"""Independent fixed-LO versus sensor-tracked homodyne test on the trained Q,K,V,O block."""

from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.linalg import det
import torch
from .blind_transfer import TaskReadout, matrices, NOMINAL
from .soi_inference import compiled, program, SensorFilter
from .soi_heat import chip, Sensors, heat_blocks, rails_at_gates, bypass_phases, PHASE_PER_K
from .soi_operator import draw_field, NOISE_K, write_csv
from .transfer_tasks import SEEDS, OUT
from .wave_mesh import Mesh


@torch.no_grad()
def run(item, *, paired=False):
    seed, training = item
    torch.set_num_threads(1)
    task = TaskReadout("har", seed, training, "cpu")
    m = Mesh(32)
    stack = chip(32)
    sensors = Sensors(32, 64)
    t, p, out, s, _ = compiled(m, task.weights)
    nominal = np.array([d * m.transfer(m.blocks(tt, pp)) for tt, pp, d in zip(t, p, out)])
    det_nominal = det(nominal)
    rows = []
    # The original HAR sweep uses the third task stream of blind_transfer.run.
    base = 1189273 + 2 * 10000 if paired else 1623053
    conditions = ((0.30, (0.02, 0.04)),) if paired else ((0.08, (0.02,)), (0.3, (0.01, 0.02, 0.04)))
    for alt in ((True,) if paired else (False, True)):
        power = program(m, t, p, alt)
        fixed = SensorFilter(m, stack, sensors, power, alt, phase_reference=True).freeze(*NOMINAL)
        for u, levels in conditions:
            for draw in range(32):
                rng = np.random.default_rng(base + draw)
                f = (draw_field(rng, 32, u, 1) + draw_field(rng, 32, u, len(t))) / np.sqrt(2.0)
                avg, point = stack.temperature(f * power, point_fraction=0.75)
                mean_phase = PHASE_PER_K * avg.sum((1, 2)) / m.n
                sensor = point[:, sensors.x[:, None], sensors.y]
                noise = rng.normal(0, NOISE_K, sensor.shape)
                for level in levels:
                    cmd = fixed(level * sensor + noise)
                    psi = cmd["reference"].ravel().reshape(-1, 2).sum(1)
                    true = level * mean_phase.reshape(-1, 2).sum(1)
                    blocks = [
                        heat_blocks(m, tt, pp, rr, idle)
                        for tt, pp, idle, *rr in zip(
                            t, p, bypass_phases(m, level * avg), *rails_at_gates(m, level * avg)
                        )
                    ]
                    if draw == 0:
                        factors = np.array([d * m.transfer(g) for d, g in zip(out, blocks)])
                        np.testing.assert_allclose(
                            det(factors) * det_nominal.conj(),
                            np.exp(1j * m.n * level * mean_phase),
                            atol=1e-10,
                        )
                    weights = []
                    names = []
                    for screen in ("bare", "edge2", "mid2"):
                        config = cmd.get(screen)
                        if config is not None:
                            assert np.max(abs(config.sum(axis=-1))) < 1e-8
                        w, _ = matrices(m, blocks, out, s, nominal, screen, config)
                        for ref in ("fixed", "tracked", "true") if screen == "mid2" else ("fixed", "tracked"):
                            names.append((screen, ref))
                            phase = {"fixed": np.zeros_like(psi), "tracked": psi, "true": true}[ref]
                            weights.append(w * np.exp(-1j * phase[:, None, None]))
                    correct, loss = task.measure(np.array(weights))
                    for idx, (screen, ref) in enumerate(names):
                        rows.append(
                            dict(
                                seed=seed,
                                training=training,
                                alt=int(alt),
                                u=u,
                                level=level,
                                draw=draw,
                                screen=screen,
                                lo=ref,
                                correct=int(correct[idx]),
                                examples=len(task.y),
                                nll=float(loss[idx]),
                                reference_residual_mse=np.mean((psi - true) ** 2),
                                initial_phase_mse=np.mean(true**2),
                            )
                        )
        print("reference", seed, training, alt, flush=True)
    if paired:
        return rows
    write_csv(OUT / f"reference_{seed}_{training}.csv", rows)


if __name__ == "__main__":
    with ProcessPoolExecutor(3) as pool:
        list(pool.map(run, [(s, tr) for s in SEEDS for tr in ("clean", "noise")]))
