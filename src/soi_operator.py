"""Paired nonperturbative transfers under power-driven two-arm SOI drift."""

from functools import lru_cache
from pathlib import Path
import argparse
import csv
import numpy as np
from .soi_heat import chip, commands, heat_blocks, rails_at_gates, bypass_phases, Sensors
from .wave_mesh import Mesh

OUT = Path(__file__).resolve().parents[1] / "results" / "soi_task"
U_VALUES = (0.0, 0.08, 0.3, 0.7, 1.5, 3.0, np.inf)
POWER = 2e-4  # W, marginal RMS signed perturbation about a positive bias
PHASE = 0.015  # rad, ensemble RMS per sampled optical arm in matched-amplitude control
NOISE_K = 0.010


@lru_cache(maxsize=20)
def root(size, length):
    a = np.arange(size)
    cov = np.exp(-0.5 * ((a[:, None] - a) / length) ** 2)
    vals, vecs = np.linalg.eigh(cov)
    return (vecs * np.sqrt(vals.clip(0))) @ vecs.T


def draw_field(rng, n, u, batch):
    if np.isinf(u):
        return np.broadcast_to(rng.normal(size=(batch, 1, 1)), (batch, 2 * n, n))
    z = rng.normal(size=(batch, 2 * n, n))
    if u == 0:
        return z
    return root(2 * n, 2 * n * u) @ z @ root(n, n * u)


def power_positions(m, field, alt):
    r, c = m.port, 2 * m.col
    q = np.zeros_like(field)
    q[:, c, r] = field[:, c, r]
    q[:, c + 1, r + (m.odd if alt else 0)] = field[:, c + 1, r]
    return POWER * q


def residual(ideal, actual):
    return max(0.0, 2.0 - 2.0 * abs(np.vdot(ideal, actual)) / len(ideal))


def write_csv(path, rows):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)


def run(n, draws):
    m = Mesh(n)
    rows = []
    for trenched in (False, True):
        stack = chip(n, trenched)
        stack.modal_green()
        for ui, u in enumerate(U_VALUES):
            for alt in (False, True):
                pilot = np.random.default_rng(200423 + n + ui)
                # Separate draws set the matched-amplitude scale. One scale for the entire ensemble.
                moments = []
                for _ in range(1 if np.isinf(u) else 32):
                    f = np.ones((1, 2 * n, n)) if np.isinf(u) else draw_field(pilot, n, u, 8)
                    T, _ = stack.temperature(power_positions(m, f, alt))
                    moments.extend(np.mean(np.square(rails_at_gates(m, T)), axis=(0, 2)))
                moment = np.mean(moments)
                scale_rel_se = (
                    0.0 if np.isinf(u) else 0.5 * np.std(moments, ddof=1) / (np.sqrt(len(moments)) * moment)
                )
                factor = PHASE / np.sqrt(moment)
                # The same underlying innovations, angle draws and noise are used in all comparisons.
                field_rng = np.random.default_rng(50321 + n)
                angle_rng = np.random.default_rng(723665 + n)
                sensor_rng = np.random.default_rng(625141 + n)
                for start in range(0, draws, 8):
                    count = min(8, draws - start)
                    f = draw_field(field_rng, n, u, count)
                    avg, pts = stack.temperature(power_positions(m, f, alt))
                    for j, (T, point) in enumerate(zip(avg, pts)):
                        t, p = m.angles(angle_rng)
                        ideal = m.transfer(m.blocks(t, p))
                        noise = sensor_rng.normal(scale=NOISE_K, size=point.shape)
                        for drive, scale in (("power", 1.0), ("phase", factor)):
                            actual = heat_blocks(
                                m, t, p, rails_at_gates(m, T * scale), bypass_phases(m, T * scale)
                            )
                            base = dict(
                                n=n,
                                trench=int(trenched),
                                u=u,
                                alt=int(alt),
                                draw=start + j,
                                drive=drive,
                                watts_scale=scale,
                                scale_rel_se=scale_rel_se if drive == "phase" else 0.0,
                                phase_rms=np.sqrt(np.mean(np.square(rails_at_gates(m, T * scale)))),
                            )

                            def record(observation, screens, sensors, noise_k, field_rmse, config):
                                rows.append(
                                    dict(
                                        **base,
                                        observation=observation,
                                        screens=screens,
                                        sensors=sensors,
                                        noise_K=noise_k,
                                        field_rmse_K=field_rmse,
                                        d2_per_mode=residual(ideal, m.transfer(actual, config)),
                                    )
                                )

                            record("off", "bare", 0, 0.0, 0.0, {})
                            configs = commands(m, T * scale, alt)
                            for policy, cmd in configs.items():
                                record("full", policy, 0, 0.0, 0.0, cmd)
                            budgets = (2, 4, 8) if u in (0.0, 0.3) and drive == "power" else (2,)
                            for b in budgets:
                                sens = Sensors(n, b * n)
                                for noise_k in (
                                    (0.0, NOISE_K)
                                    if b == 2 and u in (0.0, 0.3) and drive == "power"
                                    else (NOISE_K,)
                                ):
                                    interp = sens.estimate(point * scale, noise if noise_k else 0.0)
                                    rmse = np.sqrt(np.mean((interp - T * scale) ** 2))
                                    for policy, cmd in commands(m, interp, alt).items():
                                        record("sparse", policy, sens.count, noise_k, rmse, cmd)
            print("operator", n, trenched, u, flush=True)
    write_csv(OUT / f"operator_{n}.csv", rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("n", type=int)
    parser.add_argument("--draws", type=int, default=96)
    args = parser.parse_args()
    run(args.n, args.draws)
