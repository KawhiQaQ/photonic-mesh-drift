"""Steady 2.5D finite-volume heat transport for longitudinal N++ Si shifters."""

from functools import lru_cache
import numpy as np
from scipy import fft, linalg, sparse

PITCH = 16.0  # micrometres between rails
LENGTH = 320.0
PHASE_PER_K = 2 * np.pi * (LENGTH / 1.55) * 1.8e-4
PPI = 0.0228  # W, published N++ Si design; benchmark and power scale, not fitted
OUTLINE = (
    (2.0, 1.4, "cap"),
    (0.13, 1.4, "rib"),
    (0.09, 1.4, "slab"),
    (2.0, 1.4, "box"),
    (8.0, 148.0, "etch"),
    (12.0, 148.0, "handle"),
    (40.0, 148.0, "handle"),
    (100.0, 148.0, "handle"),
    (140.0, 148.0, "handle"),
    (200.0, 148.0, "handle"),
)


class Stack:
    """The DCT diagonalizes insulated x faces. Each mode retains the full y,z conductance matrix."""

    def __init__(self, rails, bins, trenches=(), subx=2, dy=4.0, split_z=1, margin=80.0, width=4.0):
        self.rails = np.asarray(rails, dtype=float)
        self.bins = bins
        self.subx = subx
        self.nx = bins * subx
        self.dx = LENGTH * 1e-6 / subx
        lo, hi = self.rails.min() - margin, self.rails.max() + margin
        edges = [lo, hi, *np.arange(lo, hi, dy)]
        for r in self.rails:
            edges.extend(r + np.array([-2.05, -1.05, -0.25, 0.25, 1.05, 2.05]))
        for r in trenches:
            edges.extend((r - width / 2, r + width / 2))
        edges = np.unique(np.round(edges, 9))
        y = (edges[:-1] + edges[1:]) / 2
        self.dy = np.diff(edges) * 1e-6
        near = np.min(abs(y[:, None] - self.rails), axis=1)
        trench = np.zeros(len(y), bool)
        for r in trenches:
            trench |= abs(y - r) < width / 2
        layers = [(d / split_z, k, tag) for d, k, tag in OUTLINE for _ in range(split_z)]
        self.dz = np.array([d for d, _, _ in layers]) * 1e-6
        self.ny, self.nz = len(y), len(layers)
        shape = (self.ny, self.nz)
        cond = np.empty(shape)
        H = np.zeros((*shape, len(rails)))
        W = np.zeros_like(H)
        for j, (d, k, tag) in enumerate(layers):
            c = np.full(len(y), k)
            if tag == "rib":
                c[near < 0.25] = 148.0
            if tag == "slab":
                c[near < 2.05] = 148.0
            if tag not in ("handle",):
                c[trench] = 0.026
            cond[:, j] = c
            for a, r in enumerate(self.rails):
                dist = abs(y - r)
                if tag == "slab":
                    H[:, j, a] = self.dy * d * ((dist > 1.05) & (dist < 2.05))
                if tag in ("slab", "rib"):
                    W[:, j, a] = self.dy * d * (dist < 0.25)
        self.H = H.reshape(-1, len(rails))
        self.H /= self.H.sum(axis=0)
        W = W.reshape(-1, len(rails))
        self.W = sparse.csr_matrix((W / W.sum(axis=0)).T)
        gx = cond * self.dy[:, None] * self.dz / self.dx
        gy = self.dx * self.dz / (0.5 * self.dy[:-1, None] / cond[:-1] + 0.5 * self.dy[1:, None] / cond[1:])
        gz = (
            self.dx * self.dy[:, None] / (0.5 * self.dz[:-1] / cond[:, :-1] + 0.5 * self.dz[1:] / cond[:, 1:])
        )
        sink = 2 * self.dx * self.dy * cond[:, -1] / self.dz[-1]
        diag = np.zeros(shape)
        diag[:-1] += gy
        diag[1:] += gy
        diag[:, :-1] += gz
        diag[:, 1:] += gz
        diag[:, -1] += sink
        self.ab = np.zeros((self.nz + 1, diag.size))
        self.ab[0] = diag.ravel()
        self.ab[self.nz, : -self.nz] = -gy.ravel()
        self.ab[1].reshape(shape)[:, :-1] = -gz
        self.gx = gx.ravel()
        self.sink = sink
        self._green = None

    def band(self, m):
        a = self.ab.copy()
        a[0] += self.gx * (4 * np.sin(np.pi * m / (2 * self.nx)) ** 2)
        return a

    def modal_green(self):
        if self._green is None:
            green = []
            for m in range(self.nx):
                ch = linalg.cholesky_banded(self.band(m), lower=True, check_finite=False)
                T = linalg.cho_solve_banded((ch, True), self.H, check_finite=False)
                if m == 0:
                    np.testing.assert_allclose(self.sink @ T[self.nz - 1 :: self.nz], 1.0, atol=5e-10)
                green.append(self.W @ T)
            self._green = np.array(green)
        return self._green

    def temperature(self, power, point_fraction=None):
        """W per physical 320 µm source. Returns segment means and a single FV thermometer voxel."""
        Q = np.repeat(power / self.subx, self.subx, axis=-2)
        modal = fft.dct(Q, type=2, axis=-2, norm="ortho")
        T = fft.idct(np.einsum("mij,...mj->...mi", self.modal_green(), modal), type=2, axis=-2, norm="ortho")
        fine = T.reshape(*T.shape[:-2], self.bins, self.subx, len(self.rails))
        point = (
            self.subx // 2 if point_fraction is None else min(self.subx - 1, int(point_fraction * self.subx))
        )
        return fine.mean(axis=-2), fine[..., point, :]


@lru_cache(maxsize=4)
def chip(n, trenched=True):
    rails = np.arange(n) * PITCH
    cuts = (np.arange(3, n - 1, 4) + 0.5) * PITCH if trenched else ()
    return Stack(rails, 2 * n, cuts)


def axis_weights(positions, count):
    """Piecewise-linear interpolation with constant extension at the two margins."""
    positions = np.asarray(positions)
    rows = np.arange(count)
    hi = np.searchsorted(positions, rows, side="right").clip(1, len(positions) - 1)
    lo = hi - 1
    f = np.clip((rows - positions[lo]) / (positions[hi] - positions[lo]), 0.0, 1.0)
    weights = np.zeros((count, len(positions)))
    weights[rows, lo] = 1 - f
    weights[rows, hi] = f
    return weights


class Sensors:
    def __init__(self, n, budget, subx=2):
        # Include the four corners; spacings in normalized mesh coordinates are similar.
        ny = max(2, min(n, round(np.sqrt(budget / 2))))
        nx = min(2 * n, budget // ny)
        self.y = np.rint(np.linspace(0, n - 1, ny)).astype(int)
        self.x = np.rint(np.linspace(0, 2 * n - 1, nx)).astype(int)
        self.wx = axis_weights(self.x + (subx // 2 + 0.5) / subx - 0.5, 2 * n)
        self.wy = axis_weights(self.y, n)
        self.count = ny * nx

    def estimate(self, point, read_noise):
        samples = (point + read_noise)[..., self.x[:, None], self.y]
        return self.wx @ samples @ self.wy.T


def rails_at_gates(mesh, T):
    c = 2 * mesh.col
    p = mesh.port
    return tuple(PHASE_PER_K * T[..., c + i, p + j] for i, j in ((0, 0), (0, 1), (1, 0), (1, 1)))


def bypass_phases(mesh, T):
    """Phases on two straight waveguides crossing both heated sections of each even column."""
    assert mesh.n % 2 == 0
    return PHASE_PER_K * (T[..., 0::4, :] + T[..., 1::4, :])[..., [0, -1]]


def heat_blocks(mesh, t, p, rails, bypass):
    tu, tl, eu, el = rails
    blocks = mesh.blocks(t + tu - tl, p + eu - el) * np.exp(1j * (tl + el))[:, None]
    # A straight bypass commutes through its own column. Fold its diagonal into
    # the output rows of the following active blocks.
    first = mesh.col.searchsorted(np.arange(1, mesh.n, 2))
    blocks[first, :2] *= np.exp(1j * bypass[:, 0, None])
    blocks[first + mesh.n // 2 - 1, 2:] *= np.exp(1j * bypass[:, 1, None])
    return blocks


def commands(mesh, T, alternate, policies=("edge2", "mid2")):
    tu, tl, eu, el = rails_at_gates(mesh, T)
    lower = mesh.odd if alternate else np.zeros(len(mesh.port), bool)
    other = np.where(lower, eu, el)
    diff = np.where(lower, el - eu, eu - el)
    straight = np.zeros((mesh.n, mesh.n))
    straight[::2, 0], straight[::2, -1] = bypass_phases(mesh, T).T
    _, profile = mesh.responses(tu + tl + 2 * other, diff, alternate, straight)
    return {p: mesh.calibrate(0.0, profile, p)[0] for p in policies}
