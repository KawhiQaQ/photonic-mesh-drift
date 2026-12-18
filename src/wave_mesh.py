"""Full complex MZI propagation and small-memory calibration for the finite-drift sweep."""

from __future__ import annotations

import ctypes
import hashlib
import os
import subprocess
from pathlib import Path

import numpy as np
from scipy import fft, special

from .mzi import clements_layout

_NATIVE = None


def transfer_backend():
    global _NATIVE
    if _NATIVE is None:
        source = Path(__file__).with_name("mesh_transfer.cpp")
        digest = hashlib.sha256(source.read_bytes()).hexdigest()[:16]
        build = source.resolve().parents[1] / "results" / ".native"
        build.mkdir(parents=True, exist_ok=True)
        target = build / f"clements-transfer-{digest}.so"
        if not target.exists():
            tmp = target.with_suffix(f".{os.getpid()}.so")
            subprocess.run(
                ["c++", "-std=c++17", "-O3", "-fPIC", "-shared", str(source), "-o", str(tmp)], check=True
            )
            os.replace(tmp, target)
        _NATIVE = ctypes.CDLL(str(target)).mesh_transfer
        array = np.ctypeslib.ndpointer
        _NATIVE.argtypes = [
            ctypes.c_int,
            ctypes.c_int,
            array(np.int32, flags="C_CONTIGUOUS"),
            array(np.complex128, flags="C_CONTIGUOUS"),
            array(np.float64, flags="C_CONTIGUOUS"),
            array(np.float64, flags="C_CONTIGUOUS"),
        ]
        _NATIVE.restype = None
    return _NATIVE


def mix(v, p, bar):
    a, b = v[..., p], v[..., p + 1]
    v[..., p] = bar * a + (1 - bar) * b
    v[..., p + 1] = (1 - bar) * a + bar * b


class Mesh:
    def __init__(self, n):
        self.n = n
        self.gates, self.depth = clements_layout(n)
        self.port = np.array([e.p for e in self.gates], dtype=np.int32)
        self.col = np.array([e.col for e in self.gates])
        self.k = np.array([e.k for e in self.gates])
        self.odd = self.col % 2 == 1
        self.columns = []
        for c in range(self.depth):
            i, j = self.col.searchsorted([c, c + 1])
            sl = slice(i, j)
            self.columns.append((sl, self.port[sl], 1.0 / (1 + self.k[sl])))
        self.cuts = {
            "bare": (),
            "edge2": (0, n),
            "mid1": (n // 2,),
            "mid2": (n // 4, 3 * n // 4),
            "mid4": tuple((2 * j + 1) * n // 8 for j in range(4)),
        }
        self._screen_entries = {}
        self._segments = {}
        self._inverses = {}

    def angles(self, rng):
        theta = 2 * np.arcsin(np.sqrt(-np.expm1(np.log1p(-rng.random(len(self.k))) / self.k)))
        return theta, rng.uniform(0, 2 * np.pi, len(self.k))

    def blocks(self, theta, phi, external=None, alternate=False):
        # Nominal upper-arm representation. A diagonal gauge moves the physical
        # external drift to the lower input on odd columns in the matched layout.
        e = np.exp(1j * theta)
        a, b = (e - 1) * 0.5, (e + 1) * 0.5j
        left = np.exp(1j * phi)
        right = 1.0
        if external is not None:
            d = np.exp(1j * external)
            if alternate:
                left = left * np.where(self.odd, 1.0, d)
                right = np.where(self.odd, d, 1.0)
            else:
                left = left * d
        return np.column_stack((a * left, b * right, b * left, -a * right))

    def transfer(self, blocks, screens=None):
        # Push each diagonal rightwards onto the first subsequent active gate
        # on each mode. Carry inactive modes through to the right boundary.
        remaining = None
        if screens:
            blocks = blocks.copy()
            remaining = np.ones(self.n, dtype=complex)
            for cut, angles in screens.items():
                if cut not in self._screen_entries:
                    slots = np.full(self.n, -1, dtype=int)
                    for c in range(self.depth - 1, cut - 1, -1):
                        sl, ports, _ = self.columns[c]
                        slots[ports] = slots[ports + 1] = np.arange(sl.start, sl.stop)
                    modes = np.flatnonzero(slots >= 0)
                    upper = modes[self.port[slots[modes]] == modes]
                    lower = modes[self.port[slots[modes]] != modes]
                    self._screen_entries[cut] = (upper, slots[upper], lower, slots[lower], slots < 0)
                upper, up_ids, lower, low_ids, tail = self._screen_entries[cut]
                phasors = np.exp(1j * angles)
                blocks[up_ids, :2] *= phasors[upper, None]
                blocks[low_ids, 2:] *= phasors[lower, None]
                remaining[tail] *= phasors[tail]
        r = np.zeros((self.n, self.n))
        i = np.zeros_like(r)
        transfer_backend()(self.n, len(self.port), self.port, blocks, r, i)
        U = (r + 1j * i).T
        return U if remaining is None else U * remaining

    def segment(self, a, b):
        if (a, b) not in self._segments:
            v = np.eye(self.n)
            for _, p, bar in self.columns[a:b]:
                mix(v, p, bar)
            self._segments[a, b] = v
        return self._segments[a, b]

    def responses(self, dt, dp, alternate, bypass=None):
        n = self.n
        arm = self.port + (self.odd if alternate else 0)
        fwd = np.zeros((n + 1, n))
        back = np.zeros_like(fwd)
        energy = dt @ dt + dp @ dp + dt @ dp
        for c, (s, p, bar) in enumerate(self.columns):
            v = fwd[c + 1]
            v[:] = fwd[c]
            energy += (v[p] + v[p + 1]) @ dt[s]
            mix(v, p, bar)
            energy += 2 * v[arm[s]] @ dp[s]
            v[p] += dt[s] * 0.5
            v[p + 1] += dt[s] * 0.5
            v[arm[s]] += dp[s]
            if bypass is not None:
                energy += 2 * v @ bypass[c] + bypass[c] @ bypass[c]
                v += bypass[c]
        for c in reversed(range(n)):
            s, p, bar = self.columns[c]
            v = back[c]
            v[:] = back[c + 1]
            if bypass is not None:
                v += bypass[c]
            v[arm[s]] += dp[s]
            mix(v, p, bar)
            v[p] += dt[s] * 0.5
            v[p + 1] += dt[s] * 0.5
        profile = fwd + back
        profile -= profile.mean(axis=1, keepdims=True)
        energy -= (dt.sum() + dp.sum() + (0. if bypass is None else bypass.sum())) ** 2 / n
        return energy, profile

    def calibrate(self, energy, profile, name, endpoints=False):
        cuts = self.cuts[name]
        if not cuts:
            return {}, energy, profile[0] @ profile[-1] if endpoints else None
        if name not in self._inverses:
            blocks = [[self.segment(a, b) if a <= b else self.segment(b, a).T for b in cuts] for a in cuts]
            self._inverses[name] = np.linalg.pinv(np.block(blocks) - 1 / self.n, hermitian=True, rcond=1e-10)
        rhs = profile[list(cuts)].ravel()
        phase = -self._inverses[name] @ rhs
        command = dict(zip(cuts, phase.reshape(-1, self.n)))
        overlap = None
        if endpoints:
            left, right = profile[0].copy(), profile[-1].copy()
            for c, value in command.items():
                left += self.segment(0, c) @ value
                right += value @ self.segment(c, self.depth)
            overlap = (left - left.mean()) @ (right - right.mean())
        return command, energy + rhs @ phase, overlap


def matched_alternating_angles(mesh, phi):
    # Push the residual diagonal from the input (right) to the output (left).
    residual = np.zeros(mesh.n)
    mapped = phi.copy()
    for c in reversed(range(mesh.n)):
        s, p, _ = mesh.columns[c]
        a, b = residual[p].copy(), residual[p + 1].copy()
        if c % 2:
            mapped[s] = a - phi[s] - b
            residual[p] = residual[p + 1] = a - phi[s]
        else:
            mapped[s] = phi[s] + b - a
            residual[p] = residual[p + 1] = b
    return mapped, np.exp(-1j * residual)[:, None]


class DriftField:
    """Unit variance on the physical gate grid; open-boundary target covariance."""

    def __init__(self, mesh, kernel, u, *, cutoff=0.5):
        if kernel == "thermal_k0" and cutoff <= 0:
            raise ValueError("The thermal cutoff must be positive")
        self.mesh, self.kernel, self.u = mesh, kernel, u
        n = mesh.n
        if np.isinf(u):
            return
        if kernel == "gauss":
            x = np.arange(n)
            cov = np.exp(-0.5 * ((x[:, None] - x) / (n * u)) ** 2)
            eig, V = np.linalg.eigh(cov)
            self.root = V * np.sqrt(eig.clip(min=0))
            if np.max(np.abs(self.root @ self.root.T - cov)) > 2e-12:
                raise ArithmeticError("Gaussian root changed the target covariance")
        else:
            for factor in (2, 4, 6, 8, 12, 16, 24, 32):
                size = factor * n
                x = np.arange(size)
                x = np.minimum(x, size - x)
                r = np.hypot(x[:, None], x)
                if kernel == "exp":
                    cov = np.exp(-r / (n * u))
                elif kernel == "thermal_k0":
                    cov = special.k0(np.hypot(r, cutoff) / (n * u)) / special.k0(cutoff / (n * u))
                else:
                    raise ValueError(kernel)
                # Only the extension outside the physical lag square is tapered.
                z = np.clip((x - (n - 1)) / (size / 2 - (n - 1)), 0.0, 1.0)
                taper = 1 - z**3 * (10 - 15 * z + 6 * z * z)
                cov *= taper[:, None] * taper
                spectrum = fft.rfft2(cov).real
                if spectrum.min() >= 0:
                    self.root = np.sqrt(spectrum)
                    self.size = size
                    break
            else:
                raise ArithmeticError("No positive circulant extension found")

    def draw(self, rng):
        m = self.mesh
        if np.isinf(self.u):
            return np.full(len(m.port), rng.standard_normal())
        if self.kernel == "gauss":
            grid = self.root @ rng.standard_normal((m.n, m.n)) @ self.root.T
        else:
            size = self.size
            grid = fft.irfft2(self.root * fft.rfft2(rng.standard_normal((size, size))), s=(size, size))
        return grid[m.col, m.port]
