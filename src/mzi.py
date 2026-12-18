"""Exact Reck, Clements, and Achiral Clements MZI mesh layouts, Haar sampling, and finite-delta unitary engine."""

from __future__ import annotations

from dataclasses import dataclass
from typing import List, Optional, Sequence, Tuple
import numpy as np


@dataclass(frozen=True)
class MZIElement:
    """Single 2x2 Mach-Zehnder interferometer at brick-wall column `col` acting on modes `(p, p+1)`."""
    col: int
    p: int
    k: int          # Russell (2017) Haar Beta parameter: E[sin^2(theta/2)] = 1/(k+1)
    phi_arm: int    # Waveguide mode carrying the external phase shifter phi (either p or p+1)


def _asap_brickwall(
    raw_mzis: Sequence[Tuple[int, int]],
    N: int,
    alternating_phi: bool = False,
) -> Tuple[List[MZIElement], int]:
    """Assign commuting MZI layers via greedy ASAP scheduling (preserves exact product U)."""
    last_col = [-1] * N
    elements: List[MZIElement] = []
    for p, k in raw_mzis:
        c = max(last_col[p], last_col[p + 1]) + 1
        last_col[p] = c
        last_col[p + 1] = c
        arm = (p if c % 2 == 0 else p + 1) if alternating_phi else p
        elements.append(MZIElement(col=c, p=p, k=k, phi_arm=arm))
    elements.sort(key=lambda e: (e.col, e.p))
    depth = max((e.col for e in elements), default=-1) + 1
    return elements, depth


def reck_layout(N: int) -> Tuple[List[MZIElement], int]:
    """Standard Reck (1994) triangular mesh of size N with Russell Haar weights k = c + 1."""
    raw = [(c, c + 1) for r in range(N - 1, 0, -1) for c in range(r)]
    return _asap_brickwall(raw, N, alternating_phi=False)


def reck_diagonal_order(N: int) -> List[MZIElement]:
    """Reck mesh in explicit diagonal-by-diagonal order (r = N-1 down to 1, c = 0..r-1)."""
    out: List[MZIElement] = []
    idx = 0
    for r in range(N - 1, 0, -1):
        for c in range(r):
            out.append(MZIElement(col=idx, p=c, k=c + 1, phi_arm=c))
            idx += 1
    return out


def clements_layout(N: int, alternating_phi: bool = False) -> Tuple[List[MZIElement], int]:
    """Clements (2016) rectangular mesh of size N (depth N) with exact Russell Haar weights.

    When `alternating_phi=True`, external phase shifters sit on upper arm `p` in even columns
    and lower arm `p+1` in odd columns (Achiral Clements layout: gauge-equivalent on U(N),
    same gate count; see formal/PhotonicMesh/AlternatingBound.lean).
    """
    left_ops: List[Tuple[int, int]] = []
    right_ops: List[Tuple[int, int]] = []
    for i in range(1, N):
        if i % 2 == 1:
            for j in range(i):
                p = i - 1 - j
                k = min(2 * j + 1, 2 * (i - j))
                right_ops.append((p, k))
        else:
            for j in range(i):
                p = N - i + j - 1
                k = min(2 * j + 1, 2 * (i - j))
                left_ops.append((p, k))
    # U = L_1^dag ... L_K^dag * D * R_J^dag ... R_1^dag
    raw = left_ops + list(reversed(right_ops))
    return _asap_brickwall(raw, N, alternating_phi=alternating_phi)


def sample_haar_angles(
    elements: Sequence[MZIElement],
    rng: np.random.Generator,
) -> Tuple[np.ndarray, np.ndarray]:
    """Sample the internal Russell angles. Full Haar layers also need output phases."""
    M = len(elements)
    ks = np.array([e.k for e in elements], dtype=float)
    u = rng.random(M)
    # P(sin^2(theta/2) <= x) = 1 - (1 - x)^k => sin^2(theta/2) = 1 - u^(1/k)
    sin2 = 1.0 - np.power(u, 1.0 / ks)
    thetas = 2.0 * np.arcsin(np.sqrt(np.clip(sin2, 0.0, 1.0)))
    phis = rng.uniform(0.0, 2.0 * np.pi, size=M)
    return thetas, phis


def sample_haar_layer(
    N: int, elements: Sequence[MZIElement], rng: np.random.Generator,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Sample a layer D_out @ mesh and return the output phasors as a column."""
    theta, phi = sample_haar_angles(elements, rng)
    output = np.exp(1j * rng.uniform(0.0, 2.0 * np.pi, size=(N, 1)))
    return theta, phi, output


def eval_mzi_block(
    theta: float,
    phi: float,
    phi_on_lower: bool = False,
    common_mode: float = 0.0,
    bs_err1: float = 0.0,
    bs_err2: float = 0.0,
) -> np.ndarray:
    """Exact 2x2 transfer matrix of a single-arm MZI:
        T = e^{i common_mode} * B(pi/4 + bs_err2) * diag(e^{i theta}, 1) * B(pi/4 + bs_err1) * P_phi
    where B(eta) = [[cos(eta), i sin(eta)], [i sin(eta), cos(eta)]].
    """
    if bs_err1 == 0.0 and bs_err2 == 0.0:
        e_th = np.exp(1j * theta)
        m00 = 0.5 * (e_th - 1.0)
        m01 = 0.5j * (e_th + 1.0)
        m10 = m01
        m11 = 0.5 * (1.0 - e_th)
    else:
        c1, s1 = np.cos(0.25 * np.pi + bs_err1), np.sin(0.25 * np.pi + bs_err1)
        c2, s2 = np.cos(0.25 * np.pi + bs_err2), np.sin(0.25 * np.pi + bs_err2)
        e_th = np.exp(1j * theta)
        m00 = c2 * e_th * c1 - s2 * s1
        m01 = 1j * (c2 * e_th * s1 + s2 * c1)
        m10 = 1j * (s2 * e_th * c1 + c2 * s1)
        m11 = -s2 * e_th * s1 + c2 * c1

    e_ph = np.exp(1j * phi)
    if not phi_on_lower:
        T = np.array([[m00 * e_ph, m01], [m10 * e_ph, m11]], dtype=complex)
    else:
        T = np.array([[m00, m01 * e_ph], [m10, m11 * e_ph]], dtype=complex)

    if common_mode != 0.0:
        T *= np.exp(1j * common_mode)
    return T


def eval_mesh_unitary(
    N: int,
    elements: Sequence[MZIElement],
    thetas: np.ndarray,
    phis: np.ndarray,
    common_modes: Optional[np.ndarray] = None,
    bs_err1: Optional[np.ndarray] = None,
    bs_err2: Optional[np.ndarray] = None,
    screen_phases: Optional[dict[int, np.ndarray]] = None,
) -> np.ndarray:
    """Evaluate exact NxN unitary U = D_0 * C_0 * D_1 * C_1 * ... * C_{depth-1} * D_{depth}.

    `screen_phases` maps column cut `s` in {0, ..., depth} to a length-N real phase vector
    representing diagonal phase screen diag(exp(i * screen_phases[s])).
    """
    U = np.eye(N, dtype=complex)
    depth = max((e.col for e in elements), default=-1) + 1
    if screen_phases and 0 in screen_phases:
        U = U * np.exp(1j * screen_phases[0])[None, :]

    cur_col = 0
    for idx, e in enumerate(elements):
        while cur_col < e.col:
            cur_col += 1
            if screen_phases and cur_col in screen_phases:
                U = U * np.exp(1j * screen_phases[cur_col])[None, :]
        cm = 0.0 if common_modes is None else float(common_modes[idx])
        b1 = 0.0 if bs_err1 is None else float(bs_err1[idx])
        b2 = 0.0 if bs_err2 is None else float(bs_err2[idx])
        T = eval_mzi_block(
            float(thetas[idx]),
            float(phis[idx]),
            phi_on_lower=(e.phi_arm == e.p + 1),
            common_mode=cm,
            bs_err1=b1,
            bs_err2=b2,
        )
        p = e.p
        U[:, p : p + 2] = U[:, p : p + 2] @ T

    while cur_col < depth:
        cur_col += 1
        if screen_phases and cur_col in screen_phases:
            U = U * np.exp(1j * screen_phases[cur_col])[None, :]
    return U


def proj_frob_error_sq(U0: np.ndarray, U1: np.ndarray) -> float:
    """Exact global-phase-invariant Frobenius distance squared:
        min_alpha ||U1 - e^{i alpha} U0||_F^2 = ||U0||_F^2 + ||U1||_F^2 - 2 |Tr(U0^dag U1)|.
    """
    n0 = float(np.real(np.sum(U0.conj() * U0)))
    n1 = float(np.real(np.sum(U1.conj() * U1)))
    ov = float(np.abs(np.sum(U0.conj() * U1)))
    return max(0.0, n0 + n1 - 2.0 * ov)


def clements_decompose(U: np.ndarray) -> Tuple[List[MZIElement], np.ndarray, np.ndarray, np.ndarray]:
    """Exact Clements (2016) decomposition of an arbitrary NxN unitary U (for non-Haar stress tests like DFT/QFT).

    Returns (elements_in_product_order, thetas, phis, diag_phases) such that:
        U = (prod left_ops T) * diag(exp(i diag_phases)) * (prod right_ops T)
    Wait: for general perturbation tests, we absorb D into output ports via standard push-through so
    U = diag(exp(i out_phases)) * eval_mesh_unitary(N, elements, thetas, phis).
    """
    N = U.shape[0]
    Uwork = U.astype(complex).copy()
    left_blocks: List[Tuple[int, np.ndarray]] = []
    right_blocks: List[Tuple[int, np.ndarray]] = []

    for i in range(1, N):
        if i % 2 == 1:
            for j in range(i):
                r_idx = N - 1 - j
                c_idx = i - 1 - j
                a, b = Uwork[r_idx, c_idx], Uwork[r_idx, c_idx + 1]
                r2 = abs(a) ** 2 + abs(b) ** 2
                if r2 < 1e-30:
                    G = np.eye(2, dtype=complex)
                else:
                    G = np.array([[-b, a.conj()], [a, b.conj()]], dtype=complex) / np.sqrt(r2)
                Uwork[:, c_idx : c_idx + 2] = Uwork[:, c_idx : c_idx + 2] @ G
                right_blocks.append((c_idx, G.conj().T))
        else:
            for j in range(i):
                r_idx = N - i + j
                c_idx = j
                p = r_idx - 1
                a, b = Uwork[p, c_idx], Uwork[r_idx, c_idx]
                r2 = abs(a) ** 2 + abs(b) ** 2
                if r2 < 1e-30:
                    L = np.eye(2, dtype=complex)
                else:
                    L = np.array([[a.conj(), b.conj()], [-b, a]], dtype=complex) / np.sqrt(r2)
                Uwork[p : p + 2, :] = L @ Uwork[p : p + 2, :]
                left_blocks.append((p, L.conj().T))

    # Now U = L_1^dag ... L_K^dag * D * R_J^dag ... R_1^dag where D = diag(Uwork).
    # Factor each 2x2 unitary M into D_out * T(theta, phi) where T = B diag(e^{i th}, 1) B diag(e^{i ph}, 1)
    # and push D_out to the left across left_blocks!
    def factor_2x2_to_mzi(M: np.ndarray) -> Tuple[np.ndarray, float, float]:
        # T(th, ph) = i e^{i th/2} [[e^{i ph} sin(th/2), cos(th/2)], [e^{i ph} cos(th/2), -sin(th/2)]]
        # Match |M00| = sin(th/2), |M01| = cos(th/2)
        s = min(1.0, max(0.0, abs(M[0, 0])))
        th = 2.0 * np.arcsin(s)
        # We want D_out * T(th, ph) = M, so D_out[0] * i e^{i th/2} * cos(th/2) = M[0,1] (if cos > 0)
        # Better: solve directly for D_out (2 phases) and ph!
        if abs(M[0, 1]) > 1e-12:
            # T01 = i e^{i th/2} cos(th/2) => d0 = arg(M01 / T01)
            base01 = 1j * np.exp(0.5j * th) * np.cos(0.5 * th)
            d0 = np.angle(M[0, 1] / base01)
            if abs(M[0, 0]) > 1e-12:
                base00 = 1j * np.exp(0.5j * th) * np.sin(0.5 * th)
                ph = np.angle(M[0, 0] / (np.exp(1j * d0) * base00))
                base10 = 1j * np.exp(0.5j * th) * np.cos(0.5 * th) * np.exp(1j * ph)
                d1 = np.angle(M[1, 0] / base10)
            else:
                # sin(th/2) == 0 => th = 0, T = [[0, i], [i e^{i ph}, 0]]
                ph = 0.0
                d1 = np.angle(M[1, 0] / 1j)
        else:
            # cos(th/2) == 0 => th = pi, T = [[-e^{i ph}, 0], [0, 1]]
            ph = 0.0
            d0 = np.angle(M[0, 0] / (-1.0))
            d1 = np.angle(M[1, 1])
        return np.array([d0, d1], dtype=float), float(th), float(ph)

    # Push diagonal phases from right to left across ops_list = left_blocks + [D] + reversed(right_blocks)
    D_cur = np.diag(Uwork).copy()
    right_mzis: List[Tuple[int, float, float]] = []
    # For right_blocks (applied right-to-left in R_J^dag ... R_1^dag), push D_cur to the LEFT of left_blocks?
    # Actually push diagonal D from right to left across ALL blocks!
    # Start with D_run = ones on the right of R_1^dag:
    D_run = np.ones(N, dtype=complex)
    # First process reversed(right_blocks) from right to left (i.e. R_1^dag, R_2^dag, ..., R_J^dag):
    right_factored: List[Tuple[int, float, float]] = []
    for p, mat in right_blocks:
        M_eff = mat * D_run[p : p + 2][None, :]
        d_out, th, ph = factor_2x2_to_mzi(M_eff)
        D_run[p] = np.exp(1j * d_out[0])
        D_run[p + 1] = np.exp(1j * d_out[1])
        right_factored.append((p, th, ph))
    # Multiply by central D:
    D_run = D_cur * D_run
    # Now process left_blocks from right to left (i.e. reversed(left_blocks)):
    left_factored_rev: List[Tuple[int, float, float]] = []
    for p, mat in reversed(left_blocks):
        M_eff = mat * D_run[p : p + 2][None, :]
        d_out, th, ph = factor_2x2_to_mzi(M_eff)
        D_run[p] = np.exp(1j * d_out[0])
        D_run[p + 1] = np.exp(1j * d_out[1])
        left_factored_rev.append((p, th, ph))

    all_ops = list(reversed(left_factored_rev)) + list(reversed(right_factored))
    # Schedule into brick-wall columns preserving commutation order:
    last_col = [-1] * N
    staged: List[Tuple[int, int, float, float]] = []
    for p, th, ph in all_ops:
        c = max(last_col[p], last_col[p + 1]) + 1
        last_col[p] = c
        last_col[p + 1] = c
        staged.append((c, p, th, ph))
    staged.sort(key=lambda x: (x[0], x[1]))

    elements = [MZIElement(col=c, p=p, k=1, phi_arm=p) for c, p, _, _ in staged]
    thetas = np.array([th for _, _, th, _ in staged], dtype=float)
    phis = np.array([ph for _, _, _, ph in staged], dtype=float)
    out_phases = np.angle(D_run)
    return elements, thetas, phis, out_phases
