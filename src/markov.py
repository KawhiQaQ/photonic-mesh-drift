"""Exact Haar-to-Markov transport kernels, closed-form finite-N formulas, and phase-screen projection."""

from __future__ import annotations

from fractions import Fraction
from typing import Dict, List, Sequence, Tuple
import numpy as np
from scipy.special import k0 as bessel_k0

from .mzi import MZIElement, clements_layout, reck_layout


# ---------------------------------------------------------------------------
# Finite-width formulas for uniform drift
# ---------------------------------------------------------------------------

def harmonic_frac(n: int) -> Fraction:
    """H_n = sum_{j=1}^n 1/j."""
    return sum((Fraction(1, j) for j in range(1, n + 1)), Fraction(0))


def odd_harmonic_frac(m: int) -> Fraction:
    """O_m = sum_{r=1}^m 1/(2r - 1)."""
    return sum((Fraction(1, 2 * r - 1) for r in range(1, m + 1)), Fraction(0))


def exact_reck_pi_formula(N: int) -> Fraction:
    """Exact uncalibrated Reck common-mode error E_Reck^(pi)(inf) for all N >= 2."""
    H_N = harmonic_frac(N)
    return (
        Fraction(N ** 3, 24)
        - Fraction(N ** 2, 4)
        - Fraction(19 * N, 24)
        + Fraction(N + 1, 2) * H_N
    )


def exact_reck_port_var_formula(N: int) -> Fraction:
    """Exact variance of the Reck harmonic port profile Var(p_in) = Var(p_out)."""
    H_N = harmonic_frac(N)
    return (
        Fraction(N ** 3, 48)
        - Fraction(N ** 2, 8)
        + Fraction(17 * N, 48)
        - Fraction(1, 4) * H_N
    )


def exact_reck_pi_port_formula(N: int) -> Fraction:
    """Exact port-compensated Reck common-mode residual E_Reck,port^(pi)(inf)."""
    H_N = harmonic_frac(N)
    return Fraction(N + 2, 2) * H_N - Fraction(3 * N, 2)


def exact_reck_harmonic_profile(N: int) -> List[Fraction]:
    """Exact p_in^(Reck,pi)(j) = p_out^(Reck,pi)(j) = (3N-1)/4 - H_N/2 - (j - H_j)/2."""
    H_N = harmonic_frac(N)
    c_N = Fraction(3 * N - 1, 4) - Fraction(1, 2) * H_N
    H_j = Fraction(0)
    out: List[Fraction] = []
    for j in range(N):
        if j > 0:
            H_j += Fraction(1, j)
        out.append(c_N - Fraction(1, 2) * (j - H_j))
    return out


def exact_reck_phi_formula(N: int) -> Fraction:
    """Exact deterministic Reck uniform external-phi error N(N^2 - 1)/12."""
    return Fraction(N * (N ** 2 - 1), 12)


def exact_clements_pi_formula(N: int) -> Fraction:
    """Exact uncalibrated Clements common-mode error E_Clem^(pi)(inf) for all N >= 2."""
    if N % 2 == 0:
        m = N // 2
        return Fraction(2 * m + 1, 2) * odd_harmonic_frac(m) - Fraction(3 * m, 2)
    # Odd N = 2m + 1: sum_{n=3}^{N} sum_{r=1}^{(n-1)//2} 1/(4r+2)
    tot = Fraction(0)
    for n in range(3, N + 1):
        m_n = (n - 1) // 2
        tot += sum((Fraction(1, 4 * r + 2) for r in range(1, m_n + 1)), Fraction(0))
    return tot


def exact_clements_phi_formula(N: int) -> Fraction:
    """Exact uncalibrated Standard Clements uniform external-phi error."""
    m = N // 2
    O_m = odd_harmonic_frac(m)
    if N % 2 == 0:
        return Fraction(m ** 3, 3) - Fraction(7 * m, 3) + (2 * m + Fraction(1, 2)) * O_m
    return (
        -Fraction(9, 8)
        - Fraction(25 * m, 12)
        + Fraction(m ** 2, 2)
        + Fraction(m ** 3, 3)
        + (2 * m + 2) * O_m
        + Fraction(9, 8 * (2 * m + 1))
    )


def exact_clements_phi_port_formula(N: int) -> Fraction:
    """Exact port-compensated Standard Clements external-phi residual."""
    m = N // 2
    O_m = odd_harmonic_frac(m)
    H_m = harmonic_frac(m)
    if N % 2 == 0:
        return -Fraction(7 * m, 2) + Fraction(1, 2) * H_m + (2 * m + 1) * O_m
    return (
        -Fraction(9, 4)
        - Fraction(7 * m, 2)
        + (2 * m + 3) * O_m
        + Fraction(9, 4 * (2 * m + 1))
    )


# ---------------------------------------------------------------------------
# Exact Rational Markov Propagation (Independent Verification of Closed Forms)
# ---------------------------------------------------------------------------

def _apply_M_frac(v: List[Fraction], p: int, k: int) -> List[Fraction]:
    w = list(v)
    bar = Fraction(1, k + 1)
    cross = Fraction(k, k + 1)
    a, b = w[p], w[p + 1]
    w[p] = bar * a + cross * b
    w[p + 1] = cross * a + bar * b
    return w


def exact_rational_uniform_metrics(
    N: int,
    elements: Sequence[MZIElement],
) -> Dict[str, object]:
    """Compute exact rational E_pi, E_pi_port, E_phi, E_phi_port, and port profiles via Markov sweep."""
    M = len(elements)
    mean = Fraction(M, N)

    # Common-mode pi: H_m^pi = 1/2 (|p><p| + |p+1><p+1|), commutes with T_m
    L_pi = [Fraction(0)] * N
    cross_pi = Fraction(0)
    for e in elements:
        cross_pi += (L_pi[e.p] + L_pi[e.p + 1]) * Fraction(1, 2)
        L_pi[e.p] += Fraction(1, 2)
        L_pi[e.p + 1] += Fraction(1, 2)
        L_pi = _apply_M_frac(L_pi, e.p, e.k)
    R_pi = [Fraction(0)] * N
    for e in reversed(elements):
        R_pi = _apply_M_frac(R_pi, e.p, e.k)
        R_pi[e.p] += Fraction(1, 2)
        R_pi[e.p + 1] += Fraction(1, 2)
    E_pi = Fraction(M, 2) + 2 * cross_pi - Fraction(M * M, N)
    var_in_pi = sum((x - mean) ** 2 for x in L_pi)
    var_out_pi = sum((x - mean) ** 2 for x in R_pi)
    E_pi_port = E_pi - var_in_pi - var_out_pi

    # External phi: H_m^phi = |phi_arm><phi_arm|, sits on RIGHT of T_m
    L_phi = [Fraction(0)] * N
    cross_phi = Fraction(0)
    for e in elements:
        L_phi = _apply_M_frac(L_phi, e.p, e.k)
        cross_phi += L_phi[e.phi_arm]
        L_phi[e.phi_arm] += Fraction(1)
    R_phi = [Fraction(0)] * N
    for e in reversed(elements):
        R_phi[e.phi_arm] += Fraction(1)
        R_phi = _apply_M_frac(R_phi, e.p, e.k)
    E_phi = Fraction(M) + 2 * cross_phi - Fraction(M * M, N)
    var_in_phi = sum((x - mean) ** 2 for x in L_phi)
    var_out_phi = sum((x - mean) ** 2 for x in R_phi)
    E_phi_port = E_phi - var_in_phi - var_out_phi

    return {
        "E_pi": E_pi,
        "E_pi_port": E_pi_port,
        "p_in_pi": L_pi,
        "p_out_pi": R_pi,
        "E_phi": E_phi,
        "E_phi_port": E_phi_port,
        "p_in_phi": L_phi,
        "p_out_phi": R_phi,
    }


def fast_uniform_metrics(N: int, elements: Sequence[MZIElement]) -> Dict[str, float]:
    """Fast O(N^2) float64 Markov sweep for large N (up to N=1024+)."""
    M = len(elements)
    mean = M / N

    L_pi = np.zeros(N, dtype=float)
    cross_pi = 0.0
    for e in elements:
        p, k = e.p, e.k
        cross_pi += 0.5 * (L_pi[p] + L_pi[p + 1])
        a = L_pi[p] + 0.5
        b = L_pi[p + 1] + 0.5
        bar = 1.0 / (k + 1)
        cross = k / (k + 1)
        L_pi[p] = bar * a + cross * b
        L_pi[p + 1] = cross * a + bar * b
    R_pi = np.zeros(N, dtype=float)
    for e in reversed(elements):
        p, k = e.p, e.k
        bar = 1.0 / (k + 1)
        cross = k / (k + 1)
        a, b = R_pi[p], R_pi[p + 1]
        R_pi[p] = bar * a + cross * b + 0.5
        R_pi[p + 1] = cross * a + bar * b + 0.5
    E_pi = 0.5 * M + 2.0 * cross_pi - (M * M) / N
    E_pi_port = E_pi - float(np.sum((L_pi - mean) ** 2) + np.sum((R_pi - mean) ** 2))

    L_phi = np.zeros(N, dtype=float)
    cross_phi = 0.0
    for e in elements:
        p, k = e.p, e.k
        bar = 1.0 / (k + 1)
        cross = k / (k + 1)
        a, b = L_phi[p], L_phi[p + 1]
        L_phi[p] = bar * a + cross * b
        L_phi[p + 1] = cross * a + bar * b
        cross_phi += L_phi[e.phi_arm]
        L_phi[e.phi_arm] += 1.0
    R_phi = np.zeros(N, dtype=float)
    for e in reversed(elements):
        p, k = e.p, e.k
        R_phi[e.phi_arm] += 1.0
        bar = 1.0 / (k + 1)
        cross = k / (k + 1)
        a, b = R_phi[p], R_phi[p + 1]
        R_phi[p] = bar * a + cross * b
        R_phi[p + 1] = cross * a + bar * b
    E_phi = M + 2.0 * cross_phi - (M * M) / N
    E_phi_port = E_phi - float(np.sum((L_phi - mean) ** 2) + np.sum((R_phi - mean) ** 2))

    return {
        "E_pi": float(E_pi),
        "E_pi_port": float(E_pi_port),
        "E_phi": float(E_phi),
        "E_phi_port": float(E_phi_port),
    }


# ---------------------------------------------------------------------------
# Full 2D Spatially Correlated Markov Kernel & Phase-Screen Projection
# ---------------------------------------------------------------------------

class MeshMarkovModel:
    """Full column-level Markov transition tables and exact centered Gram matrices for a mesh."""

    def __init__(self, N: int, elements: Sequence[MZIElement], depth: int):
        self.N = N
        self.elements = list(elements)
        self.M = len(self.elements)
        self.depth = depth

        self.cols: List[List[Tuple[int, MZIElement]]] = [[] for _ in range(depth)]
        for idx, e in enumerate(self.elements):
            self.cols[e.col].append((idx, e))

        # Column transition matrices T_c
        self.T_cols: List[np.ndarray] = []
        for c in range(depth):
            T = np.eye(N, dtype=float)
            for _, e in self.cols[c]:
                bar = 1.0 / (e.k + 1)
                cross = e.k / (e.k + 1)
                T[e.p, e.p] = bar
                T[e.p, e.p + 1] = cross
                T[e.p + 1, e.p] = cross
                T[e.p + 1, e.p + 1] = bar
            self.T_cols.append(T)

        # All-pairs transition matrices P[s1][s2] = T_{s1} ... T_{s2-1} for 0 <= s1 <= s2 <= depth
        self.P: List[List[np.ndarray]] = [[None] * (depth + 1) for _ in range(depth + 1)]  # type: ignore
        for s1 in range(depth + 1):
            cur = np.eye(N, dtype=float)
            self.P[s1][s1] = cur
            for s2 in range(s1 + 1, depth + 1):
                cur = cur @ self.T_cols[s2 - 1]
                self.P[s1][s2] = cur

        # 2D chip coordinates (col, p + 0.5) and generator vectors E_pi, E_phi
        self.pos = np.array([[e.col, e.p + 0.5] for e in self.elements], dtype=float)
        diff = self.pos[:, None, :] - self.pos[None, :, :]
        self.dist = np.linalg.norm(diff, axis=2)

        self.E_pi_vec = np.zeros((self.M, N), dtype=float)
        self.E_phi_vec = np.zeros((self.M, N), dtype=float)
        for idx, e in enumerate(self.elements):
            self.E_pi_vec[idx, e.p] = 0.5
            self.E_pi_vec[idx, e.p + 1] = 0.5
            self.E_phi_vec[idx, e.phi_arm] = 1.0

        self.K_pi_c = self._build_centered_pi_kernel()
        self.K_phi_c = self._build_centered_phi_kernel()

    def _build_centered_pi_kernel(self) -> np.ndarray:
        K = np.zeros((self.M, self.M), dtype=float)
        for c1 in range(self.depth):
            idx1 = [idx for idx, _ in self.cols[c1]]
            if not idx1:
                continue
            for i in idx1:
                K[i, i] = 0.5
            for c2 in range(c1 + 1, self.depth):
                idx2 = [idx for idx, _ in self.cols[c2]]
                if not idx2:
                    continue
                blk = self.E_pi_vec[idx1] @ self.P[c1 + 1][c2] @ self.E_pi_vec[idx2].T
                K[np.ix_(idx1, idx2)] = blk
                K[np.ix_(idx2, idx1)] = blk.T
        return K - 1.0 / self.N

    def _build_centered_phi_kernel(self) -> np.ndarray:
        K = np.zeros((self.M, self.M), dtype=float)
        for c1 in range(self.depth):
            idx1 = [idx for idx, _ in self.cols[c1]]
            if not idx1:
                continue
            for i in idx1:
                K[i, i] = 1.0
            for c2 in range(c1 + 1, self.depth):
                idx2 = [idx for idx, _ in self.cols[c2]]
                if not idx2:
                    continue
                # H^phi sits AFTER col c1 (cut c1+1) and AFTER col c2 (cut c2+1)
                blk = self.E_phi_vec[idx1] @ self.P[c1 + 1][c2 + 1] @ self.E_phi_vec[idx2].T
                K[np.ix_(idx1, idx2)] = blk
                K[np.ix_(idx2, idx1)] = blk.T
        return K - 1.0 / self.N

    def spatial_covariance(self, xi: float, kernel: str = "exp") -> np.ndarray:
        """Return M x M spatial phase-error covariance matrix C_{m,m'} with unit marginal variance."""
        if np.isinf(xi):
            return np.ones((self.M, self.M), dtype=float)
        if xi <= 0.0:
            return np.eye(self.M, dtype=float)
        if kernel == "exp":
            return np.exp(-self.dist / xi)
        if kernel == "gauss":
            return np.exp(-0.5 * (self.dist / xi) ** 2)
        if kernel == "thermal_k0":
            # Regularized 2D screened-Poisson Green's function K_0(sqrt(r^2 + a^2) / xi) / K_0(a / xi)
            a = 0.5
            r_eff = np.sqrt(self.dist ** 2 + a ** 2)
            return bessel_k0(r_eff / xi) / float(bessel_k0(a / xi))
        raise ValueError(f"Unknown kernel: {kernel}")

    def _centered_kernel(self, channel: str) -> np.ndarray:
        """pi is the half-common generator. theta includes its local 1/2 penalty."""
        if channel == "pi":
            return self.K_pi_c
        if channel == "phi":
            return self.K_phi_c
        if channel == "theta":
            return self.K_pi_c + 0.5 * np.eye(self.M)
        raise ValueError(f"Unknown drift channel {channel!r}, expected pi, theta or phi")

    def eval_error(self, C: np.ndarray, channel: str = "pi") -> float:
        Kc = self._centered_kernel(channel)
        return float(np.sum(C * Kc))

    def port_contrast_weights(self) -> tuple[np.ndarray, int]:
        """Coefficients of one traceless diagonal test of the mean π-generator."""
        ports = np.arange(self.N)
        hot = ports[(32 * ports >= 7 * self.N) & (32 * ports < 9 * self.N)]
        if self.N % 2 or len(hot) == 0:
            raise ValueError("This paired-port test requires an even width and nonempty bands")
        test = np.zeros(self.N)
        test[hot] = 1.0
        test[hot + self.N // 2] = -1.0
        weights = np.empty(self.M)
        for c, column in enumerate(self.cols):
            ids = [idx for idx, _ in column]
            weights[ids] = self.E_pi_vec[ids] @ (test @ self.P[0][c])
        return weights, 2 * len(hot)

    def screen_residual_kernel(
        self,
        screen_items: Sequence[Tuple[int, int]],
        channel: str = "pi",
    ) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
        """Compute exact Schur-complement residual kernel K_res = Kc - B G^+ B^T for weight-independent
        phase-shifter actuators located at `(cut_s, mode_j)` in `screen_items`.

        Also returns `(G_pinv, B)` so optimal U-independent actuator phases for any drift vector `delta`
        are `alpha*(delta) = -G_pinv @ (B.T @ delta)`.
        """
        Kc = self._centered_kernel(channel)
        q = len(screen_items)
        if q == 0:
            return Kc.copy(), np.zeros((0, 0)), np.zeros((self.M, 0))

        G = np.zeros((q, q), dtype=float)
        for a, (s1, j1) in enumerate(screen_items):
            for b in range(a, q):
                s2, j2 = screen_items[b]
                val = self.P[s1][s2][j1, j2] if s1 <= s2 else self.P[s2][s1][j2, j1]
                cval = val - 1.0 / self.N
                G[a, b] = cval
                G[b, a] = cval

        B = np.zeros((self.M, q), dtype=float)
        if channel in ("pi", "theta"):
            for a, (sc, j) in enumerate(screen_items):
                for c in range(self.depth):
                    idx_c = [idx for idx, _ in self.cols[c]]
                    if not idx_c:
                        continue
                    if sc <= c:
                        B[idx_c, a] = self.E_pi_vec[idx_c] @ self.P[sc][c][j, :] - 1.0 / self.N
                    else:
                        B[idx_c, a] = self.E_pi_vec[idx_c] @ self.P[c + 1][sc][:, j] - 1.0 / self.N
        else:
            for a, (sc, j) in enumerate(screen_items):
                for c in range(self.depth):
                    idx_c = [idx for idx, _ in self.cols[c]]
                    if not idx_c:
                        continue
                    # H^phi sits at cut c+1
                    if sc <= c + 1:
                        B[idx_c, a] = self.E_phi_vec[idx_c] @ self.P[sc][c + 1][j, :] - 1.0 / self.N
                    else:
                        B[idx_c, a] = self.E_phi_vec[idx_c] @ self.P[c + 1][sc][:, j] - 1.0 / self.N

        G_pinv = np.linalg.pinv(G, rcond=1e-10)
        K_res = Kc - B @ G_pinv @ B.T
        return K_res, G_pinv, B

    def full_cut_items(self, cuts: Sequence[int]) -> List[Tuple[int, int]]:
        return [(s, j) for s in cuts for j in range(self.N)]

    def eckart_young_spectrum(self, C: np.ndarray, channel: str = "pi") -> np.ndarray:
        """Sorted descending eigenvalues of C^{1/2} K_c C^{1/2} for universal rank-q lower bounds."""
        Kc = self._centered_kernel(channel)
        wC, vC = np.linalg.eigh(C)
        C_half = (vC * np.sqrt(np.maximum(wC, 0.0))) @ vC.T
        A = C_half @ Kc @ C_half
        A = 0.5 * (A + A.T)
        return np.sort(np.linalg.eigvalsh(A))[::-1]
