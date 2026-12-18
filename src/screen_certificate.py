"""Outward-rounded Clements counterexamples using python-flint (Arb).

Run from the project root with python3 -m src.screen_certificate.
The only shared input with the dense calculation is the definition of a
Clements gate. The entries below are generated directly from the pyramid.
"""
from functools import lru_cache

from flint import arb, arb_mat, ctx


def identity(n):
    return arb_mat([[int(i == j) for j in range(n)] for i in range(n)])


def certificate(n, kernel):
    gates = [(c, p) for c in range(n) for p in range(n - 1) if (p + c) % 2]
    count = len(gates)
    transitions, sources = [], []
    for c in range(n):
        transition, source = identity(n), arb_mat(n, count)
        for j, (column, p) in enumerate(gates):
            if c != column:
                continue
            k = min(2 * (p + 1), 2 * (n - 1 - p), 2 * c + 1, 2 * (n - 1 - c) + 1)
            bar = arb(1) / (1 + k)
            transition[p, p] = transition[p + 1, p + 1] = bar
            transition[p + 1, p] = transition[p, p + 1] = k * bar
            source[p, j] = source[p + 1, j] = arb(1) / 2
        transitions.append(transition)
        sources.append(source)

    @lru_cache(None)
    def kernel_at(square):
        distance2 = arb(100 * square) / (9 * n * n)
        return (-distance2.sqrt() if kernel == "exp" else -distance2 / 2).exp()

    covariance = arb_mat([[kernel_at((c - d)**2 + (p - q)**2) for d, q in gates]
                          for c, p in gates])

    @lru_cache(None)
    def at_cut(cut):
        left = arb_mat(n, count)
        right = arb_mat(n, count)
        for j in range(cut):
            left = transitions[j] * left + sources[j]
        for j in reversed(range(cut, n)):
            right = transitions[j] * right + sources[j]
        return left + right

    def explained(left, right):
        # Innovation relative to the entire left screen. Its last coordinate
        # is the negative sum of the rest, so take a nonsingular principal minor.
        transition = identity(n)
        for j in range(left, right):
            transition = transition * transitions[j]
        innovation = at_cut(right) - transition.transpose() * at_cut(left)
        metric = identity(n) - transition.transpose() * transition
        gram = arb_mat([row[:-1] for row in metric.tolist()[:-1]])
        basis = arb_mat(innovation.tolist()[:-1])
        captured = (at_cut(left) * covariance * at_cut(left).transpose()).trace()
        return captured + gram.solve(basis * covariance * basis.transpose()).trace()

    a, b = n // 4, 3 * n // 4
    return explained(a + 1, b) - explained(a, b)


if __name__ == "__main__":
    ctx.prec = 128
    for kernel in ("exp", "gauss"):
        gap = certificate(32, kernel)
        lo, hi = {"exp": ("0.08598096056", "0.08598096057"),
                  "gauss": ("0.52112981215", "0.52112981216")}[kernel]
        if not arb(lo) < gap < arb(hi):
            raise ArithmeticError(f"Interval failed to certify {kernel} gain")
        print(f"N=32, u=3/10, {kernel}, residual(8,24) - residual(9,24) = {gap}")
