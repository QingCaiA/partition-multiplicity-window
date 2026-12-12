"""Finite checks for the occupied multiplicity field. Run: python check.py

For each integer partition let I_m indicate that some part occurs m times.
The field at z uses weights sqrt(t/H) m**(1/2+z/H), with t=pi/sqrt(6n)
and H=log(1/t). Differentiating r times adds (log(m)/H)**r. Covariances
are for uniform partitions, with the population denominator p(n).

All tests run under python -O. The analytical row sum uses K = floor(exp(H/2)), as in the note.
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import exp, floor, fsum, gamma, isclose, log, pi, sqrt

N = 28
POINTS = [(z, r) for z in (-1, 0, 1) for r in (0, 1)]
C = 1 - pi / 4  # Var(sqrt(E)) for E exponential with mean one


def check(condition, context):
    if not condition:
        raise AssertionError(context)


def partitions(n, cap):
    """Enumerate unordered partitions once by successively choosing the largest part."""
    if not n:
        yield ()
    for j in range(min(n, cap), 0, -1):
        for tail in partitions(n - j, j):
            yield (j,) + tail


def coefficients(forbidden=(), cap=N):
    """[q^n] product_{j=1..N} sum_{0<=r<=cap, r not forbidden} q^(jr)."""
    a = [1] + [0] * N
    for j in range(1, N + 1):
        b = [0] * (N + 1)
        for r in range(min(cap, N // j) + 1):
            if r not in forbidden:
                shift = j * r
                for i in range(N + 1 - shift):
                    b[i + shift] += a[i]
        a = b
    return a


def check_partitions():
    bounded = [coefficients(cap=m) for m in range(N + 1)]
    avoid = {m: coefficients((m,)) for m in range(1, N + 1)}
    neither = {p: coefficients(p) for p in combinations(avoid, 2)}
    total = comparisons = 0
    max_error = 0.0
    for n in range(4, N + 1):
        sets = [set(Counter(p).values()) for p in partitions(n, n)]
        count = bounded[N][n]
        check(len(sets) == count, ("partition count", n))
        total += count
        ranks = range(1, n + 1)
        singles = Counter(m for s in sets for m in s)
        pairs = Counter(p for s in sets for p in combinations(sorted(s), 2))
        maxima = Counter(max(s) for s in sets)
        one = {m: count - avoid[m][n] for m in ranks}
        both = {}
        for i in ranks:
            check(singles[i] == one[i], ("occupancy", n, i))
            check(maxima[i] == bounded[i][n] - bounded[i - 1][n], ("maximum", n, i))
            for j in range(i + 1, n + 1):
                pair = count - avoid[i][n] - avoid[j][n] + neither[i, j][n]
                check(pairs[i, j] == pair, ("pair", n, i, j))
                both[i, j] = both[j, i] = pair
            both[i, i] = one[i]

        t = pi / sqrt(6 * n)
        h = log(1 / t)
        weights, centered = [], []
        for z, r in POINTS:
            w = {m: sqrt(t / h) * m ** (0.5 + z / h) * (log(m) / h) ** r for m in ranks}
            weights.append(w)
            values = [fsum(w[m] for m in s) for s in sets]
            mean = fsum(values) / count
            centered.append([x - mean for x in values])
        # The second calculation uses integer covariance numerators from the products.
        num = {(i, j): count * both[i, j] - one[i] * one[j] for i in ranks for j in ranks}
        for a, b in combinations_with_replacement(range(len(POINTS)), 2):
            direct = fsum(x * y for x, y in zip(centered[a], centered[b])) / count
            gf = fsum(weights[a][i] * weights[b][j] * num[i, j]
                      for i in ranks for j in ranks) / count**2
            check(isclose(direct, gf, rel_tol=1e-11, abs_tol=1e-11),
                  ("covariance", n, POINTS[a], POINTS[b], direct, gf))
            max_error = max(max_error, abs(direct - gf))
            comparisons += 1
    print(f"PASS n=4..{N}: {total} partitions, all single/pair counts and maximum laws")
    print(f"PASS {comparisons} centered field/derivative covariances, max abs error {max_error:.3g}")


def integral(a, d):
    """Integral of exp(a*u) u**d from 1/2 to 1, by integration by parts."""
    if a == 0:
        return (1 - 0.5 ** (d + 1)) / (d + 1)
    value = (exp(a) - exp(a / 2)) / a
    for k in range(1, d + 1):
        value = (exp(a) - 0.5**k * exp(a / 2) - k * value) / a
    return value


def check_rows():
    """Compare independent exponential row covariances with the Brownian kernel.

    At u_j=1-log(j)/H the model in equation (4) sums independent centered sqrt(E_j)
    with coefficients exp(z*u_j) u_j**r / sqrt(H*j). For r=0 we also use
    the varying powers E_j**(1/2+z/H), with their exact gamma covariances.
    """
    print(" H      K   max frozen error (r,s=0,1)   max varying-power error (r=s=0)")
    for h in (4, 8, 12, 16, 20):
        limit = floor(exp(h / 2))
        grid = [(1 - log(j) / h, 1 / (h * j)) for j in range(1, limit + 1)]
        frozen = varying = 0.0
        for (z, r), (w, s) in combinations_with_replacement(POINTS, 2):
            a, d = z + w, r + s
            rows = fsum(exp(a * u) * u**d * weight for u, weight in grid)
            target = integral(a, d)
            # exp(a*u_x)*u_x**d/x decreases on [1, exp(H/2)] since H>=4
            # and a>=-2. Left and right integral bounds differ by exp(a)/H.
            check(-1e-13 <= rows - target <= exp(a) / h + 1e-13,
                  ("row integral bound", h, a, d, rows, target))
            frozen = max(frozen, C * abs(rows - target))
            if d == 0:
                p, q = 0.5 + z / h, 0.5 + w / h
                cov = gamma(1 + p + q) - gamma(1 + p) * gamma(1 + q)
                check(cov > 0, ("power covariance", h, z, w))
                varying = max(varying, abs(cov * rows - C * target))
        print(f"{h:2d}  {limit:5d}   {frozen:21.9f}   {varying:28.9f}")
    print("PASS all Brownian kernel quadrature bounds")


if __name__ == "__main__":
    check_partitions()
    check_rows()
