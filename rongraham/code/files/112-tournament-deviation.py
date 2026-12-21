#!/usr/bin/env python3
"""#112 -- the deviation of a tournament (Chung-Graham, Quasi-random set systems, JAMS 1991, (10.1), p.184).

dev T = n^-4 sum_{v0..v3} mu(v0,v1)mu(v1,v2)mu(v2,v3)mu(v3,v0) = n^-4 tr M^4, M = I + S, S skew +-1.
Identity: n^4 dev T = n(n-1)(n-2)(n-3)/3 + n(n-1)(2n-9) + n - 32 (N_so + N_si), where N_so (N_si) is the
number of 4-sets inducing a vertex dominating (dominated by) a 3-cycle.  Hence
max_T dev T = 1/3 - 22/(3n^2) + 8/n^3 (n >= 2), attained iff N_so = N_si = 0, and rho = 1/3.

Checks: the four 4-vertex tournaments and their Hamiltonian-cycle sign sums; the identity for every
labelled tournament with n <= 6 (n <= 5 with --quick) and for random tournaments up to n = 14; the
maximum per n for n <= 6 by exhaustion; transitive tournaments attain the formula.
"""
import sys, itertools, random, time
from fractions import Fraction
QUICK = "--quick" in sys.argv
T0 = time.time()

def tournaments(n):
    pairs = list(itertools.combinations(range(n), 2))
    for bits in range(1 << len(pairs)):
        mu = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for k, (i, j) in enumerate(pairs):
            s = 1 if bits >> k & 1 else -1
            mu[i][j] = s; mu[j][i] = -s
        yield mu

def tr4(mu):
    n = len(mu)
    M2 = [[sum(mu[i][k] * mu[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    return sum(M2[i][j] * M2[j][i] for i in range(n) for j in range(n))

def wins(mu, i, j): return mu[i][j] == -1          # arcs are the pairs with mu = -1 (p.183); either convention works

def kind4(mu, X):
    """classify the 4-set X: 'tt' transitive, 'strong', 'so' (source + C3), 'si' (sink + C3)"""
    out = {v: sum(wins(mu, v, w) for w in X if w != v) for v in X}
    sc = sorted(out.values())
    if sc == [0, 1, 2, 3]: return "tt"
    if sc == [1, 1, 2, 2]: return "strong"
    if sc == [1, 1, 1, 3]: return "so"
    if sc == [0, 2, 2, 2]: return "si"
    raise AssertionError(sc)

def cyc_sum(mu, X):
    a, b, c, d = X
    return sum(mu[p][q] * mu[q][r] * mu[r][s] * mu[s][p] for (p, q, r, s) in ((a, b, c, d), (a, b, d, c), (a, c, b, d)))

print("== 1. 4-vertex tournaments")
sig = {}
for mu in tournaments(4):
    sig.setdefault(kind4(mu, (0, 1, 2, 3)), set()).add(cyc_sum(mu, (0, 1, 2, 3)))
assert sig == {"tt": {1}, "strong": {1}, "so": {-3}, "si": {-3}}
print("   sum of the three Hamiltonian 4-cycle signs: transitive +1, strong +1, source+C3 -3, sink+C3 -3")

def formula(n, nbad): return n * (n - 1) * (n - 2) * (n - 3) // 3 + n * (n - 1) * (2 * n - 9) + n - 32 * nbad

print("== 2. the identity")
nmax = 5 if QUICK else 6
for n in range(1, nmax + 1):
    best = None; cnt = 0
    for mu in tournaments(n):
        nbad = sum(kind4(mu, X) in ("so", "si") for X in itertools.combinations(range(n), 4))
        t = tr4(mu); assert t == formula(n, nbad); cnt += 1
        best = t if best is None else max(best, t)
    mx = Fraction(best, n ** 4)
    if n >= 2: assert mx == Fraction(1, 3) - Fraction(22, 3 * n * n) + Fraction(8, n ** 3) < Fraction(1, 3)
    print("   n = %d: identity holds for all %5d labelled tournaments; max dev = %s" % (n, cnt, mx))
rng = random.Random(112)
for _ in range(60 if QUICK else 300):
    n = rng.randint(7, 14)
    mu = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for i, j in itertools.combinations(range(n), 2):
        s = rng.choice((1, -1)); mu[i][j] = s; mu[j][i] = -s
    nbad = sum(kind4(mu, X) in ("so", "si") for X in itertools.combinations(range(n), 4))
    assert tr4(mu) == formula(n, nbad)
print("   identity holds on random tournaments with 7 <= n <= 14")

print("== 3. transitive tournaments")
for n in (10, 30, 60):
    mu = [[1 if i == j else (-1 if i < j else 1) for j in range(n)] for i in range(n)]
    d = Fraction(tr4(mu), n ** 4)
    assert d == Fraction(1, 3) - Fraction(22, 3 * n * n) + Fraction(8, n ** 3)
    print("   n = %d: dev = %.6f" % (n, float(d)))
assert Fraction(formula(1, 0), 1) == 1
print("   n = 1: dev = 1 (the one-vertex tournament must be excluded from the supremum)")
print("PASS: #112 max dev T(n) = 1/3 - 22/(3n^2) + 8/n^3 for n >= 2, so rho = 1/3 (%.1fs)" % (time.time() - T0))
