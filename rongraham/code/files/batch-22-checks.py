#!/usr/bin/env python3
"""Reader computations for batch 22 (1990_04, 1990_05 (+1989_06), 1990_07, 1990_08,
1990_09, 1990_10, 1990_12).

Run:  python3 batch-22-checks.py            (about 3 seconds)
      python3 batch-22-checks.py 90_05      (only the checks whose name contains the argument)

Plain Python 3, standard library only.  Every block prints what it checked;
an AssertionError means a statement recorded in the notes is wrong.
The notes cite the blocks as `check_90_04`, `check_90_05`, `check_90_07`,
`check_90_08`, `check_90_09`, `check_90_10`, `check_90_12`.
"""
import sys
import random
from fractions import Fraction as F
from math import comb, factorial, log, sqrt, e as EULER
from itertools import combinations, combinations_with_replacement, product, permutations

ONLY = sys.argv[1:]
random.seed(1990)


def section(name):
    print('\n' + '=' * 78)
    print(name)
    print('=' * 78)


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


# ---------------------------------------------------------------------------
# 1990_04  Iterated combinatorial density theorems
# ---------------------------------------------------------------------------

def check_90_04():
    section('check_90_04  Frankl-Graham-Rodl, Iterated combinatorial density theorems')

    # (a) the comment "R(2,3,r) < (r+1)!" (p.98): Ramsey numbers for triangles.
    def has_mono_triangle_free_colouring(n):
        edges = list(combinations(range(n), 2))
        idx = {e: i for i, e in enumerate(edges)}
        tris = [(idx[(a, b)], idx[(a, c)], idx[(b, c)]) for a, b, c in combinations(range(n), 3)]
        for mask in range(1 << (len(edges) - 1)):          # colour of the last edge fixed to 0
            if all(not ((mask >> x & 1) == (mask >> y & 1) == (mask >> z & 1)) for x, y, z in tris):
                return True
        return False
    assert has_mono_triangle_free_colouring(5) and not has_mono_triangle_free_colouring(6)
    print('(a) R(2,3,2) = 6 = (2+1)!  (K_5 has a triangle-free 2-colouring, K_6 has none):')
    print('    the printed strict inequality R(2,3,r) < (r+1)! fails at r = 2 (and at r = 1: 3 > 2);')
    for r in range(3, 9):
        assert int(EULER * factorial(r)) + 1 < factorial(r + 1)
    print('    for r >= 3 it holds: floor(e r!) + 1 < (r+1)!  (checked r = 3..8).  "<=" is right for r >= 2.')

    # (b) Lemma 3.2: sum_{i<l} [d choose i]_q < 2 q^{d(l-1)}
    def gauss(d, i, q):
        num = den = 1
        for j in range(i):
            num *= q ** (d - j) - 1
            den *= q ** (j + 1) - 1
        return num // den
    for q in (2, 3, 4, 5, 7):
        for d in range(1, 9):
            for l in range(1, d + 2):
                assert sum(gauss(d, i, q) for i in range(l)) < 2 * q ** (d * (l - 1)), (q, d, l)
    print('(b) sum_{i<l} [d,i]_q < 2 q^{d(l-1)} for q in {2,3,4,5,7}, d <= 8, l <= d+1.')

    # (c) a (3,1,1)-set contains all seven sums of x, y, z  (answer to the question of 1989_09)
    D = set()
    m, p, c = 3, 1, 1
    for i in range(m):
        for head in product(range(-p, p + 1), repeat=i):
            D.add(tuple(head) + (c,) + (0,) * (m - i - 1))
    sums = {v for v in product((0, 1), repeat=3) if any(v)}
    assert len(D) == 13 and sums <= D
    print('(c) the (3,1,1)-set has 13 forms and contains x, y, z, x+y, x+z, y+z, x+y+z:')
    print('    Theorem 6.1 with (m,p,c) = (3,1,1) is the iterated density theorem for FS(x,y,z).')

    # (d) Section 7: finite sums S(k,r) give finite unions U(2k,r).
    for trial in range(200):
        k = random.randint(1, 4)
        xs = [random.randint(1, 3) for _ in range(k)]
        s = sum(xs)
        pts = sorted(random.sample(range(1, 200), 3 * s))
        a, b, c = pts[0::3], pts[1::3], pts[2::3]
        X, Y, pos = [], [], 0
        for x in xs:
            X.append([(a[j], b[j]) for j in range(pos, pos + x)])
            Y.append([(b[j], c[j]) for j in range(pos, pos + x)])
            pos += x
        # the 2k sets are pairwise disjoint
        allsets = [set().union(*[set(range(u, v)) for u, v in blk]) for blk in X + Y]
        for A, B in combinations(allsets, 2):
            assert not (A & B)
        for choice in product(range(4), repeat=k):       # 0 none, 1 X_i, 2 Y_i, 3 both
            if not any(choice):
                continue
            U = set()
            for i, ch in enumerate(choice):
                if ch & 1:
                    U |= allsets[i]
                if ch & 2:
                    U |= allsets[k + i]
            runs = sum(1 for v in U if v - 1 not in U)     # number of maximal intervals
            assert runs == sum(xs[i] for i, ch in enumerate(choice) if ch)
            # endpoints of the maximal intervals lie in X* = {a_j, b_j, c_j}
            assert all(v in pts for v in U if v - 1 not in U)
            assert all(v + 1 in pts for v in U if v + 1 not in U)
    print('(d) Section 7: with X_i = union of [a_j,b_j), Y_i = union of [b_j,c_j) over the j in the')
    print('    i-th block of lengths x_1..x_k, the 2k sets are disjoint and every union over index')
    print('    sets I, J is a union of exactly sum_{i in I u J} x_i intervals with endpoints in X*')
    print('    (200 random instances): so S(k,r) => U(2k,r) once Ramsey has made the colour of a')
    print('    union of i such intervals depend only on i.')


# ---------------------------------------------------------------------------
# 1990_05  Quasi-random hypergraphs
# ---------------------------------------------------------------------------

def tK(a, P, r, N):
    """Clique density t(K_r, W) of the step function with weights a and values P (exact or float)."""
    tot = 0
    for combo in combinations_with_replacement(range(N), r):
        cnt = factorial(r)
        for i in set(combo):
            cnt //= factorial(combo.count(i))
        w = cnt
        for i in combo:
            w = w * a[i]
        for u in range(r):
            for v in range(u + 1, r):
                w = w * P[combo[u]][combo[v]]
        tot = tot + w
    return tot


def tK_grad(a, P, r, N, idx):
    """Partial derivatives of t(K_r, W) with respect to the entries P[i][j], (i,j) in idx."""
    g = {e: 0 for e in idx}
    for combo in combinations_with_replacement(range(N), r):
        cnt = factorial(r)
        for i in set(combo):
            cnt //= factorial(combo.count(i))
        mult = {}
        for u in range(r):
            for v in range(u + 1, r):
                ee = (combo[u], combo[v])
                mult[ee] = mult.get(ee, 0) + 1
        base = cnt
        for i in combo:
            base = base * a[i]
        for ee in mult:
            if ee not in g:
                continue
            w = base * mult[ee]
            for ff, mm in mult.items():
                w = w * P[ff[0]][ff[1]] ** (mm - 1 if ff == ee else mm)
            g[ee] = g[ee] + w
    return g


def step_matrix(N, fixed, free, x):
    P = [[None] * N for _ in range(N)]
    for (i, j), v in fixed.items():
        P[i][j] = P[j][i] = v
    for (i, j), v in zip(free, x):
        P[i][j] = P[j][i] = v
    return P


def clique_system(N, a, fixed, free, x, T):
    """f_r = 2^C(r,2) t(K_r) - 1 for r = 2..T and the Jacobian in the free entries."""
    P = step_matrix(N, fixed, free, x)
    f, J = [], []
    for r in range(2, T + 1):
        s = 2 ** (r * (r - 1) // 2)
        f.append(tK(a, P, r, N) * s - 1)
        g = tK_grad(a, P, r, N, free)
        J.append([g[ee] * s for ee in free])
    return f, J


def lin_solve(M, b):
    n = len(M)
    A = [list(M[i]) + [b[i]] for i in range(n)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(A[r][c]))
        A[c], A[p] = A[p], A[c]
        for r in range(n):
            if r != c:
                fac = A[r][c] / A[c][c]
                A[r] = [u - fac * v for u, v in zip(A[r], A[c])]
    return [A[i][n] / A[i][i] for i in range(n)]


def certify_clique_graphon(N, fixed, free, start, T):
    """Float Newton from `start`, then an exact-rational Krawczyk test.

    The entries of the Jacobian are polynomials with nonnegative coefficients in the
    entries of P, hence increasing in each entry, so on a box [lo,hi] the Jacobian lies
    entrywise between J(lo) and J(hi).  If  |A f(x0)| + |I - A J(box)| rho < rho  (row sums),
    the map x -> x - A f(x) sends the box into itself and has a fixed point (Brouwer),
    which is a zero of f because A is nonsingular.
    Returns the centre x0, the radius rho and a rational enclosure of 2^C(T+1,2) t(K_{T+1})."""
    m = len(free)
    af = [1.0 / N] * N
    ff = {e: float(v) for e, v in fixed.items()}
    x = list(start)
    for _ in range(50):
        f, J = clique_system(N, af, ff, free, x, T)
        d = lin_solve(J, [-v for v in f])
        x = [u + v for u, v in zip(x, d)]
        if max(abs(v) for v in d) < 1e-15:
            break
    aQ = [F(1, N)] * N
    x0 = [F(round(v * 10 ** 12), 10 ** 12) for v in x]
    rho = F(1, 10 ** 8)
    f0, J0 = clique_system(N, aQ, fixed, free, x0, T)
    Jf = [[float(v) for v in row] for row in J0]
    cols = [lin_solve(Jf, [1.0 if i == c else 0.0 for i in range(m)]) for c in range(m)]
    A = [[F(round(cols[c][r] * 10 ** 6), 10 ** 6) for c in range(m)] for r in range(m)]
    # A is nonsingular: |I - A J0| has row sums < 1
    lo = [v - rho for v in x0]
    hi = [v + rho for v in x0]
    Jlo = clique_system(N, aQ, fixed, free, lo, T)[1]
    Jhi = clique_system(N, aQ, fixed, free, hi, T)[1]
    worst = F(0)
    for i in range(m):
        rowsum = F(0)
        for j in range(m):
            assert Jlo[i][j] <= Jhi[i][j]
            mid = (1 if i == j else 0) - sum(A[i][k] * (Jlo[k][j] + Jhi[k][j]) / 2 for k in range(m))
            rad = sum(abs(A[i][k]) * (Jhi[k][j] - Jlo[k][j]) / 2 for k in range(m))
            rowsum += abs(mid) + rad
        assert rowsum < 1
        worst = max(worst, abs(sum(A[i][k] * f0[k] for k in range(m))) + rowsum * rho)
    assert worst < rho, 'Krawczyk test failed'
    assert all(F(1, 100) < v - rho and v + rho < F(99, 100) for v in x0)
    s = 2 ** ((T + 1) * T // 2)
    tlo = tK(aQ, step_matrix(N, fixed, free, lo), T + 1, N) * s
    thi = tK(aQ, step_matrix(N, fixed, free, hi), T + 1, N) * s
    return x0, rho, tlo, thi


def check_90_05():
    section('check_90_05  Chung-Graham, Quasi-random hypergraphs (and the PNAS announcement 1989_06)')

    # (a) Fact 5: H*(G) has no induced K^-_{k+1}; in fact the number of edges on k+1 points
    #     is always congruent to k+1 mod 2.
    for k in (3, 4):
        pts = range(k + 1)
        subs = list(combinations(pts, k - 1))
        ksets = list(combinations(pts, k))
        counts = set()
        for mask in range(1 << len(subs)):
            G = {subs[i] for i in range(len(subs)) if mask >> i & 1}
            ne = sum(1 for ks in ksets if sum(1 for s in combinations(ks, k - 1) if s in G) % 2 == 0)
            counts.add(ne)
        assert all(c % 2 == (k + 1) % 2 for c in counts) and k not in counts
        print('(a) k = %d: over all %d (k-1)-graphs on k+1 points, H* spans %s edges -- never k = %d'
              % (k, 1 << len(subs), sorted(counts), k))

    # (b) Fact 6, k odd: G* = {e : |e n A| even}.  Every labelled k-graph on k+1 vertices
    #     arises from exactly one of the 2^(k+1) side patterns, so Q1(k+1) holds exactly.
    for k in (3, 5):
        seen = set()
        for eps in product((0, 1), repeat=k + 1):
            seen.add(tuple((sum(eps) - eps[i]) % 2 == 0 for i in range(k + 1)))
        assert len(seen) == 2 ** (k + 1)
        seen2 = set()
        for eps in product((0, 1), repeat=k + 2):
            seen2.add(tuple(sum(eps[i] for i in ks) % 2 == 0 for ks in combinations(range(k + 2), k)))
        assert len(seen2) <= 2 ** (k + 2) < 2 ** comb(k + 2, k)
        print('(b) k = %d: side patterns -> k-graphs on k+1 points is a bijection (2^%d of each);'
              % (k, k + 1))
        print('    on k+2 points only %d of the %d k-graphs occur: Q1(k+1) holds, Q1(k+2) fails.'
              % (len(seen2), 2 ** comb(k + 2, k)))
    #     k even: parts A, A', B, B' of equal size (k = 2 and k = 4)
    for k in (2, 4):
        prob = {}
        for parts in product(range(4), repeat=k + 1):       # 0 A, 1 A', 2 B, 3 B'
            det, nrandom = [], 0
            for ks in combinations(range(k + 1), k):
                ps = [parts[i] for i in ks]
                left = all(q in (0, 1) for q in ps)
                right = all(q in (2, 3) for q in ps)
                if left:
                    det.append(sum(1 for q in ps if q == 0) % 2 == 0)
                elif right:
                    det.append(sum(1 for q in ps if q == 2) % 2 == 1)
                else:
                    det.append(None)
                    nrandom += 1
            free = [i for i, d in enumerate(det) if d is None]
            for bits in product((False, True), repeat=len(free)):
                g = list(det)
                for i, bb in zip(free, bits):
                    g[i] = bb
                key = tuple(g)
                prob[key] = prob.get(key, 0) + F(1, 4 ** (k + 1) * 2 ** len(free))
        assert len(prob) == 2 ** (k + 1) and all(v == F(1, 2 ** (k + 1)) for v in prob.values())
        print('(b) k = %d (four parts): every labelled k-graph on k+1 points has limiting density'
              ' exactly 2^-%d,' % (k, k + 1))
    print('    while A (k even) or the complement of A (k odd) spans a complete k-graph: not quasi-random.')

    # (c) Paley k-graphs: the octahedron sum.  k = 2: exactly p^2 (p-1).
    for p in (5, 7, 11, 13):
        chi = [legendre(a, p) for a in range(p)]
        S = 0
        for a in range(p):
            for b in range(p):
                inner = sum(chi[(x + a) % p] * chi[(x + b) % p] for x in range(p))
                S += inner * inner
        assert S == p * p * (p - 1)
    print('(c) Paley 2-graph: sum over (x,x\',y,y\') of chi(x+y)chi(x+y\')chi(x\'+y)chi(x\'+y\') = p^2 (p-1)')
    print('    exactly (p = 5, 7, 11, 13): the deviation is (p-1)/p^2, of order 1/p.')
    for p in (5, 7, 11):
        chi = [legendre(a, p) for a in range(p)]
        S = 0
        for a, b, c, d in product(range(p), repeat=4):      # x2, x2', x3, x3'
            sh = ((a + c) % p, (a + d) % p, (b + c) % p, (b + d) % p)
            inner = 0
            for x in range(p):
                inner += chi[(x + sh[0]) % p] * chi[(x + sh[1]) % p] * chi[(x + sh[2]) % p] * chi[(x + sh[3]) % p]
            S += inner * inner
        assert 0 <= S <= 11 * p ** 5
        print('    Paley 3-graph, p = %2d: octahedron sum = %d = %.3f p^5  (<= 11 p^5; p^6 would be random-free)'
              % (p, S, S / p ** 5))
    print('    the display on p.123 should be a sum over the remaining variables of a SQUARE of one')
    print('    character sum; Weil gives O(p^(2k-1)), i.e. deviation O(1/p), not the printed p^(2k-1/2).')

    # (d) even-intersection graph (k = 2) and 3-graph: exact deviation
    for n in (3, 4):
        V = range(1 << n)
        mu = [[1 if bin(X & Y).count('1') % 2 == 0 else -1 for Y in V] for X in V]
        S = 0
        for Y in V:
            for Y2 in V:
                inner = sum(mu[X][Y] * mu[X][Y2] for X in V)
                S += inner * inner
        assert S == (1 << n) ** 3
    print('(d) even-intersection graph on 2^[n]: signed 4-cycle sum = N^3 exactly (N = 2^n; n = 3, 4),')
    print('    so the deviation is 1/N.')

    # (e) Fact 1/2 and the sameness-graph recursion on a random 3-graph (exact identity)
    n = 6
    mu3 = {}
    for t in combinations(range(n), 3):
        mu3[t] = random.choice((1, -1))

    def m3(x, y, z):
        if len({x, y, z}) < 3:
            return 1
        return mu3[tuple(sorted((x, y, z)))]
    total = 0
    for x0, x1 in product(range(n), repeat=2):
        # sameness graph G(x0,x1): mu'(y,z) = mu(x0,y,z) mu(x1,y,z)
        ms = [[m3(x0, y, z) * m3(x1, y, z) for z in range(n)] for y in range(n)]
        dev2 = 0
        for z0 in range(n):
            for z1 in range(n):
                inner = sum(ms[y][z0] * ms[y][z1] for y in range(n))
                dev2 += inner * inner
        assert dev2 >= 0
        total += dev2
    direct = 0
    for x0, x1, y0, y1, z0, z1 in product(range(n), repeat=6):
        pr = 1
        for xx in (x0, x1):
            for yy in (y0, y1):
                for zz in (z0, z1):
                    pr *= m3(xx, yy, zz)
        direct += pr
    assert direct == total and direct >= 0
    print('(e) random 3-graph on 6 points: signed octahedron sum = %d = sum over (x,x\') of the signed' % direct)
    print('    4-cycle sums of the sameness graphs G(x,x\'), each a sum of squares (Facts 1, 2):')
    print('    dev_k(G) = average of dev_{k-1}(G(x,x\')) >= 0.')

    # (f) Question (b) of Section 11: graphs with the random number of K_r for r <= t
    #     that are not quasi-random.
    print('(f) step-function graphons with t(K_r) = 2^-C(r,2) for all 2 <= r <= t, not constant 1/2:')
    a = [F(1, 2), F(1, 2)]
    P = [[F(11, 24), F(5, 8)], [F(5, 8), F(7, 24)]]
    assert tK(a, P, 2, 2) == F(1, 2) and tK(a, P, 3, 2) == F(1, 8)
    k4 = tK(a, P, 4, 2) * 64
    assert k4 != 1
    print('    t = 3, EXACT: two halves, p11 = 11/24, p22 = 7/24, p12 = 5/8: edge density 1/2,')
    print('           triangle density 1/8, and 64 t(K_4) = %s = %.6f' % (k4, float(k4)))
    # symmetric two-block graphons cannot do it: edge density 1/2 forces q = 1 - p, and then
    # 8 t(K_3) - 1 = (2p - 1)^2 * something of one sign
    for i in range(1, 100):
        p = F(i, 100)
        q = 1 - p
        val = 8 * tK(a, [[p, q], [q, p]], 3, 2) - 1
        assert val == (2 * p - 1) ** 3
    print('           (with p11 = p22 = p, p12 = 1-p one gets 8 t(K_3) - 1 = (2p-1)^3: the diagonal blocks must differ)')
    cases = [
        (4, 2, {}, [(0, 0), (0, 1), (1, 1)], [0.462678, 0.569752, 0.397818]),
        (5, 3, {(0, 0): F(3, 10), (0, 1): F(3, 4)}, [(0, 2), (1, 1), (1, 2), (2, 2)],
         [0.277055, 0.368482, 0.647364, 0.482680]),
        (6, 3, {(0, 0): F(1, 5)}, [(0, 1), (0, 2), (1, 1), (1, 2), (2, 2)],
         [0.422103, 0.768829, 0.356925, 0.580679, 0.399855]),
        (7, 3, {}, [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)],
         [0.400967, 0.556140, 0.731289, 0.390140, 0.436697, 0.260640]),
    ]
    for T, N, fixed, free, start in cases:
        x0, rho, tlo, thi = certify_clique_graphon(N, fixed, free, start, T)
        assert thi < 1 or tlo > 1
        dev = max([abs(v - F(1, 2)) for v in x0] + [abs(v - F(1, 2)) for v in fixed.values()])
        assert dev > F(1, 20) + rho
        desc = ', '.join(['p%d%d = %s' % (i + 1, j + 1, v) for (i, j), v in fixed.items()] +
                         ['p%d%d = %.9f' % (i + 1, j + 1, float(v)) for (i, j), v in zip(free, x0)])
        print('    t = %d, CERTIFIED (%d equal blocks): %s' % (T, N, desc))
        print('           exact zero within 1e-8 of these values; 2^%d t(K_%d) in [%.8f, %.8f], not 1'
              % ((T + 1) * T // 2, T + 1, float(tlo), float(thi)))
    print('    W-random graphs of these step functions have N(K_r) = (1+o(1)) n^r / 2^C(r,2) for every')
    print('    r <= t almost surely, the wrong number of K_{t+1}, and a block of density far from 1/2.')


# ---------------------------------------------------------------------------
# 1990_07  Quantitative Versionen von kombinatorischen Partitionssaetzen
# ---------------------------------------------------------------------------

def check_90_07():
    section('check_90_07  Frankl-Graham-Rodl, Quantitative Versionen von kombinatorischen Partitionssaetzen')

    # (a) Lemma 1(ii) in a cyclic group: among k > 4d/eps^2 translates of a set of density d
    #     two meet in density > d^2 - eps.
    for trial in range(200):
        N = random.choice((101, 211, 307))
        d = random.choice((0.2, 0.35, 0.5, 0.7))
        eps = random.choice((0.5, 0.3))
        C = set(random.sample(range(N), int(d * N)))
        dd = len(C) / N
        k = int(4 * dd / eps ** 2) + 1
        bs = random.sample(range(N), k)
        best = max(len({(c + b1) % N for c in C} & {(c + b2) % N for c in C}) / N
                   for b1, b2 in combinations(bs, 2))
        assert best > dd * dd - eps
        # the Cauchy-Schwarz count behind it: sum over pairs >= (k^2 d^2 - k d) N / 2
        deg = [0] * N
        for b in bs:
            for c in C:
                deg[(c + b) % N] += 1
        pairs = sum(v * (v - 1) // 2 for v in deg)
        assert pairs >= (k * k * dd * dd - k * dd) * N / 2 - 1e-9
    print('(a) Lemma 1(ii): k > 4d/eps^2 translates always contain two meeting in density > d^2 - eps')
    print('    (200 random instances in Z_N; the count sum_x C(deg x, 2) >= N (k^2 d^2 - k d)/2 is exact).')

    # (b) the order of lower and upper density cannot be exchanged (the paper gives no example)
    def colour(n):
        if n == 1:
            return 0
        j = 0
        while n >= 2 ** (2 ** (j + 1)):
            j += 1
        return j % 2                       # n in [2^(2^j), 2^(2^(j+1)))
    col = [None] + [colour(n) for n in range(1, 2 * 65536 + 40)]
    for x in range(1, 33):
        c = col[x]
        # N = last number before a block of colour c starts, i.e. end of a block of the other colour
        for Nn in (255, 65535):
            blockcol = col[Nn]
            if blockcol == c:
                continue
            cnt = sum(1 for y in range(1, Nn + 1) if col[y] == c and col[x + y] == c)
            assert cnt / Nn < 20 / sqrt(Nn + 1)
    print('(b) colour n by the parity of floor(log2 log2 n): for every x <= 32 the proportion of')
    print('    y <= N with x, y, x+y of one colour is < 20/sqrt(N+1) at N = 255 or 65535 (whichever ends')
    print('    a block of the other colour); in general it is <= 2^(2^j) / 2^(2^(j+1)).  So the set of y')
    print('    has LOWER density 0 for every x, although its upper density is 1: the inner density in')
    print('    Satz 4.1 and in the Schur corollary must be the upper one.')

    # (c) Satz 6.1 at (k,l,r) = (2,3,2): Goodman's minimum and its monotone density
    def goodman(m):
        if m % 2 == 0:
            u = m // 2
            return u * (u - 1) * (u - 2) // 3
        if m % 4 == 1:
            u = m // 4
            return 2 * u * (u - 1) * (4 * u + 1) // 3
        u = m // 4
        return 2 * u * (u + 1) * (4 * u - 1) // 3
    for m in (3, 4, 5, 6):
        edges = list(combinations(range(m), 2))
        idx = {ed: i for i, ed in enumerate(edges)}
        tris = [(idx[(a, b)], idx[(a, c)], idx[(b, c)]) for a, b, c in combinations(range(m), 3)]
        best = min(sum(1 for x, y, z in tris if (mask >> x & 1) == (mask >> y & 1) == (mask >> z & 1))
                   for mask in range(1 << len(edges)))
        assert best == goodman(m)
    prev = F(0)
    for m in range(3, 400):
        cur = F(goodman(m), comb(m, 3))
        assert cur >= prev and cur <= F(1, 4)
        prev = cur
    assert F(goodman(6), comb(6, 3)) >= F(1, comb(6, 3))
    print('(c) f(m,2,3,2) = Goodman\'s minimum (brute force m <= 6); f(m)/C(m,3) is nondecreasing for')
    print('    3 <= m < 400 and increases to phi(2,3,2) = 1/4 >= 1/C(6,3) = 1/20 (Korollar 6.1).')
    # Erdos's conjectured value 2^(1-C(l,2)) is the random colouring's density
    for l in (3, 4, 5):
        assert F(2, 2 ** comb(l, 2)) == F(1, 2 ** (comb(l, 2) - 1))
    print('    the random 2-colouring has density 2^(1-C(l,2)) of monochromatic K_l: 1/4, 1/32, 1/512.')


# ---------------------------------------------------------------------------
# 1990_08  A whirlwind tour of computational geometry
# ---------------------------------------------------------------------------

def check_90_08():
    section('check_90_08  Graham-Yao, A whirlwind tour of computational geometry')

    # (a) the exponents
    a43, a64, a87 = log(3) / log(4), log(4) / log(6), log(7) / log(8)
    assert abs(a43 - 0.7925) < 5e-5 and abs(a64 - 0.7737) < 5e-5 and abs(a87 - 0.9358) < 5e-5
    print('(a) log_4 3 = %.4f (the paper prints 0.774), log_6 4 = %.4f, log_8 7 = %.4f (printed 0.936).'
          % (a43, a64, a87))
    T = {1: 1}

    def rec(n):
        if n not in T:
            T[n] = 3 * rec(n // 4) + 1
        return T[n]
    for j in range(3, 12):
        n = 4 ** j
        assert rec(n) == (3 ** (j + 1) - 1) // 2 and abs(rec(4 * n) / rec(n) - 4 ** a43) < 0.03
    print('    T(n) = 3T(n/4) + 1 grows like n^0.79, not n^0.774.')

    # (b) the ball-counting argument against 2^d-partitions by d hyperplanes
    #     a ball of mass w must be cut by j hyperplanes with 2^j / 2^d >= w; a hyperplane meets
    #     at most d small balls in general position, so sum of j <= d^2 is necessary.
    def best_incidences(d):
        """max over families of balls (total mass < 1) of the forced number of incidences:
        a ball forced to be cut j times has mass > 2^(j-1)/2^d; maximise sum j subject to
        sum 2^(j-1) <= 2^d - 1, also returning the fewest balls reaching more than d^2."""
        cap = 2 ** d - 1
        best = [(-1, 0)] * (cap + 1)       # best[c] = (max incidences, -balls) using cost exactly <= c
        best[0] = (0, 0)
        for cst in range(1, cap + 1):
            cand = best[cst - 1]
            for j in range(1, d + 1):
                w = 2 ** (j - 1)
                if w <= cst and best[cst - w][0] >= 0:
                    v = (best[cst - w][0] + j, best[cst - w][1] - 1)
                    if v > cand:
                        cand = v
            best[cst] = cand
        return best[cap][0]

    def fewest_balls(d):
        cap = 2 ** d - 1
        INF = 10 ** 9
        # fewest[c][s] : fewest balls with cost c and incidences >= s
        target = d * d + 1
        fewest = [[INF] * (target + 1) for _ in range(cap + 1)]
        fewest[0][0] = 0
        for cst in range(cap + 1):
            for s in range(target + 1):
                if fewest[cst][s] == INF:
                    continue
                for j in range(1, d + 1):
                    w = 2 ** (j - 1)
                    if cst + w <= cap:
                        s2 = min(target, s + j)
                        if fewest[cst + w][s2] > fewest[cst][s] + 1:
                            fewest[cst + w][s2] = fewest[cst][s] + 1
        return min(fewest[cst][target] for cst in range(cap + 1))
    res = {d: best_incidences(d) for d in range(2, 8)}
    assert all(res[d] == 2 ** d - 1 for d in res)
    assert res[4] == 15 < 16 and res[5] == 31 > 25
    assert [d for d in res if res[d] > d * d] == [5, 6, 7]
    print('(b) forced incidences can be made at most 2^d - 1: d = 4 gives 15 < 16 = d^2 (the argument')
    print('    fails by exactly one), d = 5 gives 31 > 25, and it works for every d >= 5.')
    # equal masses in d = 5: m balls of mass 1/m, each forced to j = ceil(5 + log2(1/m)) cuts
    ok = []
    for m in range(1, 32):
        j = 0
        while 2 ** j * m < 32:
            j += 1
        if j * m > 25:
            ok.append(m)
    assert ok == [13, 14, 15] + list(range(26, 32))
    assert fewest_balls(5) == 11
    print('    d = 5 with equal balls: exactly m = 13, 14, 15 (two cuts each) and 26..31 (one cut each)')
    print('    work; 13 is the least, as in the paper (26 > 25);')
    print('    with unequal masses 11 balls suffice (four of mass just over 1/8, seven just over 1/16).')

    # (c) P3: MST is a subgraph of the Delaunay triangulation; Graham's scan against brute force
    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])

    def incircle(a, b, c, d):
        m = [[p[0] - d[0], p[1] - d[1], (p[0] - d[0]) ** 2 + (p[1] - d[1]) ** 2] for p in (a, b, c)]
        det = (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
               - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
               + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))
        return det * (1 if cross(a, b, c) > 0 else -1)

    def graham_scan(pts):
        from math import atan2
        cx = sum(p[0] for p in pts[:3]) / 3.0
        cy = sum(p[1] for p in pts[:3]) / 3.0               # an interior point of the hull
        order = sorted(pts, key=lambda p: atan2(p[1] - cy, p[0] - cx))
        start = min(range(len(order)), key=lambda i: (order[i][1], order[i][0]))  # an extreme point
        order = order[start:] + order[:start]
        st = []
        for p in order + [order[0]]:
            while len(st) >= 2 and cross(st[-2], st[-1], p) <= 0:
                st.pop()
            st.append(p)
        return set(st[:-1])
    for trial in range(40):
        n = 12
        pts = list({(random.randint(0, 999), random.randint(0, 999)) for _ in range(n)})
        n = len(pts)
        dt = set()
        for i, j, k in combinations(range(n), 3):
            if cross(pts[i], pts[j], pts[k]) == 0:
                continue
            if all(incircle(pts[i], pts[j], pts[k], pts[l]) <= 0 for l in range(n) if l not in (i, j, k)):
                dt |= {(i, j), (i, k), (j, k)}
        d2 = lambda i, j: (pts[i][0] - pts[j][0]) ** 2 + (pts[i][1] - pts[j][1]) ** 2
        intree, mst = {0}, set()
        while len(intree) < n:
            i, j = min(((i, j) for i in intree for j in range(n) if j not in intree), key=lambda ed: d2(*ed))
            intree.add(j)
            mst.add((min(i, j), max(i, j)))
        assert mst <= dt
        # the diametral circle of an MST edge is empty
        for i, j in mst:
            for l in range(n):
                if l not in (i, j):
                    assert (pts[i][0] - pts[l][0]) * (pts[j][0] - pts[l][0]) + \
                           (pts[i][1] - pts[l][1]) * (pts[j][1] - pts[l][1]) >= 0
        hull = {p for p in pts if not any(
            cross(a, b, p) >= 0 and cross(b, c, p) >= 0 and cross(c, a, p) >= 0
            for a, b, c in permutations([q for q in pts if q != p], 3) if cross(a, b, c) > 0)} if n <= 12 else None
        strict = {p for p in graham_scan(pts)}
        assert strict <= hull and all(
            any(cross(a, b, p) == 0 for a, b in combinations(strict, 2)) for p in hull - strict)
    print('(c) 40 random 12-point sets: MST edges have empty diametral circles and lie in the Delaunay')
    print('    triangulation (P3); the angular-sort-and-scan hull agrees with brute force.')


# ---------------------------------------------------------------------------
# 1990_09  Balanced design of bootstrap simulations
# ---------------------------------------------------------------------------

def check_90_09():
    section('check_90_09  Graham-Hinkley-John-Shi, Balanced design of bootstrap simulations')

    def freq(rows, labels):
        return [[row.count(lab) for lab in labels] for row in rows]

    def second_order(rows, labels):
        """returns (set of sum_b f_bi^2, set of sum_b f_bi f_bj, set of sum_b f_bi)"""
        f = freq(rows, labels)
        n = len(labels)
        diag = {sum(r[i] * r[i] for r in f) for i in range(n)}
        off = {sum(r[i] * r[j] for r in f) for i in range(n) for j in range(i + 1, n)}
        first = {sum(r[i] for r in f) for i in range(n)}
        return diag, off, first

    def cyclic(blocks, n):
        return [[(v + s) % n for v in blk] for blk in blocks for s in range(n)]

    # Table 3: n = 5, B = 25 from three orthogonal Latin squares: strength-2 orthogonal array
    n = 5
    rows = [[i, j] + [(a * i + j) % n for a in (1, 2, 3)] for i in range(n) for j in range(n)]
    for c1, c2 in combinations(range(5), 2):
        assert len({(r[c1], r[c2]) for r in rows}) == n * n
    diag, off, first = second_order(rows, range(n))
    assert diag == {n * n + n * (n - 1)} and off == {n * (n - 1)} and first == {n * n}
    print('Table 3 (n = 5, B = 25): orthogonal array of strength 2; sum f^2 = n^2 + n(n-1) = 45,')
    print('    sum f_i f_j = n(n-1) = 20, i.e. (3.1): B^-1 sum f_i f_j = delta_ij + 1 - 1/n.')

    # Example 6 and Table 4
    blocks = [(0, 1, 2, 3, 4), (0, 0, 0, 1, 3), (0, 0, 0, 1, 2)]
    table = []
    for blk in blocks:
        cnt = [0] * 5
        for i in range(5):
            for j in range(5):
                if i != j:
                    cnt[(blk[i] - blk[j]) % 5] += 1
        table.append(cnt)
    assert table == [[0, 5, 5, 5, 5], [6, 3, 4, 4, 3], [6, 4, 3, 3, 4]]
    assert [sum(col) for col in zip(*table)] == [12] * 5
    diag, off, first = second_order(cyclic(blocks, 5), range(5))
    k = 3
    assert diag == {k * (2 * 5 - 1)} and off == {k * (5 - 1)} and first == {15}
    print('Example 6 (n = 5, B = 15): Table 4 reproduced (0 5 5 5 5 / 6 3 4 4 3 / 6 4 3 3 4, totals 12);')
    print('    (3.2) holds with k = 3: sum f^2 = 27, sum f_i f_j = 12.')
    blocks10 = [(0, 0, 1, 2, 3), (0, 0, 0, 1, 2)]
    diag, off, first = second_order(cyclic(blocks10, 5), range(5))
    assert diag == {2 * 9} and off == {2 * 4} and first == {10}
    print('    the B = 10 design from (0,0,1,2,3), (0,0,0,1,2) also satisfies (3.2) with k = 2.')
    # is B = n = 5 possible?  The paper stops at B = 10 ("an even smaller design exists").
    sols = [blk for blk in combinations_with_replacement(range(5), 5)
            if second_order(cyclic([blk], 5), range(5))[:2] == ({9}, {4})]
    classes = {min(tuple(sorted((v + s_) % 5 for v in blk)) for s_ in range(5)) for blk in sols}
    assert classes == {(0, 0, 1, 1, 3), (0, 0, 1, 2, 2)}
    assert sorted((v - 1) % 5 for v in (0, 0, 1, 2, 2)) == [0, 1, 1, 4, 4]      # residues 1, 4 twice, 0 once
    assert sorted((v - 3) % 5 for v in (0, 0, 1, 1, 3)) == [0, 2, 2, 3, 3]      # non-residues twice, 0 once
    print('    BUT a design with B = n = 5 exists: develop (0,0,1,1,3) or (0,0,1,2,2) mod 5 -- these are')
    print('    the only two single-block cyclic designs up to translation, and they are the residues')
    print('    {1,4} (resp. the non-residues {2,3}) twice each together with 0 once.')

    # Example 7: n = 6, B = 12 from a 2-(6,3,2) design
    bibd = [(1, 2, 5), (1, 2, 6), (1, 3, 4), (1, 3, 5), (1, 4, 6), (2, 3, 4), (2, 4, 5), (2, 3, 6), (3, 5, 6), (4, 5, 6)]
    pairs = {}
    for blk in bibd:
        for pr in combinations(blk, 2):
            pairs[pr] = pairs.get(pr, 0) + 1
    assert len(pairs) == 15 and set(pairs.values()) == {2}
    rows = [list(blk) * 2 for blk in bibd] + [[1, 2, 3, 4, 5, 6]] * 2
    diag, off, first = second_order(rows, range(1, 7))
    assert diag == {2 * (2 * 6 - 1)} and off == {2 * (6 - 1)} and first == {12}
    print('Example 7 (n = 6, B = 12): the ten blocks form a 2-(6,3,2) design; (3.2) holds with k = 2.')

    # "appears to work for B = 2n, n any even integer": needs a 2-(n, n/2, n/2 - 1) design.
    def doubled(blocks_, n):
        return [list(blk) * 2 for blk in blocks_] + [list(range(n))] * 2
    # n = q + 1, q prime: blocks QR+x with infinity, and complements of NQR+x (q = 1 mod 4);
    #                     blocks (QR u {0})+x and their complements with infinity (q = 3 mod 4)
    done = []
    for q in (3, 5, 7, 11, 13, 17, 19, 23):
        qr = {a for a in range(1, q) if legendre(a, q) == 1}
        nqr = set(range(1, q)) - qr
        n = q + 1
        blks = []
        for x in range(q):
            if q % 4 == 1:
                blks.append(sorted({(a + x) % q for a in qr} | {q}))
                blks.append(sorted(set(range(q)) - {(a + x) % q for a in nqr}))
            else:
                b0 = {(a + x) % q for a in qr | {0}}
                blks.append(sorted(b0))
                blks.append(sorted((set(range(q)) - b0) | {q}))
        assert len(blks) == 2 * (n - 1) and all(len(bk) == n // 2 for bk in blks)
        diag, off, first = second_order(doubled(blks, n), range(n))
        assert diag == {2 * (2 * n - 1)} and off == {2 * (n - 1)} and first == {2 * n}
        done.append(n)
    print('    the doubled-block construction with B = 2n needs a 2-(n, n/2, n/2-1) design; Paley-type')
    print('    designs give it for n = q+1, q prime: verified n = %s.' % done)

    # Example 8 and the quadratic residue designs with B = n
    for n in (3, 7, 11, 19, 23, 31, 43):
        qr = sorted({a * a % n for a in range(1, n)})
        blk = qr + qr + [0]                          # label n is 0 mod n
        diag, off, first = second_order(cyclic([blk], n), range(n))
        assert diag == {2 * n - 1} and off == {n - 1} and first == {n}
        nq = sorted(set(range(1, n)) - set(qr))
        diag, off, first = second_order(cyclic([nq + nq + [0]], n), range(n))
        assert diag == {2 * n - 1} and off == {n - 1}
    print('Example 8: initial block = quadratic residues twice and n once gives (3.2) with k = 1, B = n,')
    print('    for n = 3, 7, 11, 19, 23, 31, 43 (also with the non-residues).')
    b1 = [0, 0, 2, 2, 3, 3, 4, 4, 8, 8, 10]
    b2 = [0, 0, 4, 4, 5, 5, 6, 6, 8, 8, 9]
    qr11 = sorted({a * a % 11 for a in range(1, 11)})
    assert sorted(set(b1) - {10}) == sorted((a - 1) % 11 for a in qr11) and 10 == (0 - 1) % 11
    assert sorted(set(b2) - {9}) == sorted((a - 2) % 11 for a in set(range(1, 11)) - set(qr11))
    for blk in (b1, b2):
        diag, off, first = second_order(cyclic([blk], 11), range(11))
        assert diag == {21} and off == {10}
    print('    Section 4.1: the two kinds of initial block for n = 11 are the residue design shifted by -1')
    print('    and the NON-residue design shifted by -2; both satisfy (3.2).')
    # n = 4m+1: the same block works as well, and so does GF(9)
    for n in (5, 13, 17, 29, 37, 41):
        qr = sorted({a * a % n for a in range(1, n)})
        diag, off, first = second_order(cyclic([qr + qr + [0]], n), range(n))
        assert diag == {2 * n - 1} and off == {n - 1} and first == {n}
    els = [(a, b) for a in range(3) for b in range(3)]                 # GF(9) = GF(3)[i], i^2 = -1
    mul = lambda x, y: ((x[0] * y[0] - x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0]) % 3)
    add = lambda x, y: ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)
    sq = sorted({mul(x, x) for x in els if x != (0, 0)})
    rows = [[add(v, s_) for v in sq + sq + [(0, 0)]] for s_ in els]
    diag, off, first = second_order(rows, els)
    assert len(sq) == 4 and diag == {17} and off == {8} and first == {9}
    print('    The restriction to n = 4m+3 is unnecessary: the block works for n = 5, 13, 17, 29, 37, 41')
    print('    and over GF(9) (developed over the additive group): B = n for every odd prime power n.')
    # Why it works: the frequency matrix is N = J + Q, Q the Jacobsthal matrix chi(i - b), and
    # Q^T Q = nI - J, QJ = 0 for every odd prime power.  More generally N = J + C for the core C of
    # any conference matrix: a skew-Hadamard matrix of order 16 gives a design with n = B = 15.
    for n in (5, 7, 11, 13):
        Q = [[legendre(i - b, n) for i in range(n)] for b in range(n)]
        assert all(sum(row) == 0 for row in Q)
        assert all(sum(Q[b][i] * Q[b][j] for b in range(n)) == (n - 1 if i == j else -1)
                   for i in range(n) for j in range(n))
    H = [[1, 1], [-1, 1]]                                   # skew-Hadamard: H + H^T = 2I
    while len(H) < 16:
        mm = len(H)
        Ht = [[H[j][i] for j in range(mm)] for i in range(mm)]
        H = [H[i] + H[i] for i in range(mm)] + [[-v for v in Ht[i]] + Ht[i] for i in range(mm)]
    S = [[H[i][j] if i != j else 0 for j in range(16)] for i in range(16)]
    assert all(S[i][j] == -S[j][i] for i in range(16) for j in range(16))
    assert all(sum(S[i][k] * S[j][k] for k in range(16)) == (15 if i == j else 0)
               for i in range(16) for j in range(16))
    dsign = [1] + [S[0][j] for j in range(1, 16)]
    S = [[dsign[i] * dsign[j] * S[i][j] for j in range(16)] for i in range(16)]
    assert S[0][1:] == [1] * 15
    Nmat = [[1 + S[i][j] for j in range(1, 16)] for i in range(1, 16)]
    rows15 = [[lab for lab in range(15) for _ in range(Nmat[b][lab])] for b in range(15)]
    assert all(len(r) == 15 for r in rows15)
    diag, off, first = second_order(rows15, range(15))
    assert diag == {29} and off == {14} and first == {15}
    print('    Reason: N = J + Q with Q the Jacobsthal matrix (Q^T Q = nI - J, QJ = 0; checked n = 5, 7, 11, 13).')
    print('    Any conference-matrix core works: a skew-Hadamard matrix of order 16 gives n = B = 15,')
    print('    a non-prime-power case (frequencies 0, 1, 2; one label once in each row).')
    # single-block cyclic designs over Z_n for small n
    found = {}
    for n in range(2, 10):
        found[n] = len({min(tuple(sorted((v + s_) % n for v in blk)) for s_ in range(n))
                        for blk in combinations_with_replacement(range(n), n)
                        if blk[0] == 0 and second_order(cyclic([blk], n), range(n))[:2] == ({2 * n - 1}, {n - 1})})
    assert found == {2: 0, 3: 2, 4: 0, 5: 2, 6: 0, 7: 2, 8: 0, 9: 0}
    print('    single-block cyclic designs over Z_n, up to translation: %s' % found)
    # B = n needs N^T N = n I + (n-1) J with N square, so det = n^(n+1) must be a perfect square
    def det_int(M):
        M = [[F(v) for v in row] for row in M]
        nn, d = len(M), F(1)
        for c in range(nn):
            piv = next((r for r in range(c, nn) if M[r][c] != 0), None)
            if piv is None:
                return 0
            if piv != c:
                M[c], M[piv] = M[piv], M[c]
                d = -d
            d *= M[c][c]
            for r in range(c + 1, nn):
                fac = M[r][c] / M[c][c]
                M[r] = [u - fac * v for u, v in zip(M[r], M[c])]
        return d
    for n in range(2, 9):
        assert det_int([[n + (n - 1) if i == j else n - 1 for j in range(n)] for i in range(n)]) == n ** (n + 1)
    # n = 4 (a square, no determinant obstruction): exhaustive search over all 4-row designs
    n = 4
    fr = [tuple(r.count(i) for i in range(n)) for r in combinations_with_replacement(range(n), n)]
    count4 = 0

    def search(start, depth, sq_, pr):
        nonlocal count4
        if depth == n:
            if all(v == 2 * n - 1 for v in sq_) and all(v == n - 1 for v in pr.values()):
                count4 += 1
            return
        for t in range(start, len(fr)):
            f = fr[t]
            sq2 = [u + v * v for u, v in zip(sq_, f)]
            if max(sq2) > 2 * n - 1:
                continue
            pr2 = {key: pr[key] + f[key[0]] * f[key[1]] for key in pr}
            if max(pr2.values()) > n - 1:
                continue
            search(t, depth + 1, sq2, pr2)
    search(0, 0, [0] * n, {(i, j): 0 for i in range(n) for j in range(i + 1, n)})
    assert count4 == 0
    print('    det(nI + (n-1)J) = n^(n+1) (n <= 8): a design with B = n forces n^(n+1) to be a square,')
    print('    so none exists for even non-square n (2, 6, 8, 10, ...); for n = 4 an exhaustive search')
    print('    finds none either.  For even n the doubled-block designs with B = 2n are then optimal')
    print('    (B must be a multiple of n because n divides B(2n-1)).')


# ---------------------------------------------------------------------------
# 1990_10  On graphs not containing prescribed induced subgraphs
# ---------------------------------------------------------------------------

def check_90_10():
    section('check_90_10  Chung-Graham, On graphs not containing prescribed induced subgraphs')

    # (a) the constants
    for t in range(2, 9):
        eps = F(1, 10 * 2 ** (t * t + 3))
        proved = eps * eps / 24
        assert proved == F(1, 2400 * 2 ** (2 * t * t + 6))
        assert proved > F(1, 2 ** (2 * t * t + 27)) > F(1, 2 ** (2 * (t * t + 27)))
    print('(a) the proof gives (1/24) eps^2 = 2^-(2t^2+6)/2400 = 2^-(2t^2+%.2f), which is larger than the'
          % (6 + log(2400, 2)))
    print('    2^-(2t^2+27) of (13) and of the concluding remarks, itself larger than the 2^-2(t^2+27)')
    print('    printed in the Theorem: all three statements are true, the Theorem\'s is the weakest.')

    # (b) blow-ups of C_5 and of the Petersen graph: sparsest half
    def min_half(adj, cls, half):
        nv = len(adj)
        best = None
        def rec(i, left, s):
            nonlocal best
            if i == nv:
                if left == 0:
                    val = sum(s[u] * s[v] for u in range(nv) for v in adj[u] if u < v)
                    if best is None or val < best:
                        best = val
                return
            if left > (nv - i) * cls:
                return
            for x in range(min(cls, left) + 1):
                rec(i + 1, left - x, s + [x])
        rec(0, half, [])
        return best
    c5 = [[(i + 1) % 5, (i - 1) % 5] for i in range(5)]
    for nn in (1, 2, 3):
        assert min_half(c5, 2 * nn, 5 * nn) == 2 * nn * nn       # N = 10n, N^2/50 = 2 n^2
    pet = [[] for _ in range(10)]
    for i in range(5):
        for u, v in ((i, (i + 1) % 5), (i, i + 5), (i + 5, (i + 2) % 5 + 5)):
            pet[u].append(v)
            pet[v].append(u)
    for nn in (1, 2):
        assert min_half(pet, nn, 5 * nn) == 2 * nn * nn          # N = 10n again
    print('(b) blow-up of C_5 (classes 2n) and of the Petersen graph (classes n), N = 10n vertices:')
    print('    the sparsest 5n-set spans exactly 2n^2 = N^2/50 edges (n <= 3, resp. n <= 2): both are')
    print('    extremal for Erdos\'s conjecture, which asks for MORE than 2n^2 in every half.')

    # (c) Turan graphs: sparsest half
    def turan_half(parts, size):
        # parts classes of `size`; choose (parts*size)/2 vertices minimising spanned edges
        adj = [[j for j in range(parts) if j != i] for i in range(parts)]
        return min_half(adj, size, parts * size // 2)
    assert turan_half(2, 6) == 0                                  # K_3-free: bipartite, empty half
    assert F(turan_half(3, 6), 18 * 18) == F(1, 18)               # t = 4: n^2/18
    assert F(turan_half(4, 4), 16 * 16) == F(1, 16)               # t = 5: n^2/16
    assert F(turan_half(5, 4), 20 * 20) == F(2, 25)               # t = 6: 2 full + half class
    print('(c) sparsest half of the Turan graph: 0 for t = 3 (why K_3 needs the n^2/50 conjecture),')
    print('    n^2/18 for t = 4, n^2/16 for t = 5, 2n^2/25 for t = 6.')

    # (d) the split graph B(n): bisections are all n^2/8, yet no induced C_4
    for n2 in (10, 20, 50):                      # n2 = n/2
        for a in range(n2 + 1):
            assert F(a * (n2 - a)) + F(a * a, 2) + F((n2 - a) ** 2, 2) == F((2 * n2) ** 2, 8)
    n2 = 5
    V1, V2 = range(n2), range(n2, 2 * n2)
    for trial in range(30):
        adj = [[False] * (2 * n2) for _ in range(2 * n2)]
        for u, v in combinations(V1, 2):
            adj[u][v] = adj[v][u] = True
        for u in V1:
            for v in V2:
                if random.random() < 0.5:
                    adj[u][v] = adj[v][u] = True
        for q in combinations(range(2 * n2), 4):
            for a, b, c, d in ((q[0], q[1], q[2], q[3]), (q[0], q[1], q[3], q[2]), (q[0], q[2], q[1], q[3])):
                assert not (adj[a][b] and adj[b][c] and adj[c][d] and adj[d][a]
                            and not adj[a][c] and not adj[b][d])
    print('(d) B(n): a(n/2-a) + a^2/2 + (n/2-a)^2/2 = n^2/8 for every split a of a bisector (expected')
    print('    crossing edges), and 30 random instances have no induced C_4 (split graphs never do).')

    # (e) reader's sketch for H = K_t: a K_t-free graph whose half-sets are nearly uniform
    #     blow-up of a graph R on m vertices:  e(S) = sum_{ij in E(R)} s_i s_j
    m = 12
    best = None
    for trial in range(300):
        R = [[False] * m for _ in range(m)]
        for u, v in combinations(range(m), 2):
            R[u][v] = R[v][u] = random.random() < 0.5
        # clique number
        w = 0
        for size in range(1, m + 1):
            if any(all(R[u][v] for u, v in combinations(S, 2)) for S in combinations(range(m), size)):
                w = size
            else:
                break
        # worst half over 0/1 class vectors (6 full classes): |e - 1/16| in units of n^2, n = m classes
        worst = 0
        for S in combinations(range(m), m // 2):
            ee = sum(1 for u, v in combinations(S, 2) if R[u][v])
            worst = max(worst, abs(F(ee, m * m) - F(1, 16)))
        if best is None or (w, worst) < best[:2]:
            best = (w, worst)
    print('(e) blow-ups of random graphs on 12 vertices: best found has clique number %d and all'
          % best[0])
    print('    full-class halves within %.4f n^2 of n^2/16 (general bound: n^2/(8m) + n^2/sqrt(m) for a'
          % float(best[1]))
    print('    random R on m ~ 2^(t/2) vertices, which is K_t-free): half-set discrepancy 2^(-t/4+O(1)).')


# ---------------------------------------------------------------------------
# 1990_12  Topics in Euclidean Ramsey theory
# ---------------------------------------------------------------------------

def check_90_12():
    section('check_90_12  Graham, Topics in Euclidean Ramsey theory')

    # (a) the Frankl-Rodl triangles: ramps 1,2,..,k,..,2,1 on three shifted windows
    for k in range(1, 9):
        ramp = list(range(1, k + 1)) + list(range(k - 1, 0, -1))
        L = 2 * k + 1
        xs = [[0] * s + ramp + [0] * (L - len(ramp) - s) for s in range(3)]
        d = lambda u, v: sum((a - b) ** 2 for a, b in zip(u, v))
        assert d(xs[0], xs[1]) == 2 * k == d(xs[1], xs[2])
        assert d(xs[0], xs[2]) == 8 * k - 6
        assert 8 * k - 6 != 8 * k - 2
    print('(a) Frankl-Rodl points x_I (entries 1,2,...,k,...,2,1): consecutive windows are at squared')
    print('    distance 2k, windows two apart at 8k - 6, not the printed 8k - 2 (k = 1..8).  The triangle')
    print('    (sqrt 2k, sqrt 2k, sqrt(8k-6)) has apex cosine -1 + 3/(2k): angles tending to 180 degrees.')
    for k in (1, 2, 3):
        # with 8k-2 the triangle inequality 2 sqrt(2k) >= sqrt(8k-2) holds too, so only arithmetic decides
        assert 4 * 2 * k > 8 * k - 2 > 8 * k - 6
    # (b) Theorem 2.1: every 2-colouring of E(K_6) has a monochromatic 4-cycle; K_5 does not force it
    def forces_c4(n):
        edges = list(combinations(range(n), 2))
        idx = {ed: i for i, ed in enumerate(edges)}
        cyc = set()
        for q in combinations(range(n), 4):
            for a, b, c, d in ((q[0], q[1], q[2], q[3]), (q[0], q[1], q[3], q[2]), (q[0], q[2], q[1], q[3])):
                cyc.add(tuple(sorted((idx[tuple(sorted((a, b)))], idx[tuple(sorted((b, c)))],
                                      idx[tuple(sorted((c, d)))], idx[tuple(sorted((d, a)))]))))
        masks = [sum(1 << i for i in cy) for cy in cyc]
        full = (1 << len(edges)) - 1
        for col in range(1 << (len(edges) - 1)):
            if not any((col & mk) == mk or ((full ^ col) & mk) == mk for mk in masks):
                return False
        return True
    assert forces_c4(6) and not forces_c4(5)
    print('(b) every 2-colouring of the edges of K_6 has a monochromatic C_4 (K_5 does not): the points')
    print('    (e_i + e_j)/sqrt 2 of E^6 give a monochromatic unit square, R(S,6,2).')
    # (c) three collinear points at unit spacing are never monochromatic for floor(|u|^2) mod 4
    for trial in range(20000):
        dim = random.randint(1, 4)
        u = [random.uniform(-9, 9) for _ in range(dim)]
        dvec = [random.gauss(0, 1) for _ in range(dim)]
        nrm = sqrt(sum(v * v for v in dvec))
        dvec = [v / nrm for v in dvec]
        cols = [int(sum((a + j * b) ** 2 for a, b in zip(u, dvec)) // 1) % 4 for j in range(3)]
        assert not (cols[0] == cols[1] == cols[2])
    print('(c) colouring u by floor(u.u) mod 4: no three collinear points at unit spacing are')
    print('    monochromatic (20000 random triples; second difference of |u|^2 is exactly 2).')
    # (d) Frankl-Wilson pair for Theorem 4.3: beta = lambda / sqrt(2q) realises distance 2 lambda
    for lam in (0.3, 0.5, 0.9):
        for q in (2, 3, 4, 5):
            beta = lam / sqrt(2 * q)
            # two k-subsets F, F' of [n] with |F n F'| = k - q: 0/1 vectors scaled by 2 beta differ in 2q places
            assert abs(sqrt(2 * q) * 2 * beta - 2 * lam) < 1e-12
    print('(d) two sets with symmetric difference 2q, scaled by 2 lambda/sqrt(2q), are at distance 2 lambda.')


if __name__ == '__main__':
    blocks = [(name, fn) for name, fn in sorted(globals().items())
              if name.startswith('check_9') and callable(fn)]
    for name, fn in blocks:
        if ONLY and not any(a in name for a in ONLY):
            continue
        fn()
    print('\nall requested checks passed')
