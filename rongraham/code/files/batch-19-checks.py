#!/usr/bin/env python3
"""Reader computations for batch 19 (1985_09, 1985_10, 1986_02, 1986_03, 1987_01 ... 1987_05).

Run:  python3 batch-19-checks.py            (all blocks)
      python3 batch-19-checks.py 85_09      (only the checks whose name contains the argument)
      python3 batch-19-checks.py slow       (all blocks, with the longer enumerations; add a block name to restrict)

Plain Python 3, standard library only.  Every block prints what it checked;
an AssertionError means a statement recorded in the notes is wrong.
The notes cite the blocks as `check_85_09`, `check_85_10`, `check_86_02`, ...
"""
import sys
import random
from fractions import Fraction as F
from math import comb, factorial, sqrt, log, exp, gcd, hypot, cos, sin, radians, acos, degrees, pi
from itertools import combinations, permutations, product

ONLY = sys.argv[1:]
random.seed(1987)


def section(name):
    print('\n' + '=' * 78)
    print(name)
    print('=' * 78)


# ---------------------------------------------------------------------------
# 1985_09  Chung-Graham, A new bound for Euclidean Steiner minimal trees
# ---------------------------------------------------------------------------
R3 = sqrt(3.0)
P_STEINER = [1, -4, -2, 40, -31, -72, 116, 16, -151, 80, 56, -64, 16]


def _dist(p, q):
    return hypot(p[0] - q[0], p[1] - q[1])


def _poly(coeffs, x):
    v = 0.0
    for c in coeffs:
        v = v * x + c
    return v


def _bisect(fn, lo, hi, it=200):
    flo = fn(lo)
    for _ in range(it):
        mid = (lo + hi) / 2
        if flo * fn(mid) <= 0:
            hi = mid
        else:
            lo, flo = mid, fn(mid)
    return (lo + hi) / 2


def _relax(term, adj, sweeps=150):
    """Shortest tree with the given topology (degenerate trees included):
    adj[j] lists the three neighbours of Steiner point j as ('t', i) or ('s', j')."""
    k = len(adj)
    S = []
    for j in range(k):
        ts = [term[n[1]] for n in adj[j] if n[0] == 't']
        S.append([sum(p[0] for p in ts) / len(ts) + 0.003 * (j + 1),
                  sum(p[1] for p in ts) / len(ts) - 0.002 * (j + 1)])

    def pos(n):
        return term[n[1]] if n[0] == 't' else S[n[1]]
    for eps in (1e-2, 1e-4, 1e-6, 1e-8, 1e-10, 1e-12, 1e-14):
        for _ in range(sweeps):
            for j in range(k):
                nb = [pos(n) for n in adj[j]]
                w = [1 / sqrt((S[j][0] - n[0]) ** 2 + (S[j][1] - n[1]) ** 2 + eps) for n in nb]
                sw = sum(w)
                S[j][0] = sum(wi * n[0] for wi, n in zip(w, nb)) / sw
                S[j][1] = sum(wi * n[1] for wi, n in zip(w, nb)) / sw
    L = 0.0
    for j in range(k):
        for n in adj[j]:
            if n[0] == 't' or n[1] > j:
                L += _dist(S[j], pos(n))
    return L


def _steiner3(A, B, C):
    """Length of the Steiner minimal tree of three points, and whether it is degenerate."""
    for X, Y, Z in ((A, B, C), (B, C, A), (C, A, B)):
        u = (Y[0] - X[0], Y[1] - X[1])
        v = (Z[0] - X[0], Z[1] - X[1])
        if (u[0] * v[0] + u[1] * v[1]) / (hypot(*u) * hypot(*v)) <= -0.5:
            return _dist(X, Y) + _dist(X, Z), True
    a, b, c = _dist(B, C), _dist(C, A), _dist(A, B)
    s = (a + b + c) / 2
    area = sqrt(max(s * (s - a) * (s - b) * (s - c), 0.0))
    return sqrt((a * a + b * b + c * c) / 2 + 2 * R3 * area), False


def _fig1(a, b, s, c, d):
    """Coordinates of Figure 1 of 1985_09."""
    return ((-a * R3 / 2, s + a / 2), (b * R3 / 2, s + b / 2),
            (-c * R3 / 2, -c / 2), (d * R3 / 2, -d / 2))


def check_85_09():
    section('1985_09  Steiner ratio >= 0.82416874...')
    # (a) real roots of P
    roots = []
    N = 200000
    lo, hi = -5.0, 5.0
    prev = _poly(P_STEINER, lo)
    for i in range(1, N + 1):
        x = lo + (hi - lo) * i / N
        v = _poly(P_STEINER, x)
        if prev * v < 0:
            roots.append(_bisect(lambda t: _poly(P_STEINER, t), x - (hi - lo) / N, x))
        prev = v
    assert len(roots) == 4 and sum(1 for r in roots if 0.8 < r < 1) == 1
    rho = [r for r in roots if 0.8 < r < 1][0]
    assert abs(rho - 0.82416874) < 5e-9
    print('   real roots of P: ' + ', '.join('%.6f' % r for r in roots) + '; rho_0 = %.10f' % rho)

    # (b) the system (13),(14),(15),(17), g_8(1/sqrt 3) = 0
    a = b = 1 / R3

    def g8(r):
        f = (r - b) * (2 * a + b - r) / (a + 2 * b - 2 * r)
        c = (f - (R3 - 1) * a / 2) / (2 + (R3 - 1) / 2)         # s + 2c = f, s = (sqrt3 - 1)(a + c)/2
        s = (R3 - 1) * (a + c) / 2
        return 2 * a + 2 * c + s - R3 * c - r * (1 + sqrt(s * s + (a + c) * s + a * a + c * c - a * c)), (f, c, s)
    r = _bisect(lambda t: g8(t)[0], 0.8, 0.86)
    f13, c0, s0 = g8(r)[1]
    assert abs(r - rho) < 1e-12
    assert abs(f13 - 2.677) < 1e-3 and abs(c0 - 1.0420236) < 1e-6 and abs(s0 - 0.5927320) < 1e-6
    # the configuration really satisfies the five equalities
    A, B, C, D = _fig1(a, b, s0, c0, c0)
    assert abs((2 * s0 + a + c0) * (2 * s0 + b + c0) - 3 * (a + c0) * (b + c0)) < 1e-12
    assert abs(_dist(A, C) - _dist(B, D)) < 1e-12 and abs(_dist(C, D) - R3 * c0) < 1e-12
    assert abs(_dist(A, C) ** 2 - (s0 * s0 + (a + c0) * s0 + a * a + c0 * c0 - a * c0)) < 1e-12
    print('   equality in (13),(14),(15),(17) and g_8(1/sqrt3) = 0:  a = b = 1/sqrt3, c = d = %.7f, s = %.7f, rho = %.10f' % (c0, s0, r))
    print('   f(1/sqrt3) = %.5f (paper: 2.677...)' % f13)

    # (c) Claim 4
    def claim4(bb):
        aa = (-bb + sqrt(4 - 3 * bb * bb)) / 2
        f = (rho - bb) * (2 * aa + bb - rho) / (aa + 2 * bb - 2 * rho)
        return (2 * f + aa) * (2 * f + bb) - 3 * aa * bb
    bmax = _bisect(claim4, 1 / R3, 0.9)
    amin = (-bmax + sqrt(4 - 3 * bmax * bmax)) / 2
    assert abs(bmax - 0.7574) < 1e-4 and 0.3760 < amin < 0.3762 and amin > 0.3728
    print('   Claim 4: b <= %.5f (paper 0.7574), hence a >= %.5f (paper states 0.3728)' % (bmax, amin))
    # a + 2b > 2 rho_0 on the whole range
    assert min((-bb + sqrt(4 - 3 * bb * bb)) / 2 + 2 * bb for bb in [1 / R3 + i * (1 - 1 / R3) / 1000 for i in range(1001)]) > 2 * rho

    # (d) quoted constants
    assert abs((2 + 2 * R3 - sqrt(7 + 2 * R3)) / 3 - 0.74309) < 1e-5
    assert abs(R3 / (4 - sqrt(2)) - 0.66984) < 1e-5 and abs(R3 / (4 - sqrt(2)) - sqrt(1.5) / (2 ** 1.5 - 1)) < 1e-12
    assert 1500 * 6e-5 < 0.1 and 6e8 * 2.2e-8 < 60 and 1.3e5 * 2.2e-8 >= 0.58 - 1 / R3 and 15 / 200 < 0.1
    print('   0.74309, 0.66984 reproduced; the three grids are consistent with the stated derivative bounds')

    # (e) Pollak's criterion: sign of (2) = sign of cos(AEB); (2) strict => the (A,B)-paired tree beats the (A,C)-paired one
    rnd = random.Random(3)
    n_pos = n_neg = rev = 0
    for _ in range(600):
        aa, bb, cc, dd = [rnd.uniform(0.05, 2) for _ in range(4)]
        ss = rnd.uniform(0.02, 2)
        A, B, C, D = _fig1(aa, bb, ss, cc, dd)
        q = (2 * ss + aa + dd) * (2 * ss + bb + cc) - 3 * (aa + dd) * (bb + cc)
        x1, y1 = A
        x2, y2 = D
        x3, y3 = B
        x4, y4 = C
        den = (x1 - x2) * (y3 - y4) - (y1 - y2) * (x3 - x4)
        E = (((x1 * y2 - y1 * x2) * (x3 - x4) - (x1 - x2) * (x3 * y4 - y3 * x4)) / den,
             ((x1 * y2 - y1 * x2) * (y3 - y4) - (y1 - y2) * (x3 * y4 - y3 * x4)) / den)
        dot = (A[0] - E[0]) * (B[0] - E[0]) + (A[1] - E[1]) * (B[1] - E[1])
        assert (q > 0) == (dot > 0)
        full = aa + bb + ss + cc + dd
        alt = _relax([A, C, B, D], [[('t', 0), ('t', 1), ('s', 1)], [('s', 0), ('t', 2), ('t', 3)]], sweeps=100)
        if q > 1e-6:
            n_pos += 1
            assert alt >= full - 1e-7
        elif q < -1e-6:
            n_neg += 1
            if alt > full + 1e-7:
                rev += 1
    print('   Lemma 2 / (2): 600 random configurations, sign of (2) = sign of cos AEB in all;')
    print('   (2) strict in %d: the (A,B)-tree is never longer than the best (A,C)-tree; (2) false in %d, of which %d still have the (A,B)-tree shorter' % (n_pos, n_neg, rev))

    # (f) the case missing in Claim 2
    s, c, d, e = 0.6, 0.05, 3.0, 1.0
    A, B, C, D = _fig1(a, b, s, c, d)
    Ept = (D[0] + e * cos(radians(30)), D[1] + e * sin(radians(30)))
    Fpt = (D[0] + e * cos(radians(-90)), D[1] + e * sin(radians(-90)))
    X = [A, B, C, Ept, Fpt]
    full = a + b + s + c + d + 2 * e
    res = []
    for mid in range(5):
        rest = [i for i in range(5) if i != mid]
        p0 = rest[0]
        for q in rest[1:]:
            other = [i for i in rest if i not in (p0, q)]
            adj = [[('t', p0), ('t', q), ('s', 1)], [('s', 0), ('t', mid), ('s', 2)], [('s', 1), ('t', other[0]), ('t', other[1])]]
            res.append((_relax(X, adj), mid, (p0, q), tuple(other)))
    res.sort()
    assert len(res) == 15 and res[0][1:] == (2, (0, 1), (3, 4)) and abs(res[0][0] - full) < 1e-6
    assert res[1][0] - res[0][0] > 0.06
    assert (2 * s + a + d) * (2 * s + b + c) > 3 * (a + d) * (b + c)
    u = (A[0] - C[0], A[1] - C[1])
    v = (D[0] - C[0], D[1] - C[1])
    ang = degrees(acos((u[0] * v[0] + u[1] * v[1]) / (hypot(*u) * hypot(*v))))
    sp, degenerate = _steiner3(A, C, D)
    m = s + c + d
    fb = (rho - b) * (2 * a + b - rho) / (a + 2 * b - 2 * rho)
    printed = sqrt(a * a + a * m + m * m)
    assert degenerate and ang > 120 and sp > printed + 0.05
    assert m > fb and m + a + b - sp < rho < m + a + b - printed
    print('   Claim 2: a=b=1/sqrt3, s=0.6, c=0.05, d=3, two more edges of length 1 at D:')
    print('     the 5-point set has this full tree as Steiner minimal tree (%.4f; next topology %.4f)' % (res[0][0], res[1][0]))
    print('     angle ACD = %.1f deg, L_S(A,C,D) = %.4f but sqrt(a^2+am+m^2) = %.4f' % (ang, sp, printed))
    print('     m = %.2f > f(b) = %.3f, true saving from deleting B = %.4f < rho_0 (formula in the paper would give %.4f)' % (m, fb, m + a + b - sp, m + a + b - printed))
    # inequality (5) in the regime "angle ACD >= 120 deg", sampled
    rnd = random.Random(7)
    worst = 9.0
    for _ in range(150000):
        bb = rnd.uniform(1 / R3, 1.0)
        aa = (-bb + sqrt(4 - 3 * bb * bb)) / 2
        ss = 10 ** rnd.uniform(-4, 0.6)
        cc = 10 ** rnd.uniform(-7, 0.7)
        dd = 10 ** rnd.uniform(-7, 0.7)
        if (2 * ss + aa + dd) * (2 * ss + bb + cc) < 3 * (aa + dd) * (bb + cc):
            continue
        A, B, C, D = _fig1(aa, bb, ss, cc, dd)
        u = (A[0] - C[0], A[1] - C[1])
        v = (D[0] - C[0], D[1] - C[1])
        if (u[0] * v[0] + u[1] * v[1]) / (hypot(*u) * hypot(*v)) > -0.5:
            continue
        w1 = max(_dist(A, C), _dist(A, (0, 0)))
        w2 = max(_dist(B, D), _dist(B, (0, 0)))
        g = aa + bb + cc + dd + ss - _dist(C, D) - rho * min(1 + w1, 1 + w2, w1 + w2)
        worst = min(worst, g)
    # the point found by local search
    aa = bb = 1 / R3
    ss, cc, dd = 0.3072433455180986, 3.467873164333132e-06, 0.7780859271350634
    A, B, C, D = _fig1(aa, bb, ss, cc, dd)
    w1 = max(_dist(A, C), _dist(A, (0, 0)))
    w2 = max(_dist(B, D), _dist(B, (0, 0)))
    g = aa + bb + cc + dd + ss - _dist(C, D) - rho * min(1 + w1, 1 + w2, w1 + w2)
    assert (2 * ss + aa + dd) * (2 * ss + bb + cc) >= 3 * (aa + dd) * (bb + cc)
    assert -0.004 < g < -0.003 and worst > -0.004
    print('     inequality (5) on the regime angle ACD >= 120 deg: sampled minimum %.4f, local-search minimum %.4f (slightly negative)' % (worst, g))


# ---------------------------------------------------------------------------
# 1985_10  Fishburn-Graham, Classes of interval graphs under expanding length restrictions
# ---------------------------------------------------------------------------
def _ring_canon(w):
    best = None
    for ww in (w, w[::-1]):
        for i in range(len(w)):
            r = ww[i:] + ww[:i]
            if best is None or r < best:
                best = r
    return best


def _rings(p, q):
    """rings of p S's and q L's up to rotation and reflection"""
    n = p + q
    seen = set()
    for pos in combinations(range(n), p):
        w = ['L'] * n
        for i in pos:
            w[i] = 'S'
        seen.add(_ring_canon(''.join(w)))
    return sorted(seen)


def _rstar(r):
    for i in range(len(r)):
        w = r[i:] + r[:i]
        if w[0] == 'S' and w[-1] == 'L':
            return w


def _primaries(w, p, q):
    """the paper's interval assignment (p.465): S = open interval of length q, L = closed of length p"""
    iv = [('S', 0, q)]
    for i in range(1, len(w)):
        t, a, b = iv[-1]
        if t == 'S':
            iv.append(('S', b, b + q) if w[i] == 'S' else ('L', b - p, b))
        else:
            iv.append(('L', a - p, a) if w[i] == 'L' else ('S', a, a + q))
    return iv


def _meets(x, y, s_closed=False):
    o1 = (x[0] == 'S') and not s_closed
    o2 = (y[0] == 'S') and not s_closed
    if o1 and o2:
        return max(x[1], y[1]) < min(x[2], y[2])
    if o1 or o2:
        return x[1] < y[2] and y[1] < x[2]
    return x[1] <= y[2] and y[1] <= x[2]


def _igraph(iv, s_closed=False):
    n = len(iv)
    return [[1 if i != j and _meets(iv[i], iv[j], s_closed) else 0 for j in range(n)] for i in range(n)]


def _canon(A):
    """canonical form of a graph (adjacency matrix): colour refinement + exhaustive individualisation"""
    n = len(A)

    def refine(col):
        while True:
            sig = [(col[i], tuple(sorted(col[j] for j in range(n) if A[i][j]))) for i in range(n)]
            keys = sorted(set(sig))
            new = [keys.index(s) for s in sig]
            if new == col:
                return col
            col = new
    best = [None]

    def rec(col):
        col = refine(col)
        cells = {}
        for i, c in enumerate(col):
            cells.setdefault(c, []).append(i)
        multi = [c for c in sorted(cells) if len(cells[c]) > 1]
        if not multi:
            order = sorted(range(n), key=lambda i: col[i])
            key = tuple(A[order[i]][order[j]] for i in range(n) for j in range(i + 1, n))
            if best[0] is None or key > best[0]:
                best[0] = key
            return
        for v in cells[multi[0]]:
            nc = [2 * x + 1 for x in col]
            nc[v] -= 1
            rec(nc)
    rec([0] * n)
    return (n, best[0])


def _l_runs(iv):
    runs, cur = [], None
    for x in iv:
        if x[0] == 'L':
            cur = [x[1], x[2]] if cur is None else [min(cur[0], x[1]), max(cur[1], x[2])]
        elif cur:
            runs.append(tuple(cur))
            cur = None
    if cur:
        runs.append(tuple(cur))
    return runs


def _E_ring(w, p, q):
    """E(R): the graphs of the construction of p.465 for the ring word w = R*, over all
    secondary lengths in [q,p] (half-integer lengths suffice: all endpoints are integers),
    with a secondary deleted when another one serves its end too ('dual purpose')."""
    iv = _primaries(w, p, q)
    runs = _l_runs(iv)
    lens = [F(k, 2) for k in range(2 * q, 2 * p + 1)]
    ends = []
    for i, (u, v) in enumerate(runs):
        ends += [('right', v, i), ('left', u, i)]
    m = len(ends)
    lefts = {u: i for i, (u, v) in enumerate(runs)}
    rights = {v: i for i, (u, v) in enumerate(runs)}

    def sec(k, l):
        side, e, i = ends[k]
        return ('s', e, e + l) if side == 'right' else ('s', e - l, e)
    pat = [[tuple(int(_meets(sec(k, l), x)) for x in iv) for l in lens] for k in range(m)]
    dual = [[None] * len(lens) for _ in range(m)]
    for k in range(m):
        side, e, i = ends[k]
        for li, l in enumerate(lens):
            if side == 'right' and e + l in lefts:
                j = lefts[e + l]
                dual[k][li] = [mm for mm, (sd, ee, ii) in enumerate(ends) if sd == 'left' and ii == j][0]
            if side == 'left' and e - l in rights:
                j = rights[e - l]
                dual[k][li] = [mm for mm, (sd, ee, ii) in enumerate(ends) if sd == 'right' and ii == j][0]
    seen, graphs = set(), {}
    for choice in product(range(len(lens)), repeat=m):
        dele = set()
        for k in range(m):
            if k in dele:
                continue
            d = dual[k][choice[k]]
            if d is not None and d != k and d not in dele:
                dele.add(d)
        keep = [k for k in range(m) if k not in dele]
        secs = [sec(k, lens[choice[k]]) for k in keep]
        key = (tuple(keep), tuple(pat[k][choice[k]] for k in keep),
               tuple(int(_meets(secs[a], secs[b])) for a in range(len(secs)) for b in range(a + 1, len(secs))))
        if key in seen:
            continue
        seen.add(key)
        graphs.setdefault(_canon(_igraph(iv + secs)), len(iv) + len(secs))
    return graphs


def _unit_interval_connected(n):
    """connected unit interval graphs on n vertices, from nondecreasing reach functions"""
    res = set()

    def rec(i, prev, r):
        if i == n - 1:
            A = [[0] * n for _ in range(n)]
            for a in range(n - 1):
                for b in range(a + 1, r[a] + 1):
                    A[a][b] = A[b][a] = 1
            res.add(_canon(A))
            return
        for v in range(max(prev, i + 1), n):
            rec(i + 1, v, r + [v])
    rec(0, 0, [])
    return res


def check_85_10():
    section('1985_10  interval graphs with lengths in [1, alpha]: rings, E(alpha)')
    # |R(p/q)| = C(n,p)/(2n) + C(floor((n-1)/2), floor(p/2))/2, n = p+q (p.470)
    cnt = 0
    for p in range(1, 10):
        for q in range(1, p + 1):
            if gcd(p, q) == 1 and p + q <= 12:
                n = p + q
                assert len(_rings(p, q)) == F(comb(n, p), 2 * n) + F(comb((n - 1) // 2, p // 2), 2)
                cnt += 1
    print('  1. ring count formula (Polya) confirmed by listing rings for %d coprime pairs p >= q, p+q <= 12' % cnt)
    # Corollary: |E((q+1)/q)| = (Catalan_q + C(q, floor(q/2)))/2
    vals = [(comb(2 * q, q) // (q + 1) + comb(q, q // 2)) // 2 for q in range(1, 11)]
    assert vals == [1, 2, 4, 10, 26, 76, 232, 750, 2494, 8524]
    for q in range(1, 9):
        assert len(_rings(q + 1, q)) == vals[q - 1]
    print('  2. Corollary values (Catalan_q + C(q,[q/2]))/2, q = 1..10:', vals, '(the paper prints 1, 2, 4 and 8524)')
    # the short primaries of the rings for p = q+1, closed, are exactly the connected unit interval graphs on q+1 points
    for q in range(1, 6):
        p = q + 1
        ui = _unit_interval_connected(p)
        gs = set()
        for r in _rings(p, q):
            iv = _primaries(_rstar(r), p, q)
            assert iv[-1][0] == 'L' and iv[-1][1] == 0          # the zigzag closes up at 0
            gs.add(_canon(_igraph([x for x in iv if x[0] == 'S'], s_closed=True)))
        assert gs == ui and len(gs) == len(_rings(p, q)) == vals[q - 1]
    print('  3. p = q+1, q <= 5: ring -> graph of its (closed) short primaries is a bijection onto the')
    print('     connected unit interval graphs on q+1 vertices (1, 2, 4, 10, 26)')
    # Theorem 3: |E(n)| = 1, |E((2n+1)/2)| = 1 + C(n+2,3)
    for n in (1, 2, 3):
        p, q = 2 * n + 1, 2
        total = {}
        per = []
        for r in _rings(p, q):
            w = _rstar(r)
            g = _E_ring(w, p, q)
            per.append(len(g))
            for k in g:
                assert k not in total                           # Theorem 4: E(R) pairwise disjoint
                total[k] = w
        assert len(total) == 1 + comb(n + 2, 3)
        assert sorted(per) == sorted([1] + [comb(t - n + 1, 2) for t in range(n + 1, 2 * n + 1)])
        print('  4. Theorem 3, alpha = %d/2: |E| = %d = 1 + C(%d,3); per ring %s' % (p, len(total), n + 2, sorted(per)))
    for n in (1, 2, 3, 4):
        g = _E_ring('S' * n + 'L', n, 1)
        assert len(g) == 1
        (N, key), = g.keys()
        assert N == n + 3 and sum(key) == n + 2                 # a star K_{1,n+2}
    print('     alpha = n (n <= 4): the single graph is the star K_{1,n+2}')
    # Theorem 6 (p = q+1: one graph per ring), q <= 4
    for q in (1, 2, 3, 4):
        p = q + 1
        for r in _rings(p, q):
            assert len(_E_ring(_rstar(r), p, q)) == 1
    print('  5. Theorem 6: |E(R)| = 1 for every ring, p = q+1, q <= 4')
    # Figure 2 pattern for 7/4: three graphs
    assert len(_E_ring('SSLLSSSSSLL', 7, 4)) == 3
    print('     the pattern of Figure 2 (alpha = 7/4, SSLLSSSSSLL) gives 3 graphs, as stated on p.461')
    # beyond the paper: |E(5/3)|
    tot = {}
    per = []
    for r in _rings(5, 3):
        w = _rstar(r)
        g = _E_ring(w, 5, 3)
        per.append((w, len(g)))
        for k in g:
            assert k not in tot
            tot[k] = w
    assert len(tot) == 9 and len(per) == 5
    print('  6. beyond the paper: |E(5/3)| = %d under the construction (Theorem 5 gives >= %d); per ring %s' % (len(tot), len(per), per))
    if 'slow' in ONLY:
        tot = {}
        per = []
        for r in _rings(7, 3):
            g = _E_ring(_rstar(r), 7, 3)
            per.append(len(g))
            for k in g:
                assert k not in tot
                tot[k] = r
        assert len(tot) == 48
        print('     |E(7/3)| = 48; per ring', per)


# ---------------------------------------------------------------------------
# 1986_02  Graham-Nesetril, Large minimal sets which force long arithmetic progressions
# ---------------------------------------------------------------------------
def _aps(X, k):
    S = set(X)
    xs = sorted(X)
    out = []
    for i, a in enumerate(xs):
        for b in xs[i + 1:]:
            d = b - a
            if all(a + j * d in S for j in range(k)):
                out.append(tuple(a + j * d for j in range(k)))
    return out


def _ap_arrows(X, k, r):
    """True iff every r-colouring of X has a monochromatic k-term progression"""
    xs = sorted(X)
    L = _aps(X, k)
    if not L:
        return False
    by = {x: [] for x in xs}
    for l in L:
        for x in l:
            by[x].append(l)
    col = {}

    def ok(x):
        for l in by[x]:
            c = col.get(l[0])
            if c is not None and all(col.get(y) == c for y in l):
                return False
        return True

    def rec(i):
        if i == len(xs):
            return True
        x = xs[i]
        for c in range(r if i > 0 else 1):
            col[x] = c
            if ok(x) and rec(i + 1):
                return True
        del col[x]
        return False
    return not rec(0)


def _ap_critical(X, k, r):
    return _ap_arrows(X, k, r) and all(not _ap_arrows([y for y in X if y != x], k, r) for x in X)


def check_86_02():
    section('1986_02  critical sets for 3-term progressions, two colours')
    top = 20 if 'slow' in ONLY else 16
    sizes, no4 = {}, {}
    for n in range(3, top + 1):
        for mask in range(1 << (n - 2)):
            X = [1] + [i + 2 for i in range(n - 2) if mask >> i & 1] + [n]
            if not _ap_arrows(X, 3, 2):
                continue
            if all(not _ap_arrows([y for y in X if y != x], 3, 2) for x in X):
                sizes[len(X)] = sizes.get(len(X), 0) + 1
                if not _aps(X, 4):
                    no4.setdefault(len(X), []).append(X)
        if n == 8:
            assert not sizes                    # nothing arrows inside [1,8]: W(3,3;2) = 9
        if n == 9:
            assert sizes == {9: 1}              # {1,...,9} itself is critical
        if n == 16:
            assert sizes == {9: 5, 10: 42, 11: 17, 12: 8, 13: 2} and not no4
    print('  1. critical sets (min 1, max <= %d) by size: %s' % (top, dict(sorted(sizes.items()))))
    if top == 20:
        assert sizes == {9: 13, 10: 74, 11: 100, 12: 226, 13: 246, 14: 136, 15: 12, 16: 1}
        assert no4 == {12: [[1, 2, 3, 5, 6, 8, 9, 10, 15, 17, 18, 19], [1, 2, 3, 5, 10, 11, 12, 14, 15, 17, 18, 19]]}
    # direct verification of examples of the larger sizes and of the 4-AP-free critical sets
    examples = [[1, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 18],
                [1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 15, 16, 17, 18, 19],
                [1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 14, 16, 17, 18, 19, 20]]
    for X in examples:
        assert _ap_critical(X, 3, 2)
    print('  2. critical sets of sizes 14, 15, 16 inside [1,20] verified directly')
    for X in ([1, 2, 3, 5, 6, 8, 9, 10, 15, 17, 18, 19], [1, 2, 3, 5, 10, 11, 12, 14, 15, 17, 18, 19]):
        assert _ap_critical(X, 3, 2) and not _aps(X, 4)
    assert [20 - x for x in reversed([1, 2, 3, 5, 6, 8, 9, 10, 15, 17, 18, 19])] == [1, 2, 3, 5, 10, 11, 12, 14, 15, 17, 18, 19]
    print('  3. {1,2,3,5,6,8,9,10,15,17,18,19} and its mirror image: critical, no 4-term progression;')
    print('     no such set with largest element <= 16 (<= 18 with the argument slow)')


# ---------------------------------------------------------------------------
# 1986_03  Chung-Graham-Frankl-Shearer, Some intersection theorems for ordered sets and graphs
# ---------------------------------------------------------------------------
def _max_clique(adj):
    """size of a maximum clique; adj = list of neighbour bitmasks (branch and bound with greedy colouring)"""
    n = len(adj)
    best = [0]
    order = sorted(range(n), key=lambda v: bin(adj[v]).count('1'))

    def colour_sort(P):
        classes = []
        Pl = [v for v in order if P >> v & 1]
        for v in Pl:
            for ci, c in enumerate(classes):
                if not (adj[v] & c):
                    classes[ci] = c | (1 << v)
                    break
            else:
                classes.append(1 << v)
        res = []
        for ci, c in enumerate(classes):
            for v in Pl:
                if c >> v & 1:
                    res.append((v, ci + 1))
        return res

    def expand(P, size):
        for v, c in reversed(colour_sort(P)):
            if size + c <= best[0]:
                return
            newP = P & adj[v]
            if newP:
                expand(newP, size + 1)
            elif size + 1 > best[0]:
                best[0] = size + 1
            P &= ~(1 << v)
    if n:
        expand((1 << n) - 1, 0)
    return best[0]


def _family_max(bits, good):
    """largest family of subsets F of a `bits`-set with good(F & F') for all F, F' in the family"""
    cache = {}

    def g(F):
        r = cache.get(F)
        if r is None:
            r = cache[F] = good(F)
        return r
    verts = [F for F in range(1 << bits) if g(F)]
    adj = [0] * len(verts)
    for i in range(len(verts)):
        for j in range(i + 1, len(verts)):
            if g(verts[i] & verts[j]):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return _max_clique(adj)


def _contains_any(masks):
    return lambda F: any(F & c == c for c in masks)


def _copies(nv, edges, pattern, pnv):
    """edge masks (over the list `edges`) of all copies of the pattern graph in the host graph"""
    idx = {e: i for i, e in enumerate(edges)}
    out = set()
    for perm in permutations(range(nv), pnv):
        m = 0
        for a, b in pattern:
            e = (min(perm[a], perm[b]), max(perm[a], perm[b]))
            if e not in idx:
                break
            m |= 1 << idx[e]
        else:
            out.add(m)
    return sorted(out)


def check_86_03():
    section('1986_03  intersection theorems: v(B), the Product Theorem, the four conjectures')
    # the Easy Example: v(B_2) = 2^(n-2), B_2 = {{i,i+1}}
    for n in range(2, 7):
        assert _family_max(n, _contains_any([3 << i for i in range(n - 1)])) == 2 ** (n - 2)
    print('  1. v(B_2) = 2^(n-2) for pairs of consecutive elements, n <= 6 (exhaustive)')
    # Conjecture 1: cyclic translates of any X in Z_n
    def canon_set(n, X):
        return min(tuple(sorted((s * x + i) % n for x in X)) for s in (1, -1) for i in range(n))
    classes = 0
    for n in range(2, 7):
        seen = set()
        for k in range(1, n + 1):
            for X in combinations(range(n), k):
                c = canon_set(n, X)
                if c in seen:
                    continue
                seen.add(c)
                trans = sorted({sum(1 << ((x + i) % n) for x in c) for i in range(n)})
                assert _family_max(n, _contains_any(trans)) == 2 ** (n - k)
        classes += len(seen)
    print('  2. Conjecture 1 (v = 2^(n-|X|) for the cyclic translates of X) holds for every X in Z_n, n <= 6 (%d classes)' % classes)
    # Product Theorem (Shearer's lemma) on random instances
    rnd = random.Random(3)
    for _ in range(300):
        s = rnd.randint(3, 7)
        m = rnd.randint(2, 6)
        A = [rnd.randrange(1, 1 << s) for _ in range(m)]
        k = min(sum(a >> x & 1 for a in A) for x in range(s))
        if k == 0:
            continue
        Fam = {rnd.randrange(1 << s) for _ in range(rnd.randint(1, 40))}
        prod = 1
        for a in A:
            prod *= len({f & a for f in Fam})
        assert len(Fam) ** k <= prod
    print('  3. Product Theorem |F|^k <= prod |F_i| on 300 random families and covers')
    # Theorem 9: the proof gives exponent C(n,2) - 2(n-1)/(n-2) for even n
    for n in (4, 6, 8, 10):
        mA = comb(n, n // 2) // 2
        eA = 2 * comb(n // 2, 2)
        kk = comb(n - 2, n // 2 - 2)
        assert mA * eA == kk * comb(n, 2)
        assert F(mA * (eA - 1), kk) == comb(n, 2) - F(2 * (n - 1), n - 2)
    K4 = list(combinations(range(4), 2))
    tri = [(0, 1), (1, 2), (0, 2)]
    P4 = [(0, 1), (1, 2), (2, 3)]
    assert _family_max(6, _contains_any(_copies(4, K4, tri, 3))) == 8
    print('  4. Theorem 9: the proof gives |F| <= 2^(C(n,2) - 2(n-1)/(n-2)), n even; for n = 4 this is 2^3,')
    print('     the conjectured value, and exhaustive search on K_4 gives 8')
    # Theorem 8 on K_4: no isolated vertices in F & F'
    def no_isolated(Fm):
        cov = 0
        for i, (a, b) in enumerate(K4):
            if Fm >> i & 1:
                cov |= (1 << a) | (1 << b)
        return cov == 15
    assert _family_max(6, no_isolated) == 2 ** (6 - 2)
    print('  5. Theorem 8 on K_4: maximum 16 = 2^(C(4,2) - 4/2)')
    # Conjecture 3 (path of three edges): true on K_4, false on 6 vertices
    assert _family_max(6, _contains_any(_copies(4, K4, P4, 4))) == 8
    H = [(0, 5), (1, 5), (2, 5), (3, 5), (1, 4), (2, 4), (3, 4)]      # K_{2,3} on {4,5} x {1,2,3} plus the pendant edge 05
    cp = _copies(6, H, P4, 4)
    has_path = _contains_any(cp)
    k23 = 0b1111110
    fam = [Fm for Fm in range(128) if bin(Fm & k23).count('1') >= 5]
    for a, b in combinations((1, 2, 3), 2):
        c4 = sum(1 << H.index((x, y)) for x in (a, b) for y in (5, 4))
        fam.append(c4 | 1)
    assert len(set(fam)) == 17 and all(has_path(x & y) for x in fam for y in fam)
    assert _family_max(7, has_path) == 17
    print('  6. Conjecture 3 fails: on K_{2,3} plus a pendant edge (7 edges, 6 vertices) the 17 graphs with at least')
    print('     5 edges of the K_{2,3}, or the pendant edge and a 4-cycle, pairwise share a path of three edges;')
    print('     17 > 2^(7-3) = 16, so max |F| >= 17 * 2^(C(n,2)-7) > 2^(C(n,2)-3) for n >= 6  (17 is the maximum for this host)')
    # Conjecture 4 (3-term progressions) for small n
    top = 9 if 'slow' in ONLY else 8
    for n in range(3, top + 1):
        aps = [(1 << a) | (1 << (a + d)) | (1 << (a + 2 * d)) for a in range(n) for d in range(1, n) if a + 2 * d < n]
        assert _family_max(n, _contains_any(aps)) == 2 ** (n - 3)
    print('  7. Conjecture 4 (pairwise intersections contain a 3-term progression => |F| <= 2^(n-3)) holds for n <= %d' % top)


# ---------------------------------------------------------------------------
# 1987_01  Frankl-Graham-Rodl, Induced restricted Ramsey theorems for spaces
# ---------------------------------------------------------------------------
def _fu_colourable(sets):
    """is there a 2-colouring of the family `sets` (bitmasks) with no disjoint A, B such that
    A, B and A|B are all in the family and have the same colour?"""
    S = set(sets)
    trip = [(a, b, a | b) for a in sets for b in sets if a < b and a & b == 0 and (a | b) in S]
    order = sorted(sets, key=lambda x: (bin(x).count('1'), x))
    pos = {x: i for i, x in enumerate(order)}
    by = {x: [] for x in sets}
    for t in trip:
        by[max(t, key=lambda x: pos[x])].append(t)
    col = {}

    def rec(i):
        if i == len(order):
            return True
        x = order[i]
        for c in ((0,) if i == 0 else (0, 1)):
            col[x] = c
            if all(not (col[a] == col[b] == col[u]) for a, b, u in by[x]) and rec(i + 1):
                return True
        del col[x]
        return False
    return rec(0)


def check_87_01():
    section('1987_01  the finite unions theorem for r = s = 2, and a restricted witness')
    for n in (2, 3, 4):
        assert _fu_colourable(list(range(1, 1 << n)))
    # the Schur colouring by size works on [4]
    colour = {1: 0, 4: 0, 2: 1, 3: 1}
    for a in range(1, 16):
        for b in range(a + 1, 16):
            if a & b == 0:
                assert len({colour[bin(a).count('1')], colour[bin(b).count('1')], colour[bin(a | b).count('1')]}) > 1
    assert not _fu_colourable(list(range(1, 32)))
    print('  1. nonempty subsets of [n]: a 2-colouring without monochromatic {A, B, A u B} (A, B disjoint) exists')
    print('     for n <= 4 (colour by size: 1,4 | 2,3) and not for n = 5')
    names = ['1', '2', '12', '3', '4', '24', '124', '5', '35', '45', '245', '1245', '345', '2345', '12345']
    fam = [sum(1 << (int(ch) - 1) for ch in s) for s in names]
    S = set(fam)
    assert len(S) == 15 and not _fu_colourable(fam)
    # independent brute force over all 2^14 colourings
    trip = [(a, b, a | b) for a in fam for b in fam if a < b and a & b == 0 and (a | b) in S]
    idx = {x: i for i, x in enumerate(fam)}
    tm = [(idx[a], idx[b], idx[u]) for a, b, u in trip]
    for c in range(1 << 14):
        assert any((c >> i & 1) == (c >> j & 1) == (c >> k & 1) for i, j, k in tm)
    # no complete 3-space: three pairwise disjoint members with all seven unions in the family
    for a, b, c in combinations(fam, 3):
        if a & b == 0 and a & c == 0 and b & c == 0:
            assert not all(u in S for u in (a | b, a | c, b | c, a | b | c))
    print('  2. restricted witness on five points: the 15 sets %s' % ' '.join(names))
    print('     force a monochromatic {A, B, A u B} (%d triples; all 2^14 colourings checked) and contain no complete 3-space' % len(trip))


# ---------------------------------------------------------------------------
# 1987_02  Frankl-Graham-Rodl, On subsets of abelian groups with no 3-term arithmetic progression
# ---------------------------------------------------------------------------
def _sunflower_free(fam, q=3):
    """no q distinct members with all pairwise intersections equal (members = bitmasks); q = 3 only"""
    assert q == 3
    fam = sorted(set(fam))
    for i, x in enumerate(fam):
        for j in range(i + 1, len(fam)):
            y = fam[j]
            k = x & y
            for z in fam[j + 1:]:
                if x & z == k and y & z == k:
                    return False
    return True


def _hemi_icosahedron():
    """the 10 triples on 6 points with every pair in exactly two (K_6 in the projective plane)"""
    INF = 5
    blocks = [frozenset((INF, i, (i + 1) % 5)) for i in range(5)] + \
             [frozenset((i, (i + 1) % 5, (i + 3) % 5)) for i in range(5)]
    return blocks


def _max_cap(d):
    """largest subset of F_3^d with no three points on a line (x + y + z = 0, distinct)"""
    pts = list(product(range(3), repeat=d))
    idx = {p: i for i, p in enumerate(pts)}
    third = [[idx[tuple((-a - b) % 3 for a, b in zip(p, q))] for q in pts] for p in pts]
    n = len(pts)
    best = [0]

    def rec(start, chosen, banned):
        if len(chosen) > best[0]:
            best[0] = len(chosen)
        if len(chosen) + (n - start) <= best[0]:
            return
        for v in range(start, n):
            if banned >> v & 1:
                continue
            if len(chosen) + (n - v) <= best[0]:
                return
            nb = banned
            for u in chosen:
                nb |= 1 << third[u][v]
            rec(v + 1, chosen + [v], nb)
    rec(1, [0], 0)          # a largest cap may be translated to contain the origin
    return best[0]


def check_87_02():
    section('1987_02  Brown-Buhler via Ruzsa-Szemeredi; line-free sets from sunflower-free families')
    # 1. the 3-graph {(a,1),(a+b,2),(a+2b,3)} is linear, and has a triangle iff B has x + y = 2z
    rnd = random.Random(11)
    groups = [(n,) for n in (5, 7, 9, 11, 15)] + [(3, 3)]
    tested = 0
    for mods in groups:
        elems = list(product(*[range(m) for m in mods]))
        add = lambda x, y: tuple((a + b) % m for a, b, m in zip(x, y, mods))
        for _ in range(40):
            B = [e for e in elems if rnd.random() < 0.35]
            if not B:
                continue
            edges = [((a, 1), (add(a, b), 2), (add(add(a, b), b), 3)) for a in elems for b in B]
            assert len(set(edges)) == len(elems) * len(B)
            pair_seen = set()
            for e in edges:
                for u, v in combinations(e, 2):
                    assert (u, v) not in pair_seen          # linear
                    pair_seen.add((u, v))
            by_vertex = {}
            for e in edges:
                for v in e:
                    by_vertex.setdefault(v, []).append(e)
            tri = False
            for e in edges:
                if tri:
                    break
                for f in by_vertex[e[0]]:
                    if f == e:
                        continue
                    for g in by_vertex[e[1]]:
                        if g != e and g[2] == f[2] and g != f:
                            tri = True
            Bs = set(B)
            ap = any(x != y and add(x, y) == add(z, z) for x in B for y in B for z in B if z != x and z != y)
            assert tri == ap
            tested += 1
    print('  1. the 3-graph on A x [3] is linear and contains a triangle exactly when B contains x + y = 2z')
    print('     (%d random subsets of Z_5, Z_7, Z_9, Z_11, Z_15, Z_3 x Z_3)' % tested)
    # 2. a_3(d) for d = 1, 2, 3
    assert [_max_cap(d) for d in (1, 2, 3)] == [2, 4, 9]
    print('  2. a_3(1), a_3(2), a_3(3) = 2, 4, 9 (exhaustive)')
    # 3. f_3(6,2) = 6: graphs on 6 vertices with no star of 3 edges and no 3 disjoint edges
    E6 = list(combinations(range(6), 2))
    best = 0
    match3 = [m for m in combinations(range(15), 3) if len({v for i in m for v in E6[i]}) == 6]
    for mask in range(1 << 15):
        c = bin(mask).count('1')
        if c <= best:
            continue
        deg = [0] * 6
        for i in range(15):
            if mask >> i & 1:
                deg[E6[i][0]] += 1
                deg[E6[i][1]] += 1
        if max(deg) > 2:
            continue
        if any(mask >> a & 1 and mask >> b & 1 and mask >> c2 & 1 for a, b, c2 in match3):
            continue
        best = c
    assert best == 6
    two_triangles = [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)]
    print('  3. f_3(6,2) = 6 (two disjoint triangles; exhaustive over graphs on 6 vertices)')
    # 4. Proposition with q = 3, n = 6, r = 2: 6 * 2^4 = 96 points of F_3^6 with no line
    Fam = {frozenset(e) for e in two_triangles}
    Bset = {b for b in product(range(3), repeat=6) if frozenset(j for j in range(6) if b[j] == 0) in Fam}
    assert len(Bset) == 96
    for x, y in combinations(sorted(Bset), 2):
        assert tuple((-a - b) % 3 for a, b in zip(x, y)) not in Bset
    for q in (3, 5, 7):
        assert q * (q - 1) * (q - 1) ** (2 * q - 2) == q * (q - 1) ** (2 * q - 1)
    print('  4. B = {b in F_3^6 : zero set of b is an edge of two triangles}: 96 points, no line; rate 96^(1/6) = %.4f' % 96 ** (1 / 6))
    # 5. the "300 6-element subsets of [18] without a sunflower of size three", reconstructed
    H = _hemi_icosahedron()
    assert len(set(H)) == 10
    for u, v in combinations(range(6), 2):
        assert sum(1 for b in H if u in b and v in b) == 2
    assert all(a & b for a in H for b in H)                           # intersecting
    Hm = [sum(1 << x for x in b) for b in H]
    assert _sunflower_free(Hm)
    fam300 = []
    for g1, g2 in ((0, 1), (0, 2), (1, 2)):
        for a in Hm:
            for b in Hm:
                fam300.append((a << (6 * g1)) | (b << (6 * g2)))
    assert len(set(fam300)) == 300 and all(bin(x).count('1') == 6 for x in fam300)
    assert _sunflower_free(fam300)
    assert all(x & y for x in fam300 for y in fam300)
    rate = lambda size, r, m: 2 * (size / 2 ** r) ** (1 / m)
    assert abs(rate(300, 6, 18) - (300 * 4096) ** (1 / 18)) < 1e-12 and 2.1792 < rate(300, 6, 18) < 2.1793
    print('  5. 300 = 3 * 10^2: unions A u B of faces of the 10-triple design on two of three 6-point blocks;')
    print('     6-uniform on 18 points, intersecting, no sunflower with 3 petals (all C(300,3) triples checked);')
    print('     a_3(18) >= 300 * 2^12, rate (300 * 4096)^(1/18) = %.4f' % rate(300, 6, 18))
    print('     the same operation iterated: 10 on 6 points -> %.4f; 300 on 18 -> %.4f; 270000 on 54 -> %.4f'
          % (rate(10, 3, 6), rate(300, 6, 18), rate(270000, 12, 54)))
    # the same operation started from the triangle (3 edges on 3 points)
    tri3 = [0b011, 0b101, 0b110]
    t1 = [(a << (3 * g1)) | (b << (3 * g2)) for g1, g2 in ((0, 1), (0, 2), (1, 2)) for a in tri3 for b in tri3]
    assert len(set(t1)) == 27 and _sunflower_free(t1) and all(x & y for x in t1 for y in t1)
    t2 = [(a << (9 * g1)) | (b << (9 * g2)) for g1, g2 in ((0, 1), (0, 2), (1, 2)) for a in t1 for b in t1]
    assert len(set(t2)) == 2187 and all(bin(x).count('1') == 8 for x in t2)
    chain = [rate(3, 2, 3), rate(27, 4, 9), rate(2187, 8, 27), rate(3 * 2187 ** 2, 16, 81)]
    assert [round(c, 4) for c in chain] == [1.8171, 2.1197, 2.1654, 2.1376]
    assert [round(c, 4) for c in (rate(10, 3, 6), rate(300, 6, 18), rate(270000, 12, 54))] == [2.0758, 2.1792, 2.1613]
    print('     from the triangle: 3 -> 27 (checked sunflower-free) -> 2187 -> ...: rates %s' % ', '.join('%.4f' % c for c in chain))
    # the operation T fails with four blocks: A u B, A u C, A u D is a sunflower
    a = Hm[0]
    bad = [a | (Hm[1] << 6), a | (Hm[2] << 12), a | (Hm[3] << 18)]
    assert not _sunflower_free(bad)
    print('     (with four blocks the construction fails: A u B, A u C, A u D form a sunflower)')


# ---------------------------------------------------------------------------
# 1987_03  Alavi-Chartrand-Chung-Erdos-Graham-Oellermann, Highly irregular graphs
# ---------------------------------------------------------------------------
def _is_hi(adj):
    """adj: list of neighbour lists; connected, and every vertex has neighbours of pairwise distinct degrees"""
    n = len(adj)
    deg = [len(a) for a in adj]
    if any(len({deg[u] for u in a}) != len(a) for a in adj):
        return False
    seen = {0}
    stack = [0]
    while stack:
        v = stack.pop()
        for u in adj[v]:
            if u not in seen:
                seen.add(u)
                stack.append(u)
    return len(seen) == n


def _adj_from_edges(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    return adj


def _hi_degree_multisets(n):
    out = []
    for d in range(1, n // 2 + 1):
        base = [k for k in range(1, d + 1) for _ in (0, 1)]
        extra = n - len(base)
        if extra < 0:
            continue

        def rec(lo, left, cur):
            if left == 0:
                seq = sorted(base + cur)
                if sum(seq) % 2 == 0 and sum(seq) >= 2 * (n - 1):
                    out.append(tuple(seq))
                return
            for v in range(lo, d + 1):
                rec(v, left - 1, cur + [v])
        rec(1, extra, [])
    return out


def _hi_graphs_with_degrees(deg):
    """all labelled connected highly irregular graphs with prescribed degrees (bitmask adjacency tuples)"""
    n = len(deg)
    adj = [0] * n
    used = [0] * n
    cnt = [0] * n
    res = []

    def rec(i):
        if i == n:
            seen = 1
            stack = [0]
            while stack:
                v = stack.pop()
                m = adj[v] & ~seen
                while m:
                    b = m & -m
                    seen |= b
                    stack.append(b.bit_length() - 1)
                    m ^= b
            if seen == (1 << n) - 1:
                res.append(tuple(adj))
            return
        need = deg[i] - cnt[i]
        if need < 0:
            return
        cands = [j for j in range(i + 1, n) if cnt[j] < deg[j] and not (used[i] >> deg[j]) & 1 and not (used[j] >> deg[i]) & 1]
        for S in combinations(cands, need):
            if len({deg[j] for j in S}) < len(S):
                continue
            for j in S:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
                cnt[j] += 1
                used[j] |= 1 << deg[i]
                used[i] |= 1 << deg[j]
            cnt[i] += need
            rec(i + 1)
            cnt[i] -= need
            for j in S:
                adj[i] &= ~(1 << j)
                adj[j] &= ~(1 << i)
                cnt[j] -= 1
                used[j] &= ~(1 << deg[i])
                used[i] &= ~(1 << deg[j])
    rec(0)
    return res


def _class_canon(n, edges, classes):
    """canonical form under permutations preserving the given vertex classes"""
    best = None
    for ps in product(*[permutations(g) for g in classes]):
        perm = [0] * n
        for g, p in zip(classes, ps):
            for a, b in zip(g, p):
                perm[a] = b
        key = tuple(sorted((min(perm[u], perm[v]), max(perm[u], perm[v])) for u, v in edges))
        if best is None or key < best:
            best = key
    return best


def _hi_count(n):
    """(number of highly irregular graphs of order n, largest number of edges)"""
    if n == 1:
        return 1, 0
    total, most = 0, 0
    for deg in _hi_degree_multisets(n):
        classes = {}
        for v in range(n):
            classes.setdefault(deg[v], []).append(v)
        groups = [classes[k] for k in sorted(classes)]
        reps = set()
        for a in _hi_graphs_with_degrees(deg):
            edges = [(u, v) for u in range(n) for v in range(u + 1, n) if a[u] >> v & 1]
            reps.add(_class_canon(n, edges, groups))
        if reps:
            total += len(reps)
            most = max(most, sum(deg) // 2)
    return total, most


def _thm1_graph(n, Gedges):
    """the graph H of order 4n-4 of Theorem 1 (p.238); vertices v_i = i-1, v'_i = n+i-1, u_j, u'_j"""
    E = set((min(a, b), max(a, b)) for a, b in Gedges)
    v = lambda i: i - 1
    vp = lambda i: n + i - 1
    u = lambda j: 2 * n + j - 1
    up = lambda j: 3 * n - 2 + j - 1
    edges = []
    for a, b in E:
        edges.append((v(a + 1), v(b + 1)))
        edges.append((vp(a + 1), vp(b + 1)))
    for j in range(1, n + 1):
        for i in range(1, n + 1):
            if i != j and (min(i, j) - 1, max(i, j) - 1) not in E:
                edges.append((v(j), vp(i)))
        if j <= n - 1:
            edges.append((v(j), vp(j)))
    for j in range(1, n - 1):
        for i in range(1, j + 1):
            edges.append((u(j), v(i)))
            edges.append((up(j), vp(i)))
    return sorted(set((min(a, b), max(a, b)) for a, b in edges))


def _hi_dp(lam, D, L=None, max_iter=200):
    """Exact value iteration for sup(|X| - lam |V|) over branches of highly irregular trees, X independent.
    State (s,k,p): s = 1 if the root is in X, k = degree of the root (<= D), p = degree of its parent
    (0: no restriction, i.e. parent of degree > D or no parent).  If L is given, a child of degree > D
    is allowed and is counted as contributing -L (any number of such children).
    Returns (V, T, converged, pick); T holds an optimal finite branch (k, s, children) where no pseudo-child is used."""
    V, T = {}, {}
    for p in range(D + 1):
        V[(1, 1, p)] = 1 - lam
        T[(1, 1, p)] = (1, 1, ())
        V[(0, 1, p)] = -lam
        T[(0, 1, p)] = (1, 0, ())

    def pick(s, k, excluded, count):
        opts = []
        for j in range(1, D + 1):
            if j in excluded:
                continue
            keys = [q for q in ([(0, j, k)] if s == 1 else [(1, j, k), (0, j, k)]) if q in V]
            if keys:
                q = max(keys, key=lambda q: V[q])
                if L is None or V[q] > -L:
                    opts.append((V[q], q))
        opts.sort(reverse=True)
        opts = opts[:count]
        missing = count - len(opts)
        if missing and L is None:
            return None
        kids = tuple(T.get(q) for _, q in opts)
        ok = missing == 0 and all(t is not None for t in kids)
        return sum(v for v, _ in opts) - (L * missing if missing else 0), (kids if ok else None)
    for it in range(max_iter):
        changed = False
        for k in range(2, D + 1):
            for p in range(D + 1):
                for s in (1, 0):
                    r = pick(s, k, {p}, k - 1)
                    if r is None:
                        continue
                    val = (1 - lam if s else -lam) + r[0]
                    if (s, k, p) not in V or val > V[(s, k, p)]:
                        V[(s, k, p)] = val
                        T[(s, k, p)] = (k, s, r[1]) if r[1] is not None else None
                        changed = True
        if not changed:
            return V, T, True, pick
    return V, T, False, pick


def _hi_whole_tree_best(lam, D, V, pick):
    best = None
    for k in range(1, D + 1):
        for s in (1, 0):
            r = pick(s, k, set(), k)
            if r is not None:
                val = (1 - lam if s else -lam) + r[0]
                if best is None or val > best[0]:
                    best = (val, (k, s, r[1]) if r[1] is not None else None)
    return best


def _build_tree(struct):
    adj, X = [], []
    stack = [(struct, None)]
    while stack:
        s, parent = stack.pop()
        v = len(adj)
        adj.append([])
        if s[1]:
            X.append(v)
        if parent is not None:
            adj[v].append(parent)
            adj[parent].append(v)
        for c in s[2]:
            stack.append((c, v))
    return adj, X


def _tree_independence(adj):
    n = len(adj)
    order, par, seen = [], [-1] * n, [False] * n
    stack = [0]
    seen[0] = True
    while stack:
        v = stack.pop()
        order.append(v)
        for u in adj[v]:
            if not seen[u]:
                seen[u] = True
                par[u] = v
                stack.append(u)
    a1, a0 = [1] * n, [0] * n
    for v in reversed(order):
        if par[v] >= 0:
            a1[par[v]] += a0[v]
            a0[par[v]] += max(a0[v], a1[v])
    return max(a0[0], a1[0])


def check_87_03():
    section('1987_03  highly irregular graphs: counts, Theorem 1, Theorem 5, trees')
    # 1. HI(n) and Fact 10
    top = 10 if 'slow' in ONLY else 9
    counts = [_hi_count(n) for n in range(1, top + 1)]
    assert [c for c, _ in counts][:9] == [1, 1, 0, 1, 0, 1, 0, 3, 3]
    if top == 10:
        assert counts[9] == (13, 15)
    for n in (4, 6, 8):
        assert counts[n - 1][1] == n * (n + 2) // 8
    print('  1. HI(n), n = 1..%d: %s; largest size for n = 4, 6, 8 is n(n+2)/8 = 3, 6, 10 (Fact 10)' % (top, [c for c, _ in counts]))
    print('     so HI(4) = 1 < 2 = G(2) and HI(8) = 3 < 4 = G(3): "at least as many highly irregular graphs')
    print('     of order 4n-4 as graphs of order n" (p.239) fails for n = 2, 3')
    # 2. Fact 9: the bipartite graph v_i ~ u_j (d-i+1 <= j <= d), and a subdivision of it
    for d in range(1, 9):
        edges = [(i - 1, d + j - 1) for i in range(1, d + 1) for j in range(d - i + 1, d + 1)]
        adj = _adj_from_edges(2 * d, edges)
        assert _is_hi(adj) and len(edges) == d * (d + 1) // 2 == (2 * d) * (2 * d + 2) // 8
        if d >= 4:
            good = []
            for e in edges:
                e2 = [f for f in edges if f != e] + [(e[0], 2 * d), (2 * d, e[1])]
                if _is_hi(_adj_from_edges(2 * d + 1, e2)):
                    good.append((e[0] + 1, e[1] - d + 1))
            assert good
            if d == 4:
                print('  2. Fact 9: the bipartite graph of order 2d is highly irregular (d <= 8); for d = 4 the subdivisions')
                print('     of v_i u_j that stay highly irregular are (i,j) =', good)
    # 3. Theorem 1 for all labelled graphs on 3, 4, 5 vertices; the number of distinct H
    for n in (3, 4, 5):
        pairs = list(combinations(range(n), 2))
        classes = [[i, n + i] for i in range(n)] + [[2 * n + j, 3 * n - 2 + j] for j in range(n - 2)]
        forms = {}
        for mask in range(1 << len(pairs)):
            G = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
            Hh = _thm1_graph(n, G)
            adj = _adj_from_edges(4 * n - 4, Hh)
            assert _is_hi(adj)
            deg = sorted(len(a) for a in adj)
            assert deg == sorted(list(range(1, 2 * n - 1)) * 2)
            assert all(len(adj[i]) == 2 * n - 2 - i for i in range(n))          # deg v_i = 2n-1-i
            assert all(((a, b) in set(Hh)) == ((a, b) in set(G)) for a, b in pairs)   # G induced on v_1..v_n
            forms.setdefault(_class_canon(4 * n - 4, Hh, classes), []).append(mask)
        assert len(forms) == 2 ** (len(pairs) - 2)
        # every class is an orbit of switching at v_{n-1} and at v_n
        sw = lambda mask, x: mask ^ sum(1 << i for i, (a, b) in enumerate(pairs) if x in (a, b))
        for cls in forms.values():
            m0 = cls[0]
            assert sorted(cls) == sorted({m0, sw(m0, n - 1), sw(m0, n - 2), sw(sw(m0, n - 1), n - 2)})
        print('  3. Theorem 1, n = %d: all %d graphs H are highly irregular of order %d with G induced; they fall into'
              % (n, 1 << len(pairs), 4 * n - 4))
        print('     %d isomorphism classes = orbits of Seidel switching at v_{n-1} and v_n (so G is not recoverable from H)'
              % len(forms))
    # 4. G_m (p.242) and H_m (Theorem 3)
    def F_edges(m, off):
        return [(off + i - 1, off + j - 1) for i in range(1, m + 1) for j in range(i + 1, m + 1) if i + j <= m + 1]
    def G_m(m):
        return F_edges(m, 0) + F_edges(m, m) + [(i - 1, m + i - 1) for i in range(1, (m + 1) // 2 + 1)]
    for m in range(1, 13):
        adj = _adj_from_edges(2 * m, G_m(m))
        assert _is_hi(adj) and max(len(a) for a in adj) == m
        assert [len(adj[i]) for i in range(m)] == [m - i for i in range(m)]
    for m in (2, 3, 4):
        M = factorial(m)
        edges = G_m(M)
        nxt = 2 * M
        indep = []
        for side in (0, M):
            for k in range(1, m + 1):
                for blk in range(M // k):
                    for t in range(k):
                        edges.append((nxt, side + blk * k + t))
                    indep.append(nxt)
                    nxt += 1
        adj = _adj_from_edges(nxt, edges)
        assert _is_hi(adj) and nxt == 2 * M + 2 * sum(M // k for k in range(1, m + 1))
        s = set(indep)
        assert all(u not in s for v in indep for u in adj[v])
        if m == 4:
            print('  4. G_m highly irregular for m <= 12 (edges u_i v_i for i <= ceil(m/2)); H_4: order %d, independent set %d (ratio %.3f)'
                  % (nxt, len(indep), len(indep) / nxt))
    # 5. Theorem 5 as printed fails for P_4
    assert _is_hi(_adj_from_edges(4, [(0, 1), (1, 2), (2, 3)]))
    assert log(5 * 4) / log(1.5) > 7 and log(1 + 4 / 4) / log(1.5) < 2
    print('  5. Theorem 5: P_4 has independence number 2 < log(5*4)/log(3/2) = %.2f; the proof gives log(1 + n/4)/log(3/2)'
          % (log(20) / log(1.5)))
    # 6. highly irregular trees: smallest order with maximum degree d is 2^d (Theorem 6)
    f = {1: 1}
    for k in range(2, 9):
        # f(k): fewest edges in a branch (root of degree k together with its parent edge); children degrees distinct,
        # and at most one of them may coincide in degree with nothing else: choose the k-1 cheapest distinct degrees
        f[k] = 1 + sum(sorted(f[j] for j in range(1, k))[:k - 1])
    assert all(f[k] == 2 ** (k - 1) for k in f)
    print('  6. Theorem 6 recursion f(k) = 1 + f(1) + ... + f(k-1) = 2^(k-1), k <= 8')
    # 7. independence ratio of highly irregular trees
    lam = F(79, 127)
    V, T, conv, pick = _hi_dp(lam, 16, L=10)
    assert conv
    best = _hi_whole_tree_best(lam, 16, V, pick)
    assert best[0] == F(-22, 127)
    U0 = [max(V[(1, j, 0)], V[(0, j, 0)]) for j in range(1, 17)]
    assert sum(1 for x in U0 if x > 0) <= 16
    assert 1 - lam + sum(max(x, -10) for x in U0) <= -10       # roots of degree > 16 are worth at most -L
    print('  7. certificate (exact arithmetic, degrees <= 16 explicit, larger degrees bounded by -10):')
    print('     every highly irregular tree with n >= 2 vertices has  beta <= (79 n - 22)/127')
    # thresholds by maximum degree
    thr = {2: F(1, 2), 3: F(3, 5), 4: F(13, 21), 5: F(23, 37), 6: F(79, 127), 7: F(79, 127), 9: F(79, 127)}
    for D, l0 in thr.items():
        V, T, conv, pick = _hi_dp(l0, D)
        assert conv and _hi_whole_tree_best(l0, D, V, pick)[0] <= 0
        l1 = l0 - F(1, 2000)
        for its in range(1, 40):                 # stop at the first iteration that produces a tree beating l1
            V, T, conv, pick = _hi_dp(l1, D, max_iter=its)
            b = _hi_whole_tree_best(l1, D, V, pick)
            if b[0] > 0:
                break
        assert b[0] > 0 and b[1] is not None
        adj, X = _build_tree(b[1])
        assert _is_hi(adj) and max(len(a) for a in adj) <= D
        assert len(X) == _tree_independence(adj) and F(len(X), len(adj)) > l1
    print('     sup beta/n over trees of maximum degree <= D:  D=2: 1/2, 3: 3/5, 4: 13/21 (the paper\'s example),')
    print('     5: 23/37, D >= 6: 79/127 = %.5f  (paper: lower 13/21 = %.5f, upper 12/19 = %.5f)' % (79 / 127, 13 / 21, 12 / 19))
    # explicit family: backbone (in X, degree 4) - (out, 6) - (out, 5) repeated
    V, T, conv, pick = _hi_dp(lam, 6)
    assert conv

    def hang(s, k, excluded, count):
        r = pick(s, k, excluded, count)
        assert r is not None and r[1] is not None
        return r[1]
    pattern = [(1, 4), (0, 6), (0, 5)]
    prev = None
    for m in (1, 2, 3, 10):
        seq = pattern * m
        below = None
        for i in range(len(seq) - 1, -1, -1):
            s, k = seq[i]
            pdeg = seq[i - 1][1] if i > 0 else None
            if below is None:
                node = (k, s, hang(s, k, {pdeg}, k - 1))
            elif i > 0:
                node = (k, s, hang(s, k, {pdeg, below[0]}, k - 2) + (below,))
            else:
                node = (k, s, hang(s, k, {below[0]}, k - 1) + (below,))
            below = node
        adj, X = _build_tree(below)
        n = len(adj)
        beta = _tree_independence(adj)
        assert _is_hi(adj) and sum(len(a) for a in adj) == 2 * (n - 1) and max(len(a) for a in adj) == 6
        assert (n, beta) == (254 * m + 100, 158 * m + 62)
        assert F(beta, n) > F(13, 21)
    print('     explicit trees T_m: n = 254 m + 100, beta = 158 m + 62 (built and checked for m = 1, 2, 3, 10);')
    print('     ratio -> 158/254 = 79/127 > 13/21')


# ---------------------------------------------------------------------------
# 1987_04  Graham-Rodl, Numbers in Ramsey theory (survey)
# ---------------------------------------------------------------------------
def _gf2_powers(p, poly):
    """alpha^j, j = 0 .. 2^p - 2, in GF(2^p) = GF(2)[x]/(poly) as bit masks; asserts alpha = x is primitive"""
    out, v = [], 1
    for _ in range(2 ** p - 1):
        out.append(v)
        v <<= 1
        if v >> p & 1:
            v ^= poly
    assert v == 1 and len(set(out)) == 2 ** p - 1
    return out


def _has_mono_ap(col, k):
    """col: list over 1..n (index 0 unused); is there a monochromatic k-term arithmetic progression?"""
    n = len(col) - 1
    for d in range(1, (n - 1) // (k - 1) + 1):
        for a in range(1, n - (k - 1) * d + 1):
            c = col[a]
            if all(col[a + i * d] == c for i in range(1, k)):
                return True
    return False


def _schur_extend(classes, s):
    """the construction of (2.52): from a partition of [1, s] into t sum-free classes, one of [1, 3s+1] into t+1"""
    new = [sorted([3 * a for a in A] + [3 * a - 1 for a in A]) for A in classes]
    new.append([3 * k + 1 for k in range(s + 1)])
    return new, 3 * s + 1


def _sum_free(A):
    S = set(A)
    return not any(a + b in S for a in A for b in A)


def _weakly_sum_free_number(t, limit):
    """largest n such that [1, n] has a t-colouring with no x < y, x, y, x + y of one colour (by search)"""
    best = [0]
    col = [None]

    def rec(m):
        if m - 1 > best[0]:
            best[0] = m - 1
        if m > limit:
            return
        for c in range(min(t, max([-1] + [x for x in col[1:]]) + 2)):
            ok = True
            for x in range(1, (m + 1) // 2):
                if col[x] == c and col[m - x] == c and x != m - x:
                    ok = False
                    break
            if ok:
                col.append(c)
                rec(m + 1)
                col.pop()
    rec(1)
    return best[0]


def check_87_04():
    section('1987_04  Numbers in Ramsey theory: Goodman, Shearer, Schur, stepping up, Berlekamp, Behrend, Ruzsa-Szemeredi')
    rnd = random.Random(4)
    # 1. Lemma 2.15 (Goodman): T(G) + T(co-G) = C(n,3) - (1/2) sum d_i (n-1-d_i) >= (b^3 + (1-b)^3) C(n,3) - b(1-b) C(n,2)
    for _ in range(200):
        n = rnd.randint(4, 11)
        pr = rnd.random()
        adj = [[False] * n for _ in range(n)]
        for i in range(n):
            for j in range(i):
                adj[i][j] = adj[j][i] = rnd.random() < pr
        tri = sum(1 for a, b, c in combinations(range(n), 3)
                  if adj[a][b] == adj[a][c] == adj[b][c])
        deg = [sum(r) for r in adj]
        assert 2 * tri == 2 * comb(n, 3) - sum(d * (n - 1 - d) for d in deg)
        beta = F(sum(deg), 2 * comb(n, 2))
        assert tri >= (beta ** 3 + (1 - beta) ** 3) * comb(n, 3) - beta * (1 - beta) * comb(n, 2)
    # (2.33): 3A/(beta C(N,2)) = beta^2 (N-2) - (3/2)(1-beta) >= beta^2 N - 2
    for _ in range(200):
        N = rnd.randint(5, 400)
        beta = F(rnd.randint(1, 99), 100)
        A = beta ** 3 * comb(N, 3) - F(1, 2) * beta * (1 - beta) * comb(N, 2)
        val = 3 * A / (beta * comb(N, 2))
        assert val == beta ** 2 * (N - 2) - F(3, 2) * (1 - beta) and val >= beta ** 2 * N - 2
    # the gain behind Lemma 2.17: m^2/s^2 - m(m-1)/(s(s-1)) = mn/(s^2 (s-1))
    for m in range(1, 30):
        for n in range(1, 30):
            s = m + n
            assert F(m * m, s * s) - F(m * (m - 1), s * (s - 1)) == F(m * n, s * s * (s - 1))
    print('  1. Goodman: identity and bound (2.26) on 200 random graphs; (2.33) is beta^2 (N-2) - (3/2)(1-beta) (the printed')
    print('     beta^2 N - ... still >= beta^2 N - 2); the gain (2.39) m^2/s^2 - m(m-1)/(s(s-1)) = mn/(s^2(s-1))')
    # 2. Shearer: f(d) = (d log d - d + 1)/(d-1)^2 solves (d+1) f = 1 + (d - d^2) f'; bound r(k+1,3) <= 1 + k/f(k) against Table 1
    f = lambda d: (d * log(d) - d + 1) / (d - 1) ** 2
    for d in (0.3, 0.7, 1.5, 2.0, 5.0, 17.0, 300.0):
        h = 1e-6 * d
        fp = (f(d + h) - f(d - h)) / (2 * h)
        assert abs((d + 1) * f(d) - (1 + (d - d * d) * fp)) < 1e-5
    assert abs(f(1 + 1e-4) - 0.5) < 1e-3
    table = {(3, 3): (6, 6), (3, 4): (9, 9), (3, 5): (14, 14), (3, 6): (18, 18), (3, 7): (23, 23), (3, 8): (28, 29),
             (3, 9): (36, 36), (3, 10): (39, 44), (4, 4): (18, 18), (4, 5): (25, 28), (4, 6): (39, 44),
             (5, 5): (42, 55), (5, 6): (57, 94), (6, 6): (102, 169)}
    shearer = {}
    for k in range(2, 10):
        shearer[k + 1] = int(1 + k / f(k))
        assert shearer[k + 1] >= table[(3, k + 1)][1]
    for (k, l), (lo, up) in table.items():
        assert lo <= up <= comb(k + l - 2, k - 1)
        if k > 3 or l > 3:
            a = table.get((k - 1, l), table.get((l, k - 1)))
            b = table.get((k, l - 1), table.get((l - 1, k)))
            ua = a[1] if a else (l if k - 1 == 2 else None)
            ub = b[1] if b else (k if l - 1 == 2 else None)
            if ua and ub:
                assert up <= ua + ub
    # the triangle-free graphs behind the first values: C5, Petersen... and the Clebsch graph
    def alpha_of(n, edges):
        adjm = [0] * n
        for a, b in edges:
            adjm[a] |= 1 << b
            adjm[b] |= 1 << a
        comp = [((1 << n) - 1) & ~adjm[v] & ~(1 << v) for v in range(n)]
        return _max_clique(comp)
    c5 = [(i, (i + 1) % 5) for i in range(5)]
    pet = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    cleb = [(a, b) for a in range(16) for b in range(a) if bin(a ^ b).count('1') in (1, 4)]
    for name, n, edges, d in (('C5', 5, c5, 2), ('Petersen', 10, pet, 3), ('Clebsch', 16, cleb, 5)):
        assert len(edges) * 2 == n * d
        assert alpha_of(n, edges) >= n * f(d)
    assert alpha_of(16, cleb) == 5        # so r(3,6) > 16; no triangle:
    assert not any((a, b) in set(cleb) or (b, a) in set(cleb) for (x, a) in cleb for (y, b) in cleb if x == y and a != b)
    print('  2. Shearer f: differential equation (2.17), f(1) = 1/2; 1 + k/f(k) = %s for r(k+1,3), k = 2..9 (Table 1 upper bounds:'
          % [shearer[k] for k in range(3, 11)])
    print('     6, 9, 14, 18, 23, 29, 36, 44); alpha >= n f(d) on C5, Petersen, Clebsch; Table 1 consistent with (2.13), (2.14)')
    # 3. probabilistic lower bound (2.1) against the small values
    prob = {}
    for k in (4, 5, 6):
        n = k
        while comb(n + 1, k) * 2 < 2 ** comb(k, 2):
            n += 1
        prob[k] = n
    assert prob == {4: 6, 5: 11, 6: 17}
    print('  3. (2.1) gives r(k,k) > %d, %d, %d for k = 4, 5, 6 (Table 1: 18, 42-55, 102-169)' % (prob[4], prob[5], prob[6]))
    # 4. multicolour triangle numbers: recursions and Schur's construction
    a = 2
    for t in range(2, 12):
        a = t * a + 1
        assert a == int(factorial(t) * F(sum(F(1, factorial(j)) for j in range(0, 40))))   # floor(t! e)
        if t == 2:
            assert a + 1 == 6
        if t == 3:
            assert a + 1 == 17
    a = 64                                    # r(3;4) <= 65
    for t in range(5, 12):
        a = t * a + 1
        E = sum(F(1, factorial(j)) for j in range(0, 40)) - F(1, 24)
        assert a == int(factorial(t) * E)
    assert int(24 * (exp(1) - 1 / 24)) == 64 and int(24 * exp(1)) == 65
    classes, s = [[1]], 1
    for t in range(1, 6):
        assert all(_sum_free(A) for A in classes) and sorted(sum(classes, [])) == list(range(1, s + 1))
        assert s == (3 ** t - 1) // 2
        classes, s = _schur_extend(classes, s)
    weak = [_weakly_sum_free_number(t, 30) for t in (1, 2, 3)]
    assert weak == [2, 8, 23]
    assert abs(315 ** 0.2 - 3.1598) < 1e-4
    print('  4. r(3;t) - 1 <= t (r(3;t-1) - 1) + 1 from r(3;1) = 3 gives exactly floor(t! e) + 1 (6, 17, 66, ...): the printed')
    print('     (2.49) "r(3;t) <= floor(t! e), t >= 4" needs r(3;4) <= 65; from r(3;4) <= 65 one gets floor(t!(e - 1/24)) + 1,')
    print('     so "t!(e - 1/24)" asserts r(3;4) <= 64.  Construction (2.52): sum-free partitions of [1, (3^t - 1)/2], t <= 5.')
    print('     distinct summands: S(2,t) = %d, %d, %d for t = 1, 2, 3;  315^(1/5) = %.4f' % (weak[0] + 1, weak[1] + 1, weak[2] + 1, 315 ** 0.2))
    # 5. Corollary 2.8 (Frankl-Wilson graphs), q = 2: 3-subsets of [n], adjacent iff the intersection is even
    for n in (6, 7, 8):
        V = list(combinations(range(n), 3))
        adj = [0] * len(V)
        cadj = [0] * len(V)
        for i, A in enumerate(V):
            for j, B in enumerate(V):
                if i != j:
                    if len(set(A) & set(B)) % 2 == 0:
                        adj[i] |= 1 << j
                    else:
                        cadj[i] |= 1 << j
        w1, w2 = _max_clique(adj), _max_clique(cadj)
        assert w1 <= n and w2 <= n
        if n == 8:
            print('  5. Frankl-Wilson graph, q = 2, n = 8 (56 vertices): clique %d, independent set %d, bound C(n, q-1) = %d' % (w1, w2, n))
    # 6. Hajnal's stepping up (Theorem 4.5): the pentagon colouring of K_5 gives a 4-colouring of the triples of 32 points
    red = {frozenset((i, (i + 1) % 5)) for i in range(5)}
    def delta(x, y):
        return (x ^ y).bit_length() - 1
    def colour3(x, y, z):                       # x < y < z as integers = the order of the paper
        d1, d2 = delta(x, y), delta(y, z)
        return (frozenset((d1, d2)) in red, d1 < d2)
    assert all(delta(x, y) != delta(y, z) and delta(x, z) == max(delta(x, y), delta(y, z))
               for x, y, z in combinations(range(32), 3))
    mono = sum(1 for Q in combinations(range(32), 4) if len({colour3(*T) for T in combinations(Q, 3)}) == 1)
    assert mono == 0
    print('  6. stepping up: K_5 without monochromatic triangle -> 4-colouring of the triples of 2^5 points, no monochromatic 4-set')
    # 7. Lemma 5.6 / Theorem 5.5 arithmetic, finite unions and finite sums for k = 2
    aj = [3]
    for j in range(2, 6):
        prod_ = 1
        for x in aj:
            prod_ *= comb(x, 2)
        aj.append(2 * prod_ + 1)
    assert aj[:4] == [3, 7, 127, 1008127]
    for r in range(1, 6):
        assert sum(aj[:r]) < 3 ** (3 ** r)
    cols = [c for c in product((0, 1), repeat=3)]
    def has_rect(grid):
        return any(g1[i] == g1[j] == g2[i] == g2[j] for g1, g2 in combinations(grid, 2) for i, j in combinations(range(3), 2))
    assert not has_rect([c for c in cols if len(set(c)) == 2])           # 3 x 6 without
    assert all(has_rect(g) for g in combinations(cols, 7)) and all(has_rect(list(g) + [g[0]]) for g in combinations(cols, 6))
    S22, U22 = weak[1] + 1, 5
    assert log(S22, 2) <= U22 <= comb(S22 + 1, 2)
    for k in range(2, 13):
        n = int(k * k / exp(2) * 2 ** (2 ** k / k))
        assert comb(n, k) * 4 < factorial(k) * 2 ** (2 ** k)          # (5.7)
    print('  7. Lemma 5.6 (t = 2): a_j = 3, 7, 127, 1008127, sums below 3^(3^r); every 2-coloured 3 x 7 grid has a monochromatic')
    print('     rectangle, 3 x 6 need not; (5.7) holds at n = (k^2/e^2) 2^(2^k/k), k <= 12; S(2,2) = 9, U(2,2) = 5 (check_87_01)')
    # a 2-colouring of [1, 59] with no monochromatic x, y, z, x+y, x+z, y+z, x+y+z (seven distinct numbers): S(3,2) > 59
    w = '00101110110111101111000000110010010001000000101010101101101'
    assert len(w) == 59
    cls = {c: {i + 1 for i, ch in enumerate(w) if ch == c} for c in '01'}
    count = 0
    for x in range(1, 60):
        for y in range(x + 1, 60):
            for z in range(y + 1, 60 - x - y):
                sums = {x, y, z, x + y, x + z, y + z, x + y + z}
                if len(sums) == 7:
                    count += 1
                    assert not (sums <= cls['0'] or sums <= cls['1'])
    assert count == 4808
    assert 9 / exp(2) * 2 ** (8 / 3) < 8
    print('     S(3,2) > 59: explicit colouring of [1,59], all %d sum sets {x,y,z,x+y,x+z,y+z,x+y+z} two-coloured (bound (5.6): 7.7)' % count)
    # 8. Berlekamp (6.2): W(p+1) > p (2^p - 1)
    for p, poly in ((2, 0b111), (3, 0b1011), (5, 0b100101), (7, 0b10000011)):
        pw = _gf2_powers(p, poly)
        n = p * (2 ** p - 1)
        col = [None] + [pw[j % (2 ** p - 1)] & 1 for j in range(1, n + 1)]
        assert not _has_mono_ap(col, p + 1)
    assert 2 * 3 < 9 and 3 * 7 < 35 and 5 * 31 < 178
    print('  8. Berlekamp colouring by the first coordinate of alpha^j in GF(2^p): no monochromatic (p+1)-progression in')
    print('     [1, p(2^p - 1)] for p = 2, 3, 5, 7  (6 < W(3) = 9, 21 < W(4) = 35, 155 < W(6))')
    # 9. Behrend-type sets and the Ruzsa-Szemeredi graph of Theorem 6.7
    for d, kk in ((2, 3), (3, 2), (4, 2)):
        byn = {}
        for xs in product(range(d + 1), repeat=kk + 1):
            byn.setdefault(sum(x * x for x in xs), []).append(sum(x * (2 * d + 1) ** i for i, x in enumerate(xs)))
        for X in byn.values():
            S = set(X)
            assert not any((x + y) % 2 == 0 and (x + y) // 2 in S for x in X for y in X if x < y)
    for trial in range(60):
        n = rnd.randint(4, 9)
        A = set(rnd.sample(range(1, n + 1), rnd.randint(1, n)))
        has_ap = any(2 * b == a + c for a in A for b in A for c in A if a < b < c)
        N = 3 * n
        tri = [(x, x + a, x + a + b) for a in A for b in A if (a + b) % 2 == 0 and (a + b) // 2 in A
               for x in range(1, N - a - b + 1)]
        ordinary = [T for T in tri if T[1] - T[0] == T[2] - T[1]]
        assert (len(tri) > len(ordinary)) == has_ap
        assert len(ordinary) == sum(N - 2 * a for a in A) >= len(A) * n
        e1 = {(T[0], T[1]) for T in ordinary}
        e2 = {(T[1], T[2]) for T in ordinary}
        e3 = {(T[0], T[2]) for T in ordinary}
        assert len(e1) == len(e2) == len(e3) == len(ordinary)      # edge-disjoint
    print('  9. spheres in base 2d+1 contain no 3-term progression; in the graph of Theorem 6.7 the ordinary triangles are')
    print('     edge-disjoint, at least |A| n of them, and a further triangle exists iff A has a 3-term progression (60 random A)')


# ---------------------------------------------------------------------------
# 1987_05  Chung-Diaconis-Graham, Random walks arising in random number generation
# ---------------------------------------------------------------------------
def _walk_law(p, probs, N, a=2):
    """exact law of X_N for X_{n+1} = a X_n + b_n (mod p), X_0 = 0, b_n ~ probs (dict value -> probability)"""
    P = [0.0] * p
    P[0] = 1.0
    for _ in range(N):
        Q = [0.0] * p
        for x in range(p):
            px = P[x]
            if px:
                y = (a * x) % p
                for b, w in probs.items():
                    Q[(y + b) % p] += px * w
        P = Q
    return P


def _tv(P):
    p = len(P)
    return 0.5 * sum(abs(v - 1.0 / p) for v in P)


def _tv_seq(p, probs, Nmax, a=2):
    P = [0.0] * p
    P[0] = 1.0
    out = []
    for _ in range(Nmax):
        Q = [0.0] * p
        for x in range(p):
            px = P[x]
            if px:
                y = (a * x) % p
                for b, w in probs.items():
                    Q[(y + b) % p] += px * w
        P = Q
        out.append(_tv(P))
    return out


def check_87_05():
    section('1987_05  the walk X -> 2X + b (mod p): constants, exact variation distances, Mersenne moduli')
    third = {0: 1 / 3, 1: 1 / 3, -1: 1 / 3}
    # 1. constants of Section 7
    cstar = 1.0
    for k in range(1, 70):
        cstar *= (1 / 3 + 2 / 3 * cos(2 * pi / 2 ** k)) ** -2
    chat = 1 / (1 - log((5 + sqrt(17)) / 9, 2))
    assert abs(cstar - 143.659276) < 1e-5 and abs(chat - 1.01999186) < 1e-8
    assert abs(1 / log(9 / 5, 2) - 1.17925) < 1e-5
    print('  1. c* = prod (1/3 + 2/3 cos(2 pi/2^k))^-2 = %.6f; 1/log c* = %.4f against 1/log 9 = %.4f;' % (cstar, 1 / log(cstar), 1 / log(9)))
    print('     c-hat = (1 - log2((5+sqrt 17)/9))^-1 = %.8f; Theorem 3 as proved: 1/log2(9/5) = %.4f' % (chat, 1 / log(9 / 5, 2)))
    # 2. g <= h, h = 1/9 exactly when the first two binary digits differ; inequality (17)
    for i in range(4096):
        x = i / 4096
        g = (1 / 3 + 2 / 3 * cos(2 * pi * x)) ** 2
        h = 1 / 9 if 0.25 <= x < 0.75 else 1.0
        assert g <= h + 1e-12
        assert (h < 1) == ((i >> 11 & 1) != (i >> 10 & 1))
    rnd = random.Random(2)
    for _ in range(2000):
        a, a2 = sorted(rnd.sample(range(12), 2))
        b, b2 = sorted(rnd.sample(range(12), 2))
        y = rnd.random()
        assert y ** (a + b2) + y ** (a2 + b) <= y ** (a + b) + y ** (a2 + b2) + 1e-15
    print('  2. g(x) <= h(x) on a grid; h = 1/9 iff the first two binary digits of x differ; inequality (17) on 2000 samples')
    # 3. Fourier coefficients and the upper bound lemma
    for p, N in ((31, 7), (45, 9), (127, 10)):
        P = _walk_law(p, third, N)
        tot = 0.0
        for k in range(1, p):
            ft = sum(P[x] * complex(cos(2 * pi * k * x / p), sin(2 * pi * k * x / p)) for x in range(p))
            prod_ = 1.0
            for a in range(N):
                prod_ *= 1 / 3 + 2 / 3 * cos(2 * pi * (2 ** a) * k / p)
            assert abs(ft - prod_) < 1e-9
            tot += abs(ft) ** 2
        assert _tv(P) ** 2 <= tot / 4 + 1e-12
    print('  3. P_N^(k) = prod_a (1/3 + 2/3 cos(2 pi 2^a k/p)) and Lemma 1 (||P_N - U||^2 <= (1/4) sum |P_N^(k)|^2) for p = 31, 45, 127')
    # 4. the worst moduli in a dyadic range are 2^t - 1
    for t in (7, 8, 9):
        res = sorted(((_tv_seq(p, third, t + 3)[-1], p) for p in range(2 ** (t - 1) + 1, 2 ** t, 2)), reverse=True)
        assert res[0][1] == 2 ** t - 1
        med = res[len(res) // 2][0]
        assert res[0][0] > 5 * med
        if t == 9:
            print('  4. t = 9, N = t + 3 = 12 steps, all odd p in (256, 512): largest distance %.3f at p = %d, median %.4f, smallest %.4f at p = %d'
                  % (res[0][0], res[0][1], med, res[-1][0], res[-1][1]))
    # doubling mod 2^t - 1 is the cyclic shift of t binary digits (the out-shuffle of 2^t cards)
    for t in range(2, 11):
        p = 2 ** t - 1
        for x in range(p):
            rot = ((x << 1) | (x >> (t - 1))) & p
            assert (2 * x) % p == rot % p
    print('     x -> 2x mod (2^t - 1) is the cyclic shift of the t binary digits (t <= 10)')
    # 5. dependence on beta = P(b = 1) = P(b = -1) at p = 2^t - 1
    need = {}
    for t in (9, 11):
        p = 2 ** t - 1
        for beta in (0.25, 1 / 3, 0.375, 0.5):
            tv = _tv_seq(p, {0: 1 - 2 * beta, 1: beta, -1: beta}, 3 * t)
            need[(t, beta)] = next(i + 1 for i, v in enumerate(tv) if v < 0.1)
    assert need[(9, 0.25)] == need[(9, 0.5)] == 9 and need[(11, 0.25)] == need[(11, 0.5)] == 11
    assert need[(9, 1 / 3)] == 13 and need[(11, 1 / 3)] == 17 and need[(11, 0.375)] >= 17
    def Pi(beta):
        v = 1.0
        for k in range(1, 60):
            v *= (1 - 2 * beta) + 2 * beta * cos(2 * pi / 2 ** k)
        return abs(v)
    assert Pi(0.25) < 1e-12 and Pi(0.5) < 1e-12 and abs(Pi(1 / 3) - cstar ** -0.5) < 1e-12
    grid = [0.25 + i / 4000 for i in range(1, 1000)]
    bstar = max(grid, key=Pi)
    assert 0.36 < bstar < 0.375 and Pi(bstar) > Pi(1 / 3)
    print('  5. p = 2^t - 1, steps until ||P_N - U|| < 0.1:  beta = 1/4: %d, %d;  1/3: %d, %d;  3/8: %d, %d;  1/2: %d, %d  (t = 9, 11)'
          % (need[(9, 0.25)], need[(11, 0.25)], need[(9, 1 / 3)], need[(11, 1 / 3)], need[(9, 0.375)], need[(11, 0.375)], need[(9, 0.5)], need[(11, 0.5)]))
    print('     Pi(beta) = prod_k |(1-2beta) + 2beta cos(2 pi/2^k)| vanishes exactly at beta = 1/4 and 1/2;')
    print('     Pi(1/3) = c*^(-1/2) = %.5f; maximum on (1/4, 1/2) is %.5f at beta = %.4f' % (Pi(1 / 3), Pi(bstar), bstar))
    # 6. a = 1: rate exp(-(4 pi^2/3) N/p^2)
    p = 61
    tv = _tv_seq(p, third, p * p, a=1)
    N1, N2 = p * p // 2, p * p
    rate = -log(tv[N2 - 1] / tv[N1 - 1]) / ((N2 - N1) / p ** 2)
    assert abs(rate - 4 * pi ** 2 / 3) < 0.02
    assert tv[p * p // 100 - 1] > 0.5 and tv[p * p // 20 - 1] > 0.3 and tv[p * p - 1] < 1e-5
    print('  6. a = 1, p = 61: decay rate of ||P_N - U|| in N/p^2 is %.3f (4 pi^2/3 = %.3f); distance %.2f at N = p^2/100,'
          % (rate, 4 * pi ** 2 / 3, tv[p * p // 100 - 1]))
    print('     %.2f at p^2/20, %.1e at p^2' % (tv[p * p // 20 - 1], tv[p * p - 1]))


if __name__ == '__main__':
    blocks = [(name, fn) for name, fn in sorted(globals().items())
              if name.startswith('check_8') and callable(fn)]
    for name, fn in blocks:
        if ONLY and ONLY != ['slow'] and not any(a in name for a in ONLY if a != 'slow'):
            continue
        fn()
    print('\nall requested checks passed')
