#!/usr/bin/env python3
"""Reader computations for batch 26 (1995_03, 1995_04, 1995_05, 1996_01, 1996_02,
1996_03, 1996_04, 1996_05, 1996_06, 1996_07).

Run:  python3 batch-26-checks.py            (about 1-2 minutes; 95_04 is the slow block)
      python3 batch-26-checks.py 96_05      (only the checks whose name contains the argument)

Plain Python 3, standard library only.  Every block prints what it checked;
an AssertionError means a statement recorded in the notes is wrong.
The notes cite the blocks as `check_95_03`, `check_95_04`, `check_95_05`, `check_96_01`,
`check_96_02`, `check_96_03`, `check_96_04`, `check_96_05`, `check_96_06`, `check_96_07`.
"""
import sys
import random
from fractions import Fraction as F
from math import comb, factorial, log, sqrt, pi, sin, cos, atan, gcd
from itertools import combinations, product, permutations

ONLY = sys.argv[1:]
random.seed(1996)


def section(name):
    print('\n' + '=' * 78)
    print(name)
    print('=' * 78)


# ---------------------------------------------------------------- series helpers
def smul(a, b, n):
    return [sum(a[i] * b[k - i] for i in range(k + 1) if i < len(a) and k - i < len(b)) for k in range(n)]


def sinv(a, n):
    r = [F(0)] * n
    r[0] = F(1) / a[0]
    for k in range(1, n):
        r[k] = -sum(a[i] * r[k - i] for i in range(1, min(k, len(a) - 1) + 1)) / a[0]
    return r


def newton(f, df, x, it=80):
    for _ in range(it):
        x -= f(x) / df(x)
    return x


# ============================================================== 1995_03 pebbling
def check_95_03():
    section('check_95_03  Pebbling a chessboard (Chung-Graham-Morrison-Odlyzko)')
    # (a) reachable configurations by brute force
    cur = {frozenset([(0, 0)])}
    g = [1]
    for k in range(2, 12):
        nxt = set()
        for C in cur:
            for (i, j) in C:
                a, b = (i + 1, j), (i, j + 1)
                if a not in C and b not in C:
                    nxt.add((C - {(i, j)}) | {a, b})
        cur = nxt
        g.append(len(cur))
    assert g == [1, 1, 2, 4, 9, 20, 46, 105, 243, 561, 1301]
    assert sum(g[:4]) == 8          # "eight possible reachable configurations with at most four pebbles"
    print('(a) g(k), k=1..11 (brute force):', g)
    # weight invariant
    assert sum(F(1, 2 ** (i + j)) for i in range(60) for j in range(60) if i + j <= 3) == F(13, 4)
    print('    weights: L(0..3) carry 13/4 of the total 4; the rest 3/4 < 1 (Lemma 1).')

    # (b) minimal unavoidable sets by the greedy test of Theorem 1, small k
    def unavoidable(X):
        h = max(i + j for i, j in X)
        m = {(0, 0): 1}
        for lev in range(h + 1):
            for i in range(lev + 1):
                c = (i, lev - i)
                n = m.get(c, 0)
                if n == 0:
                    continue
                mv = n if c in X else n - 1
                if mv > 0:
                    m[c] = n - mv
                    for d in [(c[0] + 1, c[1]), (c[0], c[1] + 1)]:
                        m[d] = m.get(d, 0) + mv
        return max(m.values()) >= 3

    def count_min(k, L):
        cells = [(i, l - i) for l in range(0, L + 1) for i in range(l + 1)]
        cnt = 0
        for X in combinations(cells, k):
            S = set(X)
            if unavoidable(S) and all(not unavoidable(S - {x}) for x in S):
                cnt += 1
        return cnt
    assert unavoidable({(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)})    # Lemma 2 (levels 0..2)
    assert not unavoidable({(1, 0), (0, 1), (2, 0), (1, 1), (0, 2)})    # {(0,0)} itself is reachable
    assert [count_min(5, L) for L in (3, 4, 5)] == [4, 4, 4]
    assert [count_min(6, L) for L in (4, 5, 6)] == [20, 22, 22]
    print('(b) minimal unavoidable sets of size 5 and 6 (cells of levels 0..L, so (0,0) is one of the k cells): 4 and 22 = f(5), f(6).')
    print('    levels 1..3 alone weigh 9/4, so the 13/4 of Lemma 1 counts L(0): the lemmas\' "L(1) u L(2) (u L(3))" mean levels 0..2 (0..3).')

    # (c) recurrences (i)-(iii) reproduce Table 1, and (11) is their generating function
    N, T = 30, 36
    f = {}
    gf = lambda t, k: 0 if (k <= 0 or t < 0) else f.get((t, k), 0)
    for k in range(1, N + 1):
        for t in range(T):
            if t == 0:
                v = 2 * gf(0, k - 1) + gf(1, k - 2)
            elif t == 1:
                v = gf(0, k) + 3 * gf(1, k - 1) + gf(2, k - 2) + (4 if k == 2 else 0)
            else:
                v = gf(t - 1, k) + 2 * gf(t, k - 1) + gf(t + 1, k - 2) + (2 if (k == 1 and t == 2) else 0)
            f[(t, k)] = v
    assert [gf(0, k) for k in range(11)] == [0, 0, 0, 0, 4, 22, 98, 412, 1700, 6974, 28576]
    assert [gf(1, k) for k in range(10)] == [0, 0, 4, 14, 54, 216, 876, 3574, 14628, 59994]
    assert [gf(2, k) for k in range(9)] == [0, 2, 8, 32, 130, 534, 2206, 9136, 37872]
    assert [gf(10, k) for k in range(4)] == [0, 2, 40, 464]
    cat = lambda m: comb(2 * m, m) // (m + 1)
    sq = [F(1)] + [F(-2 * cat(k - 1)) for k in range(1, N)]
    num = smul(sq, [F(1), F(-3), F(1)], N)
    for k, c in enumerate([-1, 5, -1, -6]):
        num[k] += c
    s = smul(num, sinv([F(1), F(-7), F(14), F(-9)], N), N)
    S0 = [F(0), F(0)] + s[:N - 2]
    assert all(S0[k] == gf(0, k) for k in range(N))
    gam = newton(lambda x: x ** 3 - 7 * x * x + 14 * x - 9, lambda x: 3 * x * x - 14 * x + 14, 4.0)
    c = newton(lambda x: 7533 * x ** 3 + 10726 * x * x + 5068 * x - 88,
               lambda x: 3 * 7533 * x * x + 2 * 10726 * x + 5068, 0.0167)
    assert abs(gam - 4.14789903) < 1e-7 and abs(c - 0.016762198) < 1e-8
    print('(c) Table 1 reproduced; (11) = generating function of f_0 to x^29;'
          ' gamma = %.9f, c = %.9f (roots of (12), (14)); f_0(29)/gamma^29 = %.5f'
          % (gam, c, gf(0, 29) / gam ** 29))

    # (d) q(x), p(x) of (22); H0 = x^2 p/q; continued fraction (24) printed vs corrected
    n = 40
    P = lambda d: [F(x) for x in d] + [F(0)] * (n - len(d))
    xp = lambda m: [F(1) if k == m else F(0) for k in range(n)]
    add = lambda a, b, s=1: [a[k] + s * b[k] for k in range(n)]
    mul = lambda a, b: smul(a, b, n)
    one_minus_2x = lambda m: add(xp(0), [2 * v for v in xp(m)], -1)
    qs = {1: P([1, -2]), 2: add(mul(P([1, 0, -2, 0, -1]), P([1, -2])), xp(3), -1)}
    ps = {1: P([1]), 2: P([1, 0, -2, 0, -1])}
    for m in range(3, n + 2):
        qs[m] = add(mul(one_minus_2x(m), qs[m - 1]), mul(xp(2 * m - 1), qs[m - 2]), -1)
        ps[m] = add(mul(one_minus_2x(m), ps[m - 1]), mul(xp(2 * m - 1), ps[m - 2]), -1)
    q, p = qs[n + 1], ps[n + 1]
    H0 = mul(xp(2), mul(p, sinv(q, n)))
    assert [int(v) for v in H0[2:12]] == g[1:11]
    assert [int(v) for v in q[:12]] == [1, -2, -2, 1, 1, 7, 2, 5, -4, -7, -9, -14]

    def cf(levels, depth):
        val = P([0])
        for d in range(depth - 1, -1, -1):
            numr = xp(2) if d == 0 else xp(2 * d + 1)
            val = mul(numr, sinv(add(levels[d], val, -1), n))
        return val
    D = 18
    corrected = [P([1, -2]), P([1, 0, -2, 0, -1])] + [one_minus_2x(m) for m in range(3, D + 2)]
    printed = [P([1, -2]), P([1, -2, 0, 0, -1])] + [one_minus_2x(m) for m in range(3, D + 2)]
    cc, cp = cf(corrected, D), cf(printed, D)
    assert [int(v) for v in cc[:14]] == [int(v) for v in H0[:14]]
    assert [int(v) for v in cp[:8]] == [0, 0, 1, 2, 4, 9, 22, 56]
    qf = [float(v) for v in q]
    ev = lambda x: sum(qf[k] * x ** k for k in range(n))
    dev = lambda x: sum(k * qf[k] * x ** (k - 1) for k in range(1, n))
    b1 = newton(ev, dev, 0.43)
    assert abs(b1 - 0.430729593) < 1e-8 and abs(1 / b1 - 2.321642199494) < 1e-9
    hs = [float(v) for v in H0]
    c1 = hs[38] * b1 ** 38
    assert abs(c1 - 0.12268707) < 1e-6
    print('(d) H0 = x^2 p/q matches brute force; q starts 1-2x-2x^2+x^3+x^4+7x^5+...;'
          ' beta1 = %.9f, alpha = %.12f, h0(38)/alpha^38 = %.8f' % (b1, 1 / b1, c1))
    print('    continued fraction (24): with the printed second level 1-2x-x^4 the series'
          ' gives 1,2,4,9,22,56,... (wrong); with 1-2x^2-x^4 it gives 1,2,4,9,20,46,... (right).')


# ============================================================== 1995_04 cover polynomial
def ff(x, i):
    r = 1
    for t in range(i):
        r *= (x - t)
    return r


def gbinom(a, b):
    if b < 0:
        return F(0)
    r = F(1)
    for t in range(b):
        r *= F(a - t, t + 1)
    return r


def path_cycle_covers(n, E):
    cnt = {}
    succ = [[v for v in range(n) if (u, v) in E] for u in range(n)]

    def rec(u, sig, used):
        if u == n:
            seen, cyc = set(), 0
            for s in sig:
                if s in seen:
                    continue
                path, v = [], s
                while v is not None and v not in seen and v not in path:
                    path.append(v)
                    v = sig.get(v)
                if v is not None and v in path:
                    cyc += 1
                seen |= set(path)
            key = (n - len(sig), cyc)
            cnt[key] = cnt.get(key, 0) + 1
            return
        rec(u + 1, sig, used)
        for v in succ[u]:
            if v not in used:
                sig[u] = v
                used.add(v)
                rec(u + 1, sig, used)
                del sig[u]
                used.discard(v)
    rec(0, {}, set())
    return cnt


def cover_poly(n, E, x, y):
    return sum(c * ff(x, i) * y ** j for (i, j), c in path_cycle_covers(n, E).items())


def theorem3_rhs(n, E, x, y):
    tot = F(0)
    for pi_ in permutations(range(n)):
        drop = {(u, pi_[u]) for u in range(n) if (u, pi_[u]) in E}
        d = len(drop)
        seen, cycs = set(), []
        for u in range(n):
            if u in seen:
                continue
            c, v = [], u
            while v not in seen:
                seen.add(v)
                c.append(v)
                v = pi_[v]
            if all((w, pi_[w]) in drop for w in c):
                cycs.append(len(c))
        for r in range(len(cycs) + 1):
            for sub in combinations(cycs, r):
                cc, s = sum(sub), len(sub)
                tot += gbinom(x + d - cc, n - cc) * (y - 1) ** s
    return tot


def rook_numbers(n, cells):
    dp = {0: 1}
    rows = [[c for (r, c) in cells if r == i] for i in range(n)]
    for i in range(n):
        nd = dict(dp)
        for m, v in dp.items():
            for c in rows[i]:
                if not m >> c & 1:
                    nd[m | 1 << c] = nd.get(m | 1 << c, 0) + v
        dp = nd
    out = [0] * (n + 1)
    for m, v in dp.items():
        out[bin(m).count('1')] += v
    return tuple(out)


def independent_partition_vector(n, Ed):
    """(a_n, a_{n-1}, ..., a_0): a_k = partitions of [n] into k independent sets,
    so chi(G;x) = sum_k a_k x^(k falling); compared with (r_0, r_1, ..., r_n) of a board."""
    adj = set(Ed) | {(b, a) for a, b in Ed}
    a = [0] * (n + 1)

    def rec(i, blocks):
        if i == n:
            a[len(blocks)] += 1
            return
        for B in blocks:
            if all((i, v) not in adj for v in B):
                B.append(i)
                rec(i + 1, blocks)
                B.pop()
        blocks.append([i])
        rec(i + 1, blocks)
        blocks.pop()
    rec(0, [])
    return tuple(a[n - k] for k in range(n + 1))


def board_search(n, target, iters, seed):
    rnd = random.Random(seed)
    allcells = [(i, j) for i in range(n) for j in range(n)]
    cells = set(rnd.sample(allcells, target[1]))
    score = lambda c: sum(abs(a - b) for a, b in zip(rook_numbers(n, list(c)), target))
    s = score(cells)
    for _ in range(iters):
        if s == 0:
            return True
        a = rnd.choice(sorted(cells))
        b = rnd.choice([c for c in allcells if c not in cells])
        new = (cells - {a}) | {b}
        t = score(new)
        if t <= s or rnd.random() < 0.02:
            cells, s = new, t
    return s == 0


def check_95_04():
    section('check_95_04  Cover polynomial (Chung-Graham)')
    # (a) Theorem 3 and the Chow-Gessel reciprocity on random digraphs with loops
    rnd = random.Random(4)
    for trial in range(50):
        n = rnd.randint(1, 4)
        E = {(u, v) for u in range(n) for v in range(n) if rnd.random() < 0.45}
        Ec = {(u, v) for u in range(n) for v in range(n)} - E
        for x in range(-3, 4):
            for y in range(-2, 3):
                assert cover_poly(n, E, x, y) == theorem3_rhs(n, E, x, y)
                assert cover_poly(n, Ec, x, y) == (-1) ** n * cover_poly(n, E, -x - y, y)
    print('(a) Theorem 3 (expansion in binom(x+k, n-c)(y-1)^s) and the reciprocity'
          ' C(Dbar;x,y) = (-1)^n C(D;-x-y,y): 50 random digraphs on <= 4 vertices, grid of (x,y).')

    # (b) Theorem 2 (G-descents) on all labelled graphs with <= 4 vertices and 1/7 of those on 5
    def chrom(n, Ed, x):
        return sum(1 for col in product(range(x), repeat=n) if all(col[a] != col[b] for a, b in Ed))

    def thm2(n, Ed, x):
        adj = lambda a, b: (a, b) in Ed or (b, a) in Ed
        bcount = {}
        for p in permutations(range(n)):
            rho = [1] * n
            for i in range(n):
                rho[i] = 1 + max([rho[j] for j in range(i) if adj(p[j], p[i])], default=0)
            des = sum(1 for i in range(n - 1) if rho[i] > rho[i + 1] or (rho[i] == rho[i + 1] and p[i] > p[i + 1]))
            bcount[des] = bcount.get(des, 0) + 1
        return sum(v * comb(x + k, n) for k, v in bcount.items())
    tested = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            if n == 5 and mask % 7:
                continue
            Ed = [pairs[t] for t in range(len(pairs)) if mask >> t & 1]
            tested += 1
            for x in range(n + 1):
                assert chrom(n, Ed, x) == thm2(n, Ed, x)
    print('(b) Theorem 2 (chi = sum over G-descents of binom(x+k,n)): %d labelled graphs, x = 0..n.' % tested)

    # (c) open problem (b): which chromatic polynomials are not C(D;x,1)?
    for n in range(1, 5):
        allcells = [(i, j) for i in range(n) for j in range(n)]
        R = {rook_numbers(n, [allcells[t] for t in range(n * n) if mask >> t & 1]) for mask in range(1 << (n * n))}
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            Ed = [pairs[t] for t in range(len(pairs)) if mask >> t & 1]
            assert independent_partition_vector(n, Ed) in R
    print('(c) n <= 4: every chromatic polynomial is C(D;x,1) for some digraph D (all boards).')
    for n in (5, 6):
        pairs = list(combinations(range(n), 2))
        classes = {}
        for mask in range(1 << len(pairs)):
            Ed = [pairs[t] for t in range(len(pairs)) if mask >> t & 1]
            classes.setdefault(independent_partition_vector(n, Ed), Ed)
        missing = [v for v in classes if not any(board_search(n, v, 15000, s) for s in range(4))]
        if n == 5:
            assert missing == []
            print('    n = 5: all %d chromatic polynomials realised (witness boards found).' % len(classes))
        else:
            assert len(classes) == 73
            assert sorted(missing) == sorted([(1, 9, 20, 10, 1, 0, 0), (1, 7, 11, 2, 0, 0, 0), (1, 6, 8, 1, 0, 0, 0)])
            for t in missing:
                nu = max(i for i in range(n + 1) if t[i] > 0)      # matching number; Konig: nu lines cover
                for a in range(nu + 1):
                    region = [(i, j) for i in range(n) for j in range(n) if i < a or j < nu - a]
                    for cells in combinations(region, t[1]):
                        assert rook_numbers(n, cells) != t
            print('    n = 6: 70 of 73 chromatic polynomials realised; exhaustive (Konig-reduced) search proves'
                  ' that C6 [(1,9,20,10,1,0,0)] and two 6-vertex graphs with 8 and 9 edges are not:')
            for t in sorted(missing):
                print('       ', t, classes[t])


# ============================================================== 1995_05 Steiner ratio, Minkowski
def check_95_05():
    section('check_95_05  Steiner ratio >= 2/3 in normed planes (Gao-Du-Graham)')
    l1 = lambda p, q: abs(p[0] - q[0]) + abs(p[1] - q[1])
    pts = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    mst = 6            # all pairwise L1 distances are 2
    assert all(l1(p, q) == 2 for p, q in combinations(pts, 2))
    steiner = sum(l1(p, (0, 0)) for p in pts)
    assert F(steiner, mst) == F(2, 3)
    print('(a) L1 diamond: Steiner star 4 against spanning tree 6, ratio 2/3 (Hwang; Lemma 9).')
    # (b) rho_3 >= 3/4 in every norm: L_S >= (d12+d13+d23)/2, L_M <= (2/3)(d12+d13+d23)
    rnd = random.Random(5)
    for _ in range(2000):
        # random norm: polygonal unit ball = max of |<u_i, x>| over a few directions (a symmetric polygon)
        dirs = [(cos(t), sin(t)) for t in [rnd.uniform(0, pi) for _ in range(rnd.randint(2, 5))]]
        nrm = lambda v: max(abs(v[0] * a + v[1] * b) for a, b in dirs)
        P3 = [(rnd.uniform(-1, 1), rnd.uniform(-1, 1)) for _ in range(3)]
        d = [nrm((P3[i][0] - P3[j][0], P3[i][1] - P3[j][1])) for i, j in ((0, 1), (0, 2), (1, 2))]
        best = min(sum(nrm((p[0] - s[0], p[1] - s[1])) for p in P3)
                   for s in [(rnd.uniform(-1, 1), rnd.uniform(-1, 1)) for _ in range(200)] + P3)
        assert best >= sum(d) / 2 - 1e-9 and sum(d) - max(d) <= 2 * sum(d) / 3 + 1e-12
    print('(b) [reader\'s sketch] rho_3(D) >= 3/4 for every norm (triangle inequality), sampled on 2000 random'
          ' polygonal norms.')


# ============================================================== 1996_01 survey
def check_96_01():
    section('check_96_01  Ramsey theory in the work of Erdos (Graham-Nesetril)')
    # Erdos greedy Sidon: k + 3*C(k,3) kills; f_S(n) >> n^(1/3)
    seq = [1]
    x = 1
    while len(seq) < 60:
        x += 1
        sums = {a + b for a in seq for b in seq}
        if all(x + a not in sums for a in seq) and 2 * x not in sums:
            seq.append(x)
    assert seq[59] <= 60 ** 3
    print('(a) greedy Sidon sequence: a_60 = %d <= 60^3 (Erdos: f_S(n) > n^(1/3)).' % seq[59])
    # Goodman via Ramsey: R(3,3) = 6 so 1988 bound 1/R^3 = 1/216 for r = 2
    print('(b) for comparison with 1996_04: the 1988 lower bound c\'_2 >= 1/R^3 = 1/216 (R(3,3)=6).')


# ============================================================== 1996_02 primitive partition identities
def multisets(n, maxsize):
    out = []

    def rec(i, cur, size):
        if i == n:
            if size > 0:
                out.append(tuple(cur))
            return
        for c in range(0, maxsize - size + 1):
            cur.append(c)
            rec(i + 1, cur, size + c)
            cur.pop()
    rec(0, [], 0)
    return out


def sub_values(u, phi):
    vals = set()
    for sub in product(*[range(c + 1) for c in u]):
        vals.add(phi(sub))
    return vals


def primitive_identities(n, maxsize, phi):
    """unordered pairs {u,v} of multisets over 1..n (count vectors) with phi(u)=phi(v), disjoint supports, primitive"""
    groups = {}
    for u in multisets(n, maxsize):
        groups.setdefault(phi(u), []).append(u)
    res = []
    zero = phi((0,) * n)
    for key, lst in groups.items():
        for a in range(len(lst)):
            for b in range(a + 1, len(lst)):
                u, v = lst[a], lst[b]
                if any(u[i] and v[i] for i in range(n)):
                    continue
                if sub_values(u, phi) & sub_values(v, phi) == {zero, key}:
                    res.append((u, v))
    return res


def check_96_02():
    section('check_96_02  Primitive partition identities (Diaconis-Graham-Sturmfels)')
    deg = lambda u, v: sum(u) + sum(v)
    for n in range(2, 7):
        phi = lambda w, n=n: sum((i + 1) * c for i, c in enumerate(w))
        ids = primitive_identities(n, 2 * n - 2, phi)
        md = max(deg(u, v) for u, v in ids)
        top = [(u, v) for u, v in ids if deg(u, v) == md]
        assert md == 2 * n - 1 and len(top) == 1
        for u, v in ids:          # Corollary 1: k + l <= max a + max b
            ma = max(i + 1 for i in range(n) if u[i])
            mb = max(i + 1 for i in range(n) if v[i])
            assert deg(u, v) <= ma + mb
        print('    n = %d: %d primitive scalar identities, max degree %d (unique), Corollary 1 holds.'
              % (n, len(ids), md))
    print('(a) Theorem 2 and Corollary 1 confirmed for n <= 6.')
    table3 = {3: [1], 4: [3, 2], 5: [7, 7, 2], 6: [13, 22, 12, 4], 7: [22, 54, 36, 13, 2],
              8: [34, 118, 110, 54, 18, 6]}
    for n in range(3, 9):
        phi = lambda w: (sum(w), sum((i + 1) * c for i, c in enumerate(w)))
        ids = primitive_identities(n, n - 1, phi)
        dist = {}
        for u, v in ids:
            dist[deg(u, v)] = dist.get(deg(u, v), 0) + 1
        row = [dist.get(d, 0) for d in range(4, 2 * n - 1, 2)]
        assert row == table3[n], (n, row)
        phi_ = lambda m: sum(1 for l in range(1, m + 1) if gcd(l, m) == 1)
        assert dist[2 * n - 2] == phi_(n - 1)
        if n >= 5:
            assert dist[2 * n - 4] == n + 2 * phi_(n - 1) + 2 * phi_(n - 2) - 6
    print('(b) Table 3 rows n = 3..8 reproduced; phi(n-1) identities of degree 2n-2 and'
          ' n+2phi(n-1)+2phi(n-2)-6 of degree 2n-4 (Theorem 3).')
    phi = lambda w: (sum(w), sum((i + 1) * c for i, c in enumerate(w)), sum((i + 1) ** 2 * c for i, c in enumerate(w)))
    ids = primitive_identities(5, 11, phi)
    assert len(ids) == 7 and max(sum(u) for u, v in ids) == 9
    print('(c) multigrades n = 5, d = 2 (parts 1..5, up to 11 per side): exactly 7 primitive, largest has 9 terms'
          ' per side (Table 4).')
    # (d) Fact before Theorem 5: greedy f(k) <= k^3 with all slopes distinct
    fvals = [0, 1]
    for k in range(2, 40):
        slopes = {F(fvals[b] - fvals[a], b - a) for a, b in combinations(range(k), 2)}
        v = 0
        while any(F(v - fvals[i], k - i) in slopes for i in range(k)) or \
                len({F(v - fvals[i], k - i) for i in range(k)}) < k:
            v += 1
        assert v <= k ** 3
        fvals.append(v)
    print('(d) greedy slope-distinct f: f(0..39) max %d, f(k) <= k^3 holds with room (max/39^2 = %.2f;'
          ' the 1992_02 parabola mod p gives O(k^2) by construction).' % (max(fvals), max(fvals) / 39 ** 2))
    # (e) Remark after Theorem 5: a_i = p^(M)/p_i
    primes = [2, 3, 5, 7]
    PM = 2 * 3 * 5 * 7
    A = [PM // p for p in primes]
    # identity p_i copies of a_i = p_j copies of a_j  (both = PM)
    assert all(p * a == PM for p, a in zip(primes, A))
    print('(e) Remark: a_i = 210/p_i gives p_i a_i = 210; degrees p_i + p_j stay small while D(A) = 105.')


# ============================================================== 1996_03 Erdos-Nathanson remark
def check_96_03():
    section('check_96_03  Remark on Erdos-Nathanson (Graham)')
    # probability that a random perfect matching of [2N] splits a fixed N-set
    for N in range(1, 5):
        pts = list(range(2 * N))
        X = set(range(N))

        def matchings(rem):
            if not rem:
                yield []
                return
            a = rem[0]
            for b in rem[1:]:
                rest = [c for c in rem if c not in (a, b)]
                for m in matchings(rest):
                    yield [(a, b)] + m
        ms = list(matchings(pts))
        split = sum(1 for m in ms if all((a in X) != (b in X) for a, b in m))
        assert F(split, len(ms)) == F(2 ** N, comb(2 * N, N))
    print('(a) P(random perfect matching of [2N] splits a fixed N-set) = 2^N / C(2N,N), N <= 4.')
    # (b) minimal t with C(2N,N)(1 - 2^N/C(2N,N))^t < 1 ; |S'(n)| = N, n ~ t
    rows = []
    for N in (10, 20, 40, 80):
        lC = log(comb(2 * N, N))
        logp = N * log(2) - lC                  # p = 2^N / C(2N,N); t ~ (ln C)/p
        logt = log(lC) - logp
        rows.append((N, N / logt))
    assert abs(rows[-1][1] - 1 / log(2)) < 0.15 and rows[-1][1] < 1 / log(2)
    print('(b) N / log t ->', ', '.join('%.3f' % r[1] for r in rows), '-> 1/log 2 = %.3f;'
          ' Erdos-Nathanson need c > 1/log(4/3) = %.3f.' % (1 / log(2), 1 / log(4 / 3)))


# ============================================================== 1996_04 Schur triples
def check_96_04():
    section('check_96_04  Schur properties of random subsets (Graham-Rodl-Rucinski)')
    # (a) Goodman transfer constant: solve 12 g^2 - 8 g^3 = 1, alpha = g^2/4
    g = newton(lambda x: 12 * x * x - 8 * x ** 3 - 1, lambda x: 24 * x - 24 * x * x, 0.3)
    alpha = g * g / 4
    assert abs(alpha - 0.026626) < 1e-6 and alpha > 1 / 38
    print('(a) Goodman transfer: gamma = %.6f, alpha = gamma^2/4 = %.6f > 1/38 (p.390).' % (g, alpha))
    # (b) Zeilberger colouring red iff 4n/11 <= x < 10n/11
    n = 2200
    red = [False] + [4 * n <= 11 * x < 10 * n for x in range(1, n + 1)]
    M = T = 0
    for x in range(1, n + 1):
        for y in range(x + 1, n + 1 - x):
            T += 1
            if red[x] == red[y] == red[x + y]:
                M += 1
    assert abs(M / n ** 2 - 1 / 22) < 0.001 and abs(T / n ** 2 - 0.25) < 0.001
    print('(b) Zeilberger colouring at n = %d: %d mono Schur triples = %.5f n^2 (1/22 = %.5f); T = %.4f n^2.'
          % (n, M, M / n ** 2, 1 / 22, T / n ** 2))
    # (c) exact minima for small n (x < y, x + y = z)
    def minmono(n):
        best = None
        trip = [(x, y, x + y) for x in range(1, n + 1) for y in range(x + 1, n + 1) if x + y <= n]
        for mask in range(1 << (n - 1)):          # colour of 1 fixed by symmetry
            col = [0, 0] + [(mask >> (i - 2)) & 1 for i in range(2, n + 1)]
            m = sum(1 for a, b, c in trip if col[a] == col[b] == col[c])
            if best is None or m < best:
                best = m
        return best
    mins = [minmono(n) for n in range(4, 15)]
    assert mins[:5] == [0, 0, 0, 0, 0] and mins[5:] == [1, 2, 2, 3, 4, 5]
    print('(c) min mono Schur triples (x<y) for n = 4..14:', mins, '(agrees with batch 21).')
    # (d) deterministic step (2): A <= P for random colourings
    for _ in range(200):
        n = 60
        col = [random.randint(0, 1) for _ in range(n + 1)]
        A = sum(1 for x in range(1, n + 1) for y in range(x + 1, n + 1 - x)
                if len({col[x], col[y], col[x + y]}) == 2)
        Pp = sum(col[1:]) * (n - sum(col[1:]))
        assert A <= Pp
    print('(d) A <= P (achromatic triples <= |B||R|) on 200 random colourings of [60].')


# ============================================================== 1996_05 integer powers
def largest_missing(bases, s, bound):
    terms = sorted(a ** k for a in bases for k in range(s, 60) if a ** k <= bound)
    reach = 1
    mask = (1 << (bound + 1)) - 1
    for t in terms:
        reach |= (reach << t) & mask
    miss = [m for m in range(bound + 1) if not reach >> m & 1]
    return miss[-1] if miss else -1, terms


def check_96_05():
    section('check_96_05  Complete sequences of sets of integer powers (Burr-Erdos-Graham-Li)')
    for bases, printed, true in [((3, 4, 7), 581, 581), ((3, 5, 7, 13), 111, 112),
                                 ((3, 6, 7, 13, 21), 16, 17), ((3, 4, 5), 78, 79)]:
        lm, terms = largest_missing(bases, 1, 200000)
        assert lm == true, (bases, lm)
        # is the printed value itself a sum of distinct powers?
        rep = any(sum(c) == printed for r in range(1, len(terms) + 1)
                  for c in combinations([t for t in terms if t <= printed], r))
        assert rep == (printed != true)
        print('    %-18s printed %3d, computed largest missing %3d%s   sum 1/(a-1) = %s'
              % (bases, printed, lm, '' if printed == true else '  (printed value IS representable)',
                 sum(F(1, a - 1) for a in bases)))
    print('(a) 581 confirmed; the other three printed values are each one too small: the largest'
          ' non-representable integers are 112, 17 and 79 (e.g. 16 = 3 + 6 + 7, 78 = 64 + 9 + 5, 111 = 81 + 27 + 3).')
    # (b) Claim 2: Thue-Morse split of {0..2^s-1}
    for s in range(1, 9):
        C, D = [], []
        for x in range(2 ** s):
            (C if bin(x).count('1') % 2 == 0 else D).append(x)
        for j in range(s):
            assert sum(c ** j for c in C) == sum(d ** j for d in D)
        assert abs(sum(c ** s for c in C) - sum(d ** s for d in D)) == factorial(s) * 2 ** (s * (s - 1) // 2)
    print('(b) Claim 2: C(s), D(s) are the Thue-Morse (even/odd binary digit sum) halves of {0..2^s-1};'
          ' equal power sums j < s, and |difference at j = s| = s! 2^(s(s-1)/2), s <= 8.')
    # (c) {3,4}: sum 1/(a-1) = 5/6 < 1 but sum 1/log a > 1/log 2: the paper's density question
    bound = 10 ** 8
    terms = sorted(a ** k for a in (3, 4) for k in range(1, 40) if a ** k <= bound)
    reach = 1
    mask = (1 << (bound + 1)) - 1
    for t in terms:
        reach |= (reach << t) & mask
    wins = []
    for e in range(4, 9):
        X = 10 ** e
        lo = X // 2
        w = (reach >> lo) & ((1 << (X - lo + 1)) - 1)
        wins.append(bin(w).count('1') / (X - lo + 1))
    assert all(0.7 < d < 0.9 for d in wins) and wins == sorted(wins)
    print('(c) {3,4} (sum 1/log a = %.3f > 1/log 2 = %.3f): share of [X/2, X] that are sums of distinct powers,'
          ' X = 10^4..10^8:' % (1 / log(3) + 1 / log(4), 1 / log(2)), ', '.join('%.3f' % d for d in wins),
          '- rising; positive lower density looks likely, upper density < 1 by Pomerance\'s remark.')


    # (d) [reader's sketch] the 1964_04 sweep makes the case sum 1/(a-1) > 1 a finite computation.
    #     Sorted terms t: sum of terms < t >= t*sum 1/(b-1) - sum b^s/(b-1)  (b^(j+1) >= t for each base b).
    #     If [a, a+L) is covered by the first k terms and every later t <= L + (later terms below t),
    #     everything >= a is covered; for t >= T0 = (S_k + C - L)/delta this is automatic.
    def certificate(A, s, Texp):
        T = 10 ** Texp
        terms = sorted(a ** k for a in A for k in range(s, 4 * Texp) if a ** k <= T)
        small = [t for t in terms if t <= 200000]
        r = 1
        for t in small:
            r |= (r << t)
        Sk = sum(small)
        miss = [i for i in range(Sk + 1) if not r >> i & 1]
        lm = max(m for m in miss if m < Sk // 2)
        a = b = lm + 1
        while r >> (b + 1) & 1:
            b += 1
        L = b - a + 1
        fail = None
        for t in terms[len(small):]:
            if t <= L:
                L += t
            else:
                fail = t
                break
        delta = sum(F(1, x - 1) for x in A) - 1
        C = sum(F(x ** s, x - 1) for x in A)
        T0 = (Sk + C - (b - a + 1)) / delta if delta > 0 else None
        return lm, fail, T0, T
    for A, s_, want in [((3, 4, 5), 1, 79), ((2, 3, 5), 2, 30), ((3, 4, 5), 2, 77613)]:
        lm, fail, T0, T = certificate(A, s_, 40)
        assert lm == want and fail is None and T0 is not None and T0 <= T
        print('(d) Pow(%s; %d): every integer > %d is a sum of distinct powers - complete proof by sweep'
              ' (exact check to 10^40, automatic beyond T0 = %d).' % (A, s_, lm, T0))
    lm, fail, T0, T = certificate((4, 5, 6, 7), 1, 450)
    assert lm == 44 and fail is not None and 411 < log(fail, 10) < 414
    print('    {4,5,6,7} (sum 1/(a-1) = 0.95 < 1, so NOT complete by Pomerance): the sweep covers every integer'
          ' from 45 up to the term 10^%.1f, where it first fails.' % log(fail, 10))
    lm, fail, T0, T = certificate((3, 4, 7), 1, 400)
    assert lm == 581 and fail is None and T0 is None
    print('    {3,4,7} (sum = 1): sweep never fails up to 10^400, but delta = 0 gives no T0 - this is where'
          ' Mignotte-Waldschmidt is needed.')


# ============================================================== 1996_06 Markov chains
def jacobi_eigenvalues(A, sweeps=60):
    n = len(A)
    A = [row[:] for row in A]
    for _ in range(sweeps):
        off = sum(A[i][j] ** 2 for i in range(n) for j in range(n) if i != j)
        if off < 1e-22:
            break
        for p_ in range(n):
            for q_ in range(p_ + 1, n):
                if abs(A[p_][q_]) < 1e-15:
                    continue
                th = 0.5 * atan(2 * A[p_][q_] / (A[q_][q_] - A[p_][p_])) if A[q_][q_] != A[p_][p_] else pi / 4
                c, s = cos(th), sin(th)
                for k in range(n):
                    akp, akq = A[k][p_], A[k][q_]
                    A[k][p_], A[k][q_] = c * akp - s * akq, s * akp + c * akq
                for k in range(n):
                    apk, aqk = A[p_][k], A[q_][k]
                    A[p_][k], A[q_][k] = c * apk - s * aqk, s * apk + c * aqk
    return sorted(A[i][i] for i in range(n))


def check_96_06():
    section('check_96_06  On sampling with Markov chains (Chung-Graham-Yau)')
    # (a) Appendix: Q = sum over basic moves of (d/dg)^2 for m x n tables
    for m, n in [(2, 2), (2, 3), (3, 3), (3, 4)]:
        idx = {(i, j): i * n + j for i in range(m) for j in range(n)}
        N = m * n
        Q = [[0] * N for _ in range(N)]
        for (i, i2) in combinations(range(m), 2):
            for (j, j2) in combinations(range(n), 2):
                g = {idx[(i, j)]: 1, idx[(i2, j2)]: 1, idx[(i2, j)]: -1, idx[(i, j2)]: -1}
                for a, va in g.items():
                    for b, vb in g.items():
                        Q[a][b] += va * vb
        assert Q[0][0] == (m - 1) * (n - 1) and Q[0][idx[(1, 0)]] == -(n - 1) and Q[0][idx[(0, 1)]] == -(m - 1)
        assert Q[0][idx[(1, 1)]] == 1
        ev = jacobi_eigenvalues([[float(x) for x in r] for r in Q])
        nz = [e for e in ev if e > 1e-6]
        assert len(nz) == (m - 1) * (n - 1) and all(abs(e - m * n) < 1e-6 for e in nz)
        assert F(2 * m * n * (m - 1) * (n - 1), comb(m, 2) * comb(n, 2)) == 8
    print('(a) Appendix matrix Q: diagonal (m-1)(n-1), same-column entries -(n-1), same-row entries -(m-1),'
          ' others 1; eigenvalue mn with multiplicity (m-1)(n-1), else 0; 2mn(m-1)(n-1)/(C(m,2)C(n,2)) = 8.'
          ' (The paper\'s table prints -(m-1) for both line types: right only for m = n.)')

    # (b) Neumann walk on compositions: doubly stochastic, and lambda_S >= 1/(8 k D^2)
    def compositions(n, T):
        if n == 1:
            yield (T,)
            return
        for a in range(T + 1):
            for rest in compositions(n - 1, T - a):
                yield (a,) + rest
    for n, T in [(2, 6), (3, 4), (3, 6), (4, 4)]:
        S = list(compositions(n, T))
        pos = {s: i for i, s in enumerate(S)}
        K = [(i, j) for i in range(n) for j in range(n) if i != j]
        d = len(K)
        Pm = [[F(0)] * len(S) for _ in S]
        for s in S:
            for (i, j) in K:
                v = list(s)
                v[i] += 1
                v[j] -= 1
                v = tuple(v)
                if v in pos:
                    Pm[pos[s]][pos[v]] += F(1, d)
                else:
                    nb = []
                    for (a, b) in K:
                        w = list(v)
                        w[a] += 1
                        w[b] -= 1
                        if tuple(w) in pos:
                            nb.append(tuple(w))
                    for w in nb:
                        Pm[pos[s]][pos[w]] += F(1, d * len(nb))
        assert all(sum(row) == 1 for row in Pm)
        assert all(sum(Pm[i][j] for i in range(len(S))) == 1 for j in range(len(S)))
        assert all(Pm[i][j] == Pm[j][i] for i in range(len(S)) for j in range(len(S)))
        ev = jacobi_eigenvalues([[float(x) for x in r] for r in Pm])
        lam = 1 - ev[-2]
        D = T     # graph diameter of compositions with parts >= 0 under unit transfers
        assert lam >= 1 / (8 * d * D * D)
        print('    n=%d T=%d: |S|=%d, Neumann P symmetric, lambda_S = %.4f >= 1/(8kD^2) = %.5f'
              % (n, T, len(S), lam, 1 / (8 * d * D * D)))
    print('(b) Neumann walk on compositions is symmetric (uniform stationary law); the [CY2] bound holds.')
    # (c) Frobenius fact used in Section 8: every w > 2 a1 a2 is a nonneg combination (true from a1a2-a1-a2+1)
    for a1 in range(2, 15):
        for a2 in range(2, 15):
            if gcd(a1, a2) != 1:
                continue
            rep = [False] * (3 * a1 * a2 + 1)
            for x in range(0, len(rep), a1):
                for y in range(x, len(rep), a2):
                    rep[y] = True
            assert all(rep[w] for w in range(a1 * a2 - a1 - a2 + 1, len(rep)))
            assert not rep[a1 * a2 - a1 - a2]
    print('(c) Sylvester: every w > a1a2 - a1 - a2 is representable (the paper uses the weaker w > 2a1a2).')


# ============================================================== 1996_07 disks in a square
def check_96_07():
    section('check_96_07  Repeated patterns of dense packings of disks in a square (Graham-Lubachevsky)')
    r = sqrt(2 + sqrt(3))
    assert abs(0.5 * r - cos(pi / 12)) < 1e-12
    m_k2m1 = lambda k: 1 / (k - 3 + r)
    m_k2m2 = lambda k: 1 / (k - 5 + 2 * r)
    assert abs(m_k2m1(5) - 0.25433309503025) < 1e-12 and abs(m_k2m1(7) - 0.168581424) < 1e-9
    assert abs(m_k2m2(5) - 0.25881904510252) < 1e-12 and abs(m_k2m2(6) - 0.20560464675957) < 1e-12
    assert abs(m_k2m2(7) - 0.1705406887) < 1e-9
    assert m_k2m1(7) < 0.16938210954876 and m_k2m2(7) < 0.17126830721141 and 1 / 6 < 0.16738607686833
    print('(a) k^2-1: m = 1/(k-3+sqrt(2+sqrt3)) gives 24 disks %.14f, k=7 %.9f < 48-disk challenger;'
          ' k^2-2: 23 disks %.14f, 34 disks %.14f, k=7 %.10f < 47-disk challenger; 1/6 < 49-disk challenger.'
          % (m_k2m1(5), m_k2m1(7), m_k2m2(5), m_k2m2(6), m_k2m2(7)))

    def m_kk1(k):
        c = (k * k - k + sqrt(2 * k)) / (k * k + 1)
        s = sqrt(1 - c * c)
        assert abs(k * c - (k - 1 + s)) < 1e-12
        return 1 / (k * c), c

    def m_alt(k, sign=-1):
        f = lambda b: k * cos(b) + cos(b + pi / 3) - (k - 1) * sin(b + pi / 3) - sin(b)
        lo, hi = 0.0, pi / 3
        for _ in range(200):
            mid = (lo + hi) / 2
            if f(lo) * f(mid) <= 0:
                hi = mid
            else:
                lo = mid
        b = (lo + hi) / 2
        assert abs((k + 0.5) * cos(b) - sqrt(3) / 2 * sin(b) - (k * cos(b) + cos(b + pi / 3))) < 1e-12
        return 1 / ((k + 0.5) * cos(b) + sign * sqrt(3) / 2 * sin(b))
    assert abs(m_kk1(5)[0] - 0.22450296453109) < 1e-12
    assert abs(m_kk1(8)[0] - 13 / 96) < 1e-15 and abs(13 / 96 - 0.13541666666667) < 1e-13
    assert abs(m_alt(8) - 0.13549029317569) < 1e-11 and abs(m_alt(8, +1) - 0.13549029317569) > 0.01
    assert m_alt(8, +1) < m_kk1(8)[0]       # with the printed '+', the claim m_bar > m at n = 72 would fail
    assert abs(m_kk1(7)[0] - 0.15615650046215) < 1e-12
    exists = [k for k in range(2, 12) if m_kk1(k)[1] >= sqrt(3) / 2]
    assert exists[0] == 4
    better = [k for k in range(4, 12) if m_alt(k) > m_kk1(k)[0]]
    assert better == list(range(8, 12))
    print('(b) k(k+1): 30 disks m = %.14f; k=8 gives exactly 13/96 (cos alpha = 12/13), the alternative pattern'
          ' %.14f (only with -(sqrt3/2) sin beta; the printed + gives 0.1235); pattern exists from k = 4;'
          ' alternative wins exactly for k >= 8 (k <= 11 checked); 56 disks = k(k+1) pattern, k = 7.'
          % (m_kk1(5)[0], m_alt(8)))

    def m_k2h(k):
        a = atan(k / (2 * (k - 1)))
        return 1 / (k * cos(a)), sin(a)
    for k, want in [(2, 0.70710678118655), (3, 0.41666666666667), (4, 0.30046260628867),
                    (5, 0.23584952830142), (7, 0.16538623796964)]:
        assert abs(m_k2h(k)[0] - want) < 1e-12
    ok = [k for k in range(2, 12) if m_k2h(k)[1] >= 0.5]
    assert ok == [2, 3, 4, 5, 6, 7]
    assert abs(m_k2h(4)[0] - 0.30046260628867) < 1e-12 and 0.42127954398390 > m_k2h(3)[0]
    print('(c) k^2+floor(k/2): tan alpha = k/(2(k-1)); 5, 10(inferior), 18, 27, 52 disks reproduced to 1e-12;'
          ' exists iff k <= 7 (n <= 52); for n = 10 the known optimum 0.42128 beats the pattern 5/12.')
    # (d) Oler's inequality (R-oler-packing-inequality): n <= (2/sqrt3)/m^2 + 2/m + 1 for centres in a unit square
    table = {21: 0.27181225535931, 22: 0.26795840155072, 23: 0.25881904510252, 24: 0.25433309503025,
             25: 0.25, 26: 0.23873475724122, 27: 0.23584952830142, 28: 0.23053549364267,
             29: 0.22688290074421, 30: 0.22450296453109, 31: 0.21754729161912, 32: 0.21308235294443,
             33: 0.21132838414326, 34: 0.20560464675957, 44: 0.17863924567120, 45: 0.17571631417559,
             46: 0.17445936087241, 47: 0.17126830721141, 48: 0.16938210954876, 49: 0.16738607686833,
             50: 0.16645462588286, 51: 0.16561837431260, 52: 0.16538623796964, 54: 0.15913951630719,
             55: 0.15755574752972, 56: 0.15615650046215, 60: 0.14950565404867, 61: 0.14854412669518}
    slack = {}
    for nn, m in table.items():
        bound = 2 / sqrt(3) / m ** 2 + 2 / m + 1
        assert nn <= bound
        slack[nn] = bound - nn
        if nn > 21:
            prev = max(k for k in table if k < nn)
            assert table[nn] <= table[prev] + 1e-15
    print('(d) every printed m satisfies Oler (n <= 2/(sqrt3 m^2) + 2/m + 1); m decreases in n;'
          ' smallest slack %.2f at n = %d.' % (min(slack.values()), min(slack, key=slack.get)))


if __name__ == '__main__':
    blocks = [(name, fn) for name, fn in sorted(globals().items())
              if name.startswith('check_9') and callable(fn)]
    for name, fn in blocks:
        if ONLY and not any(a in name for a in ONLY):
            continue
        fn()
    print('\nall requested checks passed')
