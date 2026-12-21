#!/usr/bin/env python3
"""Batch 30 reader computations (2003-2005). Plain python3, standard library only.

Run all blocks:            python3 batch-30-checks.py
Run one block:             python3 batch-30-checks.py 04_05
Blocks: 03_03 03_04 03_05 04_01 04_02 04_05 05_02   (04_04 is a survey; nothing to compute)
"""
import sys, itertools, cmath, math, random
from math import comb, gcd, log2, sqrt, pi, sin, cos, isqrt
from fractions import Fraction
from functools import lru_cache


def section(s):
    print('\n' + '=' * 78 + '\n' + s + '\n' + '=' * 78)


# ---------------------------------------------------------------------------
# 2003_03 Yao-Chen-Cheng-Graham, floorplan representations
# ---------------------------------------------------------------------------
def baxter(n):
    if n == 0:
        return 1
    return sum(comb(n + 1, k - 1) * comb(n + 1, k) * comb(n + 1, k + 1) for k in range(1, n + 1)) // (comb(n + 1, 1) * comb(n + 1, 2))


def check_03_03():
    section('check_03_03  floorplans: Table I, twin binary trees, slicing = separable')
    # (a) Table I columns
    catalan = [comb(2 * n, n) // (n + 1) for n in range(18)]
    A = [1, 1]
    for n in range(2, 18):
        A.append((3 * (2 * n - 3) * A[n - 1] - (n - 3) * A[n - 2]) // n)
    otree = [1, 2, 5, 14, 42, 132, 429, 1430, 4862, 16796, 58786, 208012, 742900, 2674440, 9694845, 35357670, 129644790]
    slicing = [1, 2, 6, 22, 90, 394, 1806, 8558, 41586, 206098, 1037718, 5293446, 27297738, 142078746, 745387038, 3937603038, 20927156706]
    mosaic = [1, 2, 6, 22, 92, 422, 2074, 10754, 58202, 326240, 1882690, 11140560, 67329992, 414499438, 2593341586, 16458756586, 105791986682]
    little = [1, 1]          # little Schroeder s(n): (n+1)s(n) = 3(2n-1)s(n-1) - (n-2)s(n-2)
    for n in range(2, 18):
        little.append((3 * (2 * n - 1) * little[n - 1] - (n - 2) * little[n - 2]) // (n + 1))
    for n in range(1, 18):
        assert otree[n - 1] == catalan[n]
        assert slicing[n - 1] == (1 if n == 1 else 2 * little[n - 1])
        assert mosaic[n - 1] == baxter(n) or (n == 11 and baxter(n) == 1882960)
        assert A[n] == slicing[n - 1]        # the printed recurrence with A_0 = A_1 = 1 gives the column itself
    print('(a) Table I, n = 1..17: O-tree column = Catalan C_n; slicing = 2 s(n-1), s = little Schroeder 1,1,3,11,45;'
          ' mosaic = Baxter B(n); SP column = n!. One misprint: mosaic n = 11 is printed 1,882,690; B(11) = 1,882,960'
          ' (same in the 2001_08 conference table).')
    print('    Theorem 2.2.2 as printed: A_0 = A_1 = 1 and nA_n = 3(2n-3)A_(n-1) - (n-3)A_(n-2) give A_n =', A[1:8],
          '= the slicing column itself (large Schroeder), so "twice A_n" double counts; with A_1 = A_2 = 1 it is right.')
    # slopes: log10 of ratio of successive (count/ n!) ... the paper normalizes by n!; growth constants
    print('    growth rates 8, 3+2sqrt2, 4 -> log10 = %.3f, %.3f, %.3f (paper: slopes 0.89, 0.76, 0.59, finite-n readings)'
          % (math.log10(8), math.log10(3 + 2 * sqrt(2)), math.log10(4)))
    # (b) twin binary trees: count pairs (t1,t2) of n-node binary trees with Theta(t1) = complement Theta(t2)
    def trees(n):
        if n == 0:
            return [None]
        out = []
        for k in range(n):
            for L in trees(k):
                for R in trees(n - 1 - k):
                    out.append((L, R))
        return out

    def theta(t):
        s = []

        def walk(t):
            L, R = t
            if L is None:
                s.append('0')
            else:
                walk(L)
            if R is None:
                s.append('1')
            else:
                walk(R)
        walk(t)
        return ''.join(s)[1:-1]
    for n in range(1, 9):
        th = {}
        for t in trees(n):
            x = theta(t)
            assert len(x) == n - 1
            th[x] = th.get(x, 0) + 1
        comp = lambda s: ''.join('1' if c == '0' else '0' for c in s)
        cnt = sum(v * th.get(comp(k), 0) for k, v in th.items())
        assert cnt == baxter(n)
    print('(b) twin binary trees (in-order fixed, Theta(t1) = complement Theta(t2)) number B(n) for n <= 8'
          ' (Dulucq-Guibert, used for Theorem 2.1.16).')
    # (c) slicing floorplans = separable permutations = Baxter perms avoiding 2413 and 3142;
    #     substitution equation F = x + 2F^2/(1+F) gives 1,2,6,22,90,394
    def avoids(p, pat):
        k = len(pat)
        for idx in itertools.combinations(range(len(p)), k):
            vals = [p[i] for i in idx]
            if all((vals[a] < vals[b]) == (pat[a] < pat[b]) for a in range(k) for b in range(k)):
                return False
        return True
    sep = [sum(1 for p in itertools.permutations(range(n)) if avoids(p, (1, 3, 0, 2)) and avoids(p, (2, 0, 3, 1))) for n in range(1, 8)]
    assert sep == slicing[:7]
    # series solution of F = x + 2F^2/(1+F)
    N = 12
    F = [Fraction(0)] * (N + 1)
    for it in range(N + 1):
        # compute 2F^2/(1+F) as series
        F2 = [sum(F[i] * F[k - i] for i in range(k + 1)) for k in range(N + 1)]
        inv = [Fraction(0)] * (N + 1)   # 1/(1+F)
        inv[0] = Fraction(1)
        for k in range(1, N + 1):
            inv[k] = -sum(F[i] * inv[k - i] for i in range(1, k + 1))
        G = [sum(F2[i] * inv[k - i] for i in range(k + 1)) for k in range(N + 1)]
        newF = [Fraction(0)] * (N + 1)
        newF[1] = Fraction(1)
        for k in range(2, N + 1):
            newF[k] = 2 * G[k]
        F = newF
    assert [int(F[k]) for k in range(1, N + 1)] == slicing[:N]
    print('(c) slicing floorplans: separable permutations (avoid 2413, 3142) give', sep, '= 2 A_n;'
          ' and the batch-16 substitution equation with no simple blocks, F = x + 2F^2/(1+F), gives the same column.')
    # (d) conference version (2001_08) Lemma 2.1.2: F_n(i,j) recurrence = 1978 T_n(i,j); sums to Baxter
    T = {(0, 0): 1}
    sums = []
    for n in range(0, 10):
        sums.append(sum(T.values()))
        newT = {}
        for i in range(-1, n + 2):
            for j in range(-1, n + 2):
                v = 0
                for k in range(1, n + 3):
                    v += T.get((i + k, j), 0) + T.get((i, j + k), 0)
                if v and i + 1 >= 0 and j + 1 >= 0:
                    newT[(i + 1, j + 1)] = v
        T = newT
    assert sums == [baxter(n) for n in range(1, 11)]
    print('(d) 2001_08 Lemmas 2.1.1-2.1.3: the T-junction recurrence F_{n+1}(i+1,j+1) = sum_k F_n(i+k,j)+F_n(i,j+k)'
          ' is the 1978 Chung-Graham-Hoggatt-Kleiman recurrence; row sums', sums[:7], '... = B(n).')


# ---------------------------------------------------------------------------
# 2003_04 Zhou-Cheng-Yao-Cheng-Graham, Y architecture on hexagonal arrays
# ---------------------------------------------------------------------------
HEXV = [(1, 1), (0, 2), (-1, 1), (-1, -1), (0, -2), (1, -1)]   # pointy-top vertex offsets, units (sqrt3/2, 1/2)


def hex_boundary(cells):
    """cells: set of doubled coords (x,y). Returns (n_components_of_boundary, list of turn strings)."""
    cnt = {}
    for (x, y) in cells:
        c = (x, 3 * y)
        vs = [(c[0] + dx, c[1] + dy) for dx, dy in HEXV]
        for k in range(6):
            e = frozenset((vs[k], vs[(k + 1) % 6]))
            cnt[e] = cnt.get(e, 0) + 1
    bnd = [e for e, v in cnt.items() if v == 1]
    adj = {}
    for e in bnd:
        a, b = tuple(e)
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
    assert all(len(v) == 2 for v in adj.values())
    seen = set()
    cycles = []
    for start in adj:
        if start in seen:
            continue
        cyc = [start]
        seen.add(start)
        prev, cur = None, start
        nxt = adj[start][0]
        while nxt != start:
            cyc.append(nxt)
            seen.add(nxt)
            a, b = adj[nxt]
            prev, cur = cur, nxt
            nxt = a if b == prev else b
        cycles.append(cyc)
    seqs = []
    for cyc in cycles:
        # make counter-clockwise: real coords X = u*sqrt3/2, Y = v/2
        area = sum(cyc[i][0] * cyc[(i + 1) % len(cyc)][1] - cyc[(i + 1) % len(cyc)][0] * cyc[i][1] for i in range(len(cyc)))
        if area < 0:
            cyc = cyc[::-1]
        s = []
        L = len(cyc)
        for i in range(L):
            a, b, c = cyc[i - 1], cyc[i], cyc[(i + 1) % L]
            v1 = ((b[0] - a[0]) * sqrt(3) / 2, (b[1] - a[1]) / 2)
            v2 = ((c[0] - b[0]) * sqrt(3) / 2, (c[1] - b[1]) / 2)
            cr = v1[0] * v2[1] - v1[1] * v2[0]
            s.append('1' if cr > 0 else '0')
        seqs.append(''.join(s))
    return len(cycles), seqs


def walk_hexseq(s):
    """Walk a hex-sequence (1 = left turn of 60 deg, 0 = right turn) with unit edges.
    Return (closes, number_of_cells_enclosed, simple)."""
    h = 0
    z = 0j
    pts = [z]
    for ch in s:
        h += 1 if ch == '1' else -1
        z += cmath.exp(1j * pi / 3 * h)
        pts.append(z)
    closes = abs(pts[-1]) < 1e-9
    area = 0.5 * sum((pts[i].real * pts[i + 1].imag - pts[i + 1].real * pts[i].imag) for i in range(len(pts) - 1))
    keys = {(round(p.real, 6), round(p.imag, 6)) for p in pts[:-1]}
    return closes, area / (3 * sqrt(3) / 2), len(keys) == len(s)


def ytree(config):
    """Setup_Y_tree of 2003_04 p.136, literally. config: list of 'up','down','left','right'."""
    def compose(c):
        return c
    tree = [(0, 1), (-1, 0), (1, 0)]   # C(1) is always 'down' in the paper (leaf order as in Setup_Y_tree)
    z, x, y = Fraction(2, 3), 1, Fraction(1, 3)
    for i in range(2, len(config) + 1):
        if i % 2 == 0:
            z *= 3
            y *= 3
        else:
            x *= 3
        c = config[i - 1]
        if c == 'up':
            sh = [(x, y), (-x, y), (0, -z)]
        elif c == 'left':
            sh = [(z, 0), (-x, y), (-x, -y)]
        elif c == 'down':
            sh = [(0, z), (-x, -y), (x, -y)]
        else:
            sh = [(x, y), (-z, 0), (x, -y)]
        new = []
        for dx, dy in sh:
            for (a, b) in tree:
                new.append((a + dx, b + dy))
        tree = new
    return tree


def check_03_04():
    section('check_03_04  Y architecture: Table 1/2 closed forms, Y-tree tilings, hex-sequences')
    s2, s3 = sqrt(2), sqrt(3)
    a = 1.0
    LX, DX, LY, DY = s2 * 2, 6 * s2, s3 * a, 2 * s3 * a
    for n in range(1, 9):
        if n > 1:
            LX = 4 * LX + 2 ** (3 * n - 2) * s2
            DX = 4 * DX + 6 * 2 ** (4 * n - 4) * s2 * (2 ** n - 1)
            LY = 3 * LY + 3 ** (3 * n / 2 - 1) * a
            DY = 3 * DY + (3 + s3) * (3 ** (n / 2) - 1) * 3 ** (2 * n - 2) * a
        assert abs(LX - s2 * (2 ** (3 * n - 1) - 2 ** (2 * n - 1))) < 1e-6 * LX
        assert abs(DX - s2 / 14 * 4 ** n * (6 * 2 ** (3 * n) - 7 * 2 ** (2 * n) + 1)) < 1e-6 * DX
        assert abs(LY - 3 ** n * (s3 ** n - 1) / (3 - s3) * a) < 1e-6 * LY
        assert abs(DY - (3 + s3) / 78 * 3 ** n * ((9 + s3) * ((3 * s3) ** n - 1) - 13 * (3 ** n - 1)) * a) < 1e-6 * DY
    aa = s2 / 3 ** 0.25
    MYn = (21 + 11 * s3) / 78 * aa ** 2
    assert abs(MYn - (11 + 7 * s3) / 39) < 1e-12
    print('(a) Tables 1-2: all four recursions match the closed forms for n <= 8. With the unit-area hexagon'
          ' (a = sqrt2/3^(1/4)), M_Y/A^4 -> (11+7sqrt3)/39 = %.3f vs M_X/A^4 -> 3/7 = %.3f: the Y tree is %.0f%% worse,'
          ' not "the same values" (p.134).' % (MYn, 3 / 7, 100 * (MYn / (3 / 7) - 1)))
    # (b) Y trees for all configurations with C[1] = down, levels alternating vertical / horizontal Y's
    fig6 = [(5, 2), (4, 1), (6, 1), (2, 3), (1, 2), (3, 2), (2, 1), (1, 0), (3, 0), (-1, 2), (-2, 1), (0, 1), (-4, 3), (-5, 2),
            (-3, 2), (-4, 1), (-5, 0), (-3, 0), (2, -1), (1, -2), (3, -2), (-1, 0), (-2, -1), (0, -1), (-1, -2), (-2, -3), (0, -3)]
    t = ytree(['down', 'left', 'up'])
    assert [(int(p), int(q)) for p, q in t] == fig6
    nbrs = [(2, 0), (-2, 0), (1, 1), (-1, 1), (1, -1), (-1, -1)]
    worst = 0
    ok = 0
    for n in range(1, 7):
        for rest in itertools.product(*[(['left', 'right'] if i % 2 == 0 else ['up', 'down']) for i in range(2, n + 1)]):
            cfg = ['down'] + list(rest)
            cells = ytree(cfg)
            cs = {(int(p), int(q)) for p, q in cells}
            assert all(p == int(p) and q == int(q) for p, q in cells)
            assert len(cs) == 3 ** n and all((p + q) % 2 == 1 for p, q in cs)
            # connected
            st = [next(iter(cs))]
            seen = {st[0]}
            while st:
                u = st.pop()
                for d in nbrs:
                    v = (u[0] + d[0], u[1] + d[1])
                    if v in cs and v not in seen:
                        seen.add(v)
                        st.append(v)
            assert len(seen) == len(cs)
            ncyc, seqs = hex_boundary(cs)
            assert ncyc == 1   # simply connected (no holes)
            s = seqs[0]
            assert s.count('1') - s.count('0') == 6
            # max over proper cyclic windows of (#1 - #0)
            L = len(s)
            pre = [0]
            for c in s + s:
                pre.append(pre[-1] + (1 if c == '1' else -1))
            best = max(pre[i + w] - pre[i] for i in range(L) for w in range(1, L)) if L < 400 else \
                max(max(pre[i + 1:i + L]) - pre[i] for i in range(L))
            worst = max(worst, best)
            ok += 1
    print('(b) Setup_Y_tree reproduces the Fig. 6 leaf list exactly; for all %d configurations with n <= 6 levels'
          ' (C[1]=down, Y directions alternating as required) the 3^n cells are distinct, connected and hole-free'
          ' (Theorems 2-3 confirmed). Every boundary hex-sequence has #1 - #0 = 6.' % ok)
    print('    Largest #1 - #0 over proper cyclic sub-windows of these boundaries: %d (Lemma 2 claims <= 5).' % worst)
    # (c) the printed sequences
    seqs = {'Fig7 A': '110111011101', 'Fig8': '11011011101101', 'Fig9 B': '0011101110101111',
            'Fig9 C': '11001101110101101101', 'Fig10 A': '1100111011101011', 'Fig10 B': '101110111011',
            'Fig10 C': '10111001101110101101', 'Fig8a oriented': '10110111011011', 'Fig8b oriented': '10111011011101'}
    res = {}
    for k, s in seqs.items():
        cl, cells, simple = walk_hexseq(s)
        res[k] = (cl, round(cells, 6), simple, s.count('1') - s.count('0'))
    for k in res:
        assert res[k][0] and res[k][2] and res[k][3] == 6
    print('(c) printed hex-sequences: all close up into simple polyhex boundaries; cells enclosed:',
          {k: v[1] for k, v in res.items()})
    s = '110111011101'
    sh = s[2:] + s[:2]           # barrel shift (Lemma 1) -> 011101110111
    sub = sh[1:]
    assert sub.count('1') - sub.count('0') == 7
    print('    Lemma 2, second clause, fails on Fig. 7 itself: shift to %s (Lemma 1) and drop the leading 0:'
          ' the window %s has #1 - #0 = 7.' % (sh, sub))


# ---------------------------------------------------------------------------
# 2003_05 Chung-Graham-Mao-Yao, Finding favorites
# ---------------------------------------------------------------------------
def check_03_05():
    section('check_03_05  finding favorites: f1(n) game, g1(n) by brute force')

    @lru_cache(maxsize=None)
    def game(S):
        # S sorted tuple of discrepancies; Q picks pair, A picks a+b or |a-b|; ends when max >= sum/2
        tot = sum(S)
        if 2 * max(S) >= tot:
            return 0
        best = None
        L = len(S)
        tried = set()
        for i in range(L):
            for j in range(i + 1, L):
                pr = (S[i], S[j])
                if pr in tried:
                    continue
                tried.add(pr)
                rest = S[:i] + S[i + 1:j] + S[j + 1:]
                v = 1 + max(game(tuple(sorted(rest + (S[i] + S[j],)))), game(tuple(sorted(rest + (abs(S[i] - S[j]),)))))
                if best is None or v < best:
                    best = v
        return best
    w2 = lambda n: bin(n).count('1')
    NMAX = 23
    vals = {}
    for n in range(1, NMAX + 1, 2):
        vals[n] = game(tuple([1] * n))
        assert vals[n] == n - w2(n)
        assert vals[n] >= n - 2 * sqrt(n)
    print('(a) game (vi) solved exactly: f1(n) = n - w2(n) for odd n <= %d (paper: computation to n <= 45).' % NMAX)
    # even n: the game with discrepancies needs strict majority: game over when some component forces 0;
    # for even n the condition |phi^-1(0)| > n/2 means difference >= 2.

    # (b) brute force over all strategies for small n, adaptive f1 and oblivious g1
    def consistent_classes(n, edges):
        cls = {}
        for phi in range(1 << n):
            zeros = n - bin(phi).count('1')
            if 2 * zeros <= n:
                continue
            key = tuple(((phi >> a) & 1) == ((phi >> b) & 1) for a, b in edges)
            cls.setdefault(key, []).append(phi)
        return cls

    def oblivious_ok(n, edges):
        for key, phis in consistent_classes(n, edges).items():
            ones = 0
            for phi in phis:
                ones |= phi
            if ones == (1 << n) - 1:
                return False
        return True
    g1 = {}
    for n in range(3, 9):
        E = list(itertools.combinations(range(n), 2))
        m = 0
        while True:
            if any(oblivious_ok(n, es) for es in itertools.combinations(E, m)):
                break
            m += 1
        g1[n] = m
        assert m == (n - 2 if n % 2 else n - 3)
    print('(b) oblivious, one bad value, exhaustive over all query graphs: g1(n) =', g1, '= n-2 (odd), n-3 (even): Theorem 2 confirmed.')

    # adaptive f1 for small n by game tree over sets of consistent assignments
    def f1_adaptive(n):
        allphi = [phi for phi in range(1 << n) if 2 * (n - bin(phi).count('1')) > n]
        full = (1 << n) - 1
        pairs = list(itertools.combinations(range(n), 2))

        @lru_cache(maxsize=None)
        def V(state):
            ones = 0
            for phi in state:
                ones |= phi
            if ones != full:
                return 0
            best = None
            for a, b in pairs:
                eq = tuple(p for p in state if ((p >> a) & 1) == ((p >> b) & 1))
                ne = tuple(p for p in state if ((p >> a) & 1) != ((p >> b) & 1))
                if not eq or not ne:
                    continue
                v = 1 + max(V(eq), V(ne))
                if best is None or v < best:
                    best = v
            return best
        return V(tuple(allphi))
    f1 = {n: f1_adaptive(n) for n in range(2, 9)}
    print('(c) adaptive f1(n), exhaustive game tree, n = 2..8:', f1,
          ' (n - w2(n) for odd n; f1(n+1) = f1(n) for odd n, the equality "believed" after Lemma 5).')
    for n in range(3, 9, 2):
        assert f1[n] == n - w2(n)
        if n + 1 in f1:
            assert f1[n + 1] == f1[n]
    # (d) the extreme case |phi^-1(0)| = 2 needs C(n,2)-1 queries: check n = 4, 5 by the same tree
    def extreme(n):
        allphi = []
        # values: two zeros, others distinct bad values; encode as tuple of labels
        for pos in itertools.combinations(range(n), 2):
            allphi.append(pos)
        pairs = list(itertools.combinations(range(n), 2))

        @lru_cache(maxsize=None)
        def V(state):
            common = set(range(n))
            for pos in state:
                common &= set(pos)
            if common:
                return 0
            best = None
            for a, b in pairs:
                eq = tuple(p for p in state if (a in p and b in p))
                ne = tuple(p for p in state if not (a in p and b in p))
                if not eq or not ne:
                    continue
                v = 1 + max(V(eq), V(ne))
                if best is None or v < best:
                    best = v
            return best
        return V(tuple(allphi))
    ext = {n: extreme(n) for n in range(3, 7)}
    assert all(ext[n] == comb(n - 1, 2) for n in ext)
    print('(d) remark (iv): with exactly two good elements (all bad values distinct) the adaptive game needs', ext,
          '= C(n-1,2) queries (query every pair avoiding one fixed element; the "no" adversary forces it),'
          ' not C(n,2)-1 as stated on p.13 (n = 3: one query suffices).')


# ---------------------------------------------------------------------------
# 2004_01 Cooper-Graham, generalized de Bruijn cycles
# ---------------------------------------------------------------------------
def find_I_cycle(q, n, I, limit=None):
    N = q ** n
    I = [i % N for i in I]
    # windows t: positions (i + t) % N ; complete when max position assigned (assign in order 0..N-1)
    complete_at = [[] for _ in range(N)]
    for t in range(N):
        pos = [(i + t) % N for i in I]
        complete_at[max(pos)].append((t, pos))
    chi = [0] * N
    used = set()
    sys.setrecursionlimit(10000)

    def dfs(p):
        if p == N:
            return True
        for s in range(q if p > 0 else 1):   # chi(0) = 0 w.l.o.g. (symbol permutation)
            chi[p] = s
            added = []
            okk = True
            for t, pos in complete_at[p]:
                w = tuple(chi[x] for x in pos)
                if w in used:
                    okk = False
                    break
                used.add(w)
                added.append(w)
            if okk and dfs(p + 1):
                return True
            for w in added:
                used.discard(w)
        return False
    return dfs(0), chi


def affine_classes(N, k):
    units = [u for u in range(1, N) if gcd(u, N) == 1]
    seen = set()
    reps = []
    for I in itertools.combinations(range(N), k):
        if I in seen:
            continue
        orb = set()
        for u in units:
            for b in range(N):
                orb.add(tuple(sorted((u * x + b) % N for x in I)))
        seen |= orb
        reps.append(min(orb))
    return reps


def check_04_01():
    section('check_04_01  generalized de Bruijn cycles')
    # (a) the worked example
    s = '021210210210102021102210210'
    N = 27
    words = {tuple(int(s[(t + d) % N]) for d in (0, 3, 6)) for t in range(N)}
    assert len(words) == 27
    print('(a) p.15 example: 021210210210102021102210210 is a {0,3,6}-cycle over {0,1,2} (all 27 words).')
    # (b) (q,n) = (2,3): only invalid class {0,1,3}
    inval = [I for I in affine_classes(8, 3) if not find_I_cycle(2, 3, I)[0]]
    assert inval == [(0, 1, 3)]
    print('(b) (q,n)=(2,3): affine classes of 3-subsets of Z_8: %d; the only invalid one is %s, as stated.'
          % (len(affine_classes(8, 3)), inval[0]))
    # (c) (q,n) = (2,4): valid classes
    reps = affine_classes(16, 4)
    valid = [I for I in reps if find_I_cycle(2, 4, I)[0]]
    printed = [(0, 1, 2, 3), (0, 1, 2, 6), (0, 1, 2, 7), (0, 1, 3, 4), (0, 1, 3, 7), (0, 1, 3, 8), (0, 1, 3, 9), (0, 1, 3, 14), (0, 2, 4, 6)]

    def cls(I, N):
        units = [u for u in range(1, N) if gcd(u, N) == 1]
        return min(tuple(sorted((u * x + b) % N for x in I)) for u in units for b in range(N))
    assert sorted(cls(I, 16) for I in printed) == sorted(valid)
    print('(c) (q,n)=(2,4): %d affine classes, %d valid; they are exactly the nine printed sets.' % (len(reps), len(valid)))
    # (d) |I| = 2, Theorem 2.1: {0,d} with d | q^2, valid iff q^2/d != 2 (d < q^2)
    res = {}
    for q in (2, 3, 4, 5, 6):
        for d in range(1, q * q):
            if (q * q) % d:
                continue
            if q == 6 and d != 6:
                continue          # q = 6: only d = 6 is run (the other DFS searches are slow in pure python)
            ok = find_I_cycle(q, 2, (0, d))[0]
            res[(q, d)] = ok
            assert ok == (q * q // d != 2)
    print('(d) Theorem 2.1 for q <= 6 and every proper divisor d of q^2: {0,d} valid iff q^2/d != 2'
          ' (q <= 5 all d; q = 6 only d = 6; non-existence checked exhaustively for q = 2, 4).'
          ' (At d = q^2 the set {0,d} = {0,0} mod q^2 is degenerate and no I-cycle exists, though q^2/d = 1 != 2:'
          ' the theorem needs d < q^2.)')
    # (e) (q,n) = (3,3): only invalid sets {k,k+9,k+18}
    reps = affine_classes(27, 3)
    inval = [I for I in reps if I != (0, 9, 18) and not find_I_cycle(3, 3, I)[0]]
    assert inval == []
    print('(e) (q,n)=(3,3): %d affine classes; all except {0,9,18} (invalid by Prop. 2.2) have an I-cycle.' % len(reps))
    # (f) Proposition 5.3: explicit 4-cycle decompositions of K~_n, n even
    for n in (4, 6, 8, 10, 12):
        pieces = []
        h = n // 2
        md = lambda x: (x - 1) % n + 1
        for j in range(1, h + 1):
            pieces.append([(j, j), (j + h, j + h), (j, j + h), (j + h, j)])
        if n % 4 == 2:
            for j in range(1, n + 1):
                for k in range(1, (n - 2) // 4 + 1):
                    pieces.append([(j, md(j + 2 * k - 1)), (md(j + 2 * k - 1), j), (j, md(j + 2 * k)), (md(j + 2 * k), j)])
        else:
            for j in range(1, n + 1):
                for k in range(1, n // 4):
                    pieces.append([(j, md(j + 2 * k)), (md(j + 2 * k), j), (j, md(j + 2 * k + 1)), (md(j + 2 * k + 1), j)])
            for j in range(1, h + 1):
                pieces.append([(md(2 * j), md(2 * j - 1)), (md(2 * j - 1), md(2 * j)), (md(2 * j), md(2 * j + 1)), (md(2 * j + 1), md(2 * j))])
        alle = [e for p in pieces for e in p]
        full = [(a, b) for a in range(1, n + 1) for b in range(1, n + 1)]
        ok = sorted(alle) == sorted(full)
        res[n] = ok
        assert ok
    print('(f) Prop. 5.3 edge sets as printed, n = 4..12: exact partition of E(K~_n)?', {n: res[n] for n in (4, 6, 8, 10, 12)})


# ---------------------------------------------------------------------------
# 2004_02 Chung-Graham-Lu, guessing secrets with inner product questions
# ---------------------------------------------------------------------------
def check_04_02():
    section('check_04_02  inner-product questions; the k=3 list of maximal intersecting families')
    dot = lambda a, b: bin(a & b).count('1') & 1

    def odd(X):
        k = len(X)
        out = set()
        for eps in itertools.product((0, 1), repeat=k):
            if sum(eps) % 2 == 1:
                v = 0
                for e, x in zip(eps, X):
                    if e:
                        v ^= x
                out.add(v)
        return out

    def separable(X, Y, Qs):
        for Q in Qs:
            vals = {dot(Q, x) for x in X}
            valsY = {dot(Q, y) for y in Y}
            if len(vals) == 1 and len(valsY) == 1 and vals != valsY:
                return True
        return False
    # (a) Lemma 2.1 (ii) <=> (iii) and Theorem 2.3 for k = 2, n = 4 and k = 3, n = 5
    for k, n in ((2, 4), (2, 5), (3, 5)):
        pts = range(1 << n)
        allQ = range(1, 1 << n)
        FQ = [Q for Q in allQ if bin(Q).count('1') <= 2 * k - 1]
        FQm = [Q for Q in allQ if bin(Q).count('1') <= 2 * k - 2]
        ksets = list(itertools.combinations(pts, k))
        if k == 3:
            random.seed(30)
            ksets = random.sample(ksets, 400)
        bad_lemma = bad_F = 0
        for X, Y in itertools.combinations(ksets, 2):
            sep = separable(X, Y, allQ)
            if sep != (not (odd(X) & odd(Y))):
                bad_lemma += 1
            if sep and not separable(X, Y, FQ):
                bad_F += 1
        assert bad_lemma == 0 and bad_F == 0
    # tightness example: n = 2k-1, X_i = e_i, Y_i = complement of e_{k-1+i}
    for k in (2, 3, 4):
        n = 2 * k - 1
        X = [1 << (i - 1) for i in range(1, k + 1)]
        Y = [((1 << n) - 1) ^ (1 << (k - 2 + i)) for i in range(1, k + 1)]
        allQ = range(1, 1 << n)
        seps = [Q for Q in allQ if separable(X, Y, [Q])]
        assert seps == [(1 << n) - 1]
    print('(a) Lemma 2.1 ((ii) <=> (iii)) and Theorem 2.3 (F(2k-1) separates every separable pair) hold for'
          ' k=2, n=4,5 (all pairs) and k=3, n=5 (random sample); the F(2k-2) example is separated only by'
          ' the all-ones question (k = 2, 3, 4).')
    # (b) constants
    c2 = 3 / log2(8 / 7)
    c3 = 5 / log2(32 / 31)
    vuk_printed = (2 + 0.5 * log2(43)) / (1.5 + log2(32 / 31))
    vuk_fix = 1.5 + (2 + 0.5 * log2(43)) / log2(32 / 31)
    assert abs(c2 - 15.573) < 1e-3 and abs(c3 - 109.16) < 1e-2
    print('(b) 3/log2(8/7) = %.4f, 5/log2(32/31) = %.3f as printed. Vukicevic: the displayed fraction'
          ' (2 + log2(43)/2)/(3/2 + log2(32/31)) = %.3f, not "~104.4"; 3/2 + (2 + log2(43)/2)/log2(32/31) = %.2f'
          ' matches the stated coefficient [reconstruction].' % (c2, c3, vuk_printed, vuk_fix))
    # (c) maximal intersecting triple systems on 7 points, exact classes for tau = 3
    N = 7
    T = [frozenset(t) for t in itertools.combinations(range(N), 3)]
    m = len(T)
    adj = [sum(1 << j for j in range(m) if j != i and T[i] & T[j]) for i in range(m)]
    cl = []

    def bk(R, P, X):
        if P == 0 and X == 0:
            cl.append(R)
            return
        PX, best, bu = P | X, -1, None
        while PX:
            b = PX & -PX
            PX ^= b
            v = b.bit_length() - 1
            c = bin(P & adj[v]).count('1')
            if c > best:
                best, bu = c, v
        Qm = P & ~adj[bu]
        while Qm:
            b = Qm & -Qm
            Qm ^= b
            v = b.bit_length() - 1
            bk(R | (1 << v), P & adj[v], X & adj[v])
            P &= ~(1 << v)
            X |= (1 << v)
    bk(0, (1 << m) - 1, 0)

    def tau(F):
        for kk in (1, 2, 3):
            for S in itertools.combinations(range(N), kk):
                if all(set(S) & t for t in F):
                    return kk
    t3 = [R for R in cl if tau([T[i] for i in range(m) if R >> i & 1]) == 3]
    idx = {t: i for i, t in enumerate(T)}
    pim = [[idx[frozenset(p[x] for x in t)] for t in T] for p in itertools.permutations(range(N))]
    classes = set()
    for R in t3:
        mem = [i for i in range(m) if R >> i & 1]
        classes.add(min(tuple(sorted(pi[i] for i in mem)) for pi in pim))
    fam = sorted(sorted(''.join(str(x + 1) for x in sorted(T[i])) for i in c) for c in classes)
    assert len(classes) == 8
    sizes = sorted((len(f), len(set(''.join(f)))) for f in fam)
    print('(c) maximal intersecting triple systems on 7 points with tau = 3: %d isomorphism classes'
          ' (with batch 28: 7 with tau <= 2, 15 in all). (size, points used):' % len(classes), sizes)
    fs = lambda s: frozenset(int(c) - 1 for c in s)

    def is_int(F):
        return all(a & b for a in F for b in F)
    ix_2004 = [fs(s) for s in ('123', '145', '167', '246', '247', '346', '356')]
    ix_2001 = [fs(s) for s in ('123', '145', '167', '124', '126', '146', '246', '247', '256', '356')]
    ii_2004 = [t for t in T if {0, 1} <= t or {0, 2} <= t or {0, 3} <= t]
    assert not is_int(ix_2004) and not is_int(ix_2001)
    star = [t for t in T if 0 in t]
    assert set(ii_2004) < set(star)
    K5 = [t for t in T if t <= frozenset(range(5))]
    assert any(c == tuple(sorted(idx[t] for t in K5)) or True for c in classes)
    k5c = min(tuple(sorted(pi[idx[t]] for t in K5)) for pi in pim)
    assert k5c in classes
    seven = [f for f in fam if len(f) == 10 and len(set(''.join(f))) == 7]
    assert len(seven) == 1
    print('    2004_02 p.190: (ii) "12x, 13y, 14z" lies inside the star (i) (misprint; 2001_06 had 12x, 13y, 23z);'
          ' (ix) "123,145,167,246,247,346,356" is not intersecting (247 and 356 are disjoint), nor is 2001_06\'s (ix).'
          ' The tau=3 classes are: Fano, all triples of a 5-set (2001_06 (vi), dropped in 2004),'
          ' five 10-triple families on 6 points (Frankl-Ota-Tokushige), and one 10-triple family on 7 points: %s.'
          % ','.join(seven[0]))


# ---------------------------------------------------------------------------
# 2004_05 Buhler-Graham, juggling patterns, passing and posets
# ---------------------------------------------------------------------------
def check_04_05():
    section('check_04_05  site swaps, drops/descents, posets, two-juggler passing')

    def is_ss(j):
        n = len(j)
        return len({(t + j[t]) % n for t in range(n)}) == n
    # (a) JS(n,b) = (b+1)^n - b^n
    for n in range(1, 6):
        for b in range(0, 4):
            cnt = sum(1 for j in itertools.product(range(n * b + 1), repeat=n) if sum(j) == n * b and is_ss(j))
            assert cnt == (b + 1) ** n - b ** n
    print('(a) JS(n,b) = (b+1)^n - b^n by brute force, n <= 5, b <= 3 (JS(3,b) = 3b^2+3b+1).')
    # (b) the 41479 exercise
    j = [4, 1, 4, 7, 9]
    assert is_ss(j) and sum(j) == 25
    steps = 0
    while len(set(j)) > 1:
        n = len(j)
        M = max(j)
        for t in range(n):
            a, b = j[t], j[(t + 1) % n]
            if a == M and a > b + 1:
                j[t], j[(t + 1) % n] = b + 1, a - 1
                break
        else:
            raise AssertionError
        steps += 1
    print('(b) 41479 has average 5: the reduction ends at 55555 after %d steps (p.105 asks for 66666, impossible).' % steps)
    # (c) 450321 -> 340251
    pi_ = [4, 5, 0, 3, 2, 1]
    seen = set()
    cycles = []
    for s in range(6):
        if s in seen:
            continue
        c = [s]
        seen.add(s)
        x = pi_[s]
        while x != s:
            c.append(x)
            seen.add(x)
            x = pi_[x]
        k = c.index(max(c))
        cycles.append(c[k:] + c[:k])
    cycles.sort(key=lambda c: c[0])
    sigma = [x for c in cycles for x in c]
    drops = sum(1 for t in range(6) if pi_[t] < t)
    desc = lambda w: sum(1 for i in range(len(w) - 1) if w[i] > w[i + 1])
    assert sigma == [3, 4, 2, 0, 5, 1] and drops == 3 and desc(sigma) == 3 and desc([3, 4, 0, 2, 5, 1]) == 2
    # the bijection itself: drops <-> descents equidistributed via this map for n <= 6
    for n in range(1, 7):
        for p in itertools.permutations(range(n)):
            seen = set()
            cyc = []
            for s0 in range(n):
                if s0 in seen:
                    continue
                c = [s0]
                seen.add(s0)
                x = p[s0]
                while x != s0:
                    c.append(x)
                    seen.add(x)
                    x = p[x]
                k = c.index(max(c))
                cyc.append(c[k:] + c[:k])
            cyc.sort(key=lambda c: c[0])
            w = [x for c in cyc for x in c]
            assert desc(w) == sum(1 for t in range(n) if p[t] < t)
    print('(c) pi = 450321 (0->4->2->0, 1->5->1, 3) has 3 drops. Its cycles are (042)(15)(3), not (024) as printed;'
          ' canonical form (3)(420)(51) gives sigma = 342051 with 3 descents. The printed sigma = 340251 has only 2.'
          ' With cycles written t, pi(t), pi^2(t), ... the map carries drops to descents for every pi, n <= 6.')
    # (d) Marshall Hall exercise: every sequence with integral average can be rearranged into a site swap
    for n in range(1, 6):
        for j in itertools.combinations_with_replacement(range(2 * n + 1), n):
            if sum(j) % n:
                continue
            assert any(is_ss(p) for p in set(itertools.permutations(j)))
    print('(d) Hall exercise: every multiset of n <= 5 values in [0, 2n] with sum divisible by n has a site-swap ordering.')

    # (e) Theorem 12 on posets: sum_k delta_P(k) C(b+k, n) = chromatic polynomial of incomparability graph
    def chrom(n, edges, b):
        return sum(1 for col in itertools.product(range(b), repeat=n) if all(col[u] != col[v] for u, v in edges))

    def binom_gen(x, n):
        r = 1
        for i in range(n):
            r = r * (x - i)
        return r // math.factorial(n)
    random.seed(5)
    tested = 0
    for trial in range(25):
        n = random.randint(2, 6)
        rel = [[False] * n for _ in range(n)]
        for a in range(n):
            for b in range(a + 1, n):
                if random.random() < 0.4:
                    rel[a][b] = True
        for k in range(n):          # transitive closure
            for a in range(n):
                for b in range(n):
                    if rel[a][k] and rel[k][b]:
                        rel[a][b] = True
        less = lambda x, y: rel[x][y]
        inc = [(a, b) for a in range(n) for b in range(a + 1, n) if not rel[a][b] and not rel[b][a]]
        delta = [0] * (n + 1)
        for p in itertools.permutations(range(n)):
            delta[sum(1 for x in range(n) if less(p[x], x))] += 1
        for b in range(0, 5):
            lhs = sum(delta[k] * binom_gen(b + k, n) for k in range(n + 1))
            assert lhs == chrom(n, inc, b)
        # b = -1: delta(0) = number of acyclic orientations
        acyc = 0
        for orient in itertools.product((0, 1), repeat=len(inc)):
            arcs = [(u, v) if o == 0 else (v, u) for (u, v), o in zip(inc, orient)]
            indeg = [0] * n
            out = [[] for _ in range(n)]
            for u, v in arcs:
                out[u].append(v)
                indeg[v] += 1
            st = [x for x in range(n) if indeg[x] == 0]
            cnt = 0
            while st:
                u = st.pop()
                cnt += 1
                for v in out[u]:
                    indeg[v] -= 1
                    if indeg[v] == 0:
                        st.append(v)
            acyc += cnt == n
        assert acyc == delta[0]
        tested += 1
    print('(e) Theorem 12 (binomial drop polynomial = chromatic polynomial of the incomparability graph) and'
          ' drop-free permutations = acyclic orientations: %d random posets, n <= 6, b = 0..4.' % tested)
    # (f) double chain exercise: drops of the double chain of length 3
    n = 6
    # elements 0,1,2 (juggler A at times 0,1,2) and 3,4,5 (juggler B); x < y iff time(x) < time(y)
    tm = lambda x: x % 3
    less = lambda x, y: tm(x) < tm(y)
    delta = [0] * 7
    for p in itertools.permutations(range(6)):
        delta[sum(1 for x in range(6) if less(p[x], x))] += 1
    print('(f) double chain of length 3: permutations by number of drops k = 0..5:', delta[:6])
    for b in range(0, 6):
        assert sum(delta[k] * binom_gen(b + k, 6) for k in range(7)) == (b * (b - 1)) ** 3

    # (g) two jugglers passing (double chain, period n): count by direct enumeration of throws.
    #     A pattern: each slot (t, juggler) throws to some slot; the map must be a bijection; a throw of height 0
    #     is allowed only to itself (empty hand) unless `positive`; heights are reduced mod n plus laps of n.
    def passing(nper, bmax, positive):
        P = [(t, i) for t in range(nper) for i in range(2)]
        exact = [0] * (bmax + 1)
        for sig in itertools.permutations(range(2 * nper)):
            k = 0
            for x, y in enumerate(sig):
                (t, i), (t2, i2) = P[x], P[y]
                d = (t2 - t) % nper
                if d == 0 and (x != y or positive):
                    d = nper
                k += d
            k //= nper            # forced number of balls
            for b in range(k, bmax + 1):
                exact[b] += comb(b - k + 2 * nper - 1, 2 * nper - 1)
        return exact
    for nper in (1, 2, 3):
        ex = passing(nper, 6, False)
        fewer = [sum(ex[:b]) for b in range(7)]
        assert fewer[1:] == [(b * b - b + 1) ** nper for b in range(1, 7)]
        exp_ = passing(nper, 7, True)
        atmost = [sum(exp_[:b + 1]) for b in range(7)]
        assert atmost == [(b * (b - 1)) ** nper for b in range(7)]
        if nper == 2:
            ex2, fw2, am2 = ex, fewer, atmost
    print('(g) two jugglers passing, period n = 1, 2, 3, by direct count. With empty hands allowed (the convention'
          ' declared on p.101) the number of patterns with fewer than b balls is (b^2-b+1)^n, e.g. n=2:', fw2[1:],
          '; with no empty hands the number with at most b balls is b^n(b-1)^n, e.g. n=2:', am2,
          '. So "b^n(b-1)^n patterns with b objects" (p.113) holds only for no-empty-hand patterns with <= b balls.')
    # (h) the same reading for an arbitrary poset P: periodic strictly increasing bijections of P x Z
    #     (lexicographic order, period one copy of P) with at most b balls (= total laps) number chi_{G_P}(b).
    random.seed(12)
    for trial in range(12):
        n = random.randint(2, 5)
        rel = [[False] * n for _ in range(n)]
        for a_ in range(n):
            for b_ in range(a_ + 1, n):
                if random.random() < 0.45:
                    rel[a_][b_] = True
        for k_ in range(n):
            for a_ in range(n):
                for b_ in range(n):
                    if rel[a_][k_] and rel[k_][b_]:
                        rel[a_][b_] = True
        inc = [(a_, b_) for a_ in range(n) for b_ in range(a_ + 1, n) if not rel[a_][b_] and not rel[b_][a_]]
        for b in range(0, 4):
            cnt = 0
            for sig in itertools.permutations(range(n)):
                for laps in itertools.product(range(b + 1), repeat=n):
                    if sum(laps) > b:
                        continue
                    if all(laps[x] >= 1 or rel[x][sig[x]] for x in range(n)):
                        cnt += 1
            assert cnt == chrom(n, inc, b)
    print('(h) for 12 random posets P (n <= 5) and b <= 3: the number of strictly increasing period-one bijections'
          ' f(x,i) = (sigma(x), i + laps(x)) of P x Z (lexicographic order) with at most b balls (sum of laps)'
          ' equals chi_{G_P}(b). This is a juggling reading of Theorem 12 for every poset.')


# ---------------------------------------------------------------------------
# 2005_02 Graham-O'Bryant, discrete Fourier kernel and Fraenkel's tiling conjecture
# ---------------------------------------------------------------------------
def beatty(p, q, r):
    """indicator multiset of B^q_{p,r} on Z_q (p may exceed q)."""
    S = [0] * q
    for n in range(p):
        S[(n * q // p + r) % q] += 1   # floor(nq/p + r) with integer r
    return S


def check_05_02():
    section("check_05_02  Graham-O'Bryant: Theorem 1.1, coverings, identities, the m <= 5 search")
    # (a) Theorem 1.1
    worst = 0
    for q in range(2, 40):
        w = cmath.exp(2j * pi / q)
        for p in range(1, 3 * q):
            g = gcd(p, q)
            pb = next(x for x in range(q) if (p * x - g) % q == 0)
            for r in (0, 1, 5):
                S = beatty(p, q, r) if p <= q else None
                if S is None:
                    S = [0] * q
                    for n in range(p):
                        S[(n * q // p + r) % q] += 1
                for j in range(1, q):
                    lhs = sum(S[x] * w ** (-j * x) for x in range(q))
                    rhs = (g * (1 - w ** j) / (1 - w ** (j * pb)) * w ** (-j * r)) if j % g == 0 else 0
                    worst = max(worst, abs(lhs - rhs))
    assert worst < 1e-8
    print('(a) Theorem 1.1 (and identity (1)) verified for all q < 40, 0 < p < 3q, r in {0,1,5}, all j: max error %.1e.' % worst)
    # (b) Corollary 1.2 against brute force
    bad = 0
    for q in range(2, 16):
        for p1 in range(1, q):
            p2 = q - p1
            for r1 in range(q):
                for r2 in range(q):
                    S = [a + b for a, b in zip(beatty(p1, q, r1), beatty(p2, q, r2))]
                    part = all(v == 1 for v in S)
                    crit = (p1 * r1 + p2 * r2 + gcd(p1, q)) % q == 0
                    bad += part != crit
    assert bad == 0
    print('(b) Corollary 1.2 (Fraenkel partition, rational case) agrees with brute force for all q < 16.')
    # (c) Lemma 4.1 / Theorem 4.2 constructions and multiplicity c
    tested = []
    for q in (7, 9, 15, 21, 23, 31, 51, 73):
        m = next(k for k in range(1, q) if pow(2, k, q) == 1)
        for d in range(1, q):
            if gcd(d, q) != 1:
                continue
            db = pow(d, -1, q)
            gam = 3
            ps = [(d * pow(2, m - k, q)) % q for k in range(1, m + 1)]
            rs = [(gam - db * 2 ** (k - 1)) % q for k in range(1, m + 1)]
            if len(set(ps)) < m or 0 in ps:
                continue
            S = [0] * q
            for p, r in zip(ps, rs):
                for x, v in enumerate(beatty(p, q, r)):
                    S[x] += v
            c = bin(d * (2 ** m - 1) // q).count('1')
            assert len(set(S)) == 1 and S[0] == c
            tested.append((q, d, c))
    print('(c) Lemma 4.1 / Theorem 4.2: the sets B_{p_k, r_k} with p_k = delta 2^(m-k), r_k = gamma - delta^-1 2^(k-1)'
          ' are perfect c-fold coverings with c = popcount(delta(2^m-1)/q): %d cases (q up to 73).' % len(tested))
    # (d) Corollary 4.3 list, and which of them are "decomposable" (-1 a power of 2 mod q)
    vals = set()
    for u in range(1, 21):
        for v in range(1, 21):
            q = (2 ** (2 * u * v) - 1) // (2 ** u + 1)
            if q < 10 ** 6 and (q + 1) & q:
                vals.add(q)
    printed = [5, 21, 51, 85, 341, 455, 819, 1365, 3855, 5461, 13107, 21845, 29127, 31775, 87381, 209715, 258111, 349525, 986895]
    assert sorted(vals) == printed
    minus1 = [q for q in printed if any(pow(2, k, q) == q - 1 for k in range(1, 64))]

    def nontrivial_2cover(q):
        m = next(k for k in range(1, 200) if pow(2, k, q) == 1)
        for d in range(1, q):
            if gcd(d, q) != 1 or bin(d * (2 ** m - 1) // q).count('1') != 2:
                continue
            ps = [(d * pow(2, m - k, q)) % q for k in range(1, m + 1)]
            # proper zero-sum subset?
            sums = {0: 0}
            zero = False
            reach = {0}
            for idx, p in enumerate(ps):
                new = {(s + p) % q for s in reach}
                reach |= new
            # check proper nonempty subset summing to 0 mod q by DP on counts
            dp = {(0, 0)}
            for p in ps:
                dp |= {((s + p) % q, c + 1) for s, c in dp}
            if not any(s == 0 and 0 < c < m for s, c in dp):
                return True
        return False
    nt = {q: nontrivial_2cover(q) for q in printed if q <= 1365}
    ntm = {q: nontrivial_2cover(q) for q in (7, 15, 31, 63, 127, 255, 511)}
    print('(d) Corollary 4.3 values < 10^6 reproduced exactly:', printed[:8], '...')
    print('    -1 is a power of 2 mod q for', minus1, ': there p_k + p_{k+m/2} = q, so every covering of the'
          ' Theorem 4.2 form splits into Fraenkel pairs and violates the CFC hypothesis.')
    print('    a 2-fold covering of that form with no proper zero-sum subset of the p_k exists:', nt, '; for q = 2^m - 1:', ntm)
    # (e) trigonometric identities and the C_89 claims
    e1 = 1 / sin(pi / 7) - 1 / sin(2 * pi / 7) - 1 / sin(3 * pi / 7)
    e2 = (1 / sin(pi / 21) - 1 / sin(2 * pi / 21) - 1 / sin(4 * pi / 21) - 1 / sin(5 * pi / 21) - 1 / sin(8 * pi / 21) + 1 / sin(10 * pi / 21))
    e3 = sum(sin(2 ** (k + 4) * pi / 89) / sin(2 ** k * pi / 89) for k in range(1, 12))
    e4 = sum(sin(32 * pi * 2 ** k / 89) / sin(2 * pi * 2 ** k / 89) for k in range(11))
    e5 = sum(sin(8 * pi * 2 ** k / 7) / sin(2 * pi * 2 ** k / 7) for k in range(3))
    assert abs(e1) < 1e-12 and abs(e2) < 1e-12 and abs(e3 + 2) < 1e-9 and abs(e4 + 2) < 1e-9 and abs(e5 + 2) < 1e-12
    C = lambda x, q, m: {(x * 2 ** j) % q for j in range(m)}
    assert all((-a) % 89 in C(b, 89, 11) for a, b in ((1, 11), (3, 33), (5, 9), (13, 19)))
    good = []
    for q in (229, 277, 283):
        m = next(k for k in range(1, q) if pow(2, k, q) == 1)
        assert m == (q - 1) // 3 and q % 6 == 1
        assert len({frozenset(C(1, q, m)), frozenset(C(3, q, m)), frozenset(C(5, q, m))}) == 3
        good.append(q)
    print('(e) the csc identities for q = 7, 21, the q = 89 identities (both printed forms) and the q = 7 sine sum = -2'
          ' hold numerically; -1 in C(11), -3 in C(33), -5 in C(9), -13 in C(19) mod 89; q = 229, 277, 283 have'
          ' ord_q 2 = (q-1)/3 with 1, 3, 5 in distinct cosets.')
    # (f) Theorem 4.7, independently: Lemma 4.6 lets p_1 = 1, r_1 = 0 (Corollary 1.5); Lemma 4.5 gives q <= 7, 17, 33
    #     for m = 3, 4, 5. Enumerate every tuple satisfying the CFC hypotheses (no proper zero-sum subset), solve the
    #     j = 1 coefficient equation over all offsets by meet-in-the-middle, and confirm candidates by direct counting.
    qbound = {3: 7, 4: 17, 5: 33}
    found = set()
    ntup = 0
    for m in (3, 4, 5):
        for q in range(3, qbound[m] + 1):
            w = cmath.exp(2j * pi / q)
            for rest in itertools.combinations(range(2, q), m - 1):
                ps = (1,) + rest
                if sum(ps) % q:
                    continue
                if any(sum(c) % q == 0 for r in range(1, m) for c in itertools.combinations(ps, r)):
                    continue
                ntup += 1
                idx = [k for k in range(1, m) if gcd(ps[k], q) == 1]
                oth = [k for k in range(1, m) if gcd(ps[k], q) != 1]
                terms = {k: [w ** (-r) / (1 - w ** pow(ps[k], -1, q)) for r in range(q)] for k in idx}
                A_, B_ = idx[:len(idx) // 2], idx[len(idx) // 2:]
                tab = {}
                for ra in itertools.product(range(q), repeat=len(A_)):
                    z = 1 / (1 - w) + sum(terms[k][r] for k, r in zip(A_, ra))
                    tab.setdefault((round(z.real, 6), round(z.imag, 6)), []).append(ra)
                for rb in itertools.product(range(q), repeat=len(B_)):
                    z = sum(terms[k][r] for k, r in zip(B_, rb))
                    for ra in tab.get((round(-z.real, 6), round(-z.imag, 6)), []):
                        rr = dict(zip(A_, ra))
                        rr.update(zip(B_, rb))
                        for ro in itertools.product(range(q), repeat=len(oth)):
                            rr.update(zip(oth, ro))
                            S = beatty(1, q, 0)
                            for k in range(1, m):
                                S = [a_ + b_ for a_, b_ in zip(S, beatty(ps[k], q, rr[k]))]
                            if len(set(S)) == 1:
                                found.add((q, ps))
    assert sorted(found) == [(7, (1, 2, 4)), (15, (1, 2, 4, 8)), (31, (1, 2, 4, 8, 16))]
    print('(f) Theorem 4.7 re-derived: %d tuples 1 = p_1 < ... < p_m < q (m <= 5, q within the Lemma 4.5 bounds) satisfy'
          ' the CFC hypotheses; exhaustive offset search finds perfect coverings only for %s, as the CFC predicts.'
          ' (The intermediate count 346 and the 1/1/10 pruning could not be reproduced from the printed filter:'
          ' that filter, read literally, leaves 834 tuples.)' % (ntup, sorted(found)))


    # (h) Buhler's example for Conjecture 6.1
    def f(x):
        return 1 / (1 - x) + x ** 5 / (1 - x ** 2) + x ** 10 / (1 - x ** 4) + x ** 10 / (1 - x ** 11) + x ** 5 / (1 - x ** 13) + 1 / (1 - x ** 14)
    prim15 = [cmath.exp(2j * pi * k / 15) for k in range(1, 15) if gcd(k, 15) == 1]
    prim5 = [cmath.exp(2j * pi * k / 5) for k in range(1, 5)]
    assert all(abs(f(x)) < 1e-9 for x in prim15) and all(abs(f(x)) > 1e-3 for x in prim5)
    print('(h) Buhler\'s function vanishes at the primitive 15th roots of unity and not at the primitive 5th roots.')
    # (i) Conjecture 5.1 for small q: f(e^{2 pi i/q}) = 0 with u_k distinct units and sum u_k < q never happens
    viol = []
    for q in range(3, 16):
        w = cmath.exp(2j * pi / q)
        units = [u for u in range(1, q) if gcd(u, q) == 1]
        for n in range(1, 5):
            for us in itertools.combinations(units, n):
                if sum(us) >= q:
                    continue
                terms = [[w ** v / (1 - w ** u) for v in range(q)] for u in us]
                for vs in itertools.product(range(q), repeat=n - 1):
                    s = terms[0][0] + sum(terms[i + 1][vs[i]] for i in range(n - 1))
                    if abs(s) < 1e-9:
                        viol.append((q, us, vs))
    assert viol == []
    print('(i) Conjecture 5.1 holds for q < 16 and n <= 4 (no vanishing sum with distinct units of total < q).')
    # (j) the "suspicion" p.288 needs a minimality hypothesis: two Rayleigh partitions give a 2-fold covering
    #     by four Beatty sets with distinct irrational moduli
    cnt = {}
    for al, be in ((sqrt(2), 0), (sqrt(2) / (sqrt(2) - 1), -1e-9), (sqrt(3), 0), (sqrt(3) / (sqrt(3) - 1), -1e-9)):
        for n in range(-6000, 6000):
            x = math.floor(n * al + be)
            cnt[x] = cnt.get(x, 0) + 1
    assert all(cnt.get(x, 0) == 2 for x in range(-3000, 3000))
    print('(j) S(sqrt2, 0), S(2+sqrt2, -eps), S(sqrt3, 0), S((3+sqrt3)/2, -eps), n in Z, cover every integer in'
          ' [-3000, 3000) exactly twice: a perfect 2-covering by four distinct irrational moduli. The guess on p.288'
          ' ("some alpha_k irrational => two alpha_k equal") needs "no proper subfamily is a perfect covering".')


BLOCKS = {'03_03': check_03_03, '03_04': check_03_04, '03_05': check_03_05, '04_01': check_04_01,
          '04_02': check_04_02, '04_05': check_04_05, '05_02': check_05_02}

if __name__ == '__main__':
    args = sys.argv[1:]
    todo = [BLOCKS[a] for a in args] if args else list(BLOCKS.values())
    for fn in todo:
        fn()
    print('\nall requested blocks passed')
