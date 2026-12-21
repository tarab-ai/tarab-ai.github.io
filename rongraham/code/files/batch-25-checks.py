#!/usr/bin/env python3
"""Batch 25 reader computations (1993-95). Plain python3, standard library only.

Run all default blocks:      python3 batch-25-checks.py
Run one block:               python3 batch-25-checks.py 94_04
Long optional runs (not in the default set):
    python3 batch-25-checks.py graceful9   # C_9 exhaustive search, about 25-40 min
    python3 batch-25-checks.py sperner5    # N(T,5) by max clique, several minutes
"""
import sys, itertools, math, random, time
from fractions import Fraction as F
from math import comb, lgamma, log
from collections import Counter

# ---------------------------------------------------------------- 1993_01
def check_93_01():
    """Lexicographic Ramsey: Theorem 4 lower-bound construction and the Stirling claim of Theorem 2."""
    def construct(n):
        N = (n - 1) ** 2 + (n + 1) // 2 - 1          # (n-1)^2 + ceil(n/2) - 1
        f = {}
        for i in range(1, N + 1):
            for j in range(1, N + 1):
                blk = (i + j - 2) // (n - 1)            # blocks of n-1 consecutive diagonals
                e = F(i, 4 * N) * (-1 if blk % 2 == 0 else 1)   # decreasing / increasing down a diagonal
                f[i, j] = i + j + e
        return N, f
    def has_lex(N, f, n, dom):
        g = (lambda i, j: f[i, j]) if dom == 1 else (lambda i, j: f[j, i])
        for b in range(1, N + 1):
            for c in range(b + n - 1, N + 1):
                L = [1] * (N + 1)
                for i in range(1, N + 1):
                    for h in range(1, i):
                        if g(i, b) > g(h, c):
                            L[i] = max(L[i], L[h] + 1)
                if max(L) >= n:
                    return True
        return False
    for n in range(3, 8):
        N, f = construct(n)
        mono = all(f[i + 1, j] > f[i, j] and f[j, i + 1] > f[j, i] for i in range(1, N) for j in range(1, N + 1))
        assert mono and not has_lex(N, f, n, 1) and not has_lex(N, f, n, 2), n
        print(f"  n={n}: monotone f on [{N}]^2 with no lexicographic {n}x{n} subgrid (either coordinate dominant)")
    for d in range(2, 7):
        for n in range(3, 9):
            lhs = lgamma(n + 1) / n + lgamma(n ** d + 1) / (d * n) - log(2) / n - lgamma(d + 1) / (d * n)
            assert lhs >= (1 - 1 / d) * n ** (d - 1) * log(n), (d, n)
    print("  Theorem 2 auxiliary inequality holds for 2<=d<=6, 3<=n<=8")

# ---------------------------------------------------------------- 1993_02
def check_93_02():
    """Wilson's mod-2 rank of the inclusion matrix of k-sets vs j-sets (1<=j<=k-1) of a (2k-1)-set."""
    def rank2(rows):
        basis = {}
        for r in rows:
            while r:
                h = r.bit_length() - 1
                if h in basis:
                    r ^= basis[h]
                else:
                    basis[h] = r
                    break
        return len(basis)
    for k in range(2, 7):
        W = range(2 * k - 1)
        cols = [frozenset(c) for j in range(1, k) for c in itertools.combinations(W, j)]
        rows = [sum(1 << i for i, c in enumerate(cols) if c <= set(X)) for X in itertools.combinations(W, k)]
        ones = 1 << len(cols)
        r, r1 = rank2(rows), rank2([x | ones for x in rows])
        full = comb(2 * k - 1, k)
        pow2 = k & (k - 1) == 0
        assert r1 == full and (r == full) == (not pow2), k
        print(f"  k={k}: rows {full}, rank {r}, with all-ones column {r1}{'  (k a power of 2)' if pow2 else ''}")
    # parity obstruction on a 2k-set: every column of M has an even number of 1s on the 2^k transversal rows
    for k in range(2, 6):
        Z = [(i, e) for i in range(k) for e in (0, 1)]
        trans = [frozenset((i, eps[i]) for i in range(k)) for eps in itertools.product((0, 1), repeat=k)]
        for j in range(1, k):
            for Y in itertools.combinations(Z, j):
                assert sum(1 for X in trans if set(Y) <= X) % 2 == 0
    print("  transversal parity: every j-set (j<k) lies in an even number of the 2^k transversal k-sets (k<=5)")

# ---------------------------------------------------------------- 1993_03
def graceful_search(r):
    """All strict graceful labelings of C_{2r+1} up to rotation and negation: integers a_0..a_{2r} with
    {0} u {cyclic interval sums of length 1..r+1} = R distinct consecutive integers, R = 1+(r+1)(2r+1)."""
    n = 2 * r + 1; R = 1 + (r + 1) * n; M = R - 1
    a = [0] * n; sols = []
    def rec(k, vals, lo, hi, A0):
        if k == n:
            v = set(vals); l, h = lo, hi
            for s in range(n):
                for L in range(1, r + 2):
                    if s + L > n:
                        x = sum(a[(s + t) % n] for t in range(L))
                        if x in v:
                            return
                        v.add(x); l = min(l, x); h = max(h, x)
            if len(v) == R and h - l == M:
                sols.append(list(a))
            return
        rng = range(1, M + 1) if k == 0 else range(-A0, A0 + 1)   # a_0 = max |a_i| > 0
        for c in rng:
            if c == 0:
                continue
            a[k] = c
            s = 0; good = True; l, h = lo, hi; new = []
            for L in range(1, min(r + 1, k + 1) + 1):
                s += a[k - L + 1]
                if s in vals or s in new:
                    good = False; break
                new.append(s); l = min(l, s); h = max(h, s)
                if h - l > M:
                    good = False; break
            if good:
                rec(k + 1, vals.union(new), l, h, c if k == 0 else A0)
        a[k] = 0
    rec(0, frozenset([0]), 0, 0, 0)
    return sols

def polygon_regions(r):
    n = 2 * r + 1
    V = [(math.cos(2 * math.pi * k / n), math.sin(2 * math.pi * k / n)) for k in range(n)]
    lines = []
    for k in range(n):
        (x1, y1), (x2, y2) = V[k], V[(k + 1) % n]
        A, B = y2 - y1, x1 - x2
        lines.append((A, B, A * x1 + B * y1, (x2 - x1, y2 - y1)))
    sep = lambda p: frozenset(k for k, (A, B, C, _) in enumerate(lines) if (A * p[0] + B * p[1] - C) * (-C) < 0)
    S = set()
    for i, j in itertools.combinations(range(n), 2):
        A1, B1, C1, d1 = lines[i]; A2, B2, C2, d2 = lines[j]; D = A1 * B2 - A2 * B1
        x = (C1 * B2 - C2 * B1) / D; y = (A1 * C2 - A2 * C1) / D
        for s1 in (1, -1):
            for s2 in (1, -1):
                S.add(sep((x + 1e-7 * (s1 * d1[0] + s2 * d2[0]), y + 1e-7 * (s1 * d1[1] + s2 * d2[1]))))
    intervals = {frozenset()} | {frozenset((s + t) % n for t in range(L)) for s in range(n) for L in range(1, r + 2)}
    return len(S), S == intervals

def check_93_03():
    """Graceful configurations: region structure of C_{2r+1}, the divisibility argument, small searches."""
    for r in range(1, 7):
        cnt, ok = polygon_regions(r)
        assert ok and cnt == 1 + (r + 1) * (2 * r + 1)
    print("  regions of C_{2r+1} = 1+(r+1)(2r+1), separating sets = cyclic runs of 1..r+1 edges (r<=6)")
    # Theorem 2's argument: sum a_i = R(2x+R-1)/((r+1)(r+2)) must be an integer for some integer x
    blocked = []
    for r in range(1, 400):
        R = 1 + (r + 1) * (2 * r + 1); D = (r + 1) * (r + 2)
        if not any((R * (2 * x + R - 1)) % D == 0 for x in range(-R, D + 1)):
            blocked.append(r)
    assert blocked == [r for r in range(1, 400) if r % 8 == 6]
    print("  the counting argument excludes C_{2r+1} exactly for r = 6 mod 8 (n = 16t+13): Theorem 2 is its full strength")
    # the printed chain (5): 1+(r+1)(2r+1) at r=8t+6 is 128t^2+216t+92 = 2*(64t^2+108t+46)
    for t in range(5):
        r = 8 * t + 6
        assert 1 + (r + 1) * (2 * r + 1) == 2 * (64 * t * t + 108 * t + 46)
    print("  (5) third line: numerator printed as 64t^2+108t+46 is half of R = 128t^2+216t+92 (conclusion unaffected)")
    # region count (6) of the m-fold configuration: 1 + nm + C(nm,2) - n C(m,2) + n(m-1)
    for t in range(1, 6):
        for m in range(1, 7):
            n = 2 * t + 1
            assert 1 + n * m + comb(n * m, 2) - n * comb(m, 2) + n * (m - 1) == 1 + n * (t * m * m + 2 * m - 1)
    print("  (6) region count of the m-fold configuration confirmed")
    for r in (1, 2, 3):
        t0 = time.time(); s = graceful_search(r)
        print(f"  C_{2*r+1}: {len(s)} strict graceful labelings up to symmetry {s[:2]}  ({time.time()-t0:.1f}s)")
    assert graceful_search(2) == [] and graceful_search(3) == []

# ---------------------------------------------------------------- 1993_04
def sperner_N(n):
    V = list(itertools.product(range(3), repeat=n)); N = len(V); nb = [0] * N
    for i in range(N):
        for j in range(i + 1, N):
            d = [(V[j][k] - V[i][k]) % 3 for k in range(n)]
            if 1 in d and 2 in d:
                nb[i] |= 1 << j; nb[j] |= 1 << i
    best = [0]
    def expand(R, P):
        if P == 0:
            best[0] = max(best[0], R); return
        order, bounds, Q, color = [], [], P, 0
        while Q:
            color += 1; avail = Q
            while avail:
                v = (avail & -avail).bit_length() - 1
                avail &= ~(1 << v) & ~nb[v]; Q &= ~(1 << v)
                order.append(v); bounds.append(color)
        for v, b in zip(reversed(order), reversed(bounds)):
            if R + b <= best[0]:
                return
            expand(R + 1, P & nb[v]); P &= ~(1 << v)
    expand(0, (1 << N) - 1)
    return best[0]

def check_93_04():
    """Cyclic triangle: exact N(T,n) for n<=4 and the LP table of p.38."""
    vals = [sperner_N(n) for n in range(1, 5)]
    print("  N(T,n), n=1..4:", vals, " (middle binomials 1,2,3,6; LP bounds 1,3,5,11)")
    assert vals == [1, 3, 4, 10]
    w = complex(math.cos(2 * math.pi / 3), math.sin(2 * math.pi / 3))
    table = {3: [1, F(2, 5), F(1, 5), F(2, 5)], 4: [1, F(3, 11), F(2, 11), F(2, 11), F(3, 11)],
             5: [1, F(2, 7), F(1, 7), F(1, 7), F(1, 7), F(2, 7)]}
    for n, p in table.items():
        Omega = {}
        for z in itertools.product((0, 1), repeat=n):
            Omega[z] = p[sum(z)]
            Omega[tuple(2 * x for x in z)] = p[sum(z)]
        tot = sum(Omega.values())
        assert F(3 ** n) / tot == {3: 5, 4: 11, 5: 21}[n]
        mn = min(sum(float(v) * (w ** (sum(ai * zi for ai, zi in zip(a, z)) % 3)).real for z, v in Omega.items())
                 for a in itertools.product(range(3), repeat=n))
        assert mn > -1e-9
        print(f"  n={n}: 1/p^(0) = {F(3**n)/tot}, min Fourier coefficient {mn:.3g} >= 0")
    # Theorem 4.2 remainder: |1+xi^l| <= 2cos(pi/q') <= 1+cos(pi/q'), so (2+cos)^n is valid, (1+2cos)^n sharper
    for q in range(5, 40, 2):
        c = math.cos(math.pi / q)
        assert max(abs(1 + complex(math.cos(2 * math.pi * l / q), math.sin(2 * math.pi * l / q))) for l in range(1, q)) <= 1 + c + 1e-12
    print("  Thm 4.2 remainder estimate valid (non-sharp)")

# ---------------------------------------------------------------- 1993_05
def check_93_05():
    def det(M):
        M = [[F(x) for x in row] for row in M]; n = len(M); d = F(1)
        for i in range(n):
            p = next((r for r in range(i, n) if M[r][i] != 0), None)
            if p is None:
                return F(0)
            if p != i:
                M[i], M[p] = M[p], M[i]; d = -d
            d *= M[i][i]
            for r in range(i + 1, n):
                fct = M[r][i] / M[i][i]
                for c in range(i, n):
                    M[r][c] -= fct * M[i][c]
        return d
    def mat(L, a, b, c):
        return [[L, a, b, c, a, b, c, a], [1, a, b, 0, 0, 0, 0, 0], [1, a, 0, c, a, 0, 0, 0],
                [1, 0, b, c, c - b, 0, 0, 0], [1, c - b, 0, c, 0, b, 0, b - c], [1, 0, 0, 0, 0, 0, c, a],
                [1, 0, 0, 0, a, b, 0, a], [1, 0, 0, 0, b - c, b, c, 0]]
    random.seed(3)
    for _ in range(6):
        a, b, c = [F(random.randint(1, 50), random.randint(1, 50)) for _ in range(3)]
        d0, d1 = det(mat(0, a, b, c)), det(mat(1, a, b, c))
        assert d1 != d0 and -d0 / (d1 - d0) == 3
    print("  Fig. 9 determinant: L = 3 exactly for 6 random rational (a,b,c)")
    lo, hi = 0.5, 1.0
    for _ in range(100):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if 16 * m ** 3 - 3 * m - 2 < 0 else (lo, m)
    assert abs(lo - 0.62300832529) < 1e-9
    print(f"  rho_0 = root of 16x^3-3x-2 = {lo:.12f}; (sqrt13-1)/3 = {(math.sqrt(13)-1)/3:.12f}; sqrt3/2*cos(pi/6) = {math.sqrt(3)/2*math.cos(math.pi/6)}")
    # n=5, n=6 length functions >= 2(n-1)/3 on the triangle PQR (sampled)
    def f5(a, b, c): return 3 + (a - c + b) * (b - a + c) / (4 * a * b - b * c + b * b - a * a + a * c)
    def f6(a, b, c):
        u, v, w = (c - b) / a, (a - c) / b, (b - a) / c
        return [4 + (1 - 2 * u) / (7 - 2 * u), 4 + 2 * (b + c - a) / (2 * (b + c) + a), 4 + (1 - u) * (7 - 2 * w) / (u - 2 * w + 3),
                3.5 + 3 * (1 - u) / (2 * (1 + u)), 5 + (u * w + w * v + u * v + 2 + 3 * b / a) / (5 + u + v + w)]
    random.seed(1); m5 = m6 = 9.0
    for _ in range(40000):
        x, y = random.random(), random.random()
        if x + y > 1: x, y = 1 - x, 1 - y
        z = 1 - x - y
        a, b, c = (x + y) / 2, (x + z) / 2, (y + z) / 2
        for p in itertools.permutations((a, b, c)):
            try:
                m5 = min(m5, f5(*p)); m6 = min(m6, min(f6(*p)))
            except ZeroDivisionError:
                pass
    assert m5 >= 8 / 3 and m6 >= 10 / 3
    print(f"  sampled minima: n=5 functions {m5:.4f} >= 8/3, n=6 functions {m6:.4f} >= 10/3")

# ---------------------------------------------------------------- 1994_01 / 1994_01a
def check_94_01():
    def count_lt(b, n):
        return sum(1 for s in itertools.product(range(b * n), repeat=n)
                   if sum(s) < b * n and len({(t + a) % n for t, a in enumerate(s)}) == n)
    for n in range(1, 5):
        for b in range(1, 4):
            assert count_lt(b, n) == b ** n
    print("  period-n patterns with fewer than b balls = b^n (n<=4, b<=3)")
    pats = set()
    for s in itertools.product(range(10), repeat=3):
        if sum(s) == 9 and len({(t + a) % 3 for t, a in enumerate(s)}) == 3 and not s[0] == s[1] == s[2]:
            pats.add(min(s[i:] + s[:i] for i in range(3)))
    assert len(pats) == 12
    print("  M(3,3) = 12:", sorted(pats))
    drops = lambda p: sum(1 for t, x in enumerate(p) if x < t)
    desc = lambda p: sum(1 for i in range(len(p) - 1) if p[i] > p[i + 1])
    for n in range(1, 7):
        assert Counter(map(drops, itertools.permutations(range(n)))) == Counter(map(desc, itertools.permutations(range(n))))
    assert (desc((1, 0, 4, 3, 2)), drops((1, 0, 4, 3, 2))) == (3, 2)
    print("  drops and descents equidistributed (n<=6); 10432 has 3 descents, 2 drops")
    # CMS appendix: throw sequence of 3162, s(t) = #orbits meeting [f^-1(t), t]
    a = [3, 1, 6, 2]; f = lambda t: t + a[t % 4]
    finv = {f(t): t for t in range(-100, 100)}
    def oid(t):
        while t in finv and finv[t] >= -60:
            t = finv[t]
        return t
    s = [len({oid(u) for u in range(finv[t], t + 1)}) for t in range(8)]
    assert s == [3, 2, 1, 2, 3, 2, 1, 2]
    print("  throw sequence of 3162:", s, "(figure 9 labels; its caption prints 31213121)")
    for n in range(1, 5):
        for b in range(1, 4):
            c = sum(1 for q in itertools.product(range(1, b * n + 1), repeat=n)
                    if sum(q) == b * n and len({(t + x) % n for t, x in enumerate(q)}) == n)
            assert c == b ** n - (b - 1) ** n
    print("  CMS Corollary 2: b^n-(b-1)^n patterns with f(t)>t (n<=4, b<=3)")

# ---------------------------------------------------------------- 1994_02
def check_94_02():
    def chrom(n, edges, lam):
        return sum(1 for c in itertools.product(range(lam), repeat=n) if all(c[u] != c[v] for u, v in edges))
    random.seed(5)
    for _ in range(40):
        n = random.randint(1, 5); p = random.random()
        less = [[i < j and random.random() < p for j in range(n)] for i in range(n)]
        for k in range(n):
            for i in range(n):
                for j in range(n):
                    if less[i][k] and less[k][j]:
                        less[i][j] = True
        perm = list(range(n)); random.shuffle(perm)
        L = [[less[perm[i]][perm[j]] for j in range(n)] for i in range(n)]
        delta = [0] * (n + 1); wdelta = [0] * (n + 1)
        for pi in itertools.permutations(range(n)):
            delta[sum(1 for x in range(n) if L[pi[x]][x])] += 1
            wdelta[sum(1 for x in range(n) if L[pi[x]][x] or pi[x] == x)] += 1
        inc = [(i, j) for i in range(n) for j in range(i + 1, n) if not L[i][j] and not L[j][i]]
        for lam in range(5):
            assert sum(delta[k] * comb(lam + k, n) for k in range(n)) == chrom(n, inc, lam)
            rhs = 0
            for S in itertools.chain.from_iterable(itertools.combinations(range(n), s) for s in range(n + 1)):
                idx = {v: i for i, v in enumerate(S)}
                rhs += chrom(len(S), [(idx[u], idx[v]) for u, v in inc if u in idx and v in idx], lam)
            assert sum(wdelta[k] * comb(lam + k, n) for k in range(n + 1)) == rhs
        for k in range(n):
            assert delta[n - k] == sum((-1) ** j * comb(n + 1, j) * chrom(n, inc, k - j) for j in range(k + 1))
    print("  Delta_P = chi_I(P), the weak-drop companion and the inversion (5) hold on 40 random posets, n<=5")
    pi = {1: 8, 8: 3, 3: 1, 2: 4, 4: 7, 7: 5, 5: 2, 6: 9, 9: 6}
    assert sum(1 for x in pi if pi[x] < x) == 5 == sum(1 for u, v in zip('752483196', '52483196') if u > v)
    print("  example (183)(2475)(69) -> 752483196: 5 drops, 5 descents")

# ---------------------------------------------------------------- 1994_04
def matchings(edges):
    res = []
    def rec(i, used, cur):
        if i == len(edges):
            if cur:
                res.append(list(cur))
            return
        rec(i + 1, used, cur)
        u, v = edges[i]
        if u not in used and v not in used:
            cur.append((u, v)); rec(i + 1, used | {u, v}, cur); cur.pop()
    rec(0, frozenset(), [])
    return res

def routing(n, edges):
    M = matchings(edges); start = tuple(range(n)); dist = {start: 0}; frontier = [start]; d = 0
    while frontier:
        nxt = []
        for s in frontier:
            for m in M:
                t = list(s)
                for u, v in m:
                    t[u], t[v] = t[v], t[u]
                t = tuple(t)
                if t not in dist:
                    dist[t] = d + 1; nxt.append(t)
        frontier = nxt; d += 1
    return d - 1, dist

def trees(n):
    seen, out = set(), []
    for code in itertools.product(range(n), repeat=n - 2):
        deg = [1] * n
        for c in code:
            deg[c] += 1
        edges = []
        for c in code:
            leaf = min(i for i in range(n) if deg[i] == 1)
            edges.append((leaf, c)); deg[leaf] -= 1; deg[c] -= 1
        edges.append(tuple(i for i in range(n) if deg[i] == 1))
        adj = {i: [] for i in range(n)}
        for a, b in edges:
            adj[a].append(b); adj[b].append(a)
        def enc(v, p):
            return '(' + ''.join(sorted(enc(w, v) for w in adj[v] if w != p)) + ')'
        key = min(enc(v, -1) for v in range(n))
        if key not in seen:
            seen.add(key); out.append(edges)
    return out

def check_94_04():
    K = lambda n: [(i, j) for i in range(n) for j in range(i + 1, n)]
    assert [routing(n, K(n))[0] for n in range(3, 7)] == [2, 2, 2, 2]
    assert routing(6, [(i, 3 + j) for i in range(3) for j in range(3)])[0] == 4
    Q = lambda d: [(i, i ^ (1 << b)) for i in range(1 << d) for b in range(d) if i < i ^ (1 << b)]
    r2 = routing(4, Q(2))[0]; r3, dist = routing(8, Q(3))
    assert (r2, r3) == (3, 4) and dist[(7, 0, 6, 4, 5, 2, 1, 3)] == 4
    print("  rt(K_n)=2 (n=3..6), rt(K_{3,3})=4, rt(Q_2)=3, rt(Q_3)=4 exactly (paper: 4<=rt(Q_3)<=5); Fig.5 permutation needs 4")
    for n in range(2, 8):
        res = []
        for e in trees(n):
            r = routing(n, e)[0]
            degs = sorted(sum(1 for x in e for y in x if y == v) for v in range(n))
            res.append((r, tuple(degs)))
        bound = (3 * (n - 1)) // 2
        assert max(r for r, _ in res) <= bound
        att = [d for r, d in res if r == bound]
        print(f"  trees n={n}: {len(res)} trees, max rt {max(r for r,_ in res)}, bound floor(3(n-1)/2)={bound}, "
              f"attained by degree sequences {att}; rt(P_n)={routing(n, [(i, i+1) for i in range(n-1)])[0]}")
    print("  (n=8 run separately in the batch: 23 trees, maximum 10 = bound, attained only by the star)")

# ---------------------------------------------------------------- 1994_05
def check_94_05():
    random.seed(7)
    def cls(x): return math.floor(sum(c * c for c in x)) % 4
    bad = 0
    for _ in range(20000):
        d = random.randint(2, 6); t = random.randint(0, 5)
        x = [random.uniform(-30, 30) for _ in range(d)]
        u = [random.gauss(0, 1) for _ in range(d)]; s = math.sqrt(sum(c * c for c in u)); u = [c / s for c in u]
        y = [xi + (2 * t + 1) * ui for xi, ui in zip(x, u)]; z = [xi + 2 * (2 * t + 1) * ui for xi, ui in zip(x, u)]
        if cls(x) == cls(y) == cls(z):
            bad += 1
    assert bad == 0
    print("  floor(|x|^2) mod 4: no monochromatic collinear triple with spacing 2t+1 in 20000 random trials")
    # Section 4 identity for a non-spherical 4-point set in the plane (three collinear points plus one)
    X = [(0.0, 0.0), (1.0, 0.0), (2.0, 0.0), (0.3, 1.1)]
    c = [None, -2.0, 1.0, 0.0]                     # x3 - x1 = 2(x2 - x1): (i) with c2=-2, c3=1
    b = sum(c[i] * (X[i][0] ** 2 + X[i][1] ** 2 - 0) for i in (1, 2, 3)) - sum(c[i] for i in (1, 2, 3)) * 0
    c = [None] + [ci / b for ci in c[1:]]
    cp = [-sum(c[1:])] + c[1:]
    for _ in range(100):
        t = random.uniform(1, 50); th = random.uniform(0, 6.3); dx, dy = random.uniform(-9, 9), random.uniform(-9, 9)
        pts = [(t * (p[0] * math.cos(th) - p[1] * math.sin(th)) + dx, t * (p[0] * math.sin(th) + p[1] * math.cos(th)) + dy) for p in X]
        assert abs(sum(ci * (p[0] ** 2 + p[1] ** 2) for ci, p in zip(cp, pts)) - t * t) < 1e-6 * t * t
    print("  Section 4 identity sum c'_i |t x_i + d|^2 = t^2 verified on rotated, dilated copies")

# ---------------------------------------------------------------- 1995_01
def check_95_01():
    s3 = math.sqrt(3)
    printed = {4: 0.577350269189626, 24: 0.174457630187010, 40: 0.129331793710034, 60: 0.102753265449690,
               7: 0.366025403784439, 17: 0.211324865405187, 49: 0.114520634618068}
    D = lambda k: k * (k + 1) // 2
    for k in range(1, 6):
        n = 4 * D(k)
        if n in printed:
            assert abs(1 / (2 * k - 2 + s3) - printed[n]) < 1e-14
        n = 2 * D(k + 1) + 2 * D(k) - 1
        if n in printed:
            assert abs(1 / (2 * k - 1 + s3) - printed[n]) < 1e-14
    print("  d(4D(k)) = 1/(2k-2+sqrt3) and d(2D(k+1)+2D(k)-1) = 1/(2k-1+sqrt3) match the printed 15-digit values")
    npk = {}
    for p in range(1, 40):
        for k in range(1, 40):
            v1 = D((k + 1) * (p + 1) - 2) + k
            assert v1 == D((k + 1) * p - 1) + (2 * p + 1) * D(k)
            if v1 <= 300:
                assert v1 not in npk
                npk[v1] = (p, k)
    lst = sorted(npk)
    assert lst == [4, 11, 12, 22, 24, 30, 37, 40, 56, 57, 58, 60, 79, 84, 93, 95, 106, 108, 112, 137, 138, 141, 144,
                   172, 174, 175, 180, 192, 196, 211, 220, 254, 255, 256, 258, 260, 264, 280]
    assert npk[255] == (7, 2) and npk[256] == (5, 3) and npk[254] == (11, 1) and npk[258] == (3, 5) and npk[260] == (2, 7)
    print("  formula (3): both expressions agree, (p,k) unique, list of n_p(k) <= 300 as printed")
    t = lambda n: (-3 + math.sqrt(8 * n + 1)) / 2
    for k in range(1, 30):
        assert abs(t(D(k)) - (k - 1)) < 1e-9
    big = 10 ** 6
    print(f"  Oler bound t(n) tight at triangular n; delta(4D(k)) -> {2*big-2+s3 - t(4*D(big)):.6f} (sqrt3-3/2 = {s3-1.5:.6f})")

BLOCKS = {'93_01': check_93_01, '93_02': check_93_02, '93_03': check_93_03, '93_04': check_93_04,
          '93_05': check_93_05, '94_01': check_94_01, '94_02': check_94_02, '94_04': check_94_04,
          '94_05': check_94_05, '95_01': check_95_01}

def long_graceful9():
    t0 = time.time(); s = graceful_search(4)
    print(f"  C_9: {len(s)} strict graceful labelings ({time.time()-t0:.0f}s)")

def long_sperner5():
    t0 = time.time(); print(f"  N(T,5) = {sperner_N(5)} ({time.time()-t0:.0f}s)")

if __name__ == '__main__':
    args = sys.argv[1:]
    if args == ['graceful9']:
        long_graceful9()
    elif args == ['sperner5']:
        long_sperner5()
    else:
        for name in (args or BLOCKS):
            print(f"[{name}]"); t0 = time.time(); BLOCKS[name](); print(f"  ({time.time()-t0:.1f}s)")
        print("all requested checks passed")
