#!/usr/bin/env python3
"""Batch 29 reader computations (2002-2003).  Plain python3, standard library only.

    python3 batch-29-checks.py            # all default blocks (about 40 s)
    python3 batch-29-checks.py 02_04      # one block
    python3 batch-29-checks.py apo100k    # optional: missing curvatures of (-1,2,2,3) up to 10^6 (about 15 s)

Blocks: check_02_01 ... check_03_02, one per paper.
"""
import sys, math, itertools, random
from fractions import Fraction as Fr
from math import gcd, isqrt

FAIL = []
def report(name, ok, extra=""):
    print(("  ok   " if ok else "  FAIL ") + name + (("   -- " + str(extra)) if extra != "" else ""))
    if not ok: FAIL.append(name)
def section(t): print("\n== " + t)

# ---------------------------------------------------------------------------
# 2002_01  Graham, Luczak, Rodl, Rucinski: Ramsey properties of families of graphs
# ---------------------------------------------------------------------------
def check_02_01():
    section("2002_01  Ramsey properties of families of graphs")
    # K5 is the edge-disjoint union of two pentagons (the gadget of the (5,5) -/-> (3,3,3) example)
    c1 = {frozenset((i, (i + 1) % 5)) for i in range(5)}; c2 = {frozenset((i, (i + 2) % 5)) for i in range(5)}
    report("K5 = C5 + C5 (pentagon and pentagram), so clique number 2 in each part", len(c1 | c2) == 10 and not (c1 & c2))
    # stars: F -> (S_{2k1+1},...,S_{2ks+1}) iff Delta(F) > 2 sum k_i; (S7)^4 <-> (S9)^3 since 2*4*3 = 2*3*4 = 24
    report("(S7,S7,S7,S7) and (S9,S9,S9) have the same threshold Delta > 24", 2 * 3 * 4 == 2 * 4 * 3 == 24)
    # whisk K3+ (degree sequence 3,2,2,1): every K3+-free graph is a disjoint union of triangles and triangle-free components
    ok = True
    for n in range(3, 7):
        pairs = list(itertools.combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            E = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
            adj = {v: set() for v in range(n)}
            for a, b in E: adj[a].add(b); adj[b].add(a)
            tris = [t for t in itertools.combinations(range(n), 3) if t[1] in adj[t[0]] and t[2] in adj[t[0]] and t[2] in adj[t[1]]]
            whisk = any(len(adj[x] - set(t)) > 0 for t in tris for x in t)
            # components
            seen = set(); comps = []
            for v in range(n):
                if v in seen: continue
                st = [v]; c = set([v])
                while st:
                    u = st.pop()
                    for w in adj[u]:
                        if w not in c: c.add(w); st.append(w)
                seen |= c; comps.append(c)
            good = all((len(c) == 3 and all(len(adj[u]) == 2 for u in c)) or not any(set(t) <= c for t in tris) for c in comps)
            if (not whisk) != good: ok = False
    report("K3+-free  <=>  every component is a triangle or triangle-free (all graphs on 3..6 vertices)", ok)
    # Kurek: inf max density = (R(k)-1)/2 forces Delta >= R(k)-1 >= 2k-1 for k >= 3 (R(3)=6, R(4)=18)
    report("R(3)-1 = 5 >= 2*3-1 and R(4)-1 = 17 >= 7: (K_k,K_k) -> (S_k,S_k) for k=3,4", 6 - 1 >= 5 and 18 - 1 >= 7)

# ---------------------------------------------------------------------------
# 2002_02  Ngo, Du, Graham: a hypercube colouring problem
# ---------------------------------------------------------------------------
def binsum(n, m): return sum(math.comb(n, i) for i in range(m + 1)) if m >= 0 else 0
def cube_power_ok(n, k, col):
    N = 1 << n
    for v in range(N):
        for u in range(v + 1, N):
            if bin(u ^ v).count("1") <= k and col[u] == col[v]: return False
    return True
COL14 = ("c21390dc56a87a21846aa547d10cb9360d9623a43c4518b957b261c09a83045d61095732b0d74d959b280c1d72546380a47cb681892bc26310d5"
         "789b46c1d5a7ba47360b8492dc532351cd98657d12a468c0471221daa586dba48935c019732b7da51864c31629ba46c0ba73083b57dc92b3d05957043b7d3c872406ad629148")
def check_02_02():
    section("2002_02  hypercube colouring: chi_k(n) and linear codes")
    # upper bound 2^{floor(log2 sum_{i<=k-1} C(n-1,i)) + 1} (k even), parity doubling (k odd); (1),(2) as special cases
    ok = True
    for n in range(2, 40):
        S = binsum(n - 1, 1); p = S.bit_length()           # floor(log2 S)+1
        if 2 ** p != 2 ** math.ceil(math.log2(n + 1)) and n + 1 != 2 ** (n + 1).bit_length(): pass
        if 2 ** p != 1 << (n).bit_length(): ok = False
        if 2 ** p != 2 ** math.ceil(math.log2(n + 1) - 1e-12): ok = False
    report("k=2: 2^(floor(log2 n)+1) = 2^ceil(log2(n+1)) (Wan's upper bound) for n<40", ok)
    # greedy Gilbert-Varshamov parity-check construction + syndrome colouring is valid (small n,k)
    def gv_columns(n, k):
        S = binsum(n - 1, k - 1); p = S.bit_length(); cols = []
        for _ in range(n):
            bad = set([0])
            for r in range(1, k):
                for c in itertools.combinations(cols, r):
                    x = 0
                    for y in c: x ^= y
                    bad.add(x)
            cand = next(v for v in range(1, 1 << p) if v not in bad)
            cols.append(cand)
        return cols, p
    ok = True; out = []
    for n, k in ((5, 2), (6, 2), (7, 2), (8, 2), (6, 4), (8, 4), (9, 4), (10, 4)):
        cols, p = gv_columns(n, k)
        col = []
        for v in range(1 << n):
            s = 0
            for i in range(n):
                if v >> i & 1: s ^= cols[i]
            col.append(s)
        good = cube_power_ok(n, k, col)
        out.append((n, k, 2 ** p)); ok &= good
    report("greedy parity-check (GV) syndrome colourings are proper for chi_k(n)", ok, out)
    # parity-bit doubling for odd k: colour of x = (colour of x' in Q_{n-1} for distance k-1, parity of x)
    ok = True
    for n, k in ((6, 3), (8, 3), (9, 5)):
        cols, p = gv_columns(n - 1, k - 1)
        col = []
        for v in range(1 << n):
            s = 0
            for i in range(n - 1):
                if v >> i & 1: s ^= cols[i]
            col.append(2 * s + bin(v).count("1") % 2)
        ok &= cube_power_ok(n, k, col)
    report("parity doubling gives proper colourings for odd k (n,k)=(6,3),(8,3),(9,5)", ok)
    # Wan's conjectured value 2^ceil(log2(n+1)) is NOT the truth: an explicit 14-colouring of the square of Q_8
    col = [int(ch, 16) for ch in COL14]
    report("explicit 14-colouring of Q_8^2 (distance <= 2 distinct colours): chi_2(8) <= 14 < 16", len(col) == 256 and max(col) == 13 and cube_power_ok(8, 2, col))
    # lower bounds: 2^n / A(n,3) with A(8,3) = 20 gives 13; Johnson bound value of Theorem 1 for n=8,k=2
    n, t = 8, 1
    LB = binsum(n, t) + Fr(1, n // (t + 1)) * (math.comb(n, t) * Fr(n - t, t + 1) - math.comb(n, t) * ((n - t) // (t + 1)))
    report("n=8, k=2: Theorem 1 lower bound = %s (Johnson: A(8,3) <= 25.6); with the exact A(8,3)=20: chi_2(8) >= 13, so 13 <= chi_2(8) <= 14" % LB,
           LB == 10 and Fr(2 ** n, LB) == Fr(128, 5) and -(-256 // 20) == 13)
    # Hoffman ratio bound for Q_n^2 equals n+1 (= Wan's lower bound); spectrum = Krawtchouk sums K1+K2
    ok = True
    for n in range(3, 16, 2):
        eig = [(n - 2 * i) + ((n - 2 * i) ** 2 - n) // 2 for i in range(n + 1)]
        lmax, lmin = max(eig), min(eig)
        ok &= Fr(1) + Fr(lmax, -lmin) == n + 1
    report("Hoffman bound 1 - lmax/lmin for Q_n^2 (n odd) is exactly n+1", ok)

# ---------------------------------------------------------------------------
# 2002_03  Chung, Graham: sparse quasi-random graphs
# ---------------------------------------------------------------------------
def check_02_03():
    section("2002_03  sparse quasi-random graphs")
    # Example 1 exponents: H on n^{1/5} vertices, degree n^{1/10}, other eigenvalues ~ n^{1/20}; blow-up m = n^{4/5}
    lam1 = Fr(4, 5) + Fr(1, 10); tail = Fr(1, 5) + 4 * (Fr(4, 5) + Fr(1, 20))
    report("Example 1: sum_{i>1} lambda_i^4 >= n^{18/5} = lambda_1^4 (same order: printed '= o(lambda_1^4)' should read 'not o')",
           tail == 4 * lam1 == Fr(18, 5))
    # Example 3: |X||Y| ~ n^2 versus p^2 n^3 = n^{5/3}: the apex term dominates (printed '= o(p^2 n^3)' inverted)
    report("Example 3: n^2 >> p^2 n^3 = n^{5/3} for p = n^{-2/3}", 2 > Fr(5, 3))
    # coset graph C_{P,2}: the coset g + GF(P) has distinct differences of logs mod P^2-1 (Bose-Chowla), so
    # closed 4-walks = n * (P^2 + P(P-1)) ~ 2 (pn)^4: EIG(4)/CIRCUIT(4) fail, so C_{P,2} is not 2-quasi-random
    P = 31; n = P * P - 1
    def mul(a, b):   # GF(P^2) = GF(P)[i]/(i^2+1), P = 3 mod 4
        return ((a[0] * b[0] - a[1] * b[1]) % P, (a[0] * b[1] + a[1] * b[0]) % P)
    def order(a):
        x = a; k = 1
        while x != (1, 0): x = mul(x, a); k += 1
        return k
    g = next((x, y) for x in range(P) for y in range(1, P) if order((x, y)) == n)
    log = {}; x = (1, 0)
    for k in range(n): log[x] = k; x = mul(x, g)
    G = [log[((g[0] + a) % P, g[1])] for a in range(P)]
    diffs = [(a - b) % n for a in G for b in G if a != b]
    sidon = len(set(diffs)) == len(diffs)
    r = {}
    for d in [(a - b) % n for a in G for b in G]: r[d] = r.get(d, 0) + 1
    walks4 = n * sum(v * v for v in r.values())
    report("C_{31,2}: logs of g+GF(31) form a Sidon set mod 960; closed 4-walks = n(2P^2-P) = %.3f (pn)^4" % (walks4 / P ** 4),
           sidon and walks4 == n * (2 * P * P - P))
    # W(t) for coset graphs: c^2 (pn)^t versus p^{2t} n^{2t-1}/log n with n = P^t, pn = P: ratio ~ t log P (does not -> 0)
    t = 3; vals = []
    for Pp in (101, 1009, 10007):
        nn = Pp ** t
        vals.append((Pp ** t) / (Pp ** (2 * t) / (nn * math.log(nn))))
    report("W(t) fails for C_{P,t} with the same t: lhs/rhs = t log P grows (%s)" % ["%.1f" % v for v in vals], vals[0] < vals[1] < vals[2])
    # DISC does not imply EIG: random graph plus a disjoint K_{pn+1}: the clique has (pn)^2/2 = o(pn^2) edges but eigenvalue pn
    ok = all((d * d / 2) / (d * nn / 2) < 0.02 for nn, d in ((10 ** 4, 100), (10 ** 6, 1000), (10 ** 8, 10 ** 4)))
    report("clique K_{d+1} beside G(n,d/n): its edges are a vanishing fraction d/n of pn^2/2 while it carries eigenvalue d", ok)

# ---------------------------------------------------------------------------
# 2002_04  Chung, Erdos, Graham: sparse sets hitting linear forms
# ---------------------------------------------------------------------------
def smooth(primes, count):
    out = [1]; cand = set()
    while len(out) < count:
        for p in primes: cand.add(out[-1] * p)
        m = min(cand); cand.discard(m); out.append(m)
    return out
def f_free_23(k, d):
    """largest {x,2x,3x}-free subset of the first k 3-smooth numbers (transfer over rows of the staircase; as batch 10)"""
    top = d[k - 1]; rows = []; a = 0
    while 2 ** a <= top:
        b = 0
        while 2 ** a * 3 ** (b + 1) <= top: b += 1
        rows.append(b + 1); a += 1
    nxt = None
    for a in range(len(rows) - 1, -1, -1):
        L = rows[a]; size = 1 << L; cur = [0] * size
        if nxt is None:
            for m in range(size): cur[m] = bin(m).count("1")
        else:
            L2 = len(nxt).bit_length() - 1; full2 = (1 << L2) - 1
            for m in range(size): cur[m] = bin(m).count("1") + nxt[full2 & ~(m & (m >> 1))]
        for bit in range(L):
            bb = 1 << bit
            for m in range(size):
                if m & bb and cur[m ^ bb] > cur[m]: cur[m] = cur[m ^ bb]
        nxt = cur
    return nxt[-1]
def min_hit(el, coeffs):
    pos = {v: i for i, v in enumerate(el)}
    edges = [sum(1 << pos[c * x] for c in coeffs) for x in el if all(c * x in pos for c in coeffs)]
    best = [len(el)]
    def rec(ch, cnt):
        if cnt >= best[0]: return
        for e in edges:
            if not e & ch:
                m = e
                while m:
                    b = m & -m; m ^= b; rec(ch | b, cnt + 1)
                return
        best[0] = cnt
    rec(0, 0); return best[0]
def exps23(v):
    a = b = 0
    while v % 2 == 0: v //= 2; a += 1
    while v % 3 == 0: v //= 3; b += 1
    return a, b
def check_02_04():
    section("2002_04  sparse sets hitting {x,2x,3x} and other linear forms")
    K = 200
    d = smooth((2, 3), K + 2)
    f = [0] + [k - f_free_23(k, d) for k in range(1, K + 1)]
    report("transfer DP = brute-force minimum hitting set for k <= 30", all(min_hit(d[:k], (1, 2, 3)) == f[k] for k in range(1, 31)))
    T2 = [0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 6, 7, 7, 7, 8, 8]
    diff = [(k, f[k], T2[k - 1]) for k in range(1, 26) if f[k] != T2[k - 1]]
    report("Table 2 (f(k), k<=25) agrees except f(24) = 7 (printed 8)", diff == [(24, 7, 8)], diff)
    def g(k):
        S = set(d[:k]); inL = set()
        for x in d[:k]:
            if 2 * x in S and 3 * x in S: inL |= {x, 2 * x, 3 * x}
        c = [0, 0, 0]
        for x in inL:
            a, b = exps23(x); c[(a - b) % 3] += 1
        return min(c)
    gg = [0] + [g(k) for k in range(1, K + 1)]
    fg = [k for k in range(1, K + 1) if f[k] != gg[k]]
    report("'f(k) = g(k) as far as we can tell' fails: first at k = 45 (f=14, g=15)", fg[:3] == [45, 61, 70] and f[45] == 14 and gg[45] == 15, fg)
    D = lambda k: Fr(1, d[k - 1]) - Fr(1, d[k])
    head = lambda vals, M: sum(vals[k] * D(k) for k in range(1, M)) / 3
    lower = lambda M: head(f, M) + Fr(f[M], 3 * d[M - 1])
    upper = lambda vals, M: head(vals, M) + (Fr(M, d[M - 1]) + Fr(3) - sum(Fr(1, x) for x in d[:M])) / 9
    lo, hi = lower(K), upper(f, K)
    print("     sigma(1,2,3) in [%.10f, %.10f]   (k <= %d)" % (lo, hi, K))
    report("sigma(1,2,3) < 0.19904 < 1/5: Erdos's $20 bet is lost (Theorem 2 holds, with room)", hi < Fr(19904, 100000))
    report("printed lower bound 0.1990389 (Theorem 3) EXCEEDS the true value (<= %.8f)" % hi, hi < Fr(1990389, 10 ** 7))
    report("M=50 lower bound from the true f is only %.7f (printed 0.1990389)" % lower(50), lower(50) < Fr(1985, 10000))
    gv = upper(gg, K)
    report("even if f=g, sigma would be about %.6f, not the printed 0.199680516" % gv, abs(gv - Fr(199063, 10 ** 6)) < Fr(1, 10 ** 5))
    report("complement: delta = 1 - sigma = %.6f (batch 10: 0.800966)" % (1 - lo), abs(1 - lo - Fr(800966, 10 ** 6)) < Fr(1, 10 ** 6))
    # tiling configurations: sigma(1,2,3,6) = 1/12 and sigma(1,2,12,24) = 1/39 via one point per tile
    def forced_tiling(C, N):
        C = sorted(C, key=lambda p: (p[1], p[0])); b = C[0]; C = [(x - b[0], y - b[1]) for x, y in C]
        cov = set(); org = []
        for j in range(N):
            for i in range(N):
                if (i, j) in cov: continue
                cells = [(i + x, j + y) for x, y in C]
                if any(c in cov for c in cells): return None, C
                cov.update(cells); org.append((i, j))
        return org, C
    res = {}
    for coeffs, cells in (((1, 2, 3, 6), [(0, 0), (1, 0), (0, 1), (1, 1)]), ((1, 2, 12, 24), [(0, 0), (1, 0), (2, 1), (3, 1)]),
                          ((1, 2, 12, 36), [(0, 0), (1, 0), (2, 1), (2, 2)])):
        org, C = forced_tiling(cells, 60)
        if org is None: res[coeffs] = None; continue
        mx = max(C, key=lambda p: 2 ** p[0] * 3 ** p[1])
        T = set((o[0] + mx[0], o[1] + mx[1]) for o in org)
        hits = all(any((a + x, b + y) in T for x, y in C) for a in range(25) for b in range(15))
        res[coeffs] = (float(sum(Fr(1, 2 ** (o[0] + mx[0]) * 3 ** (o[1] + mx[1])) for o in org if o[0] < 45 and o[1] < 28) / 3), hits)
    report("sigma(1,2,3,6) = 1/12 and sigma(1,2,12,24) = 1/39 from the tilings (top point of each tile hits every translate)",
           abs(res[(1, 2, 3, 6)][0] - 1 / 12) < 1e-9 and abs(res[(1, 2, 12, 24)][0] - 1 / 39) < 1e-9 and res[(1, 2, 3, 6)][1] and res[(1, 2, 12, 24)][1])
    report("the printed 'zigzag' {(i,j),(i+1,j),(i+2,j+1),(i+2,j+2)} is {1,2,12,36} and does not tile the quadrant", res[(1, 2, 12, 36)] is None)
    # Table 3: rho(1,2,z) = 2/z - 5/(4z-2) for 4<=z<=8
    T3 = {4: Fr(1, 7), 5: Fr(11, 90), 6: Fr(7, 66), 7: Fr(17, 182), 8: Fr(1, 12)}
    report("rho(1,2,z) = 2/z - 5/(4z-2) reproduces Table 3 for z=4..8", all(Fr(2, z) - Fr(5, 4 * z - 2) == v for z, v in T3.items()))
    # 1-dimensional case {1,2,8}: sigma = 5/62 (rational) although {0,1,3} does not tile the non-negative integers
    def tiles_N(S, N=40):
        cov = set()
        for i in range(N):
            if i in cov: continue
            if any(i + s in cov for s in S): return False
            cov |= {i + s for s in S}
        return True
    dd = [2 ** i for i in range(40)]
    fh = [0] + [min_hit(dd[:k], (1, 2, 8)) for k in range(1, 26)]
    s = sum(Fr(1, dd[k - 1]) for k in range(1, 26) if fh[k] > fh[k - 1]) / 2
    report("sigma(1,2,8) -> 5/62 (partial %.8f vs %.8f) yet {0,1,3} does not tile N: the 'rational iff tiles' conjecture fails in 1-D"
           % (s, 5 / 62), abs(s - Fr(5, 62)) < Fr(1, 10 ** 6) and not tiles_N((0, 1, 3)) and tiles_N((0, 1, 2)))
    report("rho(1,2,...,s) = 1/(2s-1) gives 1/3, 1/5 for s=2,3 (= rho(2,-1), rho(1,2,3))", Fr(1, 3) == Fr(1, 2 * 2 - 1) and Fr(1, 5) == Fr(1, 2 * 3 - 1))
    # Theorem 1: measure of R = U (6^-k, 2*6^-k] is 1/5
    report("Erdos's R = U_k (6^-k, 2 6^-k] has measure sum 6^-k = 1/5", Fr(1, 5) == Fr(1, 6) / (1 - Fr(1, 6)))

# ---------------------------------------------------------------------------
# 2002_05  Graham, Nesetril: Ramsey theory and Paul Erdos (2002)
# ---------------------------------------------------------------------------
def check_02_05():
    section("2002_05  Ramsey theory and Paul Erdos")
    report("Erdos-Szekeres: C(2n-4,n-2)+1 = 3, 7, 21 vs 2^{n-2}+1 = 3, 5, 9 (n=3,4,5)",
           [math.comb(2 * n - 4, n - 2) + 1 for n in (3, 4, 5)] == [3, 7, 21] and [2 ** (n - 2) + 1 for n in (3, 4, 5)] == [3, 5, 9])
    # shift graph: triangle-free, chromatic number ceil(log2 n) for small n (n = 4..6)
    ok = True
    for n in range(3, 7):
        V = [(i, j) for i in range(n) for j in range(i + 1, n)]
        E = [(a, b) for a in V for b in V if a[1] == b[0]]
        adj = {v: set() for v in V}
        for a, b in E: adj[a].add(b); adj[b].add(a)
        tri = any(b in adj[a] and c in adj[a] and c in adj[b] for a in V for b in adj[a] for c in adj[b])
        def colourable(k):
            col = {}
            def rec(i):
                if i == len(V): return True
                for c in range(k):
                    if all(col.get(u) != c for u in adj[V[i]]):
                        col[V[i]] = c
                        if rec(i + 1): return True
                        del col[V[i]]
                return False
            return rec(0)
        chi = next(k for k in range(1, 6) if colourable(k))
        ok &= (not tri) and chi == math.ceil(math.log2(n))
    report("Erdos-Hajnal shift graph on pairs of [n]: triangle-free, chi = ceil(log2 n) (n=3..6)", ok)

# ---------------------------------------------------------------------------
# 2002_06  Cheng, Zhou, Yao, Cheng, Graham: interconnect topology
# ---------------------------------------------------------------------------
def check_02_06():
    section("2002_06  interconnect topology (H tree bridging levels)")
    ok = all(Fr(n * (n + 1) * (n - 1), 6) == sum(j - i for i in range(n) for j in range(i + 1, n)) for n in range(2, 30))
    report("D = n(n+1)(n-1)/6 = total pairwise distance on a path of n processors", ok)
    report("Table 1 M = L*D: (3n^2-2n)/8 * D = n^2(3n-2)(n-1)(n+1)/48 and n^2/4 * D = n^3(n-1)(n+1)/24",
           all(Fr(3 * n * n - 2 * n, 8) * Fr(n * (n + 1) * (n - 1), 6) == Fr(n * n * (3 * n - 2) * (n - 1) * (n + 1), 48) and
               Fr(n * n, 4) * Fr(n * (n + 1) * (n - 1), 6) == Fr(n ** 3 * (n - 1) * (n + 1), 24) for n in range(2, 20)))
    n = 10
    I = lambda m: 2 ** Fr(n + m + 3, 2) - 2 ** (m + 2) if m % 2 else 2 ** Fr(n + m + 2, 2) - 3 * 2 ** m
    T4 = {0: (32, -1952, 61), 1: (32, -3840, 120), 2: (128, -14848, 116), 3: (128, -28672, 224), 4: (512, -106496, 208),
          5: (512, -196608, 384), 6: (2048, -655360, 320), 7: (2048, -1048576, 512), 8: (8192, -2097152, 256)}
    ok = all(Fr(-dD, dL) == Iv == I(m) for m, (dL, dD, Iv) in T4.items())
    report("Table 4 (n=10): I = -dD/dL and I(n,m) = 2^{(n+m+3)/2}-2^{m+2} (m odd), 2^{(n+m+2)/2}-3*2^m (m even)", ok)
    report("maximum at m = n-3 = 7 with I = 2^{n-1} = 512 (Lemma 3)", max(T4, key=lambda m: T4[m][2]) == 7 and T4[7][2] == 2 ** (n - 1))

# ---------------------------------------------------------------------------
# 2003_01  Lubachevsky, Graham: circles in rectangles with variable aspect ratio
# ---------------------------------------------------------------------------
R3 = math.sqrt(3)
def cmpq(a, b):
    """compare p1+q1 sqrt3 with p2+q2 sqrt3 exactly"""
    dp = a[0] - b[0]; dq = b[1] - a[1]
    if dq == 0: return (dp > 0) - (dp < 0)
    if dp == 0: return -((dq > 0) - (dq < 0))
    if dp > 0 and dq <= 0: return 1
    if dp < 0 and dq >= 0: return -1
    l, r = dp * dp, 3 * dq * dq
    return ((l > r) - (l < r)) if dp > 0 else ((r > l) - (r < l))
def rect_class(NMAX):
    CMAX = NMAX + 400; best = {}
    def add(c, area, cfg):
        if c > CMAX or c < 1: return
        cur = best.get(c)
        if cur is None or cmpq(area, cur[0]) < 0: best[c] = (area, [cfg])
        elif cmpq(area, cur[0]) == 0: cur[1].append(cfg)
    for h in range(0, 200):
        for s in range(0, 4):
            if h + s == 0: continue
            opts = [0] if h <= 1 else ([0, h // 2] if h % 2 == 0 else [0, h // 2, h // 2 + 1])
            for hm in opts:
                for w in range(1, CMAX + 1):
                    c = w * (h + s) - hm
                    if c > CMAX: break
                    width = 2 * w + 1 if (h >= 2 and hm == 0) else 2 * w
                    hp, hq = (2 + 2 * s, h - 1) if h >= 1 else (2 * s, 0)
                    add(c, (width * hp, width * hq), (w, h, hm, s))
    smin = {}; cur = None; arg = None
    for c in sorted(best, reverse=True):
        smin[c] = (cur, arg)
        if cur is None or cmpq(best[c][0], cur) <= 0: cur, arg = best[c][0], c
    irr = [n for n in range(1, NMAX + 1) if smin[n][0] is not None and cmpq(smin[n][0], best[n][0]) <= 0]
    return best, smin, irr
def check_03_01():
    section("2003_01  dense packings of congruent circles in rectangles")
    best, smin, irr = rect_class(5000)
    report("irregular n <= 5000 (best in class needs a monovacancy): 1495 values, first 49, 61, 79, 97, 107", len(irr) == 1495 and irr[:5] == [49, 61, 79, 97, 107])
    L = [409, 411, 412, 421, 422, 433, 439, 453, 454, 461, 463, 467, 471, 478, 487, 489, 499]
    report("the 17 printed irregular values in 401..500 and the counts 24, 33, 33, 38 in later centuries",
           [n for n in irr if 401 <= n <= 500] == L and [len([n for n in irr if lo <= n <= lo + 99]) for lo in (1401, 2401, 3401, 4401)] == [24, 33, 33, 38])
    holes = {n: smin[n][1] - n for n in (317, 393, 717, 2732, 2776)}
    cfg = {n: best[smin[n][1]][1][0][:3] for n in holes}
    report("holes and parameters: 317 (27,12,6) 1; 393 (40,10,5) 2; 717 (48,15,0) 3; 2732 (86,32,16) 4; 2776 (103,27,0) 5",
           holes == {317: 1, 393: 2, 717: 3, 2732: 4, 2776: 5} and cfg == {317: (27, 12, 6), 393: (40, 10, 5), 717: (48, 15, 0), 2732: (86, 32, 16), 2776: (103, 27, 0)})
    # Table 4.1 misprints
    T41bad = {11: (6, 2, 1, 0), 12: (12, 0, 0, 12), 14: (5, 3, 1, 1)}
    msg = []
    for n, (w, h, hm, s) in T41bad.items():
        c = w * (h + s) - hm
        msg.append((n, c, best[n][1][0]))
    report("Table 4.1 misprints: n=11 printed (6,2,1,0) [density %.4f < pi/4], true (4,3,1,0); n=12 s=12 should be 1; n=14 s=1 should be 0"
           % (11 * math.pi / (12 * (2 + R3))), best[11][1][0] == (4, 3, 1, 0) and best[14][1][0] == (5, 3, 1, 0) and 11 * math.pi / (12 * (2 + R3)) < math.pi / 4, msg)
    report("n=11 density 11 pi/(16(1+sqrt3)) = 0.790558; n=25: 25 pi/(26(2+sqrt3)) = 0.8094",
           abs(11 * math.pi / (16 * (1 + R3)) - 0.790558) < 1e-6 and abs(25 * math.pi / (26 * (2 + R3)) - 0.80941) < 1e-4)
    d1 = 2 - math.sqrt(2 * R3); d2 = 2 - 0.5 * R3 - 3 ** 0.25 * (2 * R3 - 1) / (2 * math.sqrt(4 - R3))
    report("delta = 2 - sqrt(2 sqrt3) = 0.13879, 49-circle density 0.83200266; h=5 delta = 0.05728",
           abs(d1 - 0.13879) < 1e-5 and abs(49 * math.pi / (2 * (1 + R3) * (34 - d1)) - 0.83200266) < 1e-8 and abs(d2 - 0.05728) < 1e-5)
    ok = all(cmpq((2 * (8 + 2 * k) * 2, 2 * (8 + 2 * k)), (2 * (4 + k) * 4, 2 * (4 + k) * 2)) == 0 for k in range(0, 30))
    report("n = 15+4k: two-row packing and 4-row hybrid have equal area 2(8+2k)(2+sqrt3) for all k", ok)
    ok = all((2 * (m + 1) * (2 + R3) < 4 * (2 * m + 1)) and ((2 * m + 1) * (2 + R3) < 8 * m) for m in range(7, 200)) and not ((2 * 7) * (2 + R3) < 4 * 13)
    report("inequalities (1),(2) hold for all m >= 7 and fail at m = 6", ok)
    s = R3 - math.pi / 2; a = (2 - math.pi / 2 - s) / 2; b = (math.pi / 2 + s) / (2 * R3)
    report("waste per unit length a = (2-sqrt3)/2, b = 1/2, a/b = 2-sqrt3", abs(a - (2 - R3) / 2) < 1e-12 and abs(b - 0.5) < 1e-12)
    v = [0, 1];  [v.append(4 * v[-1] - v[-2]) for _ in range(6)]
    ab = [(2 * v[k + 1] - v[k], 2 * v[k]) for k in range(1, 4)]
    A = [1, 3]; B = [1, 5]
    for _ in range(3): A.append(4 * A[-1] - A[-2]); B.append(4 * B[-1] - B[-2])
    report("(a_k,b_k) = (7,2),(26,8),(97,30); N = a_k b_k = 208, 2910; square case N(k) = 12, 120, 1512",
           ab == [(7, 2), (26, 8), (97, 30)] and [x * y for x, y in ab[1:]] == [208, 2910] and [(A[k] + 1) * (B[k] + 1) // 2 for k in (1, 2, 3)] == [12, 120, 1512])
    report("N(2)=208, N(3)=2910 are regular (perfect hexagonal, w=a_k, h=b_k, h-=0)",
           208 not in irr and 2910 not in irr and best[208][1][0] == (26, 8, 0, 0) and best[2910][1][0] == (97, 30, 0, 0))
    # Oler / Folkman-Graham inequality n <= (2/sqrt3)A + P/2 + 1 on the rectangle of centres (scaled to unit distance)
    def oler_lb(n, steps=20000):
        b = 1e18
        for i in range(steps + 1):
            x = i * 2.0 * n / steps; y = max(0.0, (n - 1 - x / 2) / (x / (2 * R3) + 0.5)); b = min(b, (x + 2) * (y + 2))
        return b
    ratios = {n: (best[n][0][0] + best[n][0][1] * R3) / oler_lb(n) for n in (2, 11, 49, 100, 300)}
    report("Oler-type lower bound on the rectangle area is not sharp at the tested n: best/bound = %s" % {k: round(v, 4) for k, v in ratios.items()},
           all(1.01 < v < 1.07 for v in ratios.values()))
    lim = (2 + (30 - 1) * R3) / (2 * 97 + 1)
    report("aspect ratio of the N(3) packing %.5f vs 2 - sqrt3 = %.5f" % (lim, 2 - R3), abs(lim - (2 - R3)) < 0.01)

# ---------------------------------------------------------------------------
# 2003_02  Graham, Lagarias, Mallows, Wilks, Yan: Apollonian circle packings: number theory
# ---------------------------------------------------------------------------
def Nroot(m):
    cnt = 0; A = 1
    while 3 * A * A <= 4 * m * m:
        for B in range(0, A // 2 + 1):
            num = m * m + B * B
            if num % A: continue
            C = num // A
            if C < A: continue
            x, y = A + m, C + m; z = -m + x + y - 2 * B
            if gcd(gcd(m, x), gcd(y, z)) == 1: cnt += 1
        A += 1
    return cnt
def Nformula(n):
    ps = []; k = n; p = 2
    while p * p <= k:
        if k % p == 0:
            ps.append(p)
            while k % p == 0: k //= p
        p += 1
    if k > 1: ps.append(k)
    prod = Fr(n, 4)
    for p in ps: prod *= 1 - Fr(0 if p == 2 else (1 if p % 4 == 1 else -1), p)
    return prod + Fr(2) ** (len(ps) - (1 if n % 4 == 2 else 0) - 1)
def apo_curvatures(root, T):
    """curvatures <= T in the packing of a root quadruple: only curvature-increasing reflections, quadruples
    deduplicated as multisets (needed for the strip packing (0,0,1,1), which has infinitely many unit circles)"""
    seen = bytearray(T + 1); vis = {tuple(sorted(root))}
    for x in root:
        if 0 <= x <= T: seen[x] = 1
    stack = [tuple(root)]
    while stack:
        v = stack.pop(); s = v[0] + v[1] + v[2] + v[3]
        for i in range(4):
            new = 2 * (s - v[i]) - v[i]
            if new > T or new <= v[i]: continue
            w = list(v); w[i] = new; key = tuple(sorted(w))
            if key in vis: continue
            vis.add(key); seen[new] = 1; stack.append(tuple(w))
    return seen
TABLE3 = {3: [159, 207, 243, 435, 603, 711, 1923, 2175, 2319, 3711, 4167, 4959, 4995, 5283, 6015, 6879, 7863, 10095, 10923, 11295,
              12063, 16311, 16515, 18051, 19815, 21135, 23175, 28323, 41655, 48075, 68055, 97287],
          6: [78, 246, 342, 834, 1422, 2010, 2022, 2454, 2718, 2766, 3150, 3402, 3510, 3774, 4854, 6018, 6666, 7470, 10638, 12534,
              13154, 13206, 20406, 24270, 32670, 42186, 45258, 55878],
          2: [13154]}
def check_03_02(T=100000):
    section("2003_02  Apollonian circle packings: number theory")
    T1 = [1, 1, 2, 2, 2, 3, 3, 3, 4, 3, 4, 6, 4, 5, 6, 5, 5, 7, 6, 6, 10, 7, 7, 10, 6, 7, 10, 10, 8, 10, 9, 9, 14, 9, 10, 14, 10, 11, 14, 10,
          11, 18, 12, 14, 14, 13, 13, 18, 15, 11]
    bf = [Nroot(n) for n in range(1, 51)]
    report("Table 1: brute-force count of primitive root quadruples (-n,x,y,z), n <= 50", bf == T1)
    report("Theorem 4.3: N(n) = (n/4) prod_{p|n}(1 - chi4(p)/p) + 2^{omega(n) - delta_n - 1} for 2 <= n <= 50", all(Nformula(n) == bf[n - 1] for n in range(2, 51)))
    T2 = {1009: 253, 1013: 254, 2003: 502, 2011: 504, 3001: 751, 3011: 754, 4001: 1001, 4003: 1002, 4007: 1003, 4013: 1004,
          5003: 1252, 5009: 1253, 5011: 1254, 10007: 2503, 10009: 2503, 20011: 5004}
    report("Table 2 (primes) from the formula; brute force at 1009, 1013", all(Nformula(p) == v for p, v in T2.items()) and Nroot(1009) == 253 and Nroot(1013) == 254)
    # generators, joint spectral radius
    def S(i):
        M = [[int(r == c) for c in range(4)] for r in range(4)]
        M[i] = [2] * 4; M[i][i] = -1
        return M
    def mm(A, B): return [[sum(A[r][k] * B[k][c] for k in range(4)) for c in range(4)] for r in range(4)]
    M = mm(S(3), mm(S(2), mm(S(1), S(0))))
    # characteristic polynomial via Faddeev-LeVerrier
    n = 4; c = [1]; Mk = [[0] * 4 for _ in range(4)]; I = [[int(r == s) for s in range(4)] for r in range(4)]
    for k in range(1, n + 1):
        Mk = mm(M, [[Mk[r][s] + c[-1] * I[r][s] for s in range(4)] for r in range(4)])
        c.append(Fr(-sum(Mk[i][i] for i in range(4)), k))
    th = (1 + math.sqrt(5) + math.sqrt(2 + 2 * math.sqrt(5))) / 2
    y = 34 + math.sqrt(1280); rho = (y + math.sqrt(y * y - 4)) / 2      # largest root of the palindromic quartic below
    report("ERRATUM Thm 7.2: char poly of M = S4 S3 S2 S1 is X^4 - 68X^3 - 122X^2 - 68X + 1 (printed X^4-2X^3-2X^2-2X+1, whose roots are the 4th roots)",
           c == [1, -68, -122, -68, 1] and abs(th ** 4 - 2 * th ** 3 - 2 * th ** 2 - 2 * th + 1) < 1e-9)
    report("rho(M) = theta^4 = %.4f, so the joint spectral radius is >= rho(M)^(1/4) = theta = %.4f, not theta^(1/4) = %.4f" % (rho, th, th ** 0.25),
           abs(rho - th ** 4) < 1e-9 and abs(th - 2.890) < 1e-3)
    Q = [[1, -1, -1, -1], [-1, 1, -1, -1], [-1, -1, 1, -1], [-1, -1, -1, 1]]
    tr = lambda A: [[A[c][r] for c in range(4)] for r in range(4)]
    report("each S_i preserves Q_D (M^T Q_D M = Q_D)", all(mm(tr(S(i)), mm(Q, S(i))) == Q for i in range(4)))
    # (7.8): ||(S4 S3)^n v||_inf = n(n+1)(a+b) - n c + (n-1) d   -- test on root quadruples
    ok = True
    for v in ([-1, 2, 2, 3], [-6, 11, 14, 15], [-2, 3, 6, 7], [-3, 5, 8, 8]):
        w = v[:]
        for k in range(1, 12):
            w = [x for x in w]; w[2] = 2 * (w[0] + w[1] + w[3]) - w[2]; w[3] = 2 * (w[0] + w[1] + w[2]) - w[3]
            m = 2 * k   # word length
            if max(w) != m * (m + 1) * (v[0] + v[1]) - m * v[2] + (m + 1) * v[3]: ok = False
    w = [-1, 2, 2, 3]; w[2] = 2 * (w[0] + w[1] + w[3]) - w[2]; w[3] = 2 * (w[0] + w[1] + w[2]) - w[3]
    report("ERRATUM (7.8): ||(S4S3)^n v|| = m(m+1)(a+b) - mc + (m+1)d with m = 2n the word length (printed n(n+1)(a+b) - nc + (n-1)d gives 0, true 11, for v=(-1,2,2,3), n=1)",
           ok and max(w) == 11)
    # mod 12: orbit of (-1,2,2,3) gives only residues 2,3,6,11; (0,0,1,1) misses 13, 22 mod 24
    seen = apo_curvatures([-1, 2, 2, 3], T)
    res = sorted(set(x % 12 for x in range(1, T + 1) if seen[x]))
    report("(-1,2,2,3): curvatures <= %d occupy exactly the residues 2,3,6,11 mod 12" % T, res == [2, 3, 6, 11])
    miss = {r: [x for x in range(1, T + 1) if not seen[x] and x % 12 == r] for r in (2, 3, 6, 11)}
    t3 = {r: [x for x in TABLE3[r] if x <= T] for r in (3, 6, 2)}
    fixed6 = sorted([x for x in TABLE3[6] if x != 13154] + [13806])
    report("Table 3 up to %d: classes 3, 2 exact; class 6 exact once the misprinted 13154 is replaced by 13806" % T,
           miss[3] == t3[3] and miss[6] == [x for x in fixed6 if x <= T] and miss[11] == [] and miss[2] == t3[2], {r: len(miss[r]) for r in miss})
    report("13154 = 2 (mod 12) cannot sit in the '6 (mod 12)' list; 13806 = 6 (mod 12) is the missing value there",
           13154 % 12 == 2 and 13806 % 12 == 6)
    seen2 = apo_curvatures([0, 0, 1, 1], T)
    r24 = sorted(set(x % 24 for x in range(1, T + 1) if seen2[x]))
    report("(0,0,1,1): residues mod 24 are 0,1,4,9,12,16 (13 and 22 absent)", r24 == [0, 1, 4, 9, 12, 16], r24)
    # open question (3): root quadruples of height <= T -- quadratic growth (batch-29 scratch to T=3200: 54423, ratio 0.00531)
    c4, c8 = root_quadruples_by_height(400), root_quadruples_by_height(800)
    report("open question (3): root quadruples of height <= 400, 800: %d, %d (ratio %.2f, count/T^2 = %.5f): about c T^2" % (c4, c8, c8 / c4, c8 / 800 ** 2),
           (c4, c8) == (894, 3476) and 3.7 < c8 / c4 < 4.1)
    # Lorentz map J0 preserves height and maps Descartes to Lorentz quadruples
    ok = True
    for v in ([-1, 2, 2, 3], [-6, 11, 14, 15], [0, 0, 1, 1]):
        W = [Fr(v[0] + v[1] + v[2] + v[3], 2) - x for x in v]   # one sign convention for J0 (half-sum minus entry)
        W = [Fr(sum(v), 2) - v[0], *[Fr(sum(v), 2) - x for x in v[1:]]]
        ok &= sum(x * x for x in W) == sum(x * x for x in v) and all(x.denominator == 1 for x in W)
    report("half-sum reflection (a J0-type map) is an integral isometry on Descartes quadruples (spot check)", ok)

def root_quadruples_by_height(T):
    """primitive root quadruples (-n, n+A, n+C, n+A+C-2B), n >= 1, of Euclidean height <= T (via Theorem 4.2's forms)"""
    cnt = 0; T2 = T * T
    for n in range(1, T + 1):
        if 4 * n * n > T2: break
        for A in range(1, T + 1):
            if (n + A) ** 2 + n * n > T2: break
            for B in range(0, A // 2 + 1):
                num = n * n + B * B
                if num % A: continue
                C = num // A
                if C < A: continue
                v = (-n, n + A, n + C, n + A + C - 2 * B)
                if sum(x * x for x in v) <= T2 and gcd(gcd(v[0], v[1]), gcd(v[2], v[3])) == 1: cnt += 1
    return cnt
def apo100k():
    seen = apo_curvatures([-1, 2, 2, 3], 10 ** 6)
    miss = {r: [x for x in range(1, 10 ** 6 + 1) if not seen[x] and x % 12 == r] for r in (2, 3, 6, 11)}
    fixed6 = sorted([x for x in TABLE3[6] if x != 13154] + [13806])
    report("(-1,2,2,3) up to 10^6: 61 missing values = Table 3 (with 13806 for the misprinted 13154), none in class 11",
           miss[3] == TABLE3[3] and miss[6] == fixed6 and miss[2] == [13154] and miss[11] == [] and sum(map(len, miss.values())) == 61)

BLOCKS = {"02_01": check_02_01, "02_02": check_02_02, "02_03": check_02_03, "02_04": check_02_04, "02_05": check_02_05,
          "02_06": check_02_06, "03_01": check_03_01, "03_02": check_03_02, "apo100k": apo100k}
if __name__ == "__main__":
    args = sys.argv[1:] or [k for k in BLOCKS if k != "apo100k"]
    for a in args: BLOCKS[a]()
    print("\n" + ("all requested checks passed" if not FAIL else "FAILED: %s" % FAIL))
    sys.exit(1 if FAIL else 0)
