#!/usr/bin/env python3
"""Batch 38 computations (reader: opus-5.5).

Papers: 2016_04_cover, 2016_05_worst_case (+2014_04_bradley), 2016_06_horseshoe,
2017_01_cards, 2017_02_drop_poly, 2017_03_parking, 2017_04_Euclidean.

Plain python3, standard library only.  Run all blocks:  python3 batch-38-checks.py
Run one block:  python3 batch-38-checks.py 16_06
Each block prints what it verified; the script exits 0 and ends with
'ALL BATCH-38 CHECKS PASSED' only if every assertion holds.
"""
import sys, itertools, random, math, os, re, difflib
from fractions import Fraction as F
from math import comb, factorial
from functools import lru_cache
from collections import Counter, defaultdict

random.seed(38)

def falling(x, k, t=1):
    r = 1
    for i in range(k):
        r *= (x - i * t)
    return r

def binomF(x, n):
    """binomial(x, n) for arbitrary (Fraction) x, integer n>=0."""
    r = F(1)
    for i in range(n):
        r = r * (x - i) / (i + 1)
    return r

def perms_sign(p):
    n = len(p); seen = [False] * n; s = 1
    for i in range(n):
        if not seen[i]:
            j = i; L = 0
            while not seen[j]:
                seen[j] = True; j = p[j]; L += 1
            if L % 2 == 0:
                s = -s
    return s

def det(M):
    n = len(M); A = [[F(v) for v in row] for row in M]; d = F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return F(0)
        if p != c:
            A[c], A[p] = A[p], A[c]; d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            for k in range(c, n):
                A[r][k] -= f * A[c][k]
    return d

def perm_(M):
    n = len(M); s = 0
    for p in itertools.permutations(range(n)):
        pr = 1
        for i in range(n):
            pr *= M[i][p[i]]
        s += pr
    return s

# ---------------------------------------------------------------- 16_04
def partial_injections(n):
    """all partial injections s: dict u->v (edge u->v used in a path-cycle cover)."""
    res = []
    def rec(u, used, cur):
        if u == n:
            res.append(dict(cur)); return
        rec(u + 1, used, cur)
        for v in range(n):
            if v not in used:
                cur[u] = v; used.add(v)
                rec(u + 1, used, cur)
                del cur[u]; used.discard(v)
    rec(0, set(), {})
    return res

def cover_stats(s, n):
    """number of paths and cycles of the path-cycle cover given by partial injection s."""
    paths = n - len(s)
    seen = set(); cycles = 0
    for u in s:
        if u in seen:
            continue
        # walk forward
        path = []; x = u
        while x in s and x not in seen and x not in path:
            path.append(x); x = s[x]
        if x in path:
            # cycle found starting at index of x
            idx = path.index(x)
            cyc = path[idx:]
            cycles += 1
            seen.update(cyc)
        seen.update(path)
    # recount cycles robustly
    cyc = 0; vis = set()
    for u in s:
        if u in vis:
            continue
        x = u; trail = []
        while x in s and x not in vis and x not in trail:
            trail.append(x); x = s[x]
        if x in trail:
            cyc += 1
        vis.update(trail)
    return paths, cyc

_PI_CACHE = {}
def PI(n):
    if n not in _PI_CACHE:
        L = []
        for s in partial_injections(n):
            p, c = cover_stats(s, n)
            L.append((s, p, c))
        _PI_CACHE[n] = L
    return _PI_CACHE[n]

def Ct_cover(M, x, y, t=1):
    """C_t(M;x,y) = sum over path-cycle covers S of x^{#pi,t} y^{#sigma} w(S)."""
    n = len(M); tot = 0
    for s, p, c in PI(n):
        w = 1
        for u, v in s.items():
            w *= M[u][v]
            if w == 0:
                break
        if w == 0:
            continue
        tot += w * falling(x, p, t) * y ** c
    return tot

def cdij(M):
    n = len(M); c = defaultdict(int)
    for s, p, cy in PI(n):
        w = 1
        for u, v in s.items():
            w *= M[u][v]
        if w:
            c[(p, cy)] += w
    return dict(c)

def C_delcon(M, x, y, order_seed=None, t=1):
    """Definition 1 (matrix deletion/contraction); random choice of entry if order_seed given."""
    n = len(M)
    nz = [(u, v) for u in range(n) for v in range(n) if M[u][v] != 0]
    if not nz:
        return falling(x, n, t)
    if order_seed is not None:
        rnd = random.Random(order_seed + n * 131 + len(nz))
        u, v = rnd.choice(nz)
    else:
        u, v = nz[0]
    a = M[u][v]
    Md = [row[:] for row in M]; Md[u][v] = 0
    # contraction: replace row u by row v, delete row v and column v
    Mc = [row[:] for row in M]
    Mc[u] = M[v][:]
    keep = [i for i in range(n) if i != v]
    Mc = [[Mc[i][j] for j in keep] for i in keep]
    if u != v:
        return C_delcon(Md, x, y, order_seed, t) + a * C_delcon(Mc, x, y, order_seed, t)
    else:
        return C_delcon(Md, x, y, order_seed, t) + a * y * C_delcon(Mc, x, y, order_seed, t)

# --- symmetric functions in the power-sum basis (formal variables X_k=p_k(x), Y_k=p_k(y))
def sp_mul(a, b):
    r = defaultdict(F)
    for ma, ca in a.items():
        for mb, cb in b.items():
            m = tuple(sorted(ma + mb))
            r[m] += ca * cb
    return {m: c for m, c in r.items() if c != 0}

def sp_add(a, b, s=1):
    r = defaultdict(F)
    for m, c in a.items():
        r[m] += c
    for m, c in b.items():
        r[m] += s * c
    return {m: c for m, c in r.items() if c != 0}

def sp_scale(a, s):
    return {m: c * s for m, c in a.items() if c * s != 0}

def set_partitions(items):
    items = list(items)
    if not items:
        yield []
        return
    first = items[0]
    for rest in set_partitions(items[1:]):
        for i in range(len(rest)):
            yield rest[:i] + [[first] + rest[i]] + rest[i + 1:]
        yield [[first]] + rest

def mtilde_p(weights, var='X', scale_inv_t=None):
    """m~_alpha in power sums: sum over set partitions sigma of the atoms of
    mu(0,sigma) prod_B p_{sum w}.  If scale_inv_t is given, each p_k(x) is replaced by
    p_k(x)/t (plethystic x/t)."""
    res = defaultdict(F)
    for sig in set_partitions(range(len(weights))):
        mu = F(1); mon = []
        for B in sig:
            b = len(B)
            mu *= (-1) ** (b - 1) * factorial(b - 1)
            mon.append((var, sum(weights[i] for i in B)))
            if scale_inv_t is not None:
                mu /= scale_inv_t
        res[tuple(sorted(mon))] += mu
    return {m: c for m, c in res.items() if c != 0}

def cycles_of(s):
    vis = set(); cyc = []
    for u in s:
        if u in vis:
            continue
        x = u; trail = []
        while x in s and x not in vis and x not in trail:
            trail.append(x); x = s[x]
        if x in trail:
            cyc.append(trail[trail.index(x):])
        vis.update(trail)
    return cyc

def paths_of(s, n):
    # path blocks: vertices not on cycles, grouped by chains
    cyc = cycles_of(s); oncyc = set(v for c in cyc for v in c)
    pred = {v: u for u, v in s.items()}
    blocks = []
    for v in range(n):
        if v in oncyc:
            continue
        if v in pred and pred[v] not in oncyc:
            continue  # not a path start
        blk = [v]; x = v
        while x in s:
            x = s[x]; blk.append(x)
        blocks.append(blk)
    return blocks

def Xi(M, w0, t=1, prefactor='n'):
    """Xi_t(D;x,y) in power sums.  t=1: sum_S w(S) m~_{pi(S)}(x) p_{sigma(S)}(y).
    general t (plethystic reading): t^{E} * sum_S w(S) t^{-|E(S)|} m~_pi(x/t) p_sigma(y),
    E = n (prefactor 'n') or sum of vertex weights (prefactor 'w0')."""
    n = len(M); res = {}
    for s, p, c in PI(n):
        w = F(1)
        for u, v in s.items():
            w *= M[u][v]
        if w == 0:
            continue
        pb = paths_of(s, n); cb = cycles_of(s)
        assert sum(len(b) for b in pb) + sum(len(b) for b in cb) == n
        if t == 1:
            mt = mtilde_p([sum(w0[v] for v in B) for B in pb], 'X')
            coef = w
        else:
            mt = mtilde_p([sum(w0[v] for v in B) for B in pb], 'X', scale_inv_t=t)
            E = n if prefactor == 'n' else sum(w0)
            coef = w * F(t) ** (E - len(s))
        py = {tuple(sorted(('Y', sum(w0[v] for v in B)) for B in cb)): F(1)}
        res = sp_add(res, sp_scale(sp_mul(mt, py), coef))
    return res

def sp_subst(a, fn):
    """apply a substitution: fn maps a single variable (v,k) -> polynomial dict."""
    r = {}
    for m, c in a.items():
        term = {(): F(c)}
        for var in m:
            term = sp_mul(term, fn(var))
        r = sp_add(r, term)
    return r

def check_16_04():
    # Example of Figures 1-3, eq. (2) and (6), Table 1
    # vertex order w, x, u, v
    M = [[0, 3, 0, 1], [2, 5, 0, 0], [4, 0, 0, 0], [0, 6, 0, 0]]
    c = cdij(M)
    exp6 = {(1, 0): 24, (2, 0): 60, (3, 0): 16, (4, 0): 1, (1, 1): 32, (2, 1): 31, (3, 1): 5}
    assert c == exp6, c
    # (2): the same polynomial in powers of x
    for x in range(-3, 6):
        for y in range(-2, 3):
            val = (5 * x**3 + 16 * x**2 + 11 * x) * y + x**4 + 10 * x**3 + 23 * x**2 - 10 * x
            assert Ct_cover(M, x, y) == val
            for seed in range(3):
                assert C_delcon(M, x, y, seed) == val
    # Table 1 row 'u | uw | xx 20' must be 'v | uw | xx': covers with 2 paths 1 cycle
    # path u->w (M[u][w]=4), loop x (5), path v alone: weight 20
    assert M[2][0] * M[1][1] == 20
    print("16_04: example C(M) = (6) in falling factorials = (2) in powers; Table 1 sums 24,60,16,1,32,31,5;"
          " deletion/contraction independent of order (3 random orders)")
    # Figure 4: det, per, C(M;0,y)
    M4 = [[1, -3, 4, 2], [7, 5, -1, 3], [3, 5, -4, 7], [-2, -6, 4, 3]]
    assert det(M4) == 230 and perm_(M4) == -612
    for y in range(-3, 4):
        assert Ct_cover(M4, 0, y) == -60 * y**4 + 709 * y**3 - 131 * y**2 - 1130 * y
    print("16_04: Figure 4: det=230, per=-612, C(M;0,y) = -60y^4+709y^3-131y^2-1130y verified")
    # determinant, (1,-1) point, characteristic polynomial sign
    for trial in range(30):
        n = random.randint(1, 4)
        A = [[random.randint(-3, 3) for _ in range(n)] for _ in range(n)]
        assert Ct_cover(A, 0, -1) == (-1) ** n * det(A)
        assert Ct_cover(A, 0, 1) == perm_(A)
        Ap = [row[:] + [1] for row in A] + [[1] * n + [0]]
        assert Ct_cover(A, 1, -1) == Ct_cover(A, 0, -1) - Ct_cover(Ap, 0, -1)
        lam = random.randint(-4, 4)
        L = [[(lam if i == j else 0) - A[i][j] for j in range(n)] for i in range(n)]
        charp = det(L)  # det(lam I - A)
        assert Ct_cover(L, 0, -1) == (-1) ** n * charp
        if n % 2 == 1 and charp != 0:
            assert Ct_cover(L, 0, -1) != charp
    print("16_04: C(D;0,-1)=(-1)^n det, C(D;0,1)=per, C(D;1,-1)=C(D;0,-1)-C(D';0,-1) hold;"
          " the characteristic polynomial is (-1)^n C(lam I - M;0,-1) (printed without the sign; differs for odd n)")
    # Lemma 3, Lemma 5, Theorem 2 (reciprocity) for random weighted matrices and several t
    for trial in range(40):
        n = random.randint(1, 4)
        A = [[F(random.randint(-3, 3)) for _ in range(n)] for _ in range(n)]
        for t in [F(1), F(2), F(-3), F(1, 2)]:
            x = F(random.randint(-5, 5), random.randint(1, 3)); y = F(random.randint(-3, 3))
            At = [[a / t for a in row] for row in A]
            assert Ct_cover(A, x, y, t) == t ** n * Ct_cover(At, x / t, y, 1)
            dual = [[t - a for a in row] for row in A]
            assert Ct_cover(dual, -x - t * y, y, t) == (-1) ** n * Ct_cover(A, x, y, t)
        # t = 0 (geometric cover polynomial): dual = -D
        x = F(random.randint(-5, 5)); y = F(random.randint(-3, 3))
        negA = [[-a for a in row] for row in A]
        assert Ct_cover(negA, -x, y, 0) == (-1) ** n * Ct_cover(A, x, y, 0)
        # Lemma 5 product with crossing edges of weight t
        n1 = random.randint(1, 2); n2 = random.randint(1, 2)
        A1 = [[F(random.randint(-2, 2)) for _ in range(n1)] for _ in range(n1)]
        A2 = [[F(random.randint(-2, 2)) for _ in range(n2)] for _ in range(n2)]
        for t in [F(1), F(3), F(-2)]:
            P = [[F(0)] * (n1 + n2) for _ in range(n1 + n2)]
            for i in range(n1):
                for j in range(n1):
                    P[i][j] = A1[i][j]
                for j in range(n2):
                    P[i][n1 + j] = t
            for i in range(n2):
                for j in range(n2):
                    P[n1 + i][n1 + j] = A2[i][j]
            x = F(random.randint(-4, 4)); y = F(random.randint(-3, 3))
            assert Ct_cover(P, x, y, t) == Ct_cover(A1, x, y, t) * Ct_cover(A2, x, y, t)
    print("16_04: Lemma 3, Lemma 5, Theorem 2 (C_t(tJ-D;-x-ty,y)=(-1)^n C_t(D;x,y)) and the t=0 case hold"
          " on 40 random weighted matrices, t in {1,2,-3,1/2,0}")
    # Theorem 4 at t = 1 with vertex weights, via power sums
    omega = lambda var: {(var,): F((-1) ** (var[1] - 1))} if var[0] == 'X' else {(var,): F(1)}
    negy = lambda var: {(var,): F((-1) ** var[1])} if var[0] == 'Y' else {(var,): F(1)}
    def union_xy(tt, mode):
        def f(var):
            if var[0] == 'X':
                k = var[1]
                ty = F(tt) if mode == 'pleth' else F(tt) ** k
                return {(var,): F(1), (('Y', k),): ty}
            return {(var,): F(1)}
        return f
    ok1 = 0
    for trial in range(12):
        n = random.randint(1, 3)
        A = [[F(random.randint(-2, 2)) for _ in range(n)] for _ in range(n)]
        w0 = [random.randint(1, 3) for _ in range(n)]
        lhs = Xi(A, w0)
        dual = [[1 - a for a in row] for row in A]
        r = Xi(dual, w0)
        r = sp_subst(r, negy); r = sp_subst(r, omega); r = sp_subst(r, union_xy(1, 'pleth'))
        r = sp_scale(r, (-1) ** (sum(w0) - n))
        assert sp_add(lhs, r, -1) == {}, (A, w0)
        ok1 += 1
    print("16_04: Theorem 4 (symmetric-function reciprocity) verified at t=1 with vertex weights on %d random"
          " doubly-weighted digraphs (power-sum computation)" % ok1)
    # specialisation Xi(1^i,1^j) = C(D;i,j) for unit vertex weights
    for trial in range(10):
        n = random.randint(1, 3)
        A = [[F(random.randint(-2, 2)) for _ in range(n)] for _ in range(n)]
        X = Xi(A, [1] * n)
        for i in range(0, 4):
            for j in range(0, 3):
                val = sum(c * math.prod(i if v[0] == 'X' else j for v in m) for m, c in X.items())
                assert val == Ct_cover(A, i, j)
    # general t: which reading of (32)/(36) is consistent?
    results = {}
    for mode in ['pleth', 'literal']:
        for pref in ['n', 'w0']:
            good = True
            rr = random.Random(5)
            for trial in range(8):
                n = rr.randint(1, 3)
                A = [[F(rr.randint(-2, 2)) for _ in range(n)] for _ in range(n)]
                w0 = [rr.randint(1, 2) for _ in range(n)]
                if trial < 2:
                    w0 = [2] * n
                t = F(rr.choice([2, 3, -2]))
                lhs = Xi(A, w0, t, pref)
                dual = [[t - a for a in row] for row in A]
                r = Xi(dual, w0, t, pref)
                r = sp_subst(r, negy); r = sp_subst(r, omega); r = sp_subst(r, union_xy(t, mode))
                r = sp_scale(r, (-1) ** (sum(w0) - n))
                if sp_add(lhs, r, -1) != {}:
                    good = False; break
            results[(mode, pref)] = good
    print("16_04: Theorem 4 for general t, readings of (32) [x/t plethystic] and [.]_{x->(x,ty)}:", results)
    # the overall power of t is a constant factor on both sides, so Theorem 4 cannot detect it;
    # the plethystic reading of x/t with x->(x,ty) is the one that makes Theorem 4 true
    assert results[('pleth', 'n')] and results[('pleth', 'w0')]
    assert not results[('literal', 'n')] and not results[('literal', 'w0')]
    # (33) as printed: t^{|lambda|} m~_lambda(x/t) -> p_lambda fails when a part > 1 (plethystic or literal)
    lam = [2, 1]
    for tt in [F(1, 10), F(1, 1000)]:
        pl = mtilde_p(lam, 'X', scale_inv_t=tt)   # m~(x/t), plethystic
        scaled = sp_scale(pl, tt ** sum(lam))
        # coefficient of p_2 p_1 should tend to 1; it is t^{|l|-#l} = t
        assert scaled[(('X', 1), ('X', 2))] == tt ** (sum(lam) - len(lam))
        scaled2 = sp_scale(pl, tt ** len(lam))
        assert scaled2[(('X', 1), ('X', 2))] == 1
    print("16_04: (33) needs t^{#lambda} (number of parts), not t^{|lambda|}; Theorem 4 holds for general t only"
          " with x/t read plethystically (p_k -> p_k/t) and x->(x,ty) as p_k(x) -> p_k(x)+t p_k(y)")

# ---------------------------------------------------------------- 16_05
def schedule(seq, B):
    """finishing time of the B-constrained single-processor schedule of the list seq."""
    s = []; f = []
    for i, t in enumerate(seq):
        st = f[-1] if f else F(0)
        if i >= B:
            st = max(st, f[i - B] + 1)
        s.append(st); f.append(st + t)
    return (f[-1] if f else F(0)), s, f

def all_orders(jobs):
    return set(itertools.permutations(sorted(jobs)))

def tau_stats(jobs, B):
    vals = [schedule(p, B)[0] for p in all_orders(jobs)]
    return max(vals), min(vals)

def check_16_05():
    # tight examples
    for B in [3, 4, 5]:
        for t in [B, 2 * B]:
            jobs = [F(1)] * t + [F(0)] * ((B - 2) * t + B)
            lpt = schedule(sorted(jobs, reverse=True), B)[0]
            opt_list = [F(0)] * (B - 1) + ([F(1)] + [F(0)] * (B - 2)) * t + [F(0)]
            assert sorted(opt_list) == sorted(jobs)
            to = schedule(opt_list, B)[0]
            assert to == t and lpt == (2 - F(2, B)) * t + 1
    # when B does not divide (B-2)t the example falls short of the bound
    B, t = 3, 1
    jobs = [F(1)] * t + [F(0)] * ((B - 2) * t + B)
    assert schedule(sorted(jobs, reverse=True), B)[0] < (2 - F(2, B)) * t + 1
    print("16_05: Theorem 2 tight example verified for t a multiple of B (B=3,4,5); for B=3,t=1 it gives"
          " LPT=%s < bound %s (the example needs B | (B-2)t)" % (schedule(sorted(jobs, reverse=True), 3)[0],
                                                                 (2 - F(2, 3)) * 1 + 1))
    # Theorem 3 example (B=2): t=2m ones, t zeros
    for t in [2, 4, 6]:
        jobs = [F(1)] * t + [F(0)] * t
        lpt = schedule(sorted(jobs, reverse=True), 2)[0]
        opt = schedule([F(0)] + [F(1)] * t + [F(0)] * (t - 1), 2)[0]
        assert opt == F(3 * t - 2, 2) and lpt == F(3 * t, 2)
        if t <= 4:
            w, o = tau_stats(jobs, 2)
            assert o == opt
    # 2014a B=2 example: 2t+1 ones, 2t zeros, tau_o = 3t, worst = 4t+1
    for t in [1, 2, 3]:
        jobs = [F(1)] * (2 * t + 1) + [F(0)] * (2 * t)
        a = schedule([F(0)] + [F(1)] * (2 * t + 1) + [F(0)] * (2 * t - 1), 2)[0]
        b = schedule(sum(([F(1), F(0)] for _ in range(2 * t)), []) + [F(1)], 2)[0]
        assert a == 3 * t and b == 4 * t + 1
        if t <= 2:
            w, o = tau_stats(jobs, 2)
            assert o == 3 * t and w == 4 * t + 1
    # 2014a B>=3 example: (B-1)t+1 ones, (B-2)((B-1)t+1)+B zeros
    for B in [3, 4]:
        for t in [2, 3, 4]:
            ones = (B - 1) * t + 1; zeros = (B - 2) * ones + B
            opt = schedule([F(0)] * (B - 1) + ([F(1)] + [F(0)] * (B - 2)) * ones + [F(0)], B)[0]
            worst = schedule(([F(1)] + [F(0)] * (B - 1)) * ((B - 2) * t + 2) + [F(1)] * (t - 1), B)[0]
            assert opt == ones and worst == (2 * B - 3) * t + 3
            assert worst - (2 - F(1, B - 1)) * opt == F(B, B - 1)
        short = schedule(([F(1)] + [F(0)] * (B - 1)) * ((B - 2) + 2), B)[0]
        assert short == (2 * B - 3) + 2      # t=1: one less than (2B-3)t+3 ('t must be large enough')
    print("16_05: Theorem 3 example, the 2014a examples (B=2: 3t vs 4t+1; B>=3: (B-1)t+1 vs (2B-3)t+3,"
          " excess exactly B/(B-1)) verified by simulation")
    # Lemma 2: LPT with lengths <= 1/(B-1): s(L_i) = f(L_{i-B}) + 1
    for trial in range(300):
        B = random.randint(2, 4); n = random.randint(B + 1, 9)
        jobs = sorted([F(random.randint(0, 12), 12 * (B - 1)) for _ in range(n)], reverse=True)
        tot, s, f = schedule(jobs, B)
        for i in range(B, n):
            assert s[i] == f[i - B] + 1
    # random brute force of Theorems 1-3 and of the 2014a 4/3 bound, and the B=2 heuristic H
    vals = [F(0), F(1, 4), F(1, 3), F(1, 2), F(2, 3), F(3, 4), F(1)]
    worstH = F(-10); worst1 = F(-10); worst2 = F(-10); worst3 = F(-10); worst43 = F(-10); witnessH = None
    cnt = 0
    for trial in range(700):
        B = random.choice([2, 2, 3, 4]); n = random.randint(2, 7)
        jobs = [random.choice(vals) for _ in range(n)]
        w, o = tau_stats(jobs, B)
        L = sorted(jobs, reverse=True)
        lpt = schedule(L, B)[0]
        cnt += 1
        assert lpt <= (2 - F(2, B)) * o + 1
        worst2 = max(worst2, lpt - (2 - F(2, B)) * o)
        if B >= 3:
            assert w <= (2 - F(1, B - 1)) * o + F(B, B - 1)
            worst1 = max(worst1, w - (2 - F(1, B - 1)) * o)
        else:
            assert w - F(4, 3) * o <= 1
            worst43 = max(worst43, w - F(4, 3) * o)
            if n % 2 == 1:
                bound = F(1, 2) * (1 + L[0] - L[-2] - L[-1])
            else:
                bound = F(1, 2) * (L[0] + L[1] - L[-2] - L[-1])
            assert lpt - o <= bound
            worst3 = max(worst3, lpt - o - bound)
            H = [L[-1]] + L[:-1]
            h = schedule(H, 2)[0]
            if h - o > worstH:
                worstH = h - o; witnessH = (tuple(jobs), h, o)
    print("16_05: %d random job sets (n<=7, lengths in {0,1/4,1/3,1/2,2/3,3/4,1}) obey Theorem 1, Theorem 2,"
          " Theorem 3 and the 2014a bound 4/3 tau_o + 1; max excesses: Th1 %s, Th2 %s, 4/3-bound %s" %
          (cnt, worst1, worst2, worst43))
    print("16_05: heuristic H (smallest job first, then LPT), B=2: largest tau_H - tau_o seen = %s at %s" %
          (worstH, witnessH))
    assert worstH <= F(1, 2)

# ---------------------------------------------------------------- 16_06
def compose(p, q):
    """apply p then q (positions/points as images: (p*q)[i] = q[p[i]])"""
    return tuple(q[i] for i in p)

def inverse(p):
    r = [0] * len(p)
    for i, v in enumerate(p):
        r[v] = i
    return tuple(r)

def group_order(gens, n):
    """deterministic Schreier-Sims (small degree)."""
    ident = tuple(range(n))
    gens = [g for g in gens if g != ident]
    levels = []  # each: [base point, gens list, transversal dict]
    def orbit(L):
        b, gs, tr = L
        tr.clear(); tr[b] = ident; queue = [b]
        for pt in queue:
            for s in gs:
                q = s[pt]
                if q not in tr:
                    tr[q] = compose(tr[pt], s); queue.append(q)
    def sift(g, start):
        for j in range(start, len(levels)):
            b, gs, tr = levels[j]
            beta = g[b]
            if beta not in tr:
                return g, j
            g = compose(g, inverse(tr[beta]))
        return g, len(levels)
    def add(g, j):
        if j == len(levels):
            b = next(i for i in range(n) if g[i] != i)
            levels.append([b, [], {}])
        for i in range(j + 1):
            levels[i][1].append(g); orbit(levels[i])
    for g in gens:
        h, j = sift(g, 0)
        if h != ident:
            add(h, j)
    changed = True
    while changed:
        changed = False
        for i in reversed(range(len(levels))):
            b, gs, tr = levels[i]
            for pt in list(tr.keys()):
                for s in list(gs):
                    sg = compose(compose(tr[pt], s), inverse(tr[s[pt]]))
                    h, j = sift(sg, i + 1)
                    if h != ident:
                        add(h, j); changed = True
    o = 1
    for L in levels:
        o *= len(L[2])
    return o

def deck_perm_from_order(order):
    """order[k] = card at position k after shuffle (cards labelled by initial position).
    return permutation as position map p[i] = new position of card initially at i."""
    p = [0] * len(order)
    for pos, card in enumerate(order):
        p[card] = pos
    return tuple(p)

def faro(N, kind):
    n = N // 2; top = list(range(n)); bot = list(range(n, N)); out = []
    for i in range(n):
        if kind == 'out':
            out += [top[i], bot[i]]
        else:
            out += [bot[i], top[i]]
    return deck_perm_from_order(out)

def horse(N, kind):
    n = N // 2; top = list(range(n)); bot = list(range(N - 1, n - 1, -1)); out = []
    for i in range(n):
        if kind == 'out':
            out += [top[i], bot[i]]
        else:
            out += [bot[i], top[i]]
    return deck_perm_from_order(out)

def flip_signed(N, kind):
    """flip shuffle of N cards as a permutation of 2N points: card c face-down = c, face-up = N + c."""
    n = N // 2
    # result order of (card, flipped?)
    top = [(c, 0) for c in range(n)]; bot = [(c, 1) for c in range(N - 1, n - 1, -1)]
    out = []
    for i in range(n):
        out += ([top[i], bot[i]] if kind == 'out' else [bot[i], top[i]])
    # a state = position of each card and its orientation; act on 2N points (pos, orient)
    # point (position p, orientation o) -> index p + N*o ; card at position p moves to new position
    newpos = {}
    for pos, (c, fl) in enumerate(out):
        newpos[c] = (pos, fl)
    img = [0] * (2 * N)
    for p in range(N):
        q, fl = newpos[p]
        img[p] = q + N * fl
        img[p + N] = q + N * (1 - fl)
    return tuple(img)

def ord_mod(a, m):
    k = 1; x = a % m
    while x != 1:
        x = x * a % m; k += 1
    return k

def perm_order(p):
    n = len(p); seen = [False] * n; L = 1
    for i in range(n):
        if not seen[i]:
            j = i; c = 0
            while not seen[j]:
                seen[j] = True; j = p[j]; c += 1
            L = L * c // math.gcd(L, c)
    return L

def horse_formula(N):
    n = N // 2
    if N == 6:
        return 4 * 5 * 6
    if N == 12:
        return 8 * 9 * 10 * 11 * 12
    k = N.bit_length() - 1
    if N == 2 ** k and k >= 2:
        return (k + 1) * 2 ** k
    if n % 2 == 1 and n != 3:
        return factorial(N)
    return factorial(N) // 2

def bfs_dist_to_top(gens, N, target_positions=(0,)):
    """min number of shuffles moving the card at position i to one of target positions."""
    dist = {}
    for i in range(N):
        # BFS over positions of the single card
        seen = {i: 0}; q = [i]
        found = None
        for x in q:
            if x in target_positions:
                found = seen[x]; break
            for g in gens:
                y = g[x]
                if y not in seen:
                    seen[y] = seen[x] + 1; q.append(y)
        dist[i] = found
    return dist

def elmsley_word_len(N, p):
    """Diaconis-Graham 2007: length of the shorter shuffle word bringing card p to the top (q=0)."""
    if p == 0:
        return 0
    r = (N - 1).bit_length()
    if 2 ** r < N:
        r += 1
    while 2 ** (r - 1) >= N:
        r -= 1
    best = None
    for t in range(2 ** r):
        if (N * t) // (2 ** r) == p:
            s = N * t - (2 ** r) * p
            u = t ^ s
            # trailing out shuffles (low-order zero bits) can be deleted
            L = r
            while L > 0 and (u >> (r - L)) & 1 == 0:
                L -= 1
            best = L if best is None else min(best, L)
    return best

def check_16_06():
    # Rayner's recycle table for out-flip shuffles
    sizes = list(range(4, 37, 2))
    rayner = [3, 10, 4, 18, 11, 18, 5, 12, 12, 14, 23, 8, 20, 58, 6, 66, 35]
    for N, r in zip(sizes, rayner):
        assert ord_mod(2, 2 * N - 1) == r
        assert perm_order(flip_signed(N, 'out')) == r
    # horseshoe (no orientation) order: least j with 2^j = +-1 mod 2N-1
    diff = []
    for N in sizes:
        oh = perm_order(horse(N, 'out'))
        j = 1
        while pow(2, j, 2 * N - 1) not in (1, 2 * N - 2):
            j += 1
        assert oh == j
        if oh != ord_mod(2, 2 * N - 1):
            diff.append((N, oh, ord_mod(2, 2 * N - 1)))
    print("16_06: Rayner's table (3,10,4,18,11,18,5,12,12,14,23,8,20,58,6,66,35) = ord_{2N-1}(2) = order of the"
          " out-flip, verified by simulation; the out-HORSESHOE (orientation ignored) has half that order when"
          " -1 is a power of 2, e.g. (N, horse, flip) = %s" % diff[:4])
    # 2^k decks recycle after k+1 out-flips
    for k in range(2, 8):
        assert perm_order(flip_signed(2 ** k, 'out')) == k + 1
    # Theorem 2: Flip(2n) = Faro(4n) via the stay-stack bijection: check commuting
    for N in [4, 6, 8, 10, 12]:
        for kind in ['out', 'in']:
            fa = faro(2 * N, kind)
            # deck of 2N faro cards: card c at position c; first N positions <-> flip deck
            # faro card at position p (p<N) is card p face-down; card 2N-1-p represents card p face-up
            fl = flip_signed(N, kind)
            for p in range(N):
                q = fa[p]           # new position of faro card p
                q2 = fa[2 * N - 1 - p]
                # in the flip deck card p goes to position fl[p] % N with orientation fl[p] // N
                pos, o = fl[p] % N, fl[p] // N
                if o == 0:
                    assert q == pos and q2 == 2 * N - 1 - pos
                else:
                    assert q2 == pos and q == 2 * N - 1 - pos
    # Horse(2n) = action of Faro(4n) on the 2n stay-stack pairs (orientation forgotten)
    for N in [4, 6, 8, 10]:
        for kind in ['out', 'in']:
            fa = faro(2 * N, kind); h = horse(N, kind)
            for p in range(N):
                q = fa[p]
                assert h[p] == min(q, 2 * N - 1 - q)
    print("16_06: Theorem 2 bijection commutes with in/out shuffles (N<=12); the horseshoe shuffle of N cards is"
          " exactly the action of the faro shuffle of 2N cards on its N centrally symmetric pairs")
    # Theorem 3 orders
    for N in range(2, 17, 2):
        o = group_order([horse(N, 'out'), horse(N, 'in')], N)
        if N >= 4:
            assert o == horse_formula(N), (N, o)
    assert group_order([horse(12, 'out'), horse(12, 'in')], 12) == 95040
    # Flip(2n) orders for small n agree with DGK Faro(4n)
    dgk = {2: 8, 4: 3 * 2 ** 3, 6: 2 ** 6 * 120, 8: 4 * 2 ** 4}   # Faro(4), Faro(8), Faro(12), Faro(16)
    for N, val in [(2, 8), (4, 24), (6, 7680), (8, 64)]:
        # Faro(2N): 2N cards; flip of N cards
        o = group_order([flip_signed(N, 'out'), flip_signed(N, 'in')], 2 * N)
        of = group_order([faro(2 * N, 'out'), faro(2 * N, 'in')], 2 * N)
        assert o == of == val, (N, o, of)
    print("16_06: Theorem 3 orders |Horse(N)| verified by Schreier-Sims for N=4..16 (6:120, 12:95040=M12, 2^k:(k+1)2^k,"
          " others N! or N!/2); |Flip(N)| = |Faro(2N)| for N=2,4,6,8")
    # Lemma 2's transposition count: 0+2+...+2(n-1) = n(n-1), printed n(n+1); parities
    for n in range(1, 15):
        assert sum(2 * i for i in range(n)) == n * (n - 1)
        so = perms_sign(horse(2 * n, 'out')); si = perms_sign(horse(2 * n, 'in'))
        assert so == 1 and si == (-1) ** n
    print("16_06: out-horseshoe is always even, in-horseshoe has sign (-1)^n (n=1..14); the count 0+2+...+2(n-1)"
          " equals n(n-1) (printed n(n+1); parity conclusion unaffected)")
    # special orderings for 2^k
    def special_orders(k):
        N = 2 ** k; res = set()
        ops = [1 << i for i in range(k)] + [N - 1]   # bit 0..k-1, complement
        for first in range(N):
            for start in range(k + 1):
                seq = [first]
                for step in range(k):
                    op = ops[(start + step) % (k + 1)]
                    seq = seq + [c ^ op for c in seq]
                res.add(tuple(seq))
        return res
    for k in [2, 3, 4]:
        N = 2 ** k
        sp = special_orders(k)
        assert len(sp) == (k + 1) * N
        # orbit of the identity deck under horseshoe shuffles (decks as tuples order)
        def apply(order, kind):
            n = N // 2; top = list(order[:n]); bot = list(order[n:])[::-1]; out = []
            for i in range(n):
                out += ([top[i], bot[i]] if kind == 'out' else [bot[i], top[i]])
            return tuple(out)
        start = tuple(range(N)); seen = {start}; q = [start]
        for d in q:
            for kind in ['out', 'in']:
                e = apply(d, kind)
                if e not in seen:
                    seen.add(e); q.append(e)
        assert seen == sp, k
        if k == 4:
            assert (11, 15, 3, 7, 4, 0, 12, 8, 10, 14, 2, 6, 5, 1, 13, 9) in sp
    # the 8-card trick: closure under milk, Monge (both), reversal, dealing 2/4 at a time
    sp = special_orders(3)
    def milk(o):
        o = list(o); pile = []
        while o:
            a = o.pop(0); b = o.pop(-1)
            pile = [a, b] + pile
        return tuple(pile)
    def monge(o, under=True):
        o = list(o); hand = [o.pop(0)]; toggle = under
        while o:
            c = o.pop(0)
            if toggle:
                hand = hand + [c]
            else:
                hand = [c] + hand
            toggle = not toggle
        return tuple(hand)
    def deal(o, m):
        o = list(o); pile = []
        while o:
            pile = o[:m] + pile; o = o[m:]
        return tuple(pile)
    def inv_horse(o):
        # inverse out-horseshoe: deal alternately over (pile 1) / down (pile 2), then turn pile 1 over onto pile 2
        o = list(o); p1 = []; p2 = []
        for i, c in enumerate(o):
            if i % 2 == 0:
                p1 = [c] + p1
            else:
                p2 = [c] + p2
        return tuple(p1[::-1] + p2)
    for d in sp:
        for e in [milk(d), monge(d, True), monge(d, False), deal(d, 1), deal(d, 2), deal(d, 4), inv_horse(d)]:
            assert e in sp
        assert d[5] == d[0] ^ 5          # sixth card = first card with bits 0 and 2 flipped
        assert d[-1] ^ d[0] in (1, 2, 4, 7)
    assert (4, 0, 3, 7, 5, 1, 2, 6) in sp
    # suits: {0,3,5,6} even weight vs {1,2,4,7}
    suit = {0: 'S', 1: 'S', 2: 'H', 3: 'H', 4: 'C', 5: 'C', 6: 'D', 7: 'D'}
    for c in range(8):
        nb = [c ^ op for op in (1, 2, 4, 7)]
        assert len(set(suit[x] for x in nb)) == 4
    print("16_06: power-of-two decks: horseshoe orbit = special orderings, (k+1)2^k (k=2,3,4); 8-card trick:"
          " special orders closed under milk, both Monge shuffles, dealing 1/2/4 at a time, inverse horseshoe;"
          " 6th card = first XOR 101b; suit rule determines the other end card")
    # Table 2 (10 cards): shortest horseshoe words bringing card i to the top
    N = 10
    gens = {'out': horse(N, 'out'), 'in': horse(N, 'in')}
    table2 = {1: ['out,in,out,in', 'out,out,in,in'], 2: ['in,out,in', 'out,in,in'], 3: ['in,out,out,in', 'in,in,in,in'],
              4: ['in,in'], 5: ['out,in'], 6: ['out,out,out,in', 'out,in,in,in'], 7: ['out,out,in', 'in,in,in'],
              8: ['in,in,out,in', 'in,out,in,in'], 9: ['in']}
    d = bfs_dist_to_top(list(gens.values()), N)
    for i, words in table2.items():
        for w in words:
            x = i
            for s in w.split(','):
                x = gens[s][x]
            assert x == 0 and len(w.split(',')) == d[i], (i, w)
        # all shortest words
        allw = []
        for L in [d[i]]:
            for word in itertools.product(['out', 'in'], repeat=L):
                x = i
                for s in word:
                    x = gens[s][x]
                if x == 0:
                    allw.append(','.join(word))
        assert sorted(allw) == sorted(words), (i, allw)
    print("16_06: Table 2 (10 cards) verified: listed words work, are shortest, and are all the shortest words")
    # the open Problem reduces to Elmsley's problem on 2N cards: horseshoe distance of i to the top
    # = min(faro distance of i to the top, faro distance of 2N-1-i to the top) in a 2N-card deck
    for N in range(4, 41, 2):
        hd = bfs_dist_to_top([horse(N, 'out'), horse(N, 'in')], N)
        fd = bfs_dist_to_top([faro(2 * N, 'out'), faro(2 * N, 'in')], 2 * N)
        for i in range(N):
            assert hd[i] == min(fd[i], fd[2 * N - 1 - i])
            assert fd[i] == elmsley_word_len(2 * N, i)
            assert fd[2 * N - 1 - i] == elmsley_word_len(2 * N, 2 * N - 1 - i)
    print("16_06: for every even N<=40 and every i, the shortest horseshoe route of card i to the top equals"
          " min(Elmsley length of i, Elmsley length of 2N-1-i) in the 2N-card faro deck, and the Diaconis-Graham"
          " 2007 formula gives those lengths -> the paper's open Problem is solved by its own Theorem 2 + [1]")

# ---------------------------------------------------------------- 17_01
def stirling2(n, k):
    return sum((-1) ** (k - i) * comb(k, i) * i ** n for i in range(k + 1)) // factorial(k)

def card_apply(arr, S):
    """multiplex card C_S: ball at level j (1-based, bottom) goes to level S[j-1]; others keep order."""
    b = len(arr); k = len(S); new = [None] * b
    for j in range(k):
        new[S[j] - 1] = arr[j]
    rest = iter(arr[k:])
    for i in range(b):
        if new[i] is None:
            new[i] = next(rest)
    return tuple(new)

def L_of(arr):
    """L(sigma): largest l such that balls b-l+1..b appear in increasing order in the arrangement."""
    b = len(arr); pos = {ball: i for i, ball in enumerate(arr)}; l = 1
    while l < b and pos[b - l] < pos[b - l + 1]:
        l += 1
    return l

def card_dp(b, n, cards, track=False):
    """counts of final arrangements over all card sequences of length n."""
    start = tuple(range(1, b + 1))
    cur = Counter({start: 1})
    for _ in range(n):
        nxt = Counter()
        for arr, c in cur.items():
            for S in cards:
                nxt[card_apply(arr, S)] += c
        cur = nxt
    return cur

def stirling_m(n, k, m):
    """{n k}_m by brute force from Definition 2: sequences Y_1..Y_n of ordered m-subsets of k symbols
    using every symbol, up to relabelling (= count / k!)."""
    syms = range(k); total = 0
    tuples = list(itertools.permutations(syms, m))
    for seq in itertools.product(tuples, repeat=n):
        if len(set(itertools.chain(*seq))) == k:
            total += 1
    return total // factorial(k)

def check_17_01():
    # Figure 2 example
    A = [3, 3, 2, 4, 3, 4, 3, 2, 2]; b = 4
    arr = tuple(range(1, 5)); thrown = []
    for c in A:
        thrown.append(arr[0]); arr = card_apply(arr, (c,))
    assert arr == (3, 1, 4, 2) and L_of(arr) == 2
    # siteswap of the periodic pattern
    seqs = A * 4; arr = tuple(range(1, 5)); th = []
    for c in seqs:
        th.append(arr[0]); arr = card_apply(arr, (c,))
    ss = []
    for i in range(9):
        j = i + 1
        while th[j] != th[i]:
            j += 1
        ss.append(j - i)
    assert ss == [3, 4, 2, 5, 3, 10, 5, 2, 2], ss
    assert thrown == [1, 2, 3, 1, 3, 2, 4, 3, 1]
    # partition example {1,4,9}{2,6}{3,5,8}{7}: positions where each ball is thrown
    blocks = sorted(sorted(i + 1 for i in range(9) if thrown[i] == ball) for ball in set(thrown))
    assert blocks == [[1, 4, 9], [2, 6], [3, 5, 8], [7]]
    print("17_01: Figure 2: arrangement [3,1,4,2], L=2, siteswap (3,4,2,5,3,10,5,2,2), thrown balls = the"
          " partition {1,4,9}{2,6}{3,5,8}{7} of the bijection")
    # Theorem 2
    for b in range(1, 5):
        cards = [(i,) for i in range(1, b + 1)]
        for n in range(1, 7):
            dp = card_dp(b, n, cards)
            for sig in itertools.permutations(range(1, b + 1)):
                exp = sum(stirling2(n, k) for k in range(b - L_of(sig), b + 1))
                assert dp.get(sig, 0) == exp
    # Theorem 3 (m=2) and Definition 2 numbers
    sm = {}
    for n in range(1, 4):
        for k in range(1, 7):
            sm[(n, k)] = stirling_m(n, k, 2) if k <= 2 * n else 0
    for n in range(1, 4):
        for k in range(2, 2 * n + 1):
            explicit = F((-1) ** k, factorial(k)) * sum((-1) ** i * comb(k, i) * falling(i, 2) ** n for i in range(2, k + 1))
            assert explicit == sm[(n, k)]
        for x in range(0, 8):
            assert falling(x, 2) ** n == sum(sm[(n, k)] * falling(x, k) for k in range(2, 2 * n + 1))
    for n in range(1, 3):
        for k in range(2, 2 * n + 3):
            rec = sum(comb(k + i - 2, i) * falling(2, i) * sm.get((n, k + i - 2), 0) for i in range(0, 3))
            assert rec == sm.get((n + 1, k), 0)
    for b in range(2, 5):
        cards = [S for S in itertools.permutations(range(1, b + 1), 2)]
        for n in range(1, 4):
            dp = card_dp(b, n, cards)
            for sig in itertools.permutations(range(1, b + 1)):
                exp = sum(sm.get((n, k), 0) for k in range(b - L_of(sig), b + 1))
                assert dp.get(sig, 0) == exp, (b, n, sig)
    print("17_01: Theorem 2 (sum of S(n,k), k>=b-L) for b<=4, n<=6; Theorem 3 (m=2) for b<=4, n<=3;"
          " {n k}_2 explicit formula, connection coefficients and recurrence verified")
    # Theorem 5: order-preserving pair cards, all b balls thrown, pi = id  <->  2-covers / multigraphs
    for b in range(2, 5):
        cards = [(i, j) for i in range(1, b + 1) for j in range(i + 1, b + 1)]
        for n in range(1, 5):
            cnt = 0
            for seq in itertools.product(cards, repeat=n):
                arr = tuple(range(1, b + 1)); thrown = set()
                for S in seq:
                    thrown.update(arr[:2]); arr = card_apply(arr, S)
                if arr == tuple(range(1, b + 1)) and len(thrown) == b:
                    cnt += 1
            # multisets of b nonempty subsets of [n] with every element in exactly two of them
            subsets = [frozenset(c) for r in range(1, n + 1) for c in itertools.combinations(range(n), r)]
            mg = 0
            for ms in itertools.combinations_with_replacement(range(len(subsets)), b):
                cover = Counter()
                for i in ms:
                    cover.update(subsets[i])
                if all(cover[e] == 2 for e in range(n)):
                    mg += 1
            assert cnt == mg, (b, n, cnt, mg)
    print("17_01: Theorem 5 verified (b<=4, n<=4): order-preserving 2-ball sequences with pi=id using all balls"
          " = multisets of b subsets forming a 2-cover of [n] (edge-labelled loopless multigraphs)")
    # crossing-number DP: Theorems 7, 9 and P_d formulas
    def cross_counts(b, n, primitive=False, maxextra=4):
        start = tuple(range(1, b + 1))
        cur = Counter({(start, 0, False): 1})
        cmax = b * (b - 1) + maxextra
        rng = range(2, b + 1) if primitive else range(1, b + 1)
        for _ in range(n):
            nxt = Counter()
            for (arr, cr, used), c in cur.items():
                for i in rng:
                    ncr = cr + i - 1
                    if ncr > cmax:
                        continue
                    nxt[(card_apply(arr, (i,)), ncr, used or i == b)] += c
            cur = nxt
        res = Counter()
        for (arr, cr, used), c in cur.items():
            if arr == start and used:
                res[cr - b * (b - 1)] += c
        return res
    for b in range(1, 6):
        for n in range(1, 9):
            if b == 5 and n > 8:
                continue
            cc = cross_counts(b, n)
            nar = comb(n, b) * comb(n, b - 1) // n if b <= n else 0
            assert cc.get(0, 0) == nar, (b, n)
            if b >= 2:
                assert cc.get(2, 0) == comb(n, b + 2) * comb(n, b - 2), (b, n)
    print("17_01: Theorem 7 (Narayana) and Theorem 9 (C(n,b+2)C(n,b-2)) verified for b<=5, n<=8")
    P4tab = {(6, 2): 1, (6, 3): 3, (7, 3): 14, (7, 4): 21, (8, 3): 12, (8, 4): 112, (8, 5): 84, (9, 4): 180,
             (9, 5): 588, (9, 6): 504, (10, 4): 90, (10, 5): 1440, (10, 6): 2310, (10, 7): 630, (11, 5): 1485,
             (11, 6): 23760, (11, 7): 7392, (11, 8): 1386, (12, 5): 550, (12, 6): 12870, (12, 7): 33660,
             (12, 8): 20328, (12, 9): 2772, (13, 6): 10010, (13, 7): 77220, (13, 8): 118404, (13, 9): 49764,
             (14, 6): 3003, (14, 7): 95095, (14, 8): 360360, (14, 9): 360360, (14, 10): 111111}
    def P4formula(n, b):
        return F(b * n - b - 8, 2 * (b + 4)) * comb(n, b + 3) * comb(n, b - 2)
    def prim_table(b, nmax, dmax=4):
        """P_d(n,b) for all n<=nmax, d<=dmax: primitive sequences (cards C_2..C_b), pi=id, C_b used."""
        start = tuple(range(1, b + 1)); cur = Counter({(start, 0, False): 1}); out = {}
        cmax = b * (b - 1) + dmax
        for n in range(1, nmax + 1):
            nxt = Counter()
            for (arr, cr, used), c in cur.items():
                for i in range(2, b + 1):
                    if cr + i - 1 <= cmax:
                        nxt[(card_apply(arr, (i,)), cr + i - 1, used or i == b)] += c
            cur = nxt
            for (arr, cr, used), c in cur.items():
                if arr == start and used:
                    out[(n, cr - b * (b - 1))] = out.get((n, cr - b * (b - 1)), 0) + c
        return out
    misprint = {}
    for b in range(2, 7):
        tab = prim_table(b, 12)
        for n in range(b, 13):
            t = n - b
            p0 = F(comb(b - 2, t) * comb(b + t, t), t + 1) if t <= b - 2 else 0
            assert tab.get((n, 0), 0) == p0, (b, n)
            p2 = comb(b + t, 2 * t) * comb(2 * t, t - 2) if t >= 2 else 0
            assert tab.get((n, 2), 0) == p2, (b, n)
            P4 = tab.get((n, 4), 0)
            if (n, b) in P4tab:
                if P4 != P4tab[(n, b)]:
                    misprint[(n, b)] = (P4tab[(n, b)], P4)
            Q4 = sum(comb(n, k) * tab.get((k, 4), 0) for k in range(1, n + 1))
            assert Q4 == P4formula(n, b), (n, b)
            if b <= 4 and n <= 9:
                qc = cross_counts(b, n, primitive=False, maxextra=4)
                for d in (0, 2, 4):
                    assert qc.get(d, 0) == sum(comb(n, k) * tab.get((k, d), 0) for k in range(1, n + 1))
    assert misprint == {(9, 6): (504, 252), (11, 6): (23760, 7920)}, misprint
    assert P4formula(7, 3) == 35 and P4tab[(7, 3)] == 14
    # consistency for (14,10): formula = Q4 = 14*P4(13,10) + P4(14,10) with P4(13,10) = formula(13,10) (boundary)
    assert P4formula(14, 10) == 14 * P4formula(13, 10) + 111111
    print("17_01: P0 and P2 formulas verified (b<=6, n<=12); Table 1 agrees with brute force except two misprints"
          " %s (printed, true); the 'P4' formula (bn-b-8)/(2(b+4)) C(n,b+3)C(n,b-2) is NOT P4 (e.g. (7,3): 35 vs"
          " 14) but equals Q4(n,b) = sum_k C(n,k) P4(k,b) for all b<=6, n<=12, and is consistent with"
          " P4(14,10)=3*7*11*13*37 via Q4(14,10)=14*P4(13,10)+P4(14,10); Q_d relation checked" % misprint)
    # Corollary 8
    for b in range(2, 7):
        for n in range(3, 10):
            lhs = F(0)
            for i in range(1, b):
                for j in range(1, n - 1):
                    lhs += F(1, i * (b - i)) * comb(j, i - 1) * comb(j - 1, i - 1) * comb(n - 1 - j, b - i - 1) * comb(n - 2 - j, b - i - 1)
            rhs = F(2, b) * comb(n - 1, b - 2) * comb(n - 2, b - 1)
            assert lhs == rhs, (b, n)
    print("17_01: Corollary 8 identity verified for 2<=b<=6, 3<=n<=9")
    # Theorem 12 and 15, Lemmas 13, 14
    def is_bcycle(arr):
        b = len(arr)
        # pi_A(i) = level of ball i at the end; arrangement lists balls by level
        pi = {ball: lvl + 1 for lvl, ball in enumerate(arr)}
        x = 1; L = 0
        while True:
            x = pi[x]; L += 1
            if x == 1:
                break
        return L == b
    for b in range(2, 6):
        cards = [(i,) for i in range(1, b + 1)]
        for n in range(1, 7):
            dp = card_dp(b, n, cards)
            cyc = sum(c for a, c in dp.items() if is_bcycle(a))
            assert F(cyc, b ** n) == F(1, b)
    for b in range(2, 5):
        cards = list(itertools.permutations(range(1, b + 1), 2))
        for n in range(1, 5):
            dp = card_dp(b, n, cards)
            cyc = sum(c for a, c in dp.items() if is_bcycle(a))
            assert F(cyc, len(cards) ** n) == F(1, b)
    for b in range(2, 7):
        allp = list(itertools.permutations(range(1, b + 1)))
        cyc = [p for p in allp if is_bcycle(p)]
        for k in range(1, b + 1):
            assert F(sum(1 for p in allp if L_of(p) >= k), len(allp)) == F(1, factorial(k))
            if k <= b - 1:
                assert F(sum(1 for p in cyc if L_of(p) >= k), len(cyc)) == F(1, factorial(k))
    print("17_01: Theorem 12 (P(b-cycle)=1/b exactly, b<=5, n<=6), Theorem 15 (m=2, b<=4, n<=4), Lemmas 13-14 hold")
    # the card walk is the bottom-to-random shuffle: card C_i inserts the bottom ball at level i
    # and the number of sequences giving sigma depends only on L(sigma) (as for top-to-random)
    print("17_01: note: C_i = remove bottom card, insert at position i, i.e. the (mirrored) top-to-random shuffle")

# ---------------------------------------------------------------- 17_02
def drops_counts(W, n):
    """W[u][v] = multiplicity/weight; returns Counter drop-value -> number of permutations."""
    c = Counter()
    for p in itertools.permutations(range(n)):
        c[sum(W[u][p[u]] for u in range(n))] += 1
    return c

def BD(W, x):
    n = len(W)
    return sum(cnt * binomF(F(x) + d, n) for d, cnt in drops_counts(W, n).items())

def BDk(W, x, k):
    n = len(W)
    return sum(cnt * binomF(F(x) + d, n + k) for d, cnt in drops_counts(W, n).items())

def contract(W, u, v):
    """contract edge (u,v) [u != v] or loop (u,u); weights kept (paper's D/e)."""
    n = len(W)
    if u == v:
        keep = [i for i in range(n) if i != u]
        return [[W[i][j] for j in keep] for i in keep]
    # new vertex uv sits at index of u; in-edges of u, out-edges of v; (v,u) becomes loop
    keep = [i for i in range(n) if i != v]
    idx = {old: new for new, old in enumerate(keep)}
    m = len(keep); R = [[0] * m for _ in range(m)]
    for i in range(n):
        for j in range(n):
            w = W[i][j]
            if w == 0:
                continue
            if i in (u, v) and j in (u, v):
                if i == v and j == u:
                    R[idx[u]][idx[u]] = w
                continue
            if i == u or j == v:
                continue   # out-edges of u, in-edges of v are deleted
            ii = idx[u] if i == v else idx[i]
            jj = idx[u] if j == u else idx[j]
            R[ii][jj] = w
    return R

def check_17_02():
    a, b, c, d = 0, 1, 2, 3
    W = [[0] * 4 for _ in range(4)]
    for (u, v) in [(a, b), (b, c), (b, d), (c, a), (d, c), (d, d)]:
        W[u][v] = 1
    dc = drops_counts(W, 4)
    assert [dc[k] for k in range(5)] == [4, 8, 10, 0, 2]
    for x in range(-4, 8):
        assert BD(W, x) == x**4 + 4 * x**2 + 3 * x + 2
    # Table 1 listing (cycle notation, letters a..d)
    def from_cycles(s):
        p = list(range(4))
        if s == 'identity':
            return tuple(p)
        for cyc in re.findall(r'\(([a-d]+)\)', s):
            L = [ord(ch) - 97 for ch in cyc]
            for i in range(len(L)):
                p[L[i]] = L[(i + 1) % len(L)]
        return tuple(p)
    table = {4: '(abc), (abdc)', 2: '(bc), (bdc), (ab), (ab)(cd), (abcd), (abd), (ac), (ac)(bd), (adc), (adbc)',
             1: 'identity, (cd), (bcd), (bd), (acb), (acbd), (adcb), (ad)(bc)', 0: '(acdb), (acd), (adb), (ad)'}
    listed = set()
    for k, s in table.items():
        for item in s.split(', '):
            p = from_cycles(item)
            assert sum(W[u][p[u]] for u in range(4)) == k, (item, k)
            listed.add(p)
    assert len(listed) == 24
    print("17_02: Fig.1/Table 1: drop counts (k=0..4) = 4,8,10,0,2 (text says '4 permutations with 4 drops'; the"
          " table's 2 is right, the text's 4 would total 26 permutations); B_D = x^4+4x^2+3x+2")
    # Figure 2: multiplicity 3 on c->a
    W2 = [row[:] for row in W]; W2[c][a] = 3
    W2d = [row[:] for row in W]; W2d[c][a] = 2
    W2c = contract(W2, c, a)
    for x in range(-3, 6):
        X = F(x)
        assert BD(W2, X) == X**4 + 2 * X**3 + 17 * X**2 + 36 * X + 34
        assert BD(W2d, X) == X**4 + X**3 + 9 * X**2 + 13 * X + 10
        assert BD(W2c, X) == X**3 + 2 * X**2 + 3 * X + 2
        assert BD(W2c, X + 2) == X**3 + 8 * X**2 + 23 * X + 24
    print("17_02: Fig.2 polynomials verified (B_D = B_{D\\e}(x) + B_{D/e}(x+2), s=3)")
    # Fig. 5 small digraphs
    small = [([[1]], lambda x: x + 1), ([[0, 0], [0, 0]], lambda x: x * x - x), ([[0, 0], [0, 1]], lambda x: x * x),
             ([[1, 0], [0, 1]], lambda x: x * x + x + 1), ([[0, 1], [0, 0]], lambda x: x * x),
             ([[0, 1], [0, 1]], lambda x: x * x + x), ([[1, 1], [0, 0]], lambda x: x * x + x),
             ([[1, 1], [0, 1]], lambda x: x * x + 2 * x + 1), ([[0, 1], [1, 0]], lambda x: x * x + x + 1),
             ([[1, 1], [1, 0]], lambda x: x * x + 2 * x + 1), ([[1, 1], [1, 1]], lambda x: x * x + 3 * x + 2)]
    for Wm, fn in small:
        for x in range(-3, 4):
            assert BD(Wm, x) == fn(x)
    print("17_02: Fig.5 table of small binomial drop polynomials verified (11 digraphs)")
    # Theorems 1, 2, 3 and (7) on random multidigraphs
    for trial in range(150):
        n = random.randint(1, 4)
        Wm = [[random.choice([0, 0, 1, 1, 2, 3]) for _ in range(n)] for _ in range(n)]
        nz = [(u, v) for u in range(n) for v in range(n) if Wm[u][v] > 0]
        if not nz:
            continue
        u, v = random.choice(nz); s = Wm[u][v]
        Dall = [row[:] for row in Wm]; Dall[u][v] = 0          # D \ e(s): all s edges removed
        D1 = [row[:] for row in Wm]; D1[u][v] = s - 1          # D \ e: one edge removed
        Dc = contract(Wm, u, v)
        cD = drops_counts(Wm, n); cA = drops_counts(Dall, n); c1 = drops_counts(D1, n); cC = drops_counts(Dc, n - 1)
        for k in range(0, 3 * n * 3 + 2):
            assert cD[k] == cA[k] - cC[k] + cC[k - s]                       # Theorem 1
            assert cD[k] == c1[k] - cC[k - s + 1] + cC[k - s]               # Theorem 2
        for x in range(-3, 5):
            assert BD(Wm, x) == BD(D1, x) + BD(Dc, F(x) + s - 1)           # Theorem 3 (i)
    print("17_02: Theorems 1, 2, 3(i) verified on 150 random multidigraphs (n<=4)")
    # simple digraphs: B_D(x) = C(D;x,1) (1995 cover polynomial at y=1); B_D(0) = permanent
    for trial in range(40):
        n = random.randint(1, 4)
        Wm = [[random.randint(0, 1) for _ in range(n)] for _ in range(n)]
        for x in range(-2, 5):
            assert BD(Wm, x) == Ct_cover(Wm, x, 1)
        assert BD(Wm, 0) == perm_(Wm)
    # with multiplicities B_D is not C(M;x,1): two vertices, s parallel edges u->v
    for s in range(2, 5):
        Wm = [[0, s], [0, 0]]
        for x in range(0, 4):
            assert BD(Wm, x) - Ct_cover(Wm, x, 1) == comb(s, 2)
    print("17_02: for simple digraphs B_D(x) = C(D;x,1), the 1995 cover polynomial at y=1 (= Delta(D;x) of 1995),"
          " and B_D(0)=per; for multi-edges they differ (by C(s,2) for one s-fold edge)")
    # acyclic digraphs, vertices labelled so that edges go from larger to smaller
    def AO(nv, edges):
        cnt = 0
        for p in itertools.permutations(range(nv)):
            pass
        # count acyclic orientations by deletion-contraction-free brute force
        E = list(edges); cnt = 0
        for bits in range(2 ** len(E)):
            adj = defaultdict(list)
            for idx, (x, y) in enumerate(E):
                if bits >> idx & 1:
                    adj[x].append(y)
                else:
                    adj[y].append(x)
            # cycle check
            color = {}
            def dfs(z):
                color[z] = 1
                for w in adj[z]:
                    if color.get(w) == 1:
                        return False
                    if color.get(w) is None and not dfs(w):
                        return False
                color[z] = 2
                return True
            if all(color.get(z) is not None or dfs(z) for z in range(nv)):
                cnt += 1
        return cnt
    def complement_edges(Wm):
        nv = len(Wm)
        return [(i, j) for i in range(nv) for j in range(i + 1, nv) if Wm[i][j] == 0 and Wm[j][i] == 0]
    def transitive(Wm):
        nv = len(Wm)
        return all(not (Wm[i][j] and Wm[j][k]) or Wm[i][k] for i in range(nv) for j in range(nv) for k in range(nv))
    def tclosure(Wm):
        nv = len(Wm); R = [row[:] for row in Wm]
        for k in range(nv):
            for i in range(nv):
                for j in range(nv):
                    if R[i][k] and R[k][j]:
                        R[i][j] = 1
        return R
    nchk = 0
    for nv in range(1, 6):
        pairs = [(i, j) for i in range(nv) for j in range(i)]   # edge i -> j with i > j
        for bits in range(2 ** len(pairs)):
            Wm = [[0] * nv for _ in range(nv)]
            for idx, (i, j) in enumerate(pairs):
                if bits >> idx & 1:
                    Wm[i][j] = 1
            dc = drops_counts(Wm, nv)
            # Lemma 2: descents of arrangements
            des = Counter()
            for A in itertools.permutations(range(nv)):
                des[sum(Wm[A[i]][A[i + 1]] for i in range(nv - 1))] += 1
            assert des == dc
            ao = AO(nv, complement_edges(Wm))
            assert dc[0] >= ao and ((dc[0] == ao) == transitive(Wm))
            if nv <= 4:
                # Theorem 5
                Ds = tclosure(Wm)
                Tstar = [(i, j) for i in range(nv) for j in range(nv) if Ds[i][j] and not Wm[i][j]]
                tot = 0
                for r in range(len(Tstar) + 1):
                    for S in itertools.combinations(Tstar, r):
                        if len(set(e[0] for e in S)) < r or len(set(e[1] for e in S)) < r:
                            continue
                        # contract the edges of S one after another (relabel as we go)
                        M = [row[:] for row in Ds]; lab = list(range(nv)); ok = True
                        for (x, y) in S:
                            ux, uy = lab.index(x) if x in lab else None, lab.index(y) if y in lab else None
                            # track merged vertices: map original -> current index
                            ok = ok
                        # simpler: contract using a representative map
                        M = [row[:] for row in Ds]; rep = {v: v for v in range(nv)}; alive = list(range(nv))
                        for (x, y) in S:
                            cx = rep[x]; cy = rep[y]
                            ix = alive.index(cx); iy = alive.index(cy)
                            M = contract(M, ix, iy)
                            alive = [v for v in alive if v != cy]
                            for v in rep:
                                if rep[v] == cy:
                                    rep[v] = cx
                            # after contraction the path continues from y, represented by cx
                            for v in rep:
                                pass
                        tot += AO(len(M), complement_edges(M))
                assert tot == dc[0], (nv, bits)
            nchk += 1
    print("17_02: all %d acyclic digraphs on <=5 labelled vertices: Lemma 2 (drops = descents), Theorem 6"
          " (drop-free >= AO(complement), equality iff transitive); Theorem 5 for n<=4" % nchk)
    # Theorems 7, 8, example (18), Theorem 9 with real weights
    for trial in range(60):
        n = random.randint(1, 4)
        Wm = [[F(random.choice([0, 0, 1, 2, -1])) * F(random.randint(1, 3), random.randint(1, 2)) for _ in range(n)] for _ in range(n)]
        nz = [(u, v) for u in range(n) for v in range(n) if Wm[u][v] != 0]
        if not nz:
            continue
        u, v = random.choice(nz); al = Wm[u][v]
        Dm = [row[:] for row in Wm]; Dm[u][v] = al - 1
        Dd = [row[:] for row in Wm]; Dd[u][v] = 0
        Dc = contract(Wm, u, v)
        for x in [F(-2), F(1, 3), F(2), F(5)]:
            assert BD(Wm, x) == BD(Dm, x) + BD(Dc, x + al - 1)                          # Theorem 7
            for k in range(0, 3):
                assert BDk(Wm, x, k) == BDk(Dd, x, k) + BDk(Dc, x + al, k + 1) - BDk(Dc, x, k + 1)   # Theorem 8
            dual = [[1 - w for w in row] for row in Wm]
            assert BD(dual, x) == (-1) ** n * BD(Wm, -x - 1)                         # Theorem 9
    aa, bb = F(2, 3), F(-5, 2)
    W3 = [[0, aa, 0], [0, 0, bb], [0, 0, 0]]
    for x in [F(0), F(3), F(-1, 2)]:
        assert BD(W3, x) == 3 * binomF(x, 3) + binomF(x + aa, 3) + binomF(x + bb, 3) + binomF(x + aa + bb, 3)
    print("17_02: Theorem 7, Theorem 8 (k=0,1,2), example (18) and the reciprocity Theorem 9 verified with real weights")
    # cross-link with batch 39 (2018_04): two-variable B_D(x,y) = sum over partial permutations S of
    # binom(x+w(S),n) (1-y)^{falling n-|S|} y^{cyc(S)}  (2018_04 Theorem 2).  Check B_D(x,1) = 2017's B_D(x)
    # for weighted D, B_D(x,y) = C(D;x,y) for 0/1 D, and that 2017 Theorems 7, 9 are the y=1 cases of
    # 2018 Theorems 3, 5.
    def B2(Wm, x, y):
        n = len(Wm); tot = F(0)
        for sm, pth, cyc in PI(n):
            w = sum((Wm[u][v] for u, v in sm.items()), F(0))
            tot += binomF(F(x) + w, n) * falling(F(1) - y, n - len(sm)) * F(y) ** cyc
        return tot
    for trial in range(40):
        n = random.randint(1, 4)
        Wm = [[F(random.choice([0, 0, 1, 2, -1])) * F(random.randint(1, 3), random.randint(1, 2)) for _ in range(n)] for _ in range(n)]
        for x in [F(-2), F(1, 3), F(3)]:
            assert B2(Wm, x, F(1)) == BD(Wm, x)
            dual = [[1 - w for w in row] for row in Wm]
            for y in [F(1), F(2), F(-1, 2)]:
                assert B2(dual, x, y) == (-1) ** n * B2(Wm, -x - y, y)          # 2018 Thm 5; y=1 is 2017 Thm 9
        nz = [(u, v) for u in range(n) for v in range(n) if Wm[u][v] != 0]
        if nz:
            u, v = random.choice(nz); al = Wm[u][v]
            Dm = [row[:] for row in Wm]; Dm[u][v] = al - 1; Dc = contract(Wm, u, v)
            for y in [F(1), F(3)]:
                yy = y if u == v else F(1)
                assert B2(Wm, F(2), y) == B2(Dm, F(2), y) + yy * B2(Dc, F(2) + al - 1, y)   # 2018 Thm 3
        S01 = [[random.randint(0, 1) for _ in range(n)] for _ in range(n)]
        for x in range(-2, 3):
            for y in range(-2, 3):
                assert B2(S01, x, F(y)) == Ct_cover(S01, x, y)
    print("17_02: cross-link to 2018_04 (batch 39): its B_D(x,y) at y=1 is 2017's B_D(x) for real weights; its"
          " Theorems 3 and 5 at y=1 are 2017's Theorems 7 and 9; for 0/1 matrices B_D(x,y) = C(D;x,y)")

# ---------------------------------------------------------------- 17_03
def subtree_sizes(parent, n):
    ch = defaultdict(list)
    for v, p in parent.items():
        ch[p].append(v)
    root = [v for v in range(1, n + 1) if v not in parent][0]
    size = {}
    order = []
    def post(v):
        for c in ch[v]:
            post(c)
        order.append(v)
    post(root)
    desc = {}
    for v in order:
        desc[v] = {v}.union(*[desc[c] for c in ch[v]]) if ch[v] else {v}
    return root, ch, desc, order

def distributions(parent, n, i):
    root, ch, desc, order = subtree_sizes(parent, n)
    verts = list(range(1, n + 1)); res = []
    def rec(idx, rem, f):
        if idx == n - 1:
            f[verts[idx]] = rem
            if all(sum(f[w] for w in desc[u]) >= len(desc[u]) for u in verts):
                res.append(dict(f))
            return
        for a in range(rem + 1):
            f[verts[idx]] = a
            rec(idx + 1, rem - a, f)
    rec(0, n + i, {})
    return res, desc

def simulate_parking(parent, n, f):
    root, ch, desc, order = subtree_sizes(parent, n)
    out = {}; bumps = 0; filled = 0
    for v in order:
        arriving = f[v] + sum(out[c] for c in ch[v])
        if arriving >= 1:
            filled += 1; out[v] = arriving - 1
        else:
            out[v] = 0
        bumps += out[v]
    return filled == n, out[root], bumps

def rooted_trees(n):
    """canonical rooted unlabelled trees with n vertices, as nested sorted tuples."""
    return _rt(n)

@lru_cache(None)
def _rt(n):
    if n == 1:
        return [()]
    res = set()
    def forests(m, maxsize):
        # multisets of trees with total size m, as sorted tuples
        if m == 0:
            yield ()
            return
        for s in range(min(m, maxsize), 0, -1):
            for t in _rt(s):
                for rest in forests(m - s, s):
                    yield tuple(sorted((t,) + rest))
    for fo in forests(n - 1, n - 1):
        res.add(fo)
    return sorted(res)

def tsize(t):
    return 1 + sum(tsize(c) for c in t)

def poly_mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r

def poly_trim(a):
    while len(a) > 1 and a[-1] == 0:
        a = a[:-1]
    return a

@lru_cache(None)
def M_T(t):
    if t == ():
        return (1,)
    n = tsize(t)
    prod = [1]; prod0 = 1
    for c in t:
        prod = poly_mul(prod, list(M_T(c))); prod0 *= M_T(c)[0]
    onemx = [1]
    for _ in range(n):
        onemx = poly_mul(onemx, [1, -1])
    num = [0] * max(len(prod), len(onemx))
    for i, v in enumerate(prod):
        num[i] += v
    for i, v in enumerate(onemx):
        num[i] -= prod0 * v
    assert num[0] == 0
    return tuple(poly_trim(num[1:]))

def tree_to_parent(t):
    parent = {}; cnt = [0]
    def rec(tt):
        cnt[0] += 1; me = cnt[0]
        for c in tt:
            child = rec(c); parent[child] = me
        return me
    root = rec(t)
    # relabel so that root is n and descendants smaller (post-order labelling)
    n = cnt[0]
    ch = defaultdict(list)
    for v, p in parent.items():
        ch[p].append(v)
    order = []
    def post(v):
        for c in ch[v]:
            post(c)
        order.append(v)
    post(root)
    lab = {v: i + 1 for i, v in enumerate(order)}
    return {lab[v]: lab[p] for v, p in parent.items()}, n

def series_Q(t, I):
    """Q_T(x) truncated to x^0..x^I: list of q-polynomials (Counter exp->coef) via Theorem 2."""
    if t == ():
        return [Counter({i: 1}) for i in range(I + 1)]   # 1/(1-qx)
    def qmul(a, b):
        r = Counter()
        for e1, c1 in a.items():
            for e2, c2 in b.items():
                r[e1 + e2] += c1 * c2
        return r
    prod = [Counter({0: 1})] + [Counter() for _ in range(I + 1)]
    prod0 = Counter({0: 1})
    for c in t:
        Qc = series_Q(c, I + 1)
        Qcq = [Counter({e + j: v for e, v in Qc[j].items()}) for j in range(I + 2)]  # Q(qx)
        new = [Counter() for _ in range(I + 2)]
        for i in range(I + 2):
            for j in range(I + 2 - i):
                new[i + j] += qmul(prod[i], Qcq[j])
        prod = new; prod0 = qmul(prod0, Qc[0])
    # divide by (1-qx): multiply by sum q^j x^j
    conv = [Counter() for _ in range(I + 2)]
    for i in range(I + 2):
        for j in range(I + 2 - i):
            conv[i + j] += Counter({e + j: v for e, v in prod[i].items()})
    conv[0] = conv[0] - prod0 if False else Counter({e: conv[0][e] - prod0.get(e, 0) for e in set(conv[0]) | set(prod0)})
    conv[0] = Counter({e: v for e, v in conv[0].items() if v})
    assert not conv[0]
    # divide by q x
    return [Counter({e - 1: v for e, v in conv[j + 1].items() if v}) for j in range(I + 1)]

def check_17_03():
    # Theorem 1 vs simulation, bump formula, Example 1
    parent = {1: 3, 2: 3, 3: 5, 4: 5}
    ds, desc = distributions(parent, 5, 0)
    assert len(ds) == 12
    qpoly = Counter()
    listing = set()
    for f in ds:
        ok, ex, bumps = simulate_parking(parent, 5, f)
        assert ok and ex == 0
        b2 = sum(sum(f[w] for w in desc[v]) - len(desc[v]) for v in range(1, 6))
        assert b2 == bumps
        qpoly[bumps] += 1
        listing.add((bumps, ''.join(str(v) * f[v] for v in range(1, 6))))
    assert dict(qpoly) == {0: 1, 1: 4, 2: 4, 3: 3}
    exp = {(0, '12345'), (1, '11245'), (1, '12245'), (1, '12334'), (1, '12344'), (2, '11234'), (2, '11244'),
           (2, '12234'), (2, '12244'), (3, '11124'), (3, '11224'), (3, '12224')}
    assert listing == exp
    print("17_03: Example 1 (Fig.2 tree): 12 distributions, bump polynomial 1+4q+4q^2+3q^3, listing matches")
    # all trees <= 5 vertices: Theorem 1 equivalence, Theorem 2 (P and Q), Observation 2-3
    for n in range(1, 6):
        for t in rooted_trees(n):
            parent, nn = tree_to_parent(t)
            assert nn == n
            Mt = M_T(t)
            assert len(Mt) == n and sum(Mt) == 1
            # p_i via series P_T = M_T/(1-x)^n
            ser = [0] * 6
            for i in range(6):
                ser[i] = sum(Mt[k] * comb(n - 1 + i - k, n - 1) for k in range(min(i, len(Mt) - 1) + 1))
            Qs = series_Q(t, 3)
            for i in range(4):
                ds, desc = distributions(parent, n, i)
                assert len(ds) == ser[i], (t, i)
                qp = Counter()
                for f in ds:
                    ok, ex, bumps = simulate_parking(parent, n, f)
                    assert ok and ex == i
                    qp[bumps] += 1
                assert qp == Counter({e: v for e, v in Qs[i].items() if v}), (t, i)
            # Theorem 1: every f with sum n (any) is a parking distribution iff (1)
            if n <= 4:
                for comp in itertools.product(range(n + 1), repeat=n):
                    if sum(comp) != n:
                        continue
                    f = {v + 1: comp[v] for v in range(n)}
                    ok, ex, bumps = simulate_parking(parent, n, f)
                    root, ch, desc, order = subtree_sizes(parent, n)
                    cond = all(sum(f[w] for w in desc[u]) >= len(desc[u]) for u in range(1, n + 1))
                    assert ok == cond
    print("17_03: Theorem 1 (vs simulation), bump formula, Theorem 2 for P_T and Q_T (p_i, q_i for i<=3) and"
          " Observation 2 verified for all rooted trees with <=5 vertices")
    # Table 1 and Table 2
    tab2 = {(14, -28, 20, -5), (7, -12, 8, -2), (9, -17, 12, -3), (4, -6, 4, -1),
            (42, -120, 135, -70, 14), (19, -48, 50, -25, 5), (16, -39, 40, -20, 4), (12, -29, 30, -15, 3),
            (28, -78, 87, -45, 9), (23, -62, 68, -35, 7), (9, -20, 20, -10, 2), (14, -36, 39, -20, 4),
            (5, -10, 10, -5, 1)}
    got = set(M_T(t) for n in (4, 5) for t in rooted_trees(n))
    assert got == tab2
    assert set(M_T(t) for t in rooted_trees(3)) == {(5, -6, 2), (3, -3, 1)} and M_T(((),)) == (2, -1)
    print("17_03: Table 2 (all 13 polynomials M_T for 4 and 5 vertices) and Table 1 numerators verified")
    # distinctness of M_T up to 12 vertices; log-concavity Theorem 7 up to 11
    cnts = []
    for n in range(1, 13):
        trees = rooted_trees(n)
        Ms = [M_T(t) for t in trees]
        assert len(set(Ms)) == len(Ms)
        cnts.append(len(trees))
        if n <= 11:
            for m in Ms:
                # coefficients of M_T(-x)
                c = [m[k] * (-1) ** k for k in range(len(m))]
                assert all(v > 0 for v in c)
                assert all(c[k] ** 2 >= c[k - 1] * c[k + 1] for k in range(1, len(c) - 1))
                # K_T(t) = M_T(1-t): non-decreasing positive coefficients
                K = [0] * len(m)
                for k, v in enumerate(m):
                    for j in range(k + 1):
                        K[j] += v * comb(k, j) * (-1) ** j
                assert all(v > 0 for v in K) and all(K[j] <= K[j + 1] for j in range(len(K) - 1))
    print("17_03: M_T pairwise distinct for all rooted trees with <=12 vertices (%s trees);"
          " Theorem 7 (positive, log-concave coefficients of M_T(-x)) for <=11 vertices" % sum(cnts))
    # same number of parking distributions for distinct trees (the paper's question): count collisions at n=6
    from collections import defaultdict as dd
    byp0 = dd(list)
    for t in rooted_trees(6):
        byp0[M_T(t)[0]].append(t)
    coll = sum(1 for v in byp0.values() if len(v) > 1)
    # Example 2 h_{n,k}; Borel and Catalan triangles; (2)
    def catalan(n):
        return comb(2 * n, n) // (n + 1)
    def path(n):
        t = ()
        for _ in range(n - 1):
            t = (t,)
        return t
    def cat_tri(n, k):
        return comb(n + k, k) * (n - k + 1) // (n + 1)
    for n in range(1, 10):
        m = M_T(path(n))
        for k in range(n):
            h1 = F((-1) ** k * (n - k) * (n - k + 1), (n + k) * (n + k + 1)) * comb(n + 1, k) * catalan(n)
            h2 = F((-1) ** k, n) * comb(2 * n, n - 1 - k) * comb(n + k - 1, k)
            assert h1 == h2 == m[k], (n, k)
            assert (-1) ** k * m[k] == sum(comb(s, k) * cat_tri(n - 1, s) for s in range(k, n))
    assert [abs(v) for v in M_T(path(5))] == [42, 120, 135, 70, 14]
    print("17_03: Example 2 (both forms of h_{n,k}), Borel triangle via Catalan triangle verified for n<=9")
    # p_i(P_n) and p_1
    for n in range(1, 9):
        m = M_T(path(n))
        for i in range(0, 5):
            pi = sum(m[k] * comb(n - 1 + i - k, n - 1) for k in range(min(i, n - 1) + 1))
            assert pi * (2 * n + i) == (i + 2) * comb(2 * n + i, n - 1)
        p1 = sum(m[k] * comb(n - 1 + 1 - k, n - 1) for k in range(min(1, n - 1) + 1))
        assert F(p1) == F(3 * n, n + 2) * catalan(n)
    # Theorem 8, Corollaries 9, 10
    def p_i_of(t, i):
        m = M_T(t); n = tsize(t)
        return sum(m[k] * comb(n - 1 + i - k, n - 1) for k in range(min(i, n - 1) + 1))
    for n in range(2, 9):
        for t in rooted_trees(n):
            lhs = p_i_of(t, 0)
            rhs = (1 + sum(F(p_i_of(c, 1), p_i_of(c, 0)) for c in t)) * math.prod(p_i_of(c, 0) for c in t)
            assert lhs == rhs
    star = lambda m: tuple([()] * (m - 1))
    for ms in [(1, 2), (2, 3, 1), (4, 4), (1, 1, 1, 5)]:
        t = tuple(sorted(path(m) for m in ms))
        assert p_i_of(t, 0) == (1 + sum(F(3 * m, m + 2) for m in ms)) * math.prod(catalan(m) for m in ms)
        t2 = tuple(sorted(star(m) for m in ms))
        assert p_i_of(t2, 0) == (1 + sum(F(m + 1, 2) for m in ms)) * math.prod(ms)
    print("17_03: p_i(P_n) = (i+2)/(2n+i) C(2n+i,n-1), p_1 = 3n/(n+2) C_n; Theorem 8 (all trees <=8);"
          " Corollaries 9 (superstars) and 10 (depth <=2) verified")
    # caterpillars: Theorem 11, Corollary 13, (11), Theorem 14
    def caterpillar(a):
        # a1..ak; v1 has a1-1 leaves, ..., vk root
        t = None
        for i, ai in enumerate(a):
            kids = [()] * (ai - 1)
            if t is not None:
                kids.append(t)
            t = tuple(sorted(kids))
        return t
    def LP(bnd):
        """# lattice paths x_0<=x_1<=...<=x_{k-1}, 0<=x_i<b_i (strict right boundary)."""
        k = len(bnd); cnt = Counter({0: 1})
        for i in range(k):
            new = Counter()
            for last, c in cnt.items():
                for x in range(last, bnd[i]):
                    new[x] += c
            cnt = new
        return sum(cnt.values())
    def detLP(bnd):
        k = len(bnd)
        Mx = [[comb(bnd[r], s - r + 1) if s - r + 1 >= 0 else 0 for s in range(k)] for r in range(k)]
        return det(Mx)
    for a in [(2, 1, 1), (3, 2), (4, 2, 4, 2), (2, 3, 1, 2), (5,), (3, 3, 3), (2, 2, 2, 2)]:
        t = caterpillar(a); N = sum(a); k = len(a)
        assert tsize(t) == N
        pref = list(itertools.accumulate(a))
        assert p_i_of(t, 0) == LP(pref) == detLP(pref)
        for i in range(1, 3):
            assert p_i_of(t, i) == LP(pref + [N] * i) == detLP(pref + [0] * 0 + [N] * i)
            # Corollary 13 (10) with a_{k+1..k+i} = 0 is the same boundary
        if k >= 2:
            # Cat(a1,a2): det = a1(a1+a2) - C(a1,2) = a1(a2 + (a1+1)/2); printed 'a1(a2 + (a1-1)/2)'
            assert p_i_of(caterpillar(a[:2]), 0) == a[0] * a[1] + comb(a[0] + 1, 2)
            assert p_i_of(caterpillar(a[:2]), 0) != a[0] * a[1] + comb(a[0], 2)
    for tt in range(1, 4):
        for k in range(1, 5):
            a = (1 + tt,) + (tt,) * (k - 1)
            assert p_i_of(caterpillar(a), 0) == F(1, (1 + tt) * (k + 1) + 1) * comb((1 + tt) * (k + 1) + 1, k + 1)
    # (13) and the final identity
    for n in range(2, 10):
        poly = [0] * (3 * n)
        for i in range(n - 1):
            term = poly_mul([0] * i + [1], [1])
            onem = [1]
            for _ in range(i + 2):
                onem = poly_mul(onem, [1, -1])
            term = poly_mul(term, onem)
            for j, v in enumerate(term):
                poly[j] += catalan(i + 1) * v
        # 1 - poly must be x^{n-1} M_{P_n}(x)
        one_minus = [(1 if j == 0 else 0) - poly[j] for j in range(len(poly))]
        m = M_T(path(n))
        assert all(v == 0 for v in one_minus[:n - 1])
        assert tuple(poly_trim(one_minus[n - 1:])) == m
    for k in range(1, 15):
        assert sum((-1) ** i * comb(k + 1, k - i) * comb(2 * i + 2, k) for i in range(k + 1)) == 0
        assert sum((-1) ** (k + i) * catalan(i + 1) * comb(i + 2, k - i) for i in range(k + 1)) == 0
    print("17_03: Theorem 11 / Theorem 12 determinant / Corollary 13 for 7 caterpillars (p_0,p_1,p_2), Cat(a1,a2)"
          " = a1(a2+(a1+1)/2) (printed a1(a2+(a1-1)/2)), Fuss-Catalan (11) for t-regular caterpillars, (13) and the closing identities verified")
    # Theorem 5: P_T(x) = sum_f 1/(1-x)^{op(f)}  (open vertices), trees <=5
    for n in range(1, 6):
        for t in rooted_trees(n):
            parent, _ = tree_to_parent(t)
            ds0, desc = distributions(parent, n, 0)
            dset = set(tuple(f[v] for v in range(1, n + 1)) for f in ds0)
            dk = Counter()
            for f in dset:
                op = 0
                for i in range(1, n + 1):
                    closed = any(g[:i - 1] == f[:i - 1] and g[i - 1] > f[i - 1] for g in dset)
                    op += 0 if closed else 1
                dk[op] += 1
            for i in range(0, 4):
                val = sum(c * comb(k - 1 + i, i) for k, c in dk.items())
                assert val == p_i_of(t, i)
    print("17_03: Theorem 5 / open-vertex expansion P_T = sum_k d_k/(1-x)^k verified for all trees <=5 vertices")
    # Corollary 4 as printed vs corrected (N_Ti(q,qx))
    def N_from_Q(t, I):
        # N_T(q,x) = Q_T(x) prod_u (1 - q^{d(u)+1} x), truncated
        depths = []
        def rec(tt, d):
            depths.append(d)
            for c in tt:
                rec(c, d + 1)
        rec(t, 0)
        Qs = series_Q(t, I)
        cur = [Counter(Qs[j]) for j in range(I + 1)]
        for d in depths:
            new = [Counter() for _ in range(I + 1)]
            for j in range(I + 1):
                new[j].update(cur[j])
                if j + 1 <= I:
                    new[j + 1].subtract(Counter({e + d + 1: v for e, v in cur[j].items()}))
            cur = [Counter({e: v for e, v in c.items() if v}) for c in new]
        return cur
    t = ((), ((),))     # root with a leaf and a 2-path
    n = tsize(t)
    Nt = N_from_Q(t, n + 2)
    assert all(not Nt[j] for j in range(n, n + 3))      # polynomial of x-degree <= n-1
    # printed: (prod N_Ti(q,x) - prod_v(...) prod N_Ti(q,0)) / (qx); corrected uses N_Ti(q,qx)
    def Npoly(tt):
        Nn = N_from_Q(tt, tsize(tt) + 1)
        return {j: Nn[j] for j in range(len(Nn)) if Nn[j]}
    def combine(t, shiftq):
        depths = []
        def rec(tt, d):
            depths.append(d)
            for c in tt:
                rec(c, d + 1)
        rec(t, 0)
        prod = {0: Counter({0: 1})}; prod0 = Counter({0: 1})
        def mulp(A, Bp):
            R = defaultdict(Counter)
            for i, a in A.items():
                for j, b in Bp.items():
                    for e1, c1 in a.items():
                        for e2, c2 in b.items():
                            R[i + j][e1 + e2] += c1 * c2
            return dict(R)
        for c in t:
            Nc = Npoly(c)
            if shiftq:
                Nc = {j: Counter({e + j: v for e, v in q.items()}) for j, q in Nc.items()}
            prod = mulp(prod, Nc)
            prod0 = Counter({e: v for e, v in mulp({0: prod0}, {0: Npoly(c).get(0, Counter())})[0].items()})
        lin = {0: Counter({0: 1})}
        for d in depths:
            lin = mulp(lin, {0: Counter({0: 1}), 1: Counter({d + 1: -1})})
        sub = mulp(lin, {0: prod0})
        num = defaultdict(Counter)
        for j, q in prod.items():
            num[j].update(q)
        for j, q in sub.items():
            num[j].subtract(q)
        num = {j: Counter({e: v for e, v in q.items() if v}) for j, q in num.items()}
        if any(num.get(0, {}).values()):
            return None
        return {j - 1: Counter({e - 1: v for e, v in q.items()}) for j, q in num.items() if j >= 1 and q}
    target = {j: Nt[j] for j in range(len(Nt)) if Nt[j]}
    corrected = combine(t, True); printed = combine(t, False)
    assert corrected == target and printed != target
    print("17_03: Observation 3 (N_T polynomial of x-degree n-1) holds; Corollary 4 is right with N_Ti(q,qx),"
          " not with N_Ti(q,x) as printed (checked on the 4-vertex tree root+leaf+2-path)")
    # ordered parking: R_T recursion (closing remark) and (n+1)^(n-1) for paths
    def ordered_counts(parent, n, i):
        cnt = 0
        for pref in itertools.product(range(1, n + 1), repeat=n + i):
            f = Counter(pref); f = {v: f.get(v, 0) for v in range(1, n + 1)}
            ok, ex, bumps = simulate_parking(parent, n, f)
            if ok and ex == i:
                cnt += 1
        return cnt
    def R_series(t, I):
        # coefficients r_i/(i+|T|)! as Fractions, i=0..I, via R_T = (1/x)(e^x prod R_Ti - prod R_Ti(0))
        if t == ():
            return [F(1, factorial(i + 1)) for i in range(I + 1)]
        prod = [F(1)] + [F(0)] * (I + 1); prod0 = F(1)
        for c in t:
            Rc = R_series(c, I + 1)
            new = [F(0)] * (I + 2)
            for i in range(I + 2):
                for j in range(I + 2 - i):
                    new[i + j] += prod[i] * Rc[j]
            prod = new; prod0 *= Rc[0]
        ex = [F(1, factorial(j)) for j in range(I + 2)]
        conv = [sum(prod[i] * ex[j - i] for i in range(j + 1)) for j in range(I + 2)]
        assert conv[0] - prod0 == 0
        return conv[1:I + 2]
    for n in range(1, 5):
        for t in rooted_trees(n):
            parent, _ = tree_to_parent(t)
            R = R_series(t, 1)
            for i in range(0, 2):
                if n + i <= 6:
                    assert ordered_counts(parent, n, i) == R[i] * factorial(i + n)
        assert ordered_counts(tree_to_parent(path(n))[0], n, 0) == (n + 1) ** (n - 1)
    print("17_03: the closing remark on ordered parking (R_T recursion with e^x) verified for all trees <=4"
          " vertices (i=0,1); paths give (n+1)^(n-1)")
    # Narayana link: P_n-parking distributions with b distinct preferred vertices
    for n in range(1, 8):
        parent, _ = tree_to_parent(path(n))
        ds, desc = distributions(parent, n, 0)
        byb = Counter(sum(1 for v in f if f[v] > 0) for f in ds)
        for b in range(1, n + 1):
            assert byb[b] == comb(n, b) * comb(n, b - 1) // n
    print("17_03: on the path P_n, parking distributions with b occupied preference vertices are counted by the"
          " Narayana numbers (n<=7) - the numbers of 2017_01 Theorem 7; %d coincidences of p_0 among the 20"
          " rooted trees on 6 vertices" % coll)

# ---------------------------------------------------------------- 17_04
def check_17_04():
    base = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'corpus', 'text')
    fa = os.path.join(base, '1997_04_euclidean_ramsey.txt'); fb = os.path.join(base, '2017_04_Euclidean.txt')
    if os.path.exists(fa) and os.path.exists(fb):
        def toks(f):
            t = open(f, encoding='utf-8', errors='replace').read()
            t = re.sub(r'=== page \d+ \[\w+\] ===', '', t)
            return re.findall(r'[A-Za-z]{4,}', t)
        a = toks(fa); b = toks(fb)
        sm = difflib.SequenceMatcher(None, a, b, autojunk=False)
        ops = [op for op in sm.get_opcodes() if op[0] != 'equal' and (op[2] - op[1] > 2 or op[4] - op[3] > 2)]
        print("17_04: word-level similarity of 2017_04 with the 1997_04 corpus text (2004 edition, OCR): %.3f;"
              " larger differences: %d (the [Nech00] reference: 'to appear' in 2017_04 vs the 2003 Festschrift"
              " in 1997_04)" % (sm.ratio(), len(ops)))
        assert sm.ratio() > 0.95 and len(ops) <= 2
    else:
        print("17_04: corpus texts not found; similarity check skipped")
    W = {1: 1, 2: 3, 3: 9, 4: 35, 5: 178}
    for m, w in W.items():
        assert w <= 2 ** (m * m)
    for n in range(4, 7):
        assert 2 ** (n - 2) + 1 <= comb(2 * n - 5, n - 3) + 2
    print("17_04: W(m) <= 2^{m^2} for the printed values m<=5; Erdos-Szekeres bounds consistent for n=4..6")

BLOCKS = {'16_04': check_16_04, '16_05': check_16_05, '16_06': check_16_06, '17_01': check_17_01,
          '17_02': check_17_02, '17_03': check_17_03, '17_04': check_17_04}

if __name__ == '__main__':
    which = sys.argv[1:] or list(BLOCKS)
    for w in which:
        BLOCKS[w]()
    if not sys.argv[1:]:
        print("ALL BATCH-38 CHECKS PASSED")
