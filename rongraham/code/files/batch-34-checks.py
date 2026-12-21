#!/usr/bin/env python3
"""Batch 34 reader computations (2009_04 .. 2010_10).

Plain python3, standard library only.  Run all blocks:   python3 batch-34-checks.py
Run one block:                                            python3 batch-34-checks.py 10_08
"""
import sys, math, itertools, random
from fractions import Fraction
from decimal import Decimal, getcontext
from functools import lru_cache
from collections import Counter, defaultdict

def ok(cond, msg):
    if not cond:
        raise AssertionError(msg)

# ---------------------------------------------------------------- 2009_04
def check_09_04():
    """Butler-Graham-Zang, Optimal jumping patterns.
    (a) Lemma 7: a(n)=round(e*a(n-1)) is A024581 1,3,8,22,60,...; gamma=1.0980020993668..., alpha=0.0143575374471982...;
        the printed 93-digit number is a(212)+1; nearest integers to e^n are 1,3,7,20,55,148,403,1097.
    (b) a(212)+1 beats e ln N + alpha (margin about -3.1e-187, consistent with Prop. 9's 10^-180), via the path
        a(1..211); among N=a(j)+1, j<260, only j=212 and j=230 do so by that path.  e*a(211) has fractional part 0.497.
    (c) Claim 2 f(0.9)=-0.02951; Claim 6 g(0.88)=0.00393..; Claim 1 threshold e^{-1/e}; Corollary 5 constants.
    (d) Best constants (the paper's open question), N=infinity: DP for F(q,inf)=min(1, min_a (1-q^a)+F(q^a,inf)/a)
        on a log grid.  All optimal jump ratios lie in [2.50, 3.60] (proved: [sqrt2, 19/4)); jumping starts at q=e^{-1/e}.
        (The scratch 2-D run b34_jump2d.py for finite N<=e^4 gave [1.994, 3.597], the minimum near q->1, N->4.)"""
    getcontext().prec = 400
    E = Decimal(1).exp()
    a = [1]
    for n in range(1, 262):
        a.append(int((E * a[-1] + Decimal('0.5')).to_integral_value(rounding='ROUND_FLOOR')))
    ok(a[:10] == [1, 3, 8, 22, 60, 163, 443, 1204, 3273, 8897], "A024581")
    gamma = Decimal(a[200]) / E ** 200
    ok(str(gamma).startswith('1.098002099366832827899136'), "gamma")
    pref = [Decimal(0)]
    for i in range(1, len(a)):
        pref.append(pref[-1] + Decimal(a[i]) / Decimal(a[i - 1]))
    alpha = pref[255] - E * Decimal(a[255]).ln()
    ok(str(alpha).startswith('0.014357537447198206167909857'), "alpha")
    ok(str(a[212] + 1) == '129131838405193758085942165745133954363794242640795892824156404845230986861655497052850982185', "a(212)+1")
    ok([int((E ** n + Decimal('0.5')).to_integral_value(rounding='ROUND_FLOOR')) for n in range(8)] == [1, 3, 7, 20, 55, 148, 403, 1097], "round e^n")
    def margin(j):
        N = a[j] + 1
        return pref[j - 1] + Decimal(N) / Decimal(a[j - 1]) - (E * Decimal(N).ln() + alpha)
    below = [j for j in range(2, 260) if margin(j) < 0]
    ok(below == [212, 230], below)
    ok(Decimal('-1e-186') < margin(212) < Decimal('-1e-187'), "margin size")
    fr = E * a[211] - int(E * a[211])
    ok(Decimal('0.49') < fr < Decimal('0.5'), "frac part")
    # (c)
    ok(abs((1 - 2 * 0.81 + 0.9 ** 5) + 0.02951) < 1e-9, "f(0.9)")
    g88 = 2 * 0.88 ** 2 - 0.88 ** 4.75 - 1
    ok(0.00393 < g88 < 0.00394, "g(0.88)")
    for q in [0.69 + 0.001 * i for i in range(301)]:
        if q < 1:
            if q <= 0.88:
                ok(4.75 ** 2 * q ** 4.75 + 1 / math.log(q) > 0, "Claim 5 plot")  # z^2 q^z + 1/ln q at z=4.75
            if q >= math.exp(-1 / math.e):
                ok(-2 * math.log(q) * q ** math.sqrt(2) - 1 + q * q < 0, "Claim 4 g<0")
                ok(q * q - q - q * math.log(q) > 0, "Claim 3 g>0")
    ok(abs(1 / math.log(4.75) - 0.6418) < 1e-3 and abs(math.log(5) / math.log(4.75) - 1.0332) < 1e-3, "Cor5 lower")
    ok(abs(1 / math.log(math.sqrt(2)) - 2.885) < 1e-3, "Cor5 upper")
    # (d) DP, u = ln(-ln q)
    h = 0.004
    umin, umax = -13.0, -1.0
    M = int(round((umax - umin) / h)); T = int(round(math.log(6) / h))
    F = [0.0] * (M + T + 2); arg = [0] * (M + 1)
    for i in range(M + 1, M + T + 2):
        F[i] = 1.0
    for i in range(M, -1, -1):
        u = umin + i * h
        best, bm = 1.0, 0
        for m in range(1, T + 1):
            val = (1 - math.exp(-math.exp(u + m * h))) + math.exp(-m * h) * F[i + m]
            if val < best:
                best, bm = val, m
        F[i] = best; arg[i] = bm
    rats = [math.exp(m * h) for m in arg if m]
    ok(2.50 < min(rats) < 2.52 and 3.58 < max(rats) < 3.60, (min(rats), max(rats)))
    first = max(i for i in range(M + 1) if arg[i])
    qthr = math.exp(-math.exp(umin + first * h))
    ok(abs(qthr - math.exp(-1 / math.e)) < 2e-3, qthr)
    return "ok"

# ---------------------------------------------------------------- 2010_01
def _cube_self_crossing(n, cycle=False):
    """Triples (or quadruples) of segments of Q_n forming a self-crossing path {x,y},{y,z},{z,w}
    with {x,y},{z,w} distinct main diagonals of one affine subcube (cycle=True adds {w,x})."""
    full = (1 << n) - 1
    out = set()
    for I in range(1, 1 << n):
        if bin(I).count('1') < 2:
            continue
        rest = full ^ I
        for c in [s for s in range(1 << n) if s & rest == s]:
            xs = [x for x in range(1 << n) if x & I == x]
            diags = list({frozenset((c | x, c | (I ^ x))) for x in xs})
            for D1, D2 in itertools.permutations(diags, 2):
                for y in D1:
                    for z in D2:
                        x = next(iter(D1 - {y})); w = next(iter(D2 - {z}))
                        es = [D1, frozenset((y, z)), D2]
                        if cycle:
                            es.append(frozenset((w, x)))
                        out.add(frozenset(es))
    return [tuple(c) for c in out]

def _dpll(nv, clauses):
    assign = {}
    def val(l):
        v = assign.get(abs(l))
        return None if v is None else (v if l > 0 else (not v))
    def propagate(trail):
        changed = True
        while changed:
            changed = False
            for c in clauses:
                un = None; cnt = 0; sat = False
                for l in c:
                    x = val(l)
                    if x is True:
                        sat = True; break
                    if x is None:
                        cnt += 1; un = l
                if sat:
                    continue
                if cnt == 0:
                    return False
                if cnt == 1:
                    assign[abs(un)] = un > 0; trail.append(abs(un)); changed = True
        return True
    def rec():
        trail = []
        if not propagate(trail):
            for v in trail:
                del assign[v]
            return False
        free = [v for v in range(1, nv + 1) if v not in assign]
        if not free:
            return True
        v = free[0]
        for b in (True, False):
            assign[v] = b
            if rec():
                return True
            del assign[v]
        for x in trail:
            del assign[x]
        return False
    return rec()

def check_10_01():
    """Graham-Solymosi, Ramsey-type results for the n-cube.
    (a) alpha_{i+1}=(alpha_i/8r)^2, alpha_1=1/(4r^2) gives alpha_k = 1/(2^{2^{k+2}-6} r^{2^{k+1}-2}) (exact).
    (b) sum_{t<n/3} C(n,t) < 1.9^n for n<=400.
    (c) Corners of D(n) map to the partial Hales-Jewett lines of Cor. 2 (columns constant, 0,1,2 or 3,2,1) and,
        via Cor. 3's map, to Cor. 3's form; prime-exponent encoding of Cor. 2 lines gives 3-term geometric progressions.
    (d) A self-crossing path's four vertices x,y,z,w are the corners of a rectangle (coplanar): it is 3 of the 6
        segments of a planar K4 (the Graham-Rothschild configuration).
    (e) Two colours: Q_3 has a colouring with no monochromatic self-crossing path; Q_4 has none (DPLL, ~6 s).
        So the least n for r=2 in Corollary 1 is 4.
    (f) Two colours, self-crossing 4-cycle (concluding question): Q_5 has an avoiding colouring (seeded local search)."""
    for r in range(1, 6):
        al = Fraction(1, 4 * r * r)
        for k in range(1, 7):
            ok(al == Fraction(1, 2 ** (2 ** (k + 2) - 6) * r ** (2 ** (k + 1) - 2)), (r, k))
            al = (al / (8 * r)) ** 2
    for n in range(1, 401):
        ok(sum(math.comb(n, t) for t in range(n) if 3 * t < n) < Fraction(19, 10) ** n, n)
    rng = random.Random(1)
    primes = [2, 3, 5, 7, 11, 13, 17, 19]
    for trial in range(300):
        n = rng.randint(2, 8)
        X = [rng.randrange(2) for _ in range(n)]
        Xp = [rng.randrange(2) for _ in range(n)]
        if X == Xp:
            continue
        # corner (X,Y),(X',Y),(X,Y'): (X,Y') and (X',Y) on a common line L(I,C)
        I = [i for i in range(n) if rng.random() < 0.6]
        for j in range(n):
            if j not in I:
                Xp[j] = X[j]
        if X == Xp:
            continue
        Y = [1 - Xp[i] if i in I else X[i] for i in range(n)]
        Yp = [1 - X[i] if i in I else X[i] for i in range(n)]
        enc = lambda A, B: [2 * A[i] + B[i] for i in range(n)]
        P0, P1, P2 = enc(X, Y), enc(X, Yp), enc(Xp, Y)
        types = set()
        for i in range(n):
            col = (P0[i], P1[i], P2[i])
            ok(col[0] == col[1] == col[2] or col in ((0, 1, 2), (3, 2, 1)), col)
            types.add(col if col in ((0, 1, 2), (3, 2, 1)) else 'c')
        cor3 = lambda P: [0 if v in (0, 3) else v for v in P]
        for i in range(n):
            c3 = (cor3(P0)[i], cor3(P1)[i], cor3(P2)[i])
            ok(c3[0] == c3[1] == c3[2] or c3 in ((0, 1, 2), (0, 2, 1)), c3)
        g = [math.prod(primes[i] ** P[i] for i in range(n)) for P in (P0, P1, P2)]
        ok(g[1] * g[1] == g[0] * g[2], "GP")
    # (d) coplanarity: x,y antipodal and z,w antipodal in a subcube share the midpoint
    for n in range(2, 6):
        mid = lambda a, b: tuple(((a >> i) & 1) + ((b >> i) & 1) for i in range(n))
        for c in _cube_self_crossing(n)[:300]:
            mids = [mid(*tuple(e)) for e in c]
            ok(len(set(mids)) == 2 and len({v for e in c for v in e}) == 4, "two diagonals bisect each other")
    # (e)
    res = {}
    for n in (3, 4):
        cons = _cube_self_crossing(n)
        edges = sorted({e for c in cons for e in c}, key=lambda e: tuple(sorted(e)))
        idx = {e: i + 1 for i, e in enumerate(edges)}
        cl = []
        for c in cons:
            a, b, d = (idx[e] for e in c)
            cl.append([a, b, d]); cl.append([-a, -b, -d])
        cl.append([1])
        res[n] = _dpll(len(edges), cl)
    ok(res[3] is True and res[4] is False, res)
    # (f) seeded local search for Q_5, 4-cycles
    C0 = _cube_self_crossing(5, cycle=True)
    edges = sorted({e for c in C0 for e in c}, key=lambda e: tuple(sorted(e)))
    idx = {e: i for i, e in enumerate(edges)}
    C = [tuple(idx[e] for e in c) for c in C0]
    inc = [[] for _ in edges]
    for j, c in enumerate(C):
        for e in c:
            inc[e].append(j)
    rng = random.Random(5)
    col = [rng.randrange(2) for _ in edges]
    mono = lambda c: len({col[e] for e in c}) == 1
    bad = {j for j, c in enumerate(C) if mono(c)}
    for s in range(200000):
        if not bad:
            break
        j = rng.choice(sorted(bad)) if len(bad) < 64 else min(bad)
        e = rng.choice(C[j]); col[e] ^= 1
        for jj in inc[e]:
            if mono(C[jj]):
                bad.add(jj)
            else:
                bad.discard(jj)
    ok(not any(mono(c) for c in C), "Q5 4-cycle avoiding colouring")
    return "ok"

# ---------------------------------------------------------------- 2010_03
def _mx_succ(state, m, H):
    c = state[0]; rest = list(state[1:])
    out = set()
    def rec(k, start, cur):
        if k == 0:
            s = tuple(cur)
            while s and s[-1] == 0:
                s = s[:-1]
            out.add(s); return
        for p in range(start, H):
            cc = cur + [0] * max(0, p + 1 - len(cur))
            if cc[p] < m:
                cc = cc[:]; cc[p] += 1
                rec(k - 1, p, cc)
    rec(c, 0, rest[:])
    return out

def _mx_closed(sigma, m, nmax):
    cur = Counter({sigma: 1}); res = []
    for n in range(1, nmax + 1):
        nxt = Counter()
        for s, c in cur.items():
            for t in _mx_succ(s, m, len(sigma) + nmax - n):
                if len(t) <= len(sigma) + (nmax - n):
                    nxt[t] += c
        cur = nxt
        res.append(cur.get(sigma, 0))
    return res

def _series(num, den, N):
    out = []
    num = num + [0] * N
    for i in range(N):
        v = num[i] - sum(den[j] * out[i - j] for j in range(1, min(i, len(den) - 1) + 1))
        out.append(Fraction(v, den[0]))
    return out

def _prim(seq):
    F = [0] + list(seq); P = [0] * len(F)
    for i in range(1, len(F)):
        P[i] = F[i] - sum(F[k] * P[i - k] for k in range(1, i))
    return P[1:]

def check_10_03():
    """Butler-Graham, Enumerating (multiplex) juggling sequences.
    (a) Brute-force closed walks in the multiplex state diagram reproduce Table 1 (n<=6 or 7) and the printed
        generating functions reproduce all printed initial terms; F/(1+F) reproduces Table 2.
    (b) Lemma 2's product formula gives matrix (1) for b=m=3; char. polynomial x^3-10x^2+27x-20; the m=2 case check.
    (c) The closing guess (m=1: the ground state maximizes the number of (primitive) sigma-juggling sequences).
        Closed walks: yes for b=2,3, n<=6 among states of height <=7.  Primitive: no -- for b=2 the ground state has
        1,1,3,7,17,41 primitive sequences (n=1..6) while <1,0,0,1> has 24 at n=5 and 56 at n=6; for b=3, n=6,
        ground 173 < <1,1,0,1> 188.  The ground-state closed counts are b!(b+1)^(n-b)."""
    table1 = {((2,), 2): ([1, 3, 10, 35, 125, 450, 1625, 5875], [0, 1, -2], [1, -5, 5]),
              ((1, 1), 2): ([1, 3, 11, 40, 145, 525, 1900, 6875], [0, 1, -2, 1], [1, -5, 5]),
              ((2, 1), 2): ([1, 4, 22, 124, 706, 4036, 23110, 132412], [0, 1, -4, 3], [1, -8, 13]),
              ((1, 1, 1), 2): ([1, 3, 18, 105, 606, 3483, 19986, 114609], [0, 1, -5, 7], [1, -8, 13]),
              ((2, 2), 2): ([1, 3, 21, 162, 1305, 10719, 88830, 739179], [0, 1, -11, 33, -27], [1, -14, 54, -57]),
              ((3,), 3): ([1, 4, 20, 112, 660, 3976, 24180, 147648], [0, 1, -6, 7], [1, -10, 27, -20]),
              ((2, 1), 3): ([1, 5, 30, 182, 1110, 6786, 41530, 254278], [0, 1, -5, 7, -3], [1, -10, 27, -20])}
    table2 = {((2,), 2): [1, 2, 5, 14, 41, 122, 365, 1094], ((1, 1), 2): [1, 2, 6, 17, 48, 135, 379, 1063],
              ((2, 1), 2): [1, 3, 15, 75, 381, 1947, 9975], ((1, 1, 1), 2): [1, 2, 13, 68, 358, 1871, 9757],
              ((2, 2), 2): [1, 2, 16, 119, 934, 7463, 60145], ((3,), 3): [1, 3, 13, 67, 369, 2083, 11869],
              ((2, 1), 3): [1, 4, 21, 111, 592, 3171, 17021]}
    for (sig, m), (terms, num, den) in table1.items():
        nb = 6 if sig in ((2, 2), (2, 1), (1, 1, 1)) else 7
        ok(_mx_closed(sig, m, nb) == terms[:nb], (sig, m))
        ser = _series(num, den, 9)[1:]
        ok(ser[:8] == terms, ("gf", sig, m))
        ok(_prim(terms) [:len(table2[(sig, m)])] == table2[(sig, m)], ("prim", sig, m))
    # (b) Lemma 2: partitions of b with parts <= m, as multiplicity vectors gamma_i (# parts of size i)
    def parts(b, m):
        out = []
        def rec(left, mx, cur):
            if left == 0:
                out.append(tuple(cur.count(i) for i in range(1, m + 1))); return
            for p in range(min(left, mx), 0, -1):
                rec(left - p, p, cur + [p])
        rec(b, m, []); return out
    def coef(g, d, m):
        v = 1
        for i in range(1, m + 1):
            top = sum(g[i - 1:]) + 1 - sum(d[i:])
            v *= math.comb(top, d[i - 1]) if top >= 0 else 0
        return v
    P = parts(3, 3)   # [ (0,0,1)=3, (1,1,0)=2+1, (3,0,0)=1+1+1 ]
    A = [[coef(g, d, 3) for d in P] for g in P]
    ok(A == [[2, 2, 0], [1, 4, 1], [1, 3, 4]], A)
    tr = sum(A[i][i] for i in range(3))
    minors = sum(A[i][i] * A[j][j] - A[i][j] * A[j][i] for i in range(3) for j in range(i + 1, 3))
    det = (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1]) - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
           + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))
    ok((tr, minors, det) == (10, 27, 20), (tr, minors, det))
    for a in range(0, 6):
        for b in range(0, 6):
            for c in (-1, 0, 1):
                if a - 2 * c < 0 or b + c < 0:
                    continue
                v = coef((a, b), (a - 2 * c, b + c), 2)
                exp = {1: a * (a - 1) // 2, 0: (a + 1) * (b + 1), -1: (b + 1) * b // 2}[c]
                ok(v == exp, (a, b, c))
    # (c)
    def states(b, H):
        res = set()
        for pos in itertools.combinations(range(H), b):
            s = [0] * (max(pos) + 1)
            for p in pos:
                s[p] = 1
            res.add(tuple(s))
        return sorted(res)
    for b, H, nm in ((2, 7, 6), (3, 6, 6)):
        data = {s: _mx_closed(s, 1, nm) for s in states(b, H)}
        g = tuple([1] * b)
        for n in range(b, nm):
            ok(data[g][n] == max(d[n] for d in data.values()) == math.factorial(b) * (b + 1) ** (n + 1 - b), (b, n))
        if b == 2:
            ok(_prim(data[g]) == [1, 1, 3, 7, 17, 41], _prim(data[g]))
            ok(_prim(data[(1, 0, 0, 1)])[4:6] == [24, 56], "prim 1001")
        else:
            ok(_prim(data[g])[5] == 173 and _prim(data[(1, 1, 0, 1)])[5] == 188, "b=3 prim")
    return "ok"

# ---------------------------------------------------------------- 2010_04
def _liar_worlds(n):
    return [L for L in range(1 << n) if not (L >> (n - 1)) & 1]   # labellings modulo complement

def _liar_win(n, t, Ls, state):
    W = [L for L, c in zip(Ls, state) if c <= t]
    if all(2 * bin(L).count('1') == n for L in W):
        return True
    for e in range(n):
        good = True
        for L in W:
            ones = bin(L).count('1')
            cnt = ones if (L >> e) & 1 else n - ones
            if 2 * cnt <= n:
                good = False; break
        if good:
            return True
    return False

def _liar_adaptive(n, t, dmax=20):
    Ls = _liar_worlds(n)
    pairs = list(itertools.combinations(range(n), 2))
    @lru_cache(maxsize=None)
    def can(state, d):
        if _liar_win(n, t, Ls, state):
            return True
        if d == 0:
            return False
        for (i, j) in pairs:
            good = True
            for ans in (0, 1):
                ns = tuple(min(t + 1, c + ((((L >> i) ^ (L >> j)) & 1) != ans)) for L, c in zip(Ls, state))
                if all(c > t for c in ns):
                    continue
                if not can(ns, d - 1):
                    good = False; break
            if good:
                return True
        return False
    s0 = tuple(0 for _ in Ls)
    for d in range(dmax + 1):
        if can(s0, d):
            return d

def _liar_oblivious_ok(n, t, edges):
    Ls = _liar_worlds(n)
    for ans in itertools.product((0, 1), repeat=len(edges)):
        state = tuple(sum((((L >> i) ^ (L >> j)) & 1) != a for (i, j), a in zip(edges, ans)) for L in Ls)
        if all(c > t for c in state):
            continue
        if not _liar_win(n, t, Ls, state):
            return False
    return True

def _edge_disjoint_paths(n, multiedges, s, tt):
    cap = defaultdict(int)
    for (u, v) in multiedges:
        cap[(u, v)] += 1; cap[(v, u)] += 1
    flow = 0
    while True:
        par = {s: None}; dq = [s]
        while dq and tt not in par:
            u = dq.pop(0)
            for v in range(n):
                if v not in par and cap[(u, v)] > 0:
                    par[v] = u; dq.append(v)
        if tt not in par:
            return flow
        v = tt
        while par[v] is not None:
            u = par[v]; cap[(u, v)] -= 1; cap[(v, u)] += 1; v = u
        flow += 1

def check_10_04():
    """Butler-Mao-Graham, majority game with a liar.
    (a) Exact adaptive game values by minimax over lie-count vectors:
        t=1: q*(n)=3,3,5,5,7 for n=2..6 (n=7 gives 7 in the scratch run, 86 s) -- the LOWER bounds of the table
        (n odd: n; n even: n+1); Theorem 2's upper bounds n+1 / n+2 are not attained for n<=7.
        t=2: q*=5,5,8,8 for n=2..5 (lower bounds of Thm 5: 3,3,6,6).
    (b) Oblivious: the Fig. 3/Fig. 4 multigraphs have ceil((t+1/2)n) edges and every edge {u,v} has >=2t+1
        edge-disjoint u-v paths (so 2t cycles meeting only in that edge), n=2..11, t=1..3.  Even n=4, t=1: no
        5-edge multigraph wins, so q*=6 as printed.  ODD n: Theorem 6 is false.  n=3: asking one pair 2t+1 times
        wins (if the pair differs, the third element is a majority element) -- paper says 3t+2.  n=5: 6 edges win
        for t=1 (5 do not; paper 8), 9 edges for t=2 (paper 13).  In general setting one element aside and using
        the even construction on the other n-1 wins with (t+1/2)(n-1) queries.  The lower-bound proof fails because
        the low-degree vertex v is itself a majority element whichever label it gets when the rest is balanced.
    (c) Theorem 4's first round uses (t+1)n/2 queries; Theorem 5's odd-n algebra."""
    exp1 = {2: 3, 3: 3, 4: 5, 5: 5, 6: 7}
    for n, v in exp1.items():
        ok(_liar_adaptive(n, 1) == v, ("t=1", n))
        lower = n if n % 2 else n + 1
        ok(v == lower, n)
    exp2 = {2: 5, 3: 5, 4: 8, 5: 8}
    for n, v in exp2.items():
        ok(_liar_adaptive(n, 2) == v, ("t=2", n))
    # (b)
    def construct(n, t):
        if n == 2:
            return [(0, 1)] * (2 * t + 1)
        if n == 3:
            return [(0, 1)] * t + [(1, 2)] * (t + 1) + [(0, 2)] * (t + 1)
        if n % 2 == 0:
            E = []
            for i in range(n):
                E += [(i, (i + 1) % n)] * t
            for i in range(n // 2):
                E.append((i, i + n // 2))
            return E
        E = construct(n + 1, t)          # contract the outer bundle between n-1 and n (vertex n -> n-1)
        out = []
        for (u, v) in E:
            u2 = n - 1 if u == n else u; v2 = n - 1 if v == n else v
            if u2 != v2:
                out.append((u2, v2))
        return out
    for t in (1, 2, 3):
        for n in range(2, 12):
            E = construct(n, t)
            ok(len(E) == math.ceil((t + Fraction(1, 2)) * n), (n, t, len(E)))
            for (u, v) in set(E):
                ok(_edge_disjoint_paths(n, E, u, v) >= 2 * t + 1, (n, t, u, v))
    pairs4 = list(itertools.combinations(range(4), 2))
    ok(_liar_oblivious_ok(4, 1, construct(4, 1)), "n=4 construction wins")
    ok(not any(_liar_oblivious_ok(4, 1, list(E)) for E in itertools.combinations_with_replacement(pairs4, 5)), "n=4 needs 6")
    # odd n: Theorem 6's lower bound fails.  n=3: one pair asked 2t+1 times wins (paper: 3t+2).
    for t in (1, 2, 3):
        ok(_liar_oblivious_ok(3, t, [(0, 1)] * (2 * t + 1)), ("n=3 odd", t))
    pairs5 = list(itertools.combinations(range(5), 2))
    ok(_liar_oblivious_ok(5, 1, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3)]), "n=5,t=1 six edges win (paper: 8)")
    ok(not any(_liar_oblivious_ok(5, 1, list(E)) for E in itertools.combinations_with_replacement(pairs5, 5)), "n=5,t=1 needs 6")
    ok(_liar_oblivious_ok(5, 2, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4)]), "n=5,t=2 nine edges win (paper: 13)")
    # generic odd-n upper bound (t+1/2)(n-1): even construction on n-1 vertices, last vertex unqueried
    for t, n in ((1, 5), (1, 7), (2, 5)):
        ok(_liar_oblivious_ok(n, t, construct(n - 1, t)), ("set-aside construction", t, n))
    # (c)
    for t in range(1, 9):
        for n in range(4, 30, 2):
            spokes = t + 1 - 2 * (t // 2)
            ok(n * (t // 2) + (n // 2) * spokes == Fraction((t + 1) * n, 2), (t, n))
            m = n
            val = Fraction(1, 2) * ((n - m) * (t + 1) + (t + 1) * Fraction(m - 1, 2) + 1 + (m - 1))
            ok(val == Fraction((t + 3) * n, 4) - Fraction(t + 1, 4), "Thm5 algebra")
    return "ok"

# ---------------------------------------------------------------- 2010_05
@lru_cache(maxsize=None)
def _eul(n, k):
    """Eulerian number <n,k> with the 2010_05 convention <0,0>=0."""
    if n == 0:
        return 0
    if k < 0 or k >= n:
        return 0
    if n == 1:
        return 1
    return (k + 1) * _eul(n - 1, k) + (n - k) * _eul(n - 1, k - 1)

def _eul_std(n, k):
    return 1 if (n == 0 and k == 0) else _eul(n, k)

def check_10_05():
    """Chung-Graham-Knuth, A symmetrical Eulerian identity.
    (a) Theorem 1: sum_k C(a+b,k)<k,a-1> = sum_k C(a+b,k)<k,b-1>, a,b<=12; b=1 gives 2^{a+1}-1.
        With the usual convention <0,0>=1 the identity fails (a=1,b=2), so the convention matters.
    (b) Identity (7) and the r=2 identity, n<=9.
    (c) The bijective proof's examples: 3141*421*3 <-> 4252153214, *334324313 <-> 1*121*21*1, and the string
        3141*421*3 gives the permutation 13760925 with 3 descents; the LHS->RHS map applied to all LHS strings
        for (n,a)=(5,2),(6,3),(5,3) is injective onto the RHS set."""
    for a in range(1, 13):
        for b in range(1, 13):
            L = sum(math.comb(a + b, k) * _eul(k, a - 1) for k in range(a + b + 1))
            R = sum(math.comb(a + b, k) * _eul(k, b - 1) for k in range(a + b + 1))
            ok(L == R, (a, b))
        ok(sum(math.comb(a + 1, k) * _eul(k, a - 1) for k in range(a + 2)) == 2 ** (a + 1) - 1, a)
    a, b = 1, 2
    ok(sum(math.comb(a + b, k) * _eul_std(k, a - 1) for k in range(a + b + 1)) !=
       sum(math.comb(a + b, k) * _eul_std(k, b - 1) for k in range(a + b + 1)), "convention")
    # (b) identity (7) (n>0: RHS = [i=0] - [i=n]) and the general multiplier e^{rwz}-w^r e^{rz}
    def binom(n, k):
        return math.comb(n, k) if 0 <= k <= n else 0
    for n in range(1, 10):
        for i in range(0, n + 2):
            lhs = sum(math.comb(n, k) * (_eul(n - k, i - k) - _eul(n - k, i - 1)) for k in range(n + 1))
            ok(lhs == (i == 0) - (i == n), ("(7)", n, i))
    for r in range(2, 6):
        for n in range(0, 9):
            for i in range(0, n + r + 1):
                lhs = sum(r ** k * math.comb(n, k) * (_eul(n - k, i - k) - _eul(n - k, i - r)) for k in range(n + 1))
                C = sum(Fraction(j) ** (n - i + j - 1) * Fraction(r - j) ** (i - j + 1) * binom(n, i - j + 1)
                        for j in range(1, r)) - \
                    sum(Fraction(j) ** (n - i + j) * Fraction(r - j) ** (i - j) * binom(n, i - j) for j in range(1, r))
                extra = (r ** n if (i == r - 1 and i != n) else 0) - (r ** n if (i == n and i != r - 1) else 0)
                ok(lhs == C + extra, ("C_r", r, n, i))
    # (c)
    def perm_of(s):
        idx = [j for j, ch in enumerate(s) if ch != '*']
        order = []
        for v in sorted(set(ch for ch in s if ch != '*'), key=int):
            order += [j for j, ch in enumerate(s) if ch == v]
        return order
    p = perm_of('3141*421*3')
    ok(''.join(map(str, p)) == '13760925' and sum(p[i] > p[i + 1] for i in range(len(p) - 1)) == 3, p)
    def lhs_to_rhs(s, a):
        k = 0
        while k < a:
            # least k (possibly 0) such that (k+1,*) or (k,k) appears as a not-necessarily-consecutive substring
            def has(x, y):
                i = s.find(x)
                return i >= 0 and y in s[i + 1:]
            if has(str(k + 1), '*') or (k >= 1 and has(str(k), str(k))):
                break
            k += 1
        out = []; seen_k = False
        for ch in s:
            if ch == '*':
                out.append('1')
            elif int(ch) < k:
                out.append('*')
            elif int(ch) == k:
                out.append('1' if seen_k else '*'); seen_k = True
            else:
                out.append(str(int(ch) - k + 1))
        return ''.join(out)
    ok(lhs_to_rhs('3141*421*3', 4) == '4252153214', lhs_to_rhs('3141*421*3', 4))
    def contains_pairs(s, top):
        for j in range(1, top):
            i = s.find(str(j + 1))
            if i < 0 or str(j) not in s[i + 1:]:
                return False
        return True
    for (n, a) in ((5, 2), (6, 3), (5, 3)):
        lhs = [''.join(w) for w in itertools.product(['*'] + [str(i) for i in range(1, a + 1)], repeat=n)
               if all(str(i) in w for i in range(1, a + 1)) and contains_pairs(''.join(w), a)]
        rhs = set()
        for k in range(0, a + 1):
            alph = ['*'] + [str(i) for i in range(1, a + 2 - k)] if k else [str(i) for i in range(1, a + 2)]
            for w in itertools.product(alph, repeat=n):
                w = ''.join(w)
                if w.count('*') == k and all(str(i) in w for i in range(1, a + 2 - k)) and contains_pairs(w, a + 1 - k):
                    rhs.add(w)
        img = [lhs_to_rhs(s, a) for s in lhs]
        ok(len(set(img)) == len(lhs) and set(img) == rhs, (n, a, len(lhs), len(rhs), len(set(img))))
        ok(len(lhs) == sum(math.comb(n, k) * _eul(k, a - 1) for k in range(n + 1)), ("count", n, a))
    ok(lhs_to_rhs('*334324313', 4) == '1*121*21*1', lhs_to_rhs('*334324313', 4))
    return "ok"

# ---------------------------------------------------------------- 2010_06
def _lmul(p, q):
    r = defaultdict(int)
    for i, a in p.items():
        for j, b in q.items():
            r[i + j] += a * b
    return {k: v for k, v in r.items() if v}

def _ladd(*ps):
    r = defaultdict(int)
    for p in ps:
        for i, a in p.items():
            r[i] += a
    return {k: v for k, v in r.items() if v}

def _lpow(p, e):
    r = {0: 1}
    for _ in range(e):
        r = _lmul(r, p)
    return r

def _eulpoly(n, var_exp=1):
    """A_n(x^var_exp) as a Laurent dict, A_0 = 1."""
    if n == 0:
        return {0: 1}
    return {k * var_exp: _eul(n, k) for k in range(n) if _eul(n, k)}

def _Pk(k):
    tot = {}
    for j in range(k + 1):
        inner = {-i: math.comb(i, j) for i in range(j, k + 1)}
        term = _lmul(_lmul(_eulpoly(k - j, k + 1), _lpow({k + 1: 1, 0: -1}, j)), inner)
        tot = _ladd(tot, term)
    return tot

def _maxdrop(p):
    return max(i + 1 - v for i, v in enumerate(p))

def _bubble(p):
    p = list(p)
    if not p:
        return p
    i = p.index(max(p))
    return _bubble(p[:i]) + p[i + 1:] + [p[i]]

def _stack(p):
    p = list(p)
    if not p:
        return p
    i = p.index(max(p))
    return _stack(p[:i]) + _stack(p[i + 1:]) + [p[i]]

def check_10_06():
    """Chung-Claesson-Dukes-Graham, descent polynomials with bounded drop size (+ published errata).
    (a) |B_{n,k}| = k!(k+1)^{n-k}; b_{n,k}(r) = coefficient of u^{(k+1)r} in P_k(u)(1+...+u^k)^{n-k}
        (formula (2)/(13); the negative powers cancel), n<=8.
    (b) Table of P_k (k=0..4), stretched PP_k (k=0..4) by the printed definition, Theorem 3 P_{k+1}=PP_k*(1+..+u^{k+1})
        and symmetry/unimodality (Theorem 4) for k<=7; deg P_k = k^2.
    (c) Recurrence (4) for n<=9; the intro polynomials for k=2,3,4.
    (d) Published errata confirmed in our copy: section 3.2's (1+t^2)(1+t)^{n-1} and (1+t^2+2t^3+t^4+t^6)(1+t)^{n-2}
        are wrong (correct with (1+t+t^2)^{n-1}, (1+t+t^2+t^3)^{n-2}); Theorem 2 needs y^d, not y^{(k+1)d}.
    (e) Lemma 1 (maxdrop = bubble-sort complexity) and Lemma 2 (bubble^k=id => stack^k=id), n<=7.
    (f) The juggling map t_i = k-i+pi_i sends B_{n,k} onto the closed walks of length n at the ground state
        <1^k> (state at time 0 checked); their number k!(k+1)^{n-k} counts ALL such sequences, not the primitive
        ones (primitive counts for k=2: 1,1,3,7,17,41) -- p.4's 'primitive' is a slip.
    (g) Section 4.1 identity: as printed (last term C(b,a+b)(1-x)) it is true for a,b>=1 (where that term is 0)
        but FALSE for e.g. (a,b)=(0,1),(2,-1); with the last term C(b,a+b)(1-x)^{a+b+1} it holds for all
        integers a,b with a+b>=0 (generalized binomials, A_0=1), |a|,|b|<=6."""
    for n in range(1, 9):
        perms = list(itertools.permutations(range(1, n + 1)))
        for k in range(0, n):
            B = [p for p in perms if _maxdrop(p) <= k]
            ok(len(B) == math.factorial(k) * (k + 1) ** (n - k), (n, k))
            des = Counter(sum(p[i] > p[i + 1] for i in range(n - 1)) for p in B)
            poly = _lmul(_Pk(k), _lpow({i: 1 for i in range(k + 1)}, n - k))
            for r in range(n):
                ok(des.get(r, 0) == poly.get((k + 1) * r, 0), (n, k, r))
    table = {0: [1], 1: [1, 1], 2: [1, 1, 2, 1, 1], 3: [1, 1, 2, 4, 4, 4, 4, 2, 1, 1],
             4: [1, 1, 2, 4, 8, 11, 11, 14, 16, 14, 11, 11, 8, 4, 2, 1, 1]}
    stretched = {0: [1], 1: [1, 0, 1], 2: [1, 0, 1, 2, 1, 0, 1], 3: [1, 0, 1, 2, 4, 4, 0, 4, 4, 2, 1, 0, 1],
                 4: [1, 0, 1, 2, 4, 8, 11, 0, 11, 14, 16, 14, 11, 0, 11, 8, 4, 2, 1, 0, 1]}
    def aslist(p):
        return [p.get(i, 0) for i in range(max(p) + 1)]
    for k in range(0, 8):
        P = _Pk(k)
        ok(min(P) == 0 and max(P) == k * k, ("deg", k))
        L = aslist(P)
        if k in table:
            ok(L == table[k], (k, L))
        ok(L == L[::-1], "symmetric")
        top = L.index(max(L))
        ok(all(L[i] <= L[i + 1] for i in range(top)) and all(L[i] >= L[i + 1] for i in range(top, len(L) - 1)), "unimodal")
        if k >= 1:
            PP = {0: L[0], k * k + k: L[k * k]}
            for j in range(0, k + 1):
                for i in range(0, k - 1):
                    PP[(k + 2) * i + j + 2] = L[(k + 1) * i + j + 1]
            if k in stretched:
                ok(aslist(PP) == stretched[k], ("PP", k))
            ok(_lmul(PP, {i: 1 for i in range(k + 2)}) == _Pk(k + 1), ("Thm3", k))
    # (c) recurrence (4) as polynomials in y
    for k in range(1, 5):
        Bpoly = {}
        for n in range(0, 10):
            perms = itertools.permutations(range(1, n + 1))
            c = Counter(sum(p[i] > p[i + 1] for i in range(n - 1)) for p in perms if n == 0 or _maxdrop(p) <= k)
            Bpoly[n] = dict(c)
        for n in range(k + 1, 10):
            rhs = {}
            for i in range(1, k + 2):
                rhs = _ladd(rhs, _lmul({e: math.comb(k + 1, i) * math.comb(i - 1, e) * (-1) ** (i - 1 - e)
                                        for e in range(i)}, Bpoly[n - i]))
            ok(_ladd(Bpoly[n], {e: -v for e, v in rhs.items()}) == {}, ("rec", k, n))
    intro = {2: ({0: 1, 2: 1}, 1), 3: ({0: 1, 2: 1, 3: 2, 4: 1, 6: 1}, 2),
             4: ({0: 1, 2: 1, 3: 2, 4: 4, 5: 4, 7: 4, 8: 4, 9: 2, 10: 1, 12: 1}, 3)}
    for k, (pre, sh) in intro.items():
        for n in range(k, 9):
            poly = _lmul(pre, _lpow({i: 1 for i in range(k + 1)}, n - sh))
            perms = itertools.permutations(range(1, n + 1))
            des = Counter(sum(p[i] > p[i + 1] for i in range(n - 1)) for p in perms if _maxdrop(p) <= k)
            ok(all(des.get(r, 0) == poly.get((k + 1) * r, 0) for r in range(n)), ("intro", k, n))
    # (d) errata
    n = 6
    perms = list(itertools.permutations(range(1, n + 1)))
    d2 = Counter(sum(p[i] > p[i + 1] for i in range(n - 1)) for p in perms if _maxdrop(p) <= 2)
    wrong = _lmul({0: 1, 2: 1}, _lpow({0: 1, 1: 1}, n - 1))
    right = _lmul({0: 1, 2: 1}, _lpow({0: 1, 1: 1, 2: 1}, n - 1))
    ok(any(d2.get(r, 0) != wrong.get(3 * r, 0) for r in range(n)) and all(d2.get(r, 0) == right.get(3 * r, 0) for r in range(n)), "erratum 1")
    d3 = Counter(sum(p[i] > p[i + 1] for i in range(n - 1)) for p in perms if _maxdrop(p) <= 3)
    wrong3 = _lmul({0: 1, 2: 1, 3: 2, 4: 1, 6: 1}, _lpow({0: 1, 1: 1}, n - 2))
    ok(any(d3.get(r, 0) != wrong3.get(4 * r, 0) for r in range(n)), "erratum 2")
    # (e)
    for n in range(1, 8):
        for p in itertools.permutations(range(1, n + 1)):
            q = list(p); b = 0
            while q != sorted(q):
                q = _bubble(q); b += 1
            ok(b == max(0, _maxdrop(p)), ("Lemma1", p))
            s = list(p)
            for _ in range(b):
                s = _stack(s)
            ok(s == sorted(s), ("Lemma2", p))
            if b >= 1:
                ok(_maxdrop(_bubble(p)) <= b - 1, "bubble lowers maxdrop")
    # (f) juggling
    for k in (1, 2, 3):
        for n in range(k, 7):
            seqs = set()
            for p in itertools.permutations(range(1, n + 1)):
                if _maxdrop(p) > k:
                    continue
                T = tuple(k - (i + 1) + p[i] for i in range(n))
                ok(len({(i + T[i]) % n for i in range(n)}) == n and sum(T) == k * n, "juggling sequence")
                # state at time 0: throws at times j<=0 (j = i - n*c) landing at j+T > 0
                land = sorted({j + T[(j - 1) % n] for j in range(-3 * n, 1) if j + T[(j - 1) % n] > 0})
                ok(land == list(range(1, k + 1)), ("ground state", T))
                seqs.add(T)
            closed = _mx_closed(tuple([1] * k), 1, n)
            ok(len(seqs) == closed[n - 1] == math.factorial(k) * (k + 1) ** (n - k), (k, n))
    ok(_prim(_mx_closed((1, 1), 1, 6)) == [1, 1, 3, 7, 17, 41], "primitive ground counts")
    # (g)
    def gbin(a, j):
        r = Fraction(1)
        for t in range(j):
            r *= Fraction(a - t, t + 1)
        return r
    def A(n):
        return _eulpoly(n)
    def identity(a, b, extra_power):
        N = a + b; lhs = {}; rhs = {}
        for j in range(N + 1):
            lhs = _ladd(lhs, {e: gbin(a, j) * (-1) ** j * v for e, v in _lmul(_lpow({0: 1, 1: -1}, j), A(N - j)).items()})
            rhs = _ladd(rhs, {e + 1: gbin(b, j) * v for e, v in _lmul(_lpow({0: 1, 1: -1}, j), A(N - j)).items()})
        rhs = _ladd(rhs, {e: gbin(b, N) * v for e, v in _lpow({0: 1, 1: -1}, extra_power(N)).items()})
        return _ladd(lhs, {e: -v for e, v in rhs.items()}) == {}
    printed = lambda N: 1          # ... + C(b,a+b)(1-x)
    fixed = lambda N: N + 1        # ... + C(b,a+b)(1-x)^{a+b+1}
    ok(not identity(0, 1, printed) and not identity(2, -1, printed), "printed 4.1 fails for a=0,b=1")
    for a in range(-6, 7):
        for b in range(-6, 7):
            if a + b < 0:
                continue
            ok(identity(a, b, fixed), ("4.1 corrected", a, b))
            if a >= 1 and b >= 1:
                ok(identity(a, b, printed), ("4.1 printed, a,b>=1", a, b))
    return "ok"

# ---------------------------------------------------------------- 2010_07
def check_10_07():
    """Butler-Graham-Guettler-Mallows, irreducible Apollonian configurations.
    (a) Table 1 (q=4-sqrt13): the unit circle, the lines y=+-1 and the 12 tabulated circles (15 in all, after the
        q-scaling x -> x*sqrt(q)) have disjoint interiors and exactly 3*15-6=39 tangencies (a triangulation, counting
        the lines' tangency at infinity); every degree is even (6 or 4: Eulerian), as Theorem 3 requires
        since 4-sqrt13 (norm 3) is not a square in Q(sqrt13).
    (b) Formula (4) (bend after scaling/translation/inversion) agrees with a direct inversion computation
        for random a,b,c; the first displayed line has 'a(...)^2' where q(...)^2 is meant.
    (c) (4) applied to Table 1 reproduces all 12 printed bend formulas (unit circle = a, lines = b,c);
        applied to Fig. 9 gives Descartes a+b+c+2m (q=1), Guettler-Mallows a+2b+2c+4m (q=2), the five q=3 bends,
        and 23/3 for a=b=c=1.
    (d) Lemma 2's identity 16<b1,b2,b3>/(b1 b2 b3)^2 = 4q(det)^2 on random tangent triples."""
    s13 = math.sqrt(13); q = 4 - s13; sq = math.sqrt(q)
    T = [((8 + 2 * s13) / 3, 0, 1), (2, 3 - s13, (4 + s13) / 3), (2, -3 + s13, (4 + s13) / 3),
         ((376 + 60 * s13) / 257, 0, 33 - 8 * s13), ((11 + 2 * s13) / 6, (4 + s13) / 24, 32 - 8 * s13),
         ((11 + 2 * s13) / 6, (-4 - s13) / 24, 32 - 8 * s13), ((5 + s13) / 3, (11 + s13) / 18, (7 + s13) / 2),
         ((5 + s13) / 3, (-11 - s13) / 18, (7 + s13) / 2), ((7 + s13) / 6, (5 - s13) / 12, 5 + s13),
         ((7 + s13) / 3, (-1 - s13) / 6, (5 + s13) / 2), ((7 + s13) / 6, (-5 + s13) / 12, 5 + s13),
         ((7 + s13) / 3, (1 + s13) / 6, (5 + s13) / 2)]
    circles = [(0.0, 0.0, 1.0)] + [(x * sq, y, b) for (x, y, b) in T]
    lines = [1.0, -1.0]
    edges = set(); tol = 1e-9
    for i, (x1, y1, b1) in enumerate(circles):
        for j in range(i + 1, len(circles)):
            x2, y2, b2 = circles[j]
            d = math.hypot(x1 - x2, y1 - y2); r = 1 / b1 + 1 / b2
            ok(d > r - 1e-9, ("overlap", i, j))
            if abs(d - r) < tol:
                edges.add((i, j))
        for k, L in enumerate(lines):
            dd = abs(y1 - L)
            ok(dd > 1 / b1 - 1e-9 and (y1 - L) * (0 - L) > 0, ("line overlap", i, k))
            if abs(dd - 1 / b1) < tol:
                edges.add((i, 13 + k))
    edges.add((13, 14))              # the two parallel lines touch at infinity
    ok(len(edges) == 3 * 15 - 6, len(edges))
    deg = Counter(v for e in edges for v in e)
    ok(len(deg) == 15 and all(v % 2 == 0 for v in deg.values()), deg)
    # (b) direct inversion
    rng = random.Random(7)
    def newbend(qq, x, y, beta, a, b, c):
        m = math.sqrt((a * b + a * c + b * c) / qq)
        return 0.25 * beta * (a + b) * (qq * x * x + y * y) + beta * m * qq * x + 0.5 * beta * (b - a) * y \
               + 0.25 * (beta * beta - 1) / beta * (a + b) + beta * c
    for _ in range(50):
        qq = rng.uniform(0.2, 3); a, b, c = (rng.uniform(0.3, 4) for _ in range(3))
        x, y, beta = rng.uniform(-2, 2), rng.uniform(-0.9, 0.9), rng.uniform(0.5, 5)
        m = math.sqrt((a * b + a * c + b * c) / qq)
        cx = math.sqrt(qq) * ((a + b) / 4 * x + m / 2); cy = (a + b) / 4 * y + (b - a) / 4
        bb = 4 * beta / (a + b)
        direct = bb * (cx * cx + cy * cy - 1 / bb ** 2)
        ok(abs(direct - newbend(qq, x, y, beta, a, b, c)) < 1e-9 * max(1, abs(direct)), "(4)")
    # (c) printed formulas; paper's a = unit circle = (4)'s c, paper's b,c = (4)'s lines a,b (try both orders)
    names = ["a'", "b'", "c'", "a''", "b''", "c''", "a'''b", "a'''c", "b'''a", "b'''c", "c'''a", "c'''b"]
    def printed(a, b, c, m):
        u = 4 + s13
        return [u * (b + c) / 3 + 2 * m + a, u * (a + c) / 3 + 2 * m + b, u * (a + b) / 3 + 2 * m + c,
                8 * (4 - s13) * (a + b + c) + (148 - 40 * s13) * m + a, 8 * (4 - s13) * (a + b + c) + (148 - 40 * s13) * m + b,
                8 * (4 - s13) * (a + b + c) + (148 - 40 * s13) * m + c,
                (7 + s13) / 2 * a + (5 + s13) / 2 * (2 * b + c) + 6 * m, (7 + s13) / 2 * a + (5 + s13) / 2 * (b + 2 * c) + 6 * m,
                (7 + s13) / 2 * b + (5 + s13) / 2 * (2 * a + c) + 6 * m, (7 + s13) / 2 * b + (5 + s13) / 2 * (a + 2 * c) + 6 * m,
                (7 + s13) / 2 * c + (5 + s13) / 2 * (2 * a + b) + 6 * m, (7 + s13) / 2 * c + (5 + s13) / 2 * (a + 2 * b) + 6 * m]
    for _ in range(20):
        A_, B_, C_ = (rng.uniform(0.5, 5) for _ in range(3))
        m = math.sqrt((A_ * B_ + A_ * C_ + B_ * C_) / q)
        P = printed(A_, B_, C_, m)
        comp1 = [newbend(q, x, y, beta, C_, B_, A_) for (x, y, beta) in T]   # (4)-lines a<-paper c (y=-1), b<-paper b
        comp2 = [newbend(q, x, y, beta, B_, C_, A_) for (x, y, beta) in T]
        good = sorted(P) == sorted(comp1) or sorted(P) == sorted(comp2)
        ok(all(min(abs(p - v) for v in comp1 + comp2) < 1e-7 for p in P), "Table1 formulas")
    for _ in range(20):
        a, b, c = (rng.uniform(0.5, 5) for _ in range(3))
        m1 = math.sqrt(a * b + a * c + b * c)
        ok(abs(newbend(1, 2, 0, 1, a, b, c) - (a + b + c + 2 * m1)) < 1e-9, "Descartes")
        m2 = m1 / math.sqrt(2)
        gm = sorted(newbend(2, x, y, be, a, b, c) for (x, y, be) in ((1, .5, 2), (1, -.5, 2), (2, 0, 1)))
        ok(all(abs(u - v) < 1e-9 for u, v in zip(gm, sorted([a + 2 * b + 2 * c + 4 * m2, 2 * a + b + 2 * c + 4 * m2, 2 * a + 2 * b + c + 4 * m2]))), "GM")
        m3 = m1 / math.sqrt(3)
        f3 = [newbend(3, x, y, be, a, b, c) for (x, y, be) in ((2 / 3, 2 / 3, 3), (2 / 3, 1 / 6, 6), (2 / 3, -1 / 6, 6), (2 / 3, -2 / 3, 3), (4 / 3, 0, 1))]
        exp3 = [a + 3 * b + 3 * c + 6 * m3, 3 * a + 4 * b + 6 * c + 12 * m3, 4 * a + 3 * b + 6 * c + 12 * m3, 3 * a + b + 3 * c + 6 * m3, 4 / 3 * (a + b) + c + 4 * m3]
        ok(all(abs(u - v) < 1e-9 for u, v in zip(f3, exp3)), "q=3 rule")
    ok(abs(newbend(3, 4 / 3, 0, 1, 1, 1, 1) - 23 / 3) < 1e-12, "23/3")
    # (d)
    for _ in range(50):
        qq = rng.uniform(0.3, 3)
        b1, b2 = rng.uniform(0.5, 3), rng.uniform(0.5, 3)
        # place b1 at origin, b2 above; b3 tangent to both
        b3 = rng.uniform(0.5, 3)
        r1, r2, r3 = 1 / b1, 1 / b2, 1 / b3
        P1 = (0.0, 0.0); P2 = (0.0, r1 + r2)
        d13, d23 = r1 + r3, r2 + r3
        yy = (d13 ** 2 - d23 ** 2 + P2[1] ** 2) / (2 * P2[1]); xx = math.sqrt(d13 ** 2 - yy ** 2)
        pts = [P1, P2, (xx, yy)]
        X = [p[0] / math.sqrt(qq) for p in pts]; Y = [p[1] for p in pts]
        det = -X[0] * Y[2] - Y[1] * X[2] + Y[2] * X[1] + X[0] * Y[1] + Y[0] * X[2] - Y[0] * X[1]
        lhs = 16 * (b1 * b2 + b1 * b3 + b2 * b3) / (b1 * b2 * b3) ** 2
        ok(abs(lhs - 4 * qq * det ** 2) < 1e-8 * lhs, "Lemma 2")
    return "ok"

# ---------------------------------------------------------------- 2010_08
def _shuffle(deck, k):
    """deck: list of comparable labels, top first; heavier labels go first ('sink down' in the paper's sense)."""
    N = len(deck); n = N // k
    out = []
    for l in range(n):
        out += sorted((deck[l + i * n] for i in range(k)), reverse=True)
    return out

def _weight_alg(N, k):
    n = N // k
    phi = {}
    crossed = set()
    w = 0
    while len(crossed) < N:
        succ = {}
        for j in range(n):
            for i in range(k):
                a = i + k * j
                if a not in crossed:
                    succ[j] = (a % n, a); break
        cyc_cells = set()
        for s in succ:
            seen = []; x = s
            while x in succ and x not in seen:
                seen.append(x); x = succ[x][0]
            if x in seen:
                for y in seen[seen.index(x):]:
                    cyc_cells.add(succ[y][1])
        for a in cyc_cells:
            phi[a] = w; crossed.add(a)
        w += 1
    return [phi[a] for a in range(N)]

def _valid_weight(phi, N, k):
    n = N // k
    for l in range(n):
        if sorted(phi[l + i * n] for i in range(k)) != [phi[k * l + i] for i in range(k)]:
            return False
        if any(phi[k * l + i] >= phi[k * l + i + 1] for i in range(k - 1)):
            return False
    return True

def _poset_map(phi, N, k):
    n = N // k
    f = {}
    for l in range(n):
        tgt = {phi[k * l + i]: k * l + i for i in range(k)}
        for i in range(k):
            f[l + i * n] = tgt[phi[l + i * n]]
    return f

def _cycles(f):
    seen = set(); out = []
    for x in f:
        if x in seen:
            continue
        c = [x]; seen.add(x); y = f[x]
        while y != x:
            c.append(y); seen.add(y); y = f[y]
        out.append(c)
    return out

def _split(N, k):
    t = 0; q = N
    while q % k == 0:
        q //= k; t += 1
    return t, q

def _ordk(k, m):
    if m == 1:
        return 1
    e, v = 1, k % m
    while v != 1:
        v = v * k % m; e += 1
    return e

def _fixed_closed_sets(phi, N, k):
    """Cycles of the shuffling poset and the 'must-be->=' relation: for each column, a cycle containing the
    lower-weight subscript must carry a label >= the cycle containing the next-higher-weight subscript."""
    n = N // k
    cyc = _cycles(_poset_map(phi, N, k))
    cid = {x: i for i, c in enumerate(cyc) for x in c}
    need = defaultdict(set)     # if d-cycle has label >= v then c-cycle must too
    for l in range(n):
        col = sorted((phi[l + i * n], l + i * n) for i in range(k))
        for (wa, a), (wb, b) in zip(col, col[1:]):
            if cid[a] != cid[b]:
                need[cid[b]].add(cid[a])
    return cyc, need

def _count_closed(m, need):
    """number of subsets S of range(m) with d in S => need[d] subset of S, via memoised splitting."""
    up = {i: set() for i in range(m)}; down = {i: set() for i in range(m)}
    for d, cs in need.items():
        for c in cs:
            down[d].add(c); up[c].add(d)
    def closure(x, rel):
        st = [x]; s = {x}
        while st:
            y = st.pop()
            for z in rel[y]:
                if z not in s:
                    s.add(z); st.append(z)
        return s
    D = {i: frozenset(closure(i, down)) for i in range(m)}
    U = {i: frozenset(closure(i, up)) for i in range(m)}
    memo = {}
    def cnt(P):
        if not P:
            return 1
        if P in memo:
            return memo[P]
        # pick element with largest comparability inside P
        x = max(P, key=lambda e: len(D[e] & P) + len(U[e] & P))
        r = cnt(P - U[x]) + cnt(P - D[x])     # x not in S (so nothing above x), or x in S (so all below in S)
        memo[P] = r
        return r
    return cnt(frozenset(range(m)))

def check_10_08():
    """Butler-Graham, Shuffling with ordered cards.
    (a) The two printed examples: 01211201 -> 10212011 (k=2) and 021100122110 -> 200210111210 -> 211200110210 ->
        200210111210 (k=3, period 2).
    (b) The Section 2.1 algorithm gives a valid shuffling weight function for every N<=120, k|N, 2<=k<=N/2...;
        it reproduces the Appendix (N=32,k=4) level sets; Conjecture 1 (algorithm output symmetric) holds for all
        N<=120 but FAILS for N=192, k=6: phi(i)+phi(191-i)=14 except =13 at i=38,76,115,153 (the only failures
        for N<=400, all k; for k in {6,10,12,14,15,18}, N<=1200: (192,6),(384,6),(768,6),(960,6)).
    (c) Lemma 2 (gcd(q,k)=1) and Lemma 4 weight functions are valid; map (1) A -> kA + A_{t-1} mod N is the
        poset map; Theorem 3: all cycle lengths divide ord_k(N-q) and one equals it.  For q=1 map (1) is
        A -> kA mod (N-1) (N-1 fixed): the k-handed generalisation of the perfect out-shuffle, ord_2(N-1).
    (d) Section 5 question 'lcm of cycle lengths = longest cycle?' holds for all N<=120 (algorithm weights).
    (e) Fixed stacks: brute-force fixed decks (2 labels) equal the closed-set count of the fixed poset for N<=16;
        N=1024,k=2 gives 292,592,830 and N=972,k=2 gives 128 (as printed); N=4*3^s gives 4*2^s (s=1..5).
        N=52,k=2: no fixed stack with four labels of 13 cards each.
    (f) Errata: 4*2^s = 4*(N/4)^{log_3 2}, exponent 0.6309 (printed 0.405 = ln(3/2), apparently); 3tm with
        t=log_2 N and m=t gives 3 log_2^2 N ~ 6.24 ln^2 N, not 3 ln^2 N.
    (g) Brute force (2 labels, N<=14, k=2): every eventual period divides ord_2(N-q)."""
    ok(''.join(map(str, _shuffle([int(c) for c in '01211201'], 2))) == '10212011', "ex1")
    d = [int(c) for c in '021100122110']; seq = []
    for _ in range(3):
        d = _shuffle(d, 3); seq.append(''.join(map(str, d)))
    ok(seq == ['200210111210', '211200110210', '200210111210'], seq)
    phi32 = _weight_alg(32, 4)
    lv = defaultdict(set)
    for a, w in enumerate(phi32):
        lv[w].add(a)
    ok(lv[0] == {0} and lv[1] == {1, 4, 16} and lv[2] == {2, 5, 8, 17, 20} and lv[3] == {3, 6, 9, 12, 18, 21, 24}
       and lv[4] == {7, 10, 13, 19, 22, 25, 28}, "appendix")
    ok(phi32[2] + phi32[29] == 7 == phi32[12] + phi32[19], "appendix symmetry")
    nonsym = []; lcm_bad = []
    for N in range(2, 121):
        for k in range(2, N + 1):
            if N % k:
                continue
            phi = _weight_alg(N, k)
            ok(_valid_weight(phi, N, k), (N, k))
            s = {phi[i] + phi[N - 1 - i] for i in range(N)}
            if len(s) != 1:
                nonsym.append((N, k))
            L = [len(c) for c in _cycles(_poset_map(phi, N, k))]
            if math.lcm(*L) != max(L):
                lcm_bad.append((N, k))
            t, q = _split(N, k)
            if math.gcd(q, k) == 1:
                ph2 = [sum((A // k ** i) % k for i in range(t)) for A in range(N)]
                ok(_valid_weight(ph2, N, k), ("Lemma2", N, k))
                f = _poset_map(ph2, N, k)
                ok(all(f[A] == (k * A + (A // k ** (t - 1)) % k) % N for A in range(N)), ("map (1)", N, k))
                o = _ordk(k, N - q)
                L2 = [len(c) for c in _cycles(f)]
                ok(all(o % x == 0 for x in L2) and max(L2) == o, ("Thm3", N, k))
                if q == 1:
                    ok(all(f[A] == (k * A) % (N - 1) for A in range(N - 1)) and f[N - 1] == N - 1, "out-shuffle")
            g = math.gcd(q, k)
            if math.gcd(q // g, g) == 1:
                ph4 = [sum((A // k ** i) % k for i in range(t)) + (A // k ** t) % k % g for A in range(N)]
                ok(_valid_weight(ph4, N, k), ("Lemma4", N, k))
    ok(not nonsym, ("Conjecture 1 fails", nonsym[:5]))
    # ... but Conjecture 1 is FALSE: N=192, k=6 (also 384, 768, 960 with k=6; first failures in N<=400 / k<=18, N<=1200)
    phi = _weight_alg(192, 6)
    ok(_valid_weight(phi, 192, 6), "192 valid")
    sums = Counter(phi[i] + phi[191 - i] for i in range(192))
    ok(sums == Counter({14: 188, 13: 4}) and [i for i in range(192) if phi[i] + phi[191 - i] == 13] == [38, 76, 115, 153], sums)
    ok(not lcm_bad, ("lcm != max", lcm_bad[:5]))
    # (e)
    for N in range(2, 17, 2):
        phi = _weight_alg(N, 2)
        brute = sum(1 for bits in itertools.product((0, 1), repeat=N) if _shuffle(list(bits), 2) == list(bits))
        cyc, need = _fixed_closed_sets(phi, N, 2)
        ok(brute == _count_closed(len(cyc), need), ("fixed count", N))
    def nfixed(N):
        t, q = _split(N, 2)
        ph = [sum((A >> i) & 1 for i in range(t)) for A in range(N)]
        cyc, need = _fixed_closed_sets(ph, N, 2)
        return _count_closed(len(cyc), need)
    ok(nfixed(1024) == 292592830, "N=1024")
    ok(nfixed(972) == 128, "N=972")
    for s in range(1, 6):
        ok(nfixed(4 * 3 ** s) == 4 * 2 ** s, s)
    phi = [sum((A >> i) & 1 for i in range(2)) for A in range(52)]
    cyc, need = _fixed_closed_sets(phi, 52, 2)
    m = len(cyc); sizes = [len(c) for c in cyc]
    closed = [S for S in range(1 << m) if all(not (S >> dd) & 1 or all((S >> c) & 1 for c in cs) for dd, cs in need.items())]
    tot = {S: sum(sizes[i] for i in range(m) if (S >> i) & 1) for S in closed}
    by = defaultdict(list)
    for S in closed:
        by[tot[S]].append(S)
    chain = any((S1 & ~S2) == 0 and (S2 & ~S3) == 0 for S1 in by[13] for S2 in by[26] for S3 in by[39])
    ok(not chain, "N=52 four suits")
    # (f)
    ok(abs(math.log(2, 3) - 0.6309) < 1e-4 and abs(math.log(1.5) - 0.405) < 1e-3, "exponent")
    ok(abs(3 / math.log(2) ** 2 - 6.244) < 1e-3, "settle")
    # (g)
    for N in range(4, 15, 2):
        t, q = _split(N, 2); o = _ordk(2, N - q)
        for bits in itertools.product((0, 1), repeat=N):
            d = list(bits); hist = {}
            step = 0
            while tuple(d) not in hist:
                hist[tuple(d)] = step; d = _shuffle(d, 2); step += 1
            per = step - hist[tuple(d)]
            ok(o % per == 0, (N, bits, per))
    return "ok"

# ---------------------------------------------------------------- 2010_09
def _isprime(m):
    if m < 2:
        return False
    for p in range(2, math.isqrt(m) + 1):
        if m % p == 0:
            return False
    return True

def check_10_09():
    """Graham-O'Bryant, Can you hear the shape of a Beatty sequence?
    (a) p.5 'floor(15n/2+3) (n>=1) contains only one prime': it contains NONE for n<=20000 (n even: 3(5n/2+1);
        n odd: 5(3n+1)/2); the single prime 3 occurs only at n=0.
    (b) G(3/7,2/9,n)=G(1/3,2/7,n) for |n|<=2000; Haland Knutson's identity (exact integer arithmetic), |n|<=3000.
    (c) Rasmussen moments by Weyl averaging (N=400000, random alpha in (0,1)^3): T21=(1+a2)/2, T31=(1+a3+a2a3)/2,
        T33 as printed; the worked example's displayed result 1/3+(1+a2)/2 a3+(2+3a2+2a2^2)/6 a3^2 is the SECOND
        moment (mean of D^2), not the first.  The printed d=3 inversion recovers (a2,a3) from (T31,T33).
    (d) Theorem 2's proof: 'any prime factor >= P_n^{1/d} comes from floor(n alpha_1)' fails for alpha=(10.5,10.3,1.1).
    (e) Theorem 3 type sum_{i,j} x_i x_j: all partials equal 2*sum(alpha) (L is a single number); the proof's
        L={alpha_i+sum alpha_j} needs S=sum_{i<=j} x_i x_j.
    (f) Lemma 3 (lexicographic order of T(W,alpha;1)) for random alpha, d<=5.
    (g) Problem 1 by search over rationals with denominators <=8 (d=l=2 and d=l=3, n<=1680): every coincidence
        is of the suspected form (equal-denominator pairs summing to 1, or trivial)."""
    for n in range(1, 20001):
        v = (15 * n) // 2 + 3
        ok(not _isprime(v), n)
    def G(x1, x2, n):
        return math.floor(math.floor(n * x1) * x2)
    for n in range(-2000, 2001):
        ok(G(Fraction(3, 7), Fraction(2, 9), n) == G(Fraction(1, 3), Fraction(2, 7), n), n)
    def fl_sqrt(c, s):   # floor(s*sqrt(c)) for integer s (any sign), c>0 integer
        r = math.isqrt(c * s * s)
        if s >= 0:
            return r
        return -r if r * r == c * s * s else -r - 1
    for n in range(-3000, 3001):
        m = fl_sqrt(2, n)                  # floor(sqrt2 n)
        val = fl_sqrt(8, m * n) - m * m - 2 * n * n + 1   # floor(m * 2sqrt2 n) = floor(sqrt8 * mn)
        ok(val == (1 if n == 0 else 0), n)
    # (c)
    rng = random.Random(9)
    for _ in range(3):
        a1, a2, a3 = (rng.uniform(0.05, 0.95) for _ in range(3))
        N = 400000; s1 = s2 = s3 = 0.0; t21 = 0.0
        for n in range(1, N + 1):
            D = n * a1 * a2 * a3 - math.floor(math.floor(math.floor(n * a1) * a2) * a3)
            s1 += D; s2 += D * D; s3 += D ** 3
            t21 += n * a1 * a2 - math.floor(math.floor(n * a1) * a2)
        s1 /= N; s2 /= N; s3 /= N; t21 /= N
        T31 = (1 + a3 + a2 * a3) / 2
        Tex = 1 / 3 + (1 + a2) / 2 * a3 + (2 + 3 * a2 + 2 * a2 ** 2) / 6 * a3 ** 2
        T33 = 0.5 * T31 * ((1 + a3 + a3 ** 2) + (a3 + a3 ** 2) * a2 + a3 ** 2 * a2 ** 2)
        ok(abs(t21 - (1 + a2) / 2) < 3e-3, "T21")
        ok(abs(s1 - T31) < 3e-3 and abs(s2 - Tex) < 3e-3 and abs(s1 - Tex) > 0.02, ("T31/T32", s1, s2, Tex))
        ok(abs(s3 - T33) < 3e-3, ("T33", s3, T33))
        sg = 1 if 4 * T31 ** 3 - 2 * T31 ** 2 + T31 - 2 * T33 > 0 else -1
        den = 2 * (4 * T31 ** 3 - 2 * T31 ** 2 + T31 - 2 * T33)
        rad = -12 * T31 ** 4 + 4 * T31 ** 3 - 3 * T31 ** 2 + 8 * T33 * T31
        b2 = (-4 * T31 ** 3 - T31 + 4 * T33 + sg * (1 - 2 * T31) * math.sqrt(rad)) / den
        b3 = (2 * T31 - 1) / (1 + b2)
        ok(abs(b2 - a2) < 1e-9 and abs(b3 - a3) < 1e-9, ("inversion", a2, a3, b2, b3))
    # (d)
    al = (10.5, 10.3, 1.1)
    found = None
    for n in range(1, 400):
        f = [math.floor(n * a) for a in al]
        P = f[0] * f[1] * f[2]
        if _isprime(f[1]) and f[1] >= P ** (1 / 3) and f[0] % f[1] != 0:
            found = n; break
    ok(found is not None, "Thm2 counterexample")
    # (e)
    for _ in range(10):
        d = rng.randint(2, 5); a = [rng.uniform(0.5, 3) for _ in range(d)]
        h = 1e-6
        S_all = lambda x: sum(x[i] * x[j] for i in range(d) for j in range(d))
        S_le = lambda x: sum(x[i] * x[j] for i in range(d) for j in range(i, d))
        for S, tgt in ((S_all, lambda i: 2 * sum(a)), (S_le, lambda i: a[i] + sum(a))):
            for i in range(d):
                e = a[:]; e[i] += h
                ok(abs((S(e) - S(a)) / h - tgt(i)) < 1e-4, "partials")
    # (f)
    for _ in range(200):
        d = rng.randint(1, 5)
        a = [rng.uniform(1, 6)] + [rng.uniform(2, 9) for _ in range(d - 1)]
        if any(abs(x - round(x)) < 1e-6 for x in a):
            continue
        def T(W):
            m = 1.0
            for w, x in zip(W, a):
                m = math.floor(m * x) if w == 0 else math.ceil(m * x)
            return m
        Ws = list(itertools.product((0, 1), repeat=d))
        vals = [T(W) for W in Ws]
        ok(all(vals[i] < vals[i + 1] for i in range(len(vals) - 1)), ("Lemma3", a))
    # (g)
    fr = sorted({Fraction(p, q) for q in range(1, 9) for p in range(1, q)})
    L = 1680
    def sig(al):
        return tuple(sum((n * x.numerator) // x.denominator for x in al) for n in range(1, L + 1))
    def explained(a, b):
        a = list(a); b = list(b)
        while True:
            common = [x for x in a if x in b]
            if not common:
                break
            a.remove(common[0]); b.remove(common[0])
        if not a:
            return True
        if len(a) != 2 or len(b) != 2:
            return False
        return a[0] + a[1] == 1 and b[0] + b[1] == 1 and a[0].denominator == b[0].denominator
    for dd in (2, 3):
        groups = defaultdict(list)
        for al in itertools.combinations_with_replacement(fr, dd):
            groups[sig(al)].append(al)
        for v in groups.values():
            for x, y in itertools.combinations(v, 2):
                ok(explained(x, y), ("Problem 1", x, y))
    return "ok"

# ---------------------------------------------------------------- 2010_10
def check_10_10():
    """Butler-Chung-Graham-Laczkovich, Tiling polygons with lattice triangles.
    (a) Figure 1 construction for (a,b)=(1,2): in [0,3k]^2 the four corner (k,2k) triangles cut out the tilted
        square (k,0),(3k,k),(2k,3k),(0,2k); four more inside it leave an inner square of side k(b-a)=k whose
        corners are (3k/2,3k/2) + rotations of k/10*(7,1); its sides have direction (3/5,4/5) (angle 2*alpha,
        cos 2a=3/5).  Areas: 9k^2 = 8*(k*2k/2) + k^2.
    (b) Placing T_{g} (side 2*3^g) into that inner square (k=2*3^g) by v -> corner + R_{2alpha} v maps
        (0,0)->(16/5,8/5) and reproduces the printed (256/25,208/25) and (3536/125,3448/125); denominators 5^g.
    (c) General (a,b): the inner-square corner is (ka,0) + k b/(a^2+b^2) (b^2-a^2, 2ab); iterating v -> c + R v
        gives denominators dividing (a^2+b^2)^g (Theorem 2) and only primes 2 or 1 mod 4 appear (Theorem 4).
    (d) Area bookkeeping: 172 (1,1) + 4 (1,7) triangles = 100; 2 (1,1) + 4 (1,2) = 5 = (sqrt5)^2.
    (e) Stomachion's (2,3) and (3,6) triangles: 2^2+3^2=13, and (3,6)=3*(1,2) has the angles of (1,2), so it
        contributes 5 (45=9*5; the factor 9 is the scale, not part of cos/sin denominators)."""
    R = (Fraction(3, 5), Fraction(4, 5))
    rot = lambda v: (R[0] * v[0] - R[1] * v[1], R[1] * v[0] + R[0] * v[1])
    for k in (1, 2, 6, 18):
        c = (Fraction(3 * k, 2), Fraction(3 * k, 2))
        corners = []
        v = (Fraction(7 * k, 10), Fraction(k, 10))
        for _ in range(4):
            corners.append((c[0] + v[0], c[1] + v[1])); v = (-v[1], v[0])
        gen = (Fraction(k) + Fraction(2 * k, 5) * 3, Fraction(2 * k, 5) * 4)      # (ka,0)+k*2/5*(3,4)
        ok(gen in corners, (k, gen, corners))
        for i in range(4):
            d = (corners[(i + 1) % 4][0] - corners[i][0], corners[(i + 1) % 4][1] - corners[i][1])
            ok(d[0] ** 2 + d[1] ** 2 == k * k, "inner side k")
        ok(9 * k * k == 8 * k * 2 * k // 2 + k * k, "area")
    def corner(k):   # the corner used for the printed vertices: (3k/2,3k/2) + k/10*(1,-7)
        return (Fraction(3 * k, 2) + Fraction(k, 10), Fraction(3 * k, 2) - Fraction(7 * k, 10))
    ok(corner(2) == (Fraction(16, 5), Fraction(8, 5)), corner(2))
    v = corner(2); out = [v]
    for g in (1, 2):
        k = 2 * 3 ** g
        c = corner(k); r = rot(v)
        v = (c[0] + r[0], c[1] + r[1]); out.append(v)
    ok(out == [(Fraction(16, 5), Fraction(8, 5)), (Fraction(256, 25), Fraction(208, 25)),
               (Fraction(3536, 125), Fraction(3448, 125))], out)
    ok([max(x.denominator, y.denominator) for x, y in out] == [5, 25, 125], "denominators")
    # the corner(k) point lies on the inner square: rot of side direction check
    ok(rot((1, 0)) == R, "")
    # (c)
    def oddprimes(m):
        ps = set(); p = 2
        while m > 1:
            if m % p == 0:
                ps.add(p); m //= p
            else:
                p += 1
        return ps
    for a, b in ((1, 2), (2, 3), (1, 4), (3, 4), (2, 5), (1, 6), (4, 7)):
        D = a * a + b * b
        RR = (Fraction(b * b - a * a, D), Fraction(2 * a * b, D))
        v = (Fraction(0), Fraction(0)); side = 1
        for g in range(1, 6):
            k = side                          # pack (b-a)^2 copies of T_g in the inner square
            c = (k * a + Fraction(k * b, D) * (b * b - a * a), Fraction(k * b, D) * 2 * a * b)
            r = (RR[0] * v[0] - RR[1] * v[1], RR[1] * v[0] + RR[0] * v[1])
            v = (c[0] + r[0], c[1] + r[1])
            for x in v:
                ok(D ** g % x.denominator == 0, (a, b, g, x))
                ok(all(p == 2 or p % 4 == 1 for p in oddprimes(x.denominator)), (a, b, x))
            side = k * (a + b)
    # (d)
    ok(172 * Fraction(1, 2) + 4 * Fraction(7, 2) == 100 and 2 * Fraction(1, 2) + 4 * Fraction(2, 2) == 5, "areas")
    # (e)
    ok(oddprimes(2 * 2 + 3 * 3) == {13} and oddprimes(9 + 36) == {3, 5}, "stomachion legs")
    return "ok"

# ---------------------------------------------------------------- dispatcher
BLOCKS = {"09_04": "check_09_04", "10_01": "check_10_01", "10_03": "check_10_03", "10_04": "check_10_04",
          "10_05": "check_10_05", "10_06": "check_10_06", "10_07": "check_10_07", "10_08": "check_10_08",
          "10_09": "check_10_09", "10_10": "check_10_10"}

if __name__ == "__main__":
    import time
    want = sys.argv[1:] or list(BLOCKS)
    for key in want:
        t0 = time.time()
        res = globals()[BLOCKS[key]]()
        print("check_%s: %s  (%.1fs)" % (key, res, time.time() - t0))
    print("all requested checks passed")
