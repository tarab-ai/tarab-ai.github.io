#!/usr/bin/env python3
"""Reader computations for batch 07 (papers 1973_03 ... 1974_04).
Plain python3, standard library only.  Run:  python3 batch-07-checks.py
(add the argument  slow  to also run the 4x4x3 window bound, about a minute).
Every block prints what it checked; an AssertionError means a claim in the notes is wrong."""
import sys, itertools, math, random
from fractions import Fraction as F
from math import comb, isqrt, gcd

random.seed(7)
SLOW = 'slow' in sys.argv[1:]

def head(s):
    print('\n' + '=' * 78 + '\n' + s + '\n' + '=' * 78)

# ----------------------------------------------------------------------------
# 1973_03  Covering the positive integers by disjoint sets {[n*alpha+beta]}
# ----------------------------------------------------------------------------
def beatty_set(alpha, beta, limit):
    """S(alpha,beta) = {floor(n*alpha+beta): n>=1} below limit; alpha, beta exact Fractions."""
    out = []
    n = 1
    while True:
        v = (n * alpha + beta).__floor__()
        if v >= limit:
            break
        out.append(v)
        n += 1
    return out

def cover_counts(sets, limit):
    c = [0] * limit
    for s in sets:
        for v in s:
            if 0 <= v < limit:
                c[v] += 1
    return c

def is_ecf(sets, limit, start):
    c = cover_counts(sets, limit)
    return all(x == 1 for x in c[start:])

def check_73_03():
    head('1973_03  eventual covering families (ECF)')
    L = 3000
    ex = {
        '{S(2,0),S(2,1)}': [(F(2), F(0)), (F(2), F(1))],
        '{S(3/2,1),S(3,0)}': [(F(3, 2), F(1)), (F(3), F(0))],
        '{S(9/7,0),S(9/2,-1/2)}': [(F(9, 7), F(0)), (F(9, 2), F(-1, 2))],
        '{S(7/4,0),S(7/2,-1),S(7,-3)}': [(F(7, 4), F(0)), (F(7, 2), F(-1)), (F(7), F(-3))],
    }
    for name, fam in ex.items():
        sets = [beatty_set(a, b, L) for a, b in fam]
        first = next(s for s in range(L) if is_ecf(sets, L, s))
        dens = sum(1 / a for a, b in fam)
        assert dens == 1
        print(f'  {name}: exact cover of every integer >= {first} (checked below {L}); sum 1/alpha = {dens}')
    # the family alpha_i = (2^m-1)/2^(m-i), beta_i = 1-2^(i-1)   (m=3 is the paper's fourth example)
    for m in range(2, 8):
        fam = [(F(2 ** m - 1, 2 ** (m - i)), F(1 - 2 ** (i - 1))) for i in range(1, m + 1)]
        sets = [beatty_set(a, b, L) for a, b in fam]
        assert is_ecf(sets, L, 1), m
    print('  alpha_i=(2^m-1)/2^(m-i), beta_i=1-2^(i-1), m=2..7: exact covers of the positive integers, all moduli distinct')
    # irrational example with golden ratio: S(2phi,0), S(2phi,phi), S(phi^2,0)
    def fl_phi(k):          # floor(k*phi), phi=(1+sqrt5)/2, exact
        return (k + isqrt(5 * k * k)) // 2
    A = [fl_phi(2 * n) for n in range(1, L)]
    B = [fl_phi(2 * n + 1) for n in range(1, L)]
    C = [fl_phi(n) + n for n in range(1, L)]
    assert is_ecf([A, B, C], L, 2)
    print('  {S(2phi,0),S(2phi,phi),S(phi^2,0)}: exact cover of every integer >= 2 (two equal moduli, as the Corollary demands)')
    # construction (1): alpha1 = sqrt2, alpha2 = 2+sqrt2, beta_i = t_i*alpha_i with t1+t2 = 1 (Skolem's condition)
    from decimal import Decimal, getcontext
    getcontext().prec = 60
    r2 = Decimal(2).sqrt()
    a1, a2 = r2, 2 + r2
    def S(alpha, beta, lim):
        out = []; n = 1
        while True:
            v = int((n * alpha + beta).to_integral_value(rounding='ROUND_FLOOR'))
            if v >= lim: break
            out.append(v); n += 1
        return out
    t1, t2 = Decimal(3) / 10, Decimal(7) / 10
    b1, b2 = t1 * a1, t2 * a2
    assert is_ecf([S(a1, b1, L), S(a2, b2, L)], L, 3)
    cong1 = [(2, 0), (4, 1), (4, 3)]            # exact covering congruences {an+b}
    cong2 = [(3, 0), (3, 1), (6, 2), (6, 5)]
    fam = [S(a1 * a, a1 * b + b1, L) for a, b in cong1] + [S(a2 * a, a2 * b + b2, L) for a, b in cong2]
    st = next(s for s in range(L) if is_ecf(fam, L, s))
    print(f'  construction (1) with sqrt2, 2+sqrt2 and congruences {cong1}, {cong2}: 7 sets, exact cover from {st} on')
    bad = [S(a1, b1, L), S(a2, b2 + Decimal(1) / 3, L)]
    c = cover_counts(bad, L)
    assert any(x != 1 for x in c[100:])
    print('  violating beta1/alpha1+beta2/alpha2 = 0 (mod 1): collisions and gaps persist (first 2-covered/uncovered above 100:',
          next(i for i in range(100, L) if c[i] == 2), next(i for i in range(100, L) if c[i] == 0), ')')

# ----------------------------------------------------------------------------
# 1973_04  Euclidean Ramsey theorems II
# ----------------------------------------------------------------------------
def a_dirs(m):
    """unit vectors of the simplicial lattice in coordinates w.r.t. v_1..v_m: e_i and e_i-e_j"""
    D = []
    for i in range(m):
        e = [0] * m; e[i] = 1; D.append(tuple(e))
    for i in range(m):
        for j in range(i + 1, m):
            e = [0] * m; e[i] = 1; e[j] = -1; D.append(tuple(e))
    return D

def max_triple_free(n, triples):
    """exact maximum subset of range(n) containing no triple (branch and bound)."""
    tri = [tuple(t) for t in triples]
    through = [[] for _ in range(n)]
    for ti, T in enumerate(tri):
        for v in T:
            through[v].append(ti)
    best = [0, None]
    state = [0] * n
    def bound():
        used = set(); k = 0
        for T in tri:
            if state[T[0]] == -1 or state[T[1]] == -1 or state[T[2]] == -1:
                continue
            und = [v for v in T if state[v] == 0]
            if any(v in used for v in und):
                continue
            used.update(und); k += 1
        return sum(1 for s in state if s >= 0) - k
    def rec(i):
        if bound() <= best[0]:
            return
        while i < n and state[i] != 0:
            i += 1
        if i == n:
            c = sum(1 for s in state if s == 1)
            if c > best[0]:
                best[0] = c; best[1] = [v for v in range(n) if state[v] == 1]
            return
        ok = True
        for ti in through[i]:
            if all(state[u] == 1 for u in tri[ti] if u != i):
                ok = False; break
        if ok:
            state[i] = 1; rec(i + 1); state[i] = 0
        state[i] = -1; rec(i + 1); state[i] = 0
    rec(0)
    return best

def torus_triples(N, m):
    pts = list(itertools.product(range(N), repeat=m)); idx = {p: i for i, p in enumerate(pts)}
    T = set()
    for p in pts:
        for d in a_dirs(m):
            T.add(frozenset(idx[tuple((p[k] + t * d[k]) % N for k in range(m))] for t in range(3)))
    return pts, [sorted(t) for t in T if len(t) == 3]

def box_triples(dims):
    pts = list(itertools.product(*[range(a) for a in dims])); idx = {p: i for i, p in enumerate(pts)}
    m = len(dims); T = set()
    for p in pts:
        for d in a_dirs(m):
            q = [tuple(p[k] + t * d[k] for k in range(m)) for t in range(3)]
            if all(x in idx for x in q):
                T.add(frozenset(idx[x] for x in q))
    return pts, [sorted(t) for t in T]

def count_exact_transversals(m):
    """subsets E of Z_3^m meeting every line in the directions e_i, e_i-e_j exactly once"""
    pts, lines = torus_triples(3, m)
    n = len(pts)
    through = [[] for _ in range(n)]; closing = [[] for _ in range(n)]
    for li, Lq in enumerate(lines):
        for v in Lq: through[v].append(li)
        closing[max(Lq)].append(li)
    cnt = [0] * len(lines); sol = [0]
    def rec(v):
        if v > 0 and any(cnt[li] != 1 for li in closing[v - 1]):
            return
        if v == n:
            sol[0] += 1; return
        if all(cnt[li] == 0 for li in through[v]):
            for li in through[v]: cnt[li] += 1
            rec(v + 1)
            for li in through[v]: cnt[li] -= 1
        rec(v + 1)
    rec(0)
    return len(lines), sol[0]

def arrows_triangle(n, edges):
    """True if every 2-colouring of the edge list has a monochromatic triangle (backtracking)."""
    E = list(edges); eid = {frozenset(e): i for i, e in enumerate(E)}
    tris = []
    for a, b, c in itertools.combinations(range(n), 3):
        if all(frozenset(p) in eid for p in ((a, b), (a, c), (b, c))):
            tris.append((eid[frozenset((a, b))], eid[frozenset((a, c))], eid[frozenset((b, c))]))
    by_edge = [[] for _ in E]
    for t in tris:
        for e in t: by_edge[e].append(t)
    col = [-1] * len(E)
    def rec(i):
        if i == len(E):
            return True          # a colouring with no monochromatic triangle
        for c in (0, 1):
            col[i] = c
            if not any(col[t[0]] == col[t[1]] == col[t[2]] for t in by_edge[i]):
                if rec(i + 1):
                    return True
        col[i] = -1
        return False
    col[0] = 0
    return not rec(1), len(tris)

def check_73_04():
    head('1973_04  Euclidean Ramsey theorems II')
    # --- Theorem 7: points (e_i+e_j)/sqrt2 <-> edges of K_n; (1,1,sqrt2)-triangles <-> paths with 3 edges
    def d2(p, q):   # squared distance between edge-points
        return 2 - len(set(p) & set(q)) if p != q else 0     # share a vertex: 1, disjoint: 2
    for n in range(4, 8):
        E = list(itertools.combinations(range(n), 2))
        t = 0
        for x, y, z in itertools.combinations(E, 3):
            if sorted((d2(x, y), d2(x, z), d2(y, z))) == [1, 1, 2]:
                t += 1
        assert t == 12 * comb(n, 4)
        assert F(t, len(E) ** 2) > 2 - F(8, n)
    print('  Thm 7: number of (1,1,sqrt2)-triangles in the C(n,2)-point set = 12*C(n,4) > (2-8/n)|S|^2   (n=4..7)')
    for n in range(3, 8):
        E = list(itertools.combinations(range(n), 2))
        def has_p4(sub):
            for x, y, z in itertools.combinations(sub, 3):
                if sorted((d2(x, y), d2(x, z), d2(y, z))) == [1, 1, 2]:
                    return True
            return False
        best = 0
        for k in range(len(E), 0, -1):
            if any(not has_p4(sub) for sub in itertools.combinations(E, k)):
                best = k; break
        assert best == (n if n % 3 == 0 else n - 1)
        print(f'    n={n}: largest subset with no (1,1,sqrt2)-triangle has {best} points', '(= n: the statement "any n points" fails, the proof gives n+1)' if best == n else '')
    # --- Theorem 8
    for n in (12, 30, 300):
        N = F(3 * n, 2); tri = comb(n, 2) * F(n, 2)
        assert tri == F(2, 27) * (1 - F(1, n)) * N ** 3
    assert all((F(2, 27) * (1 - F(1, n)) > F(1, 15)) == (n > 10) for n in range(2, 100))
    # distance from (e_i,0,0) to (1/n,...,1/n,y,z) is 1 iff y^2+z^2 = 1/n (the print has z^2 = 1/n)
    n = 9
    assert (1 - F(1, n)) ** 2 + (n - 1) * F(1, n) ** 2 + F(1, n) == 1
    print('  Thm 8: C(n,2)*n/2 = (2/27)(1-1/n)N^3, exceeds N^3/15 exactly when n > 10; needs y^2+z^2 = 1/n')
    # --- Theorem 9
    m, k = 8, 2
    P = [frozenset(c) for c in itertools.combinations(range(m), 2 * k)]
    sq = 0
    for a in range(len(P)):
        for b in range(a + 1, len(P)):
            if P[a] & P[b]: continue                       # diagonal: disjoint supports
            for c in range(a + 1, len(P)):
                if len(P[c] & P[a]) != k or len(P[c] & P[b]) != k: continue
                dd = (P[a] | P[b]) - P[c]
                if len(dd) == 2 * k and dd in P and P.index(dd) > c:
                    sq += 1
    Q = lambda m, k: F(comb(m, 2 * k) * comb(m - 2 * k, 2 * k) * comb(2 * k, k) ** 2, 8)
    assert sq == Q(m, k), (sq, Q(m, k))
    print(f'  Thm 9: m=8,k=2: unit squares counted by brute force {sq}, formula Q = {Q(m, k)}')
    wrong = 0
    for m in range(16, 400):
        k = isqrt(m) // 2
        lhs = F(comb(m - 2 * k, 2 * k), comb(m, 2 * k)); rhs = F(m - 2 * k, m) ** (2 * k)
        if lhs > rhs: wrong += 1
    print(f'    printed inequality C(m-2k,2k)/C(m,2k) > ((m-2k)/m)^(2k): true for {wrong} of the m in [16,400) (it is reversed)')
    ok = [m for m in range(4, 3000) if isqrt(m) // 2 >= 1 and Q(m, isqrt(m) // 2) >= comb(m, 2 * (isqrt(m) // 2)) ** 2]
    bad = [m for m in range(4, 3000) if m not in set(ok)]
    print(f'    Q >= N^2 holds for all m in [{max(bad) + 1}, 3000); fails for {len(bad)} values, the largest m = {max(bad)}')
    # --- pairs at distance 5 in the n x n lattice
    for n in range(5, 12):
        pts = [(x, y) for x in range(n) for y in range(n)]
        c5 = sum(1 for p, q in itertools.combinations(pts, 2) if (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2 == 25)
        c1 = sum(1 for p, q in itertools.combinations(pts, 2) if (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2 == 1)
        assert c1 == 2 * n * (n - 1)
        assert c5 == 2 * n * (n - 5) + 4 * (n - 3) * (n - 4)
        assert c5 != 2 * n * (n - 5) + 2 * (n - 3) * (n - 4)
    print('  p.543: pairs at distance 5 in the n x n lattice = 2n(n-5)+4(n-3)(n-4)  (print: 2n(n-5)+2(n-3)(n-4)), n=5..11')
    # --- Theorem 10: no closed polygon with an odd number of sides of equal length in Z^2
    for dsq in range(1, 131):
        V = [(x, y) for x in range(-12, 13) for y in range(-12, 13) if x * x + y * y == dsq]
        if not V: continue
        reach = {(0, 0)}
        for steps in range(1, 8):
            reach = {(p[0] + v[0], p[1] + v[1]) for p in reach for v in V}
            assert ((0, 0) in reach) == (steps % 2 == 0), (dsq, steps)
    print('  Thm 10: for every d^2 <= 130, closed walks with all steps of length d in Z^2 exist for 2,4,6 steps, never for 1,3,5,7')
    # --- the "undecided" simplicial-lattice question
    for m in (2, 3, 4):
        nl, ns = count_exact_transversals(m)
        print(f'  Z_3^{m}: {nl} lines in the directions e_i, e_i-e_j; subsets meeting every line exactly once: {ns}')
        assert ns == (3 if m == 2 else 0)
    # Fourier explanation: characters a with a_i != 0 and a_i != a_j for all i<j
    for m in (2, 3, 4):
        good = [a for a in itertools.product(range(3), repeat=m)
                if all(x != 0 for x in a) and len(set(a)) == m]
        print(f'    characters of Z_3^{m} allowed to carry Fourier mass: {len(good)}')
        assert (len(good) > 0) == (m == 2)
    pts, T = torus_triples(3, 3)
    b = max_triple_free(len(pts), T)
    assert b[0] == 14
    print(f'  period-3 sets in the 3-dim simplicial lattice with no 3 consecutive collinear points: max density {b[0]}/27')
    print('    one such set (coordinates mod 3):', ' '.join(''.join(map(str, pts[v])) for v in b[1]))
    pts, T = box_triples((3, 3, 3))
    b = max_triple_free(len(pts), T)
    assert b[0] == 16
    # independent confirmation for the 3x3x3 window by a layer computation
    lay = list(itertools.product(range(3), range(3))); li = {p: i for i, p in enumerate(lay)}
    inl = []
    for (x, y) in lay:
        for d in ((1, 0), (0, 1), (1, -1)):
            q = [(x + t * d[0], y + t * d[1]) for t in range(3)]
            if all(p in li for p in q): inl.append(sum(1 << li[p] for p in q))
    valid = [s for s in range(512) if all(s & t != t for t in inl)]
    cross = []        # (point in layer z=0, point in z=1, point in z=2), all directions with a v_3 component
    for (x, y) in lay:
        for d in ((0, 0, 1), (1, 0, -1), (0, 1, -1)):
            q = [(x + t * d[0], y + t * d[1], 0 + t * d[2]) for t in range(3)]
            q2 = [(x + t * d[0], y + t * d[1], 2 + t * d[2]) for t in range(3)]
            for qq in (q, q2):
                if all((p[0], p[1]) in li and 0 <= p[2] <= 2 for p in qq):
                    byz = {p[2]: li[(p[0], p[1])] for p in qq}
                    cross.append((byz[0], byz[1], byz[2]))
    cross = sorted(set(cross))
    bestsub = [0] * 512
    for s in valid:
        bestsub[s] = bin(s).count('1')
    for s in range(512):
        for i in range(9):
            if s >> i & 1:
                bestsub[s] = max(bestsub[s], bestsub[s & ~(1 << i)])
    best2 = 0
    for s0 in valid:
        for s2 in valid:
            forb = 0
            for a, mid, c in cross:
                if s0 >> a & 1 and s2 >> c & 1: forb |= 1 << mid
            best2 = max(best2, bin(s0).count('1') + bin(s2).count('1') + bestsub[511 & ~forb])
    assert best2 == 16, best2
    print(f'  3x3x3 window (36 triples): at most 16 of 27 points, two methods  =>  density <= 16/27 < 2/3 in every dimension m >= 3')
    pts, T = box_triples((4, 3, 3)); b = max_triple_free(len(pts), T)
    print(f'  4x3x3 window: {b[0]}/36')
    if SLOW:
        pts, T = box_triples((4, 4, 3)); b = max_triple_free(len(pts), T)
        assert b[0] == 28
        print(f'  4x4x3 window: {b[0]}/48 = 7/12')
    else:
        print('  (4x4x3 window gives 28/48 = 7/12; run with the argument "slow")')
    # linear construction mod 4, density 1/2: x1+2x2+3x3 mod 4 in {2,3}
    Sset = {2, 3}
    for p in itertools.product(range(4), repeat=3):
        for d in a_dirs(3):
            vals = [sum((p[k] + t * d[k]) * (k + 1) for k in range(3)) % 4 for t in range(3)]
            assert not all(v in Sset for v in vals)
    print('  {x: x1+2x2+3x3 mod 4 in {2,3}}: density 1/2, no three consecutive collinear points (m=3)')
    # norm form mod 3: a 3-colouring of the simplicial lattice of any dimension
    for m in (2, 3, 4, 5):
        Qf = lambda x: sum(v * v for v in x) + sum(x[i] * x[j] for i in range(m) for j in range(i + 1, m))
        assert all(Qf(d) == 1 for d in a_dirs(m))
        for p in itertools.product(range(3), repeat=m):
            for d in a_dirs(m):
                vals = {Qf(tuple(p[k] + t * d[k] for k in range(m))) % 3 for t in range(3)}
                assert len(vals) > 1
        cnt = sum(1 for p in itertools.product(range(3), repeat=m) if Qf(p) % 3 == 0)
        print(f'    m={m}: |x|^2 mod 3 is a 3-colouring with no monochromatic triple; class sizes mod 3: {cnt}/{3 ** m} for value 0')
    # --- Theorem 24, third statement: K_3 + C_5 = K_8 - C_5
    edges = [(i, j) for i in range(3) for j in range(i + 1, 3)] + [(i, 3 + j) for i in range(3) for j in range(5)] + [(3 + j, 3 + (j + 1) % 5) for j in range(5)]
    forced, ntri = arrows_triangle(8, edges)
    assert forced and len(edges) == 23
    # geometric realization: p1,p2,p3 three consecutive vertices of a regular pentagon, q_1..q_5 on the line L near the star tip q
    cx = lambda k: (math.cos(math.radians(90 + 72 * k)), math.sin(math.radians(90 + 72 * k)))
    p = {i: cx(i - 1) for i in range(1, 6)}      # p1 at the top, counterclockwise
    def inter(a, b, c, d):     # intersection of lines ab and cd
        x1, y1 = a; x2, y2 = b; x3, y3 = c; x4, y4 = d
        den = (x1 - x2) * (y3 - y4) - (y1 - y2) * (x3 - x4)
        px = ((x1 * y2 - y1 * x2) * (x3 - x4) - (x1 - x2) * (x3 * y4 - y3 * x4)) / den
        py = ((x1 * y2 - y1 * x2) * (y3 - y4) - (y1 - y2) * (x3 * y4 - y3 * x4)) / den
        return (px, py)
    q = inter(p[5], p[1], p[3], p[4])
    lam = 1e-4
    q1 = (q[0] + lam * (p[5][0] - q[0]), q[1] + lam * (p[5][1] - q[1]))
    q5 = (q[0] + lam * (p[4][0] - q[0]), q[1] + lam * (p[4][1] - q[1]))
    qs = [tuple(q1[i] + s * (q5[i] - q1[i]) for i in range(2)) for s in (0, 0.25, 0.5, 0.75, 1)]
    P8 = [p[1], p[2], p[3]] + qs
    def angles(a, b, c):
        def ang(u, v, w):
            x = (v[0] - u[0], v[1] - u[1]); y = (w[0] - u[0], w[1] - u[1])
            cs = (x[0] * y[0] + x[1] * y[1]) / math.hypot(*x) / math.hypot(*y)
            return math.degrees(math.acos(max(-1, min(1, cs))))
        return ang(a, b, c), ang(b, a, c), ang(c, a, b)
    es = {frozenset(e) for e in edges}
    worst = 0
    for a, b, c in itertools.combinations(range(8), 3):
        if all(frozenset(x) in es for x in ((a, b), (a, c), (b, c))):
            worst = max(worst, max(angles(P8[a], P8[b], P8[c])))
    assert 108 - 1e-6 < worst < 108.1
    print(f'  Thm 24: K_3+C_5 (23 edges, {ntri} triangles) has a monochromatic triangle in every 2-colouring; in the embedding with')
    print(f'    q_1..q_5 on the line L the largest angle of any of its triangles is {worst:.3f} degrees')

# ----------------------------------------------------------------------------
# 1973_05  On partition theorems for finite graphs  (r(G;k))
# ----------------------------------------------------------------------------
def has_cycle_len(adj, n, L):
    """is there a cycle of length exactly L in the graph (adjacency sets)?"""
    def ext(path, seen):
        if len(path) == L:
            return path[0] in adj[path[-1]]
        for w in adj[path[-1]]:
            if w not in seen and w > path[0]:
                seen.add(w); path.append(w)
                if ext(path, seen): return True
                path.pop(); seen.discard(w)
        return False
    for s in range(n):
        if ext([s], {s}): return True
    return False

def mono_free_colouring_exists(n, k, bad):
    """is there a k-colouring of E(K_n) such that no colour class contains a 'bad' subgraph?
    bad(adj, n, u, v) -> True if adding edge uv (already inserted) created a forbidden subgraph."""
    E = list(itertools.combinations(range(n), 2))
    adj = [[set() for _ in range(n)] for _ in range(k)]
    def rec(i, used):
        if i == len(E): return True
        u, v = E[i]
        for c in range(min(used + 1, k)):
            adj[c][u].add(v); adj[c][v].add(u)
            if not bad(adj[c], n, u, v) and rec(i + 1, max(used, c + 1)):
                return True
            adj[c][u].discard(v); adj[c][v].discard(u)
        return False
    return rec(0, 0)

def check_73_05():
    head('1973_05  partition theorems for finite graphs')
    c4 = lambda adj, n, u, v: any(len((adj[u] & adj[w]) - {w}) >= 1 and (adj[u] & adj[w]) - {v} for w in adj[v] if w != u) and \
        any(True for w in adj[v] if w != u for x in adj[w] if x not in (u, v) and x in adj[u])
    assert mono_free_colouring_exists(5, 2, c4) and not mono_free_colouring_exists(6, 2, c4)
    print('  r(C_4;2) = 6:  k^2-k+1 = 3 < 6 <= k^2+k+1 = 7')
    p3 = lambda adj, n, u, v: len(adj[u]) > 1 or len(adj[v]) > 1          # path with two edges = two edges sharing a vertex
    r = {}
    for k in (1, 2, 3, 4):
        n = 2
        while mono_free_colouring_exists(n, k, p3): n += 1
        r[k] = n
    assert r == {1: 3, 2: 3, 3: 5, 4: 5}
    print('  tree with n=2 edges: r(P_3;k) =', r, '-> exceeds (n-1)k+1 = k+1 exactly for odd k = 1 (mod n), as in Thm 1(i);')
    print('    upper bound 2kn+1 = 4k+1 holds; so "T_n" has n edges')
    # Lemma 1 with half as many colours: k groups of u-1 vertices (the last of size u); an edge gets the colour of the
    # earlier of its two groups, edges inside group i get colour i.  Every colour class then has a vertex cover of u-1 vertices.
    for k, u in ((2, 2), (3, 3), (4, 3), (3, 5)):
        sizes = [u - 1] * (k - 1) + [u]
        grp = [g for g, sz in enumerate(sizes) for _ in range(sz)]
        Nv = len(grp); assert Nv == k * (u - 1) + 1
        for c in range(k):
            Ec = [(a, b) for a, b in itertools.combinations(range(Nv), 2) if min(grp[a], grp[b]) == c]
            cover = min(r_ for r_ in range(Nv) if any(all(a in Cv or b in Cv for a, b in Ec)
                                                      for Cv in map(set, itertools.combinations(range(Nv), r_))))
            assert cover <= u - 1
    print('  Lemma 1 improved: K_{k(u-1)+1} has a k-colouring with every colour class covered by u-1 vertices  ((k,u) = (2,2),(3,3),(4,3),(3,5))')
    # lower bound 2^k n < r(C_{2n+1};k): split 2^k n vertices by k-1 bits, last colour inside blocks of 2n
    for k, n in ((2, 1), (2, 2), (3, 1), (3, 2), (2, 3)):
        Nv = 2 ** k * n
        adj = [[set() for _ in range(Nv)] for _ in range(k)]
        for u, v in itertools.combinations(range(Nv), 2):
            bu, bv = u // (2 * n), v // (2 * n)
            c = k - 1 if bu == bv else (bu ^ bv).bit_length() - 1
            adj[c][u].add(v); adj[c][v].add(u)
        assert not any(has_cycle_len(adj[c], Nv, 2 * n + 1) for c in range(k))
    print('  K_{2^k n} has a k-colouring with no monochromatic C_{2n+1}: checked (k,n) = (2,1),(2,2),(3,1),(3,2),(2,3)')
    # question (iii): decompositions of K_{2^n+1} into n graphs; least odd cycle forced
    E5 = list(itertools.combinations(range(5), 2)); best = 0
    for mask in range(1 << 10):
        adj = [[set() for _ in range(5)] for _ in range(2)]
        for i, (u, v) in enumerate(E5):
            c = mask >> i & 1; adj[c][u].add(v); adj[c][v].add(u)
        g = min((L for L in (3, 5) for c in (0, 1) if has_cycle_len(adj[c], 5, L)), default=99)
        best = max(best, g)
    assert best == 5
    print('  K_5 into 2 graphs: an odd cycle of length <= 5 always occurs, and 3 can be avoided (pentagon + pentagram)')
    # K_9 into 3 graphs: if no part had a C_3 or C_5, no part is bipartite (a part with a side of >= 5 vertices would leave
    # a K_5 to two triangle-free parts = two pentagons), so each part has a chordless C_7 or C_9 and at most 12 edges, with
    # equality only for H = C_7 + x~{0,2} + y~{1,3} + xy.  36 = 3*12, so K_9 would be three edge-disjoint copies of H.
    n = 9
    H = [(i, (i + 1) % 7) for i in range(7)] + [(7, 0), (7, 2), (8, 1), (8, 3), (7, 8)]
    Hs = frozenset(frozenset(e) for e in H)
    def short_odd_free(edges):
        adj = [set() for _ in range(n)]
        for e in edges:
            u, v = tuple(e); adj[u].add(v); adj[v].add(u)
        return not has_cycle_len(adj, n, 3) and not has_cycle_len(adj, n, 5)
    assert short_odd_free(Hs)
    # maximality of 12 edges among graphs  C_7 + two more vertices  with no C_3, C_5
    cyc = [frozenset((i, (i + 1) % 7)) for i in range(7)]
    extra = [frozenset((7, i)) for i in range(7)] + [frozenset((8, i)) for i in range(7)] + [frozenset((7, 8))]
    bestH = 0; shapes = set()
    for r_ in range(len(extra) + 1):
        for sub in itertools.combinations(extra, r_):
            if r_ > 5: break
            if short_odd_free(cyc + list(sub)):
                bestH = max(bestH, 7 + r_)
    assert bestH == 12
    allE = frozenset(frozenset(e) for e in itertools.combinations(range(n), 2))
    seen = set(); found = False
    for perm in itertools.permutations(range(n)):
        H2 = frozenset(frozenset((perm[u], perm[v])) for u, v in H)
        if H2 & Hs or H2 in seen: continue
        seen.add(H2)
        if short_odd_free(allE - Hs - H2): found = True
    assert not found
    print(f'  K_9 into 3 graphs: no decomposition into three copies of the 12-edge graph H ({len(seen)} disjoint placements tried)')
    print('    => every decomposition of K_9 into 3 graphs has a part with a C_3 or a C_5; forced odd cycle: 3, 5, 5 for n = 1, 2, 3')

# ----------------------------------------------------------------------------
# 1973_06  Euclidean Ramsey theorems III
# ----------------------------------------------------------------------------
def check_73_06():
    head('1973_06  Euclidean Ramsey theorems III')
    # Theorem 1: eight points A..H, six copies of the triangle (a,b,c) and two equilateral triangles of each side
    scal = ['HBC', 'ABD', 'CDE', 'EFH', 'DFG', 'AHG']
    equi = {'a': ['ABH', 'DFE'], 'b': ['BCD', 'FGH'], 'c': ['HEC', 'ADG']}
    names = 'ABCDEFGH'
    ok = True
    for col in range(256):
        c = {names[i]: col >> i & 1 for i in range(8)}
        mono = lambda T: c[T[0]] == c[T[1]] == c[T[2]]
        if any(mono(T) for T in scal) != any(mono(T) for ts in equi.values() for T in ts):
            ok = False
    assert ok
    print('  Thm 1 (combinatorial part): in each of the 256 two-colourings of A..H, some triple of the six (a,b,c)-triangles')
    print('    is monochromatic if and only if some triple of the six equilateral triangles is')
    # geometric realization: start from A, B, D with |AB|=a, |BD|=b, |AD|=c and rotate by +-60 degrees
    a, b, cc = 1.0, 1.37, 1.9
    A = complex(0, 0); B = complex(a, 0)
    x = (a * a + cc * cc - b * b) / (2 * a); D = complex(x, math.sqrt(cc * cc - x * x))
    rot = lambda P, O, s: O + (P - O) * complex(0.5, s * math.sqrt(3) / 2)
    sols = 0
    for s1, s2, s3, s4, s5 in itertools.product((1, -1), repeat=5):
        Hh = rot(B, A, s1); C = rot(D, B, s2); G = rot(D, A, s3); E_ = rot(C, Hh, s4); Fp = rot(E_, D, s5)
        P = dict(A=A, B=B, C=C, D=D, E=E_, F=Fp, G=G, H=Hh)
        good = True
        for T in scal:
            ds = sorted(abs(P[u] - P[v]) for u, v in itertools.combinations(T, 2))
            if max(abs(p - q) for p, q in zip(ds, sorted((a, b, cc)))) > 1e-9: good = False
        for side, ts in equi.items():
            L = dict(a=a, b=b, c=cc)[side]
            for T in ts:
                if any(abs(abs(P[u] - P[v]) - L) > 1e-9 for u, v in itertools.combinations(T, 2)): good = False
        sols += good
    assert sols >= 1
    print(f'    the configuration exists for a generic triangle (a,b,c)=(1,1.37,1.9): {sols} of the 32 orientation choices work')
    # Theorem 9 families evaluated on isosceles triangles (x,x,y), apex angle theta, y = 2x sin(theta/2)
    fam = {
        '(iii) 4a^2b^2-a^2c^2-b^4': lambda a, b, c: 4 * a * a * b * b - a * a * c * c - b ** 4,
        '(iv) a^2+2b^2-c^2': lambda a, b, c: a * a + 2 * b * b - c * c,
        '(v+) a^2+ac-b^2': lambda a, b, c: a * a + a * c - b * b,
        '(v-) a^2-ac-b^2': lambda a, b, c: a * a - a * c - b * b,
        '(vi)': lambda a, b, c: a ** 6 - 2 * a ** 4 * b ** 2 + a ** 2 * b ** 4 - 3 * a ** 2 * b ** 2 * c ** 2 + b ** 2 * c ** 4,
        '(vii)': lambda a, b, c: a ** 4 * c ** 2 + a ** 2 * b ** 4 - 5 * a ** 2 * b ** 2 * c ** 2 + b ** 2 * c ** 4,
    }
    found = {}
    for name, f in fam.items():
        angs = set()
        for perm in ((0, 0, 1), (0, 1, 0), (1, 0, 0)):          # which of a,b,c is the base y
            if name.startswith('(v') and perm == (0, 1, 0): continue      # (v) requires a != c
            g = lambda th: f(*[2 * math.sin(math.radians(th) / 2) if p else 1.0 for p in perm])
            prev = g(0.5); t = 0.5
            while t < 179.5:
                t2 = t + 0.25; cur = g(t2)
                if prev == 0 or prev * cur < 0:
                    lo, hi = t, t2
                    for _ in range(60):
                        mid = (lo + hi) / 2
                        if g(lo) * g(mid) <= 0: hi = mid
                        else: lo = mid
                    angs.add(round((lo + hi) / 2, 3))
                prev = cur; t = t2
        found[name] = sorted(angs)
        print(f'    isosceles apex angles satisfying {name}: {found[name]}')
    allang = sorted({x for v in found.values() for x in v} | {30.0, 120.0, 150.0})
    print('  Thm 9: apex angles of isosceles triangles covered by (i)-(vii):', allang)
    assert any(abs(x - 36) < 1e-2 for x in allang) and any(abs(x - 108) < 1e-2 for x in allang)
    print('    72 degrees among them:', any(abs(x - 72) < 1e-2 for x in allang), '; 90 degrees:', any(abs(x - 90) < 1e-2 for x in allang))
    # by Theorem 1, R(x,x,y) <=> "a monochromatic equilateral triangle of side x or y always exists" <=> R(y,y,x):
    # apex angles t, t' with sin(t/2) sin(t'/2) = 1/4 are equivalent
    dual = lambda t: 2 * math.degrees(math.asin(1 / (4 * math.sin(math.radians(t) / 2))))
    pairs = [(t, round(dual(t), 3)) for t in (30, 36, 72, 90, 120)]
    assert abs(dual(30) - 150) < 1e-9 and abs(dual(36) - 108) < 1e-9
    print('    dual apex angles (same Ramsey statement):', pairs)
    # the regular pentagon: every three vertices form a (36,72,72) or a (108,36,36) triangle, and these two are dual
    pent = [complex(math.cos(2 * math.pi * k / 5), math.sin(2 * math.pi * k / 5)) for k in range(5)]
    shapes = set()
    for T in itertools.combinations(range(5), 3):
        ds = sorted(round(abs(pent[u] - pent[v]), 6) for u, v in itertools.combinations(T, 2))
        shapes.add(tuple(ds))
    assert len(shapes) == 2
    print('    three vertices of a regular pentagon: only the shapes (s,s,phi s) and (s,phi s,phi s) -> a direct proof for 36 and 108 degrees')
    # circumradius identity for (iii): a = circumradius of the isosceles triangle (b,b,c)
    b_, c_ = 1.3, 0.9
    R = b_ * b_ / math.sqrt(4 * b_ * b_ - c_ * c_)
    assert abs(fam['(iii) 4a^2b^2-a^2c^2-b^4'](R, b_, c_)) < 1e-12
    # (v): b^2 = a(a+c) <=> angle B = 2 * angle A
    A_ = math.radians(25); B_ = 2 * A_; C_ = math.pi - A_ - B_
    assert abs(fam['(v+) a^2+ac-b^2'](math.sin(A_), math.sin(B_), math.sin(C_))) < 1e-12
    assert fam['(v+) a^2+ac-b^2'](1, 2, 3) == 0
    print('    (iii): a = circumradius of the isosceles triangle (b,b,c);  (v): b^2 = a(a+c) iff angle B = 2 angle A; (1,2,3) satisfies it')
    # Theorem 16: u, v unit vectors at 60 degrees; u' = (5v+3u)/7, v' = (8v-5u)/7
    nrm = lambda p, q: p * p + p * q + q * q            # |p u + q v|^2
    assert nrm(3, 5) == 49 and nrm(-5, 8) == 49 and nrm(-5, 3) == 19
    dot = lambda p, q, r, s: p * r + q * s + F(p * s + q * r, 2)
    assert dot(3, 5, -5, 8) == F(49, 2)                 # u'.v' = 1/2
    # u = 8u'-5v', v = 5u'+3v'
    to_new = lambda p, q: (8 * p + 5 * q, -5 * p + 3 * q)          # p u + q v in the basis u', v'
    assert to_new(72, 120) == (1176, 0) and to_new(-75, 120) == (0, 735) and to_new(-320, 120) == (-1960, 1960)
    print("  Thm 16: |3u+5v| = |8v-5u| = 7 while |3v-5u|^2 = 19; the points x+120v+72u, x+120v-75u, x+120v-320u are")
    print("    x+1176u', x+735v', x+1960(v'-u')  with v' = (8v-5u)/7  (the print has (3v-5u)/7)")
    # strip colouring has no monochromatic equilateral triangle of side d
    d = 1.0; h = d * math.sqrt(3) / 2
    for _ in range(200000):
        x0, y0, th = random.uniform(0, 5), random.uniform(0, 5), random.uniform(0, 2 * math.pi)
        ys = [y0, y0 + d * math.sin(th), y0 + d * math.sin(th + math.pi / 3)]
        cols = {math.floor(y / h) % 2 for y in ys}
        assert len(cols) == 2
    print('  strip colouring (strips of height d*sqrt3/2): 200000 random equilateral triangles of side d, none monochromatic')

# ----------------------------------------------------------------------------
# 1973_07  Bounds on scheduling with limited resources
# ----------------------------------------------------------------------------
def list_schedule(n, tau, res, prec, order):
    """Resource-constrained list scheduling.  n processors; tau[j] time; res[j] tuple of resource needs (each total 1);
    prec[j] set of predecessors; order = priority list.  Returns the finishing time (exact Fractions)."""
    done = {}; running = {}; t = F(0); s = len(res[order[0]]) if res else 0
    remaining = list(order)
    while remaining or running:
        started = True
        while started:
            started = False
            use = [sum(res[j][i] for j in running) for i in range(s)]
            if len(running) < n:
                for j in remaining:
                    if all(p in done and done[p] <= t for p in prec.get(j, ())) and all(use[i] + res[j][i] <= 1 for i in range(s)):
                        running[j] = t + tau[j]; remaining.remove(j); started = True
                        break
        t = min(running.values())
        for j in [j for j in running if running[j] == t]:
            done[j] = t; del running[j]
    return t

def max_matching_bip(nl, adjl):
    match = {}
    def aug(u, seen):
        for v in adjl[u]:
            if v in seen: continue
            seen.add(v)
            if v not in match or aug(match[v], seen):
                match[v] = u; return True
        return False
    return sum(aug(u, set()) for u in range(nl))

def score(n, edges):
    """S(G) = min sum L(v), L(a)+L(b) >= 1 on edges = (max matching of the bipartite double cover)/2."""
    adjl = [[] for _ in range(n)]
    for a, b in edges:
        adjl[a].append(b); adjl[b].append(a)
    return F(max_matching_bip(n, adjl), 2)

def check_73_07():
    head('1973_07  scheduling with limited resources')
    # Example 1 (one resource, precedence): ratio -> n
    for n in (2, 3, 5, 8):
        eps = F(1, 1000)
        tau = {}; res = {}; prec = {}
        for i in range(1, n + 1):
            tau[('T', i)] = F(1); res[('T', i)] = (F(1, n),)
            tau[('S', i)] = eps; res[('S', i)] = (F(1),)
            prec[('T', i)] = {('S', j) for j in range(1, i + 1)}
        Lb = [('T', i) for i in range(1, n + 1)] + [('S', i) for i in range(1, n + 1)]
        Lg = [('S', i) for i in range(1, n + 1)] + [('T', i) for i in range(1, n + 1)]
        w, w2 = list_schedule(n, tau, res, prec, Lb), list_schedule(n, tau, res, prec, Lg)
        assert w == n + n * eps and w2 == 1 + n * eps
    print('  Example 1: omega = n+n*eps, omega\' = 1+n*eps  (n = 2,3,5,8)')
    # Example 2 (one resource, no precedence): 3 - 4/n + 2/n^2
    for n in (3, 4, 5, 7):
        tau = {'T1': F(1), 'T2': 1 - F(1, n)}; res = {'T1': (F(1, n),), 'T2': (1 - F(1, n),)}
        for i in range(1, n):
            tau[('p', i)] = F(1, n); res[('p', i)] = (F(1, n),)
        for i in range(n * (n - 2)):
            tau[('pp', i)] = F(1, n) - F(1, n * n); res[('pp', i)] = (F(0),)
        P1 = [('p', i) for i in range(1, n)]; P2 = [('pp', i) for i in range(n * (n - 2))]
        w = list_schedule(n, tau, res, {}, P2 + ['T2'] + P1 + ['T1'])
        w2 = list_schedule(n, tau, res, {}, ['T1'] + P1 + ['T2'] + P2)
        assert w == 3 - F(4, n) + F(2, n * n) and w2 == 1, (n, w, w2)
        assert w / w2 <= 3 - F(1, n)
    print('  Example 2: omega = 3-4/n+2/n^2, omega\' = 1  (n = 3,4,5,7); bound 3-1/n')
    # Example 3 (s resources, no precedence, n >= r): s+1 against 1+s/N
    for s, N in ((1, 4), (2, 3), (3, 5), (4, 6)):
        tau = {}; res = {}
        for j in range(1, s + 2):
            tau[('T', j)] = F(1)
            res[('T', j)] = tuple((1 - F(1, N)) if i == j else F(1, s * N) for i in range(1, s + 1))
        for j in range(1, s * N + 1):
            tau[('p', j)] = F(1, N); res[('p', j)] = tuple(F(1, N) for _ in range(s))
        nproc = s * (N + 1) + 1
        Lb = []
        for j in range(1, s + 1):
            Lb += [('T', j)] + [('p', (j - 1) * N + i) for i in range(1, N + 1)]
        Lb += [('T', s + 1)]
        Lg = [('p', j) for j in range(1, s * N + 1)] + [('T', j) for j in range(1, s + 2)]
        w, w2 = list_schedule(nproc, tau, res, {}, Lb), list_schedule(nproc, tau, res, {}, Lg)
        assert w == s + 1 and w2 == 1 + F(s, N), (s, N, w, w2)
    print('  Example 3: omega = s+1, omega\' = 1+s/N  ((s,N) = (1,4),(2,3),(3,5),(4,6))')
    # random sanity tests of Theorems 1-3 (ratio of any two lists)
    worst = {1: F(0), 2: F(0), 3: F(0)}
    for trial in range(150):
        r_ = 5; tasks = list(range(r_))
        tau = {j: F(random.randint(1, 6)) for j in tasks}
        # Theorem 2: one resource, no precedence, n processors
        n = random.randint(2, 3)
        res = {j: (F(random.randint(0, 6), 6),) for j in tasks}
        ws = [list_schedule(n, tau, res, {}, list(p)) for p in itertools.permutations(tasks)]
        ratio = max(ws) / min(ws); worst[2] = max(worst[2], ratio / (3 - F(1, n)))
        assert ratio <= 3 - F(1, n)
        # Theorem 3: s resources, no precedence, n >= r
        s = random.randint(1, 3)
        res = {j: tuple(F(random.randint(0, 5), 5) for _ in range(s)) for j in tasks}
        ws = [list_schedule(r_, tau, res, {}, list(p)) for p in itertools.permutations(tasks)]
        ratio = max(ws) / min(ws); worst[3] = max(worst[3], ratio / (s + 1))
        assert ratio <= s + 1
        # Theorem 1: one resource, random partial order (edges i<j), n processors
        res = {j: (F(random.randint(0, 6), 6),) for j in tasks}
        prec = {j: {i for i in range(j) if random.random() < 0.3} for j in tasks}
        ws = [list_schedule(n, tau, res, prec, list(p)) for p in itertools.permutations(tasks)]
        ratio = max(ws) / min(ws); worst[1] = max(worst[1], ratio / n)
        assert ratio <= n
    print('  150 random 5-task instances, all 120 lists each: Thms 1-3 hold; largest ratio/bound seen:',
          {k: round(float(v), 3) for k, v in worst.items()})
    # Lemma 1: half-integrality (score = min over labellings with values 0, 1/2, 1 = half the matching number of the double cover)
    for trial in range(300):
        nv = random.randint(2, 7)
        edges = [e for e in itertools.combinations(range(nv), 2) if random.random() < 0.45]
        if not edges: continue
        best = min(sum(Lb) for Lb in itertools.product((0, 1, 2), repeat=nv) if all(Lb[a] + Lb[b] >= 2 for a, b in edges))
        assert F(best, 2) == score(nv, edges)
        # weak duality: an odd cycle or matching certificate is not needed; compare with the integral cover as an upper bound
    print('  Lemma 1: on 300 random graphs (<= 7 vertices) the best {0,1/2,1}-labelling equals half the matching number of the double cover')
    # Lemma 2: G(m,s) on {0..(s+1)m-1}, edges |a-b| >= m; any partition of the edges into s graphs has a part with score >= m
    def lemma2(m, s, exhaustive, samples=0):
        V = (s + 1) * m
        E = [(a, b) for a in range(V) for b in range(a + 1, V) if b - a >= m]
        it = itertools.product(range(s), repeat=len(E)) if exhaustive else (tuple(random.randrange(s) for _ in E) for _ in range(samples))
        mn = None
        for col in it:
            v = max(score(V, [e for e, c in zip(E, col) if c == i]) for i in range(s))
            mn = v if mn is None else min(mn, v)
        return mn, len(E)
    mn, ne = lemma2(2, 2, True); assert mn >= 2
    print(f'  Lemma 2: m=2,s=2 ({ne} edges, all {2 ** ne} partitions): min over partitions of max score = {mn} >= m')
    mn, ne = lemma2(3, 2, False, 3000); assert mn >= 3
    mn2, ne2 = lemma2(2, 3, False, 3000); assert mn2 >= 2
    print(f'    m=3,s=2 and m=2,s=3 (3000 random partitions each): min seen {mn}, {mn2}')
    # the circular graph: Z_{(s+1)m}, edges at circular distance >= m; m disjoint edges of one colour in every s-colouring?
    def circ_ok(m, s):
        V = (s + 1) * m
        E = [(a, b) for a in range(V) for b in range(a + 1, V) if min(b - a, V - (b - a)) >= m]
        cls = [[] for _ in range(s)]
        def has_matching(edges, k):
            if k == 0: return True
            if len(edges) < k: return False
            e = edges[0]; rest = edges[1:]
            if has_matching([f for f in rest if not (set(f) & set(e))], k - 1): return True
            return has_matching(rest, k)
        def rec(i, used):
            if i == len(E): return True            # colouring without a monochromatic m-matching
            for c in range(min(used + 1, s)):
                cls[c].append(E[i])
                # only matchings using the new edge matter
                others = [f for f in cls[c][:-1] if not (set(f) & set(E[i]))]
                if not has_matching(others, m - 1) and rec(i + 1, max(used, c + 1)):
                    return True
                cls[c].pop()
            return False
        return not rec(0, 0), len(E)
    for m, s in ((2, 2), (3, 2), (4, 2), (2, 3), (2, 4)):
        ok_, ne = circ_ok(m, s)
        assert ok_
        print(f'  circular graph on Z_{(s + 1) * m} (distance >= {m}, {ne} edges), {s} colours: a monochromatic {m}-matching is forced')

# ----------------------------------------------------------------------------
# packing rules (1973_08, 1974_04)
# ----------------------------------------------------------------------------
def FF(L, cap=1):
    bins = []
    for a in L:
        for i in range(len(bins)):
            if bins[i] + a <= cap:
                bins[i] += a; break
        else:
            bins.append(a)
    return len(bins)

def BF(L, cap=1):
    bins = []
    for a in L:
        best = -1
        for i in range(len(bins)):
            if bins[i] + a <= cap and (best < 0 or bins[i] > bins[best]):
                best = i
        if best < 0: bins.append(a)
        else: bins[best] += a
    return len(bins)

FFD = lambda L, cap=1: FF(sorted(L, reverse=True), cap)
BFD = lambda L, cap=1: BF(sorted(L, reverse=True), cap)

def check_73_08():
    head('1973_08  an analysis of some packing algorithms')
    L = [6] * 7 + [10] * 7 + [16] * 3 + [34] * 10 + [51] * 10
    assert sum(L) == 1010 and FF(L, 101) == 17 and BF(L, 101) == 17
    assert 3 * (51 + 34 + 16) + 7 * (51 + 34 + 10 + 6) == 1010
    print('  capacity 101, 37 weights in increasing order: FF = BF = 17, optimum 10 (10 exactly full boxes)')
    A = [760, 395, 395, 379, 379, 241, 200, 105, 105, 40]
    assert FFD(A, 1000) == 3 and FFD([a - 1 for a in A], 1000) == 4
    Bp = [760, 395, 305, 379, 379, 241, 200, 105, 105, 40]
    print('  FFD anomaly: (760,395,395,379,379,241,200,105,105,40), capacity 1000: 3 boxes; every weight reduced by 1: 4 boxes')
    print(f'    with the printed "305" in third place: {FFD(Bp, 1000)} and {FFD([a - 1 for a in Bp], 1000)} boxes (sum {sum(Bp)}) -> 305 is a misprint for 395')
    assert FFD(Bp, 1000) == FFD([a - 1 for a in Bp], 1000)
    Lf = [7, 9, 7, 1, 6, 2, 4, 3]
    assert FF(Lf, 13) == 3 and FF([x for x in Lf if x != 1], 13) == 4
    print('  FF anomaly: (7,9,7,1,6,2,4,3), capacity 13: 3 boxes; with the 1 deleted: 4 boxes')
    s = sum(F(1, 2 ** n - 1) for n in range(1, 80))
    assert abs(float(s) - 1.606695152415) < 1e-11
    print(f'  sum 1/(2^n-1) = {float(s):.9f}')
    eps = F(1, 1000)
    for N in (1, 2, 3):
        L5 = [F(2, 3)] * (3 * N) + [F(1, 3) + eps] * (12 * N) + [F(1, 6)] * (6 * N) + [F(1, 6) - eps] * (12 * N)
        assert (FFD(L5), BFD(L5)) == (9 * N, 10 * N)
        L6 = [F(3, 5) + 2 * eps] * (5 * N) + [F(2, 5)] * (10 * N) + [F(1, 5)] * (5 * N) + [F(1, 5) - eps] * (10 * N)
        assert (FFD(L6), BFD(L6)) == (11 * N, 10 * N)
        assert min(L6) > F(1, 5) - 2 * eps and min(L5) < F(1, 6)
    print('  BFD/FFD = 10/9 (pieces 2/3, 1/3+e, 1/6, 1/6-e) and FFD/BFD = 11/10 (pieces 3/5+2e, 2/5, 1/5, 1/5-e): confirmed, N = 1,2,3')

# ----------------------------------------------------------------------------
# 1974_01  A short proof of van der Waerden's theorem
# ----------------------------------------------------------------------------
def check_74_01():
    head('1974_01  short proof of van der Waerden')
    # number of l-equivalence classes of [0,l]^m
    for l in (1, 2, 3):
        for m in (1, 2, 3):
            cls = set()
            for x in itertools.product(range(l + 1), repeat=m):
                last = max((i for i in range(m) if x[i] == l), default=-1)
                cls.add(x[:last + 1])
            assert len(cls) == 1 + sum((l + 1) ** (j - 1) for j in range(1, m + 1))
    print('  number of l-equivalence classes of [0,l]^m = 1 + sum_{j<=m} (l+1)^(j-1)   (l,m <= 3)')
    # exact N(2,2,2): least N such that every 2-colouring of [1,N] has a,d1,d2 with the colour of a+x1 d1+x2 d2
    # constant on the 2-equivalence classes of [0,2]^2
    def longest(l, m, r, cap=40):
        classes = {}
        for x in itertools.product(range(l + 1), repeat=m):
            last = max((i for i in range(m) if x[i] == l), default=-1)
            classes.setdefault(x[:last + 1], []).append(x)
        groups = [g for g in classes.values() if len(g) > 1]
        best = [0]
        col = [None]
        def bad_at(p):
            # is there a pattern whose largest point a + l*(d1+...+dm) equals p ?
            for ds in itertools.product(range(1, p), repeat=m):
                a = p - l * sum(ds)
                if a < 1: continue
                if all(len({col[a + sum(xi * di for xi, di in zip(x, ds))] for x in g}) == 1 for g in groups):
                    return True
            return False
        def rec(p):
            best[0] = max(best[0], p - 1)
            if p > cap: return
            for c in range(r):
                if p == 1 and c > 0: break
                col.append(c)
                if not bad_at(p): rec(p + 1)
                col.pop()
        rec(1)
        return best[0] + 1
    n212 = longest(2, 1, 2); n213 = longest(2, 1, 3); n222 = longest(2, 2, 2); n312 = longest(3, 1, 2)
    # all points a + sum x_i d_i, x in [0,l]^m, must lie in [1,N]; so N(l,1,r) is van der Waerden's number for l terms
    # with room for one more term: N(2,1,r) = 2r+1
    assert n212 == 5 and n213 == 7
    W = 1
    while True:      # W(3;2) by brute force
        if not any(all(not (c >> a & 1 == c >> (a + d) & 1 == c >> (a + 2 * d) & 1)
                       for a in range(W) for d in range(1, W) if a + 2 * d < W) for c in range(1 << W)):
            break
        W += 1
    assert W == 9 and W <= n312 <= 2 * n222 and n222 <= n212 * (2 * 2 ** n212 + 1)
    print(f'  N(2,1,2) = {n212}, N(2,1,3) = {n213}, N(2,2,2) = {n222}, N(3,1,2) = {n312} >= W(3;2) = {W}')
    print(f'    Fact 2: N(3,1,2) <= 2 N(2,2,2) = {2 * n222};  Fact 1: N(2,2,2) <= N(2,1,2) N(2,1,2^5) = {n212 * (2 * 2 ** n212 + 1)}')

# ----------------------------------------------------------------------------
# 1974_02  Are there n+2 points in E^n with odd integral distances?
# ----------------------------------------------------------------------------
def det_bareiss(M):
    M = [row[:] for row in M]; n = len(M); sign = 1; prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if M[i][k] != 0), None)
            if sw is None: return 0
            M[k], M[sw] = M[sw], M[k]; sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[-1][-1]

def cayley_menger(D2):
    N = len(D2)
    return det_bareiss([[0] + [1] * N] + [[1] + list(D2[i]) for i in range(N)])

def gram_rank_psd(D2):
    """rank of the Gram matrix of the points 1..N-1 relative to point 0, and whether it is positive semidefinite"""
    N = len(D2)
    G = [[F(D2[0][i] + D2[0][j] - D2[i][j], 2) for j in range(1, N)] for i in range(1, N)]
    n = N - 1; rank = 0; psd = True
    for k in range(n):
        if G[k][k] < 0: psd = False
        if G[k][k] == 0:
            if any(G[k][j] != 0 for j in range(n)): psd = False
            continue
        rank += 1
        for i in range(n):
            if i != k and G[i][k] != 0:
                f = G[i][k] / G[k][k]
                for j in range(n): G[i][j] -= f * G[k][j]
    return rank, psd

def blocks_D2(sizes, within, cross):
    """squared distance matrix: blocks of given sizes, 'within[i]' inside block i, cross[(i,j)] between blocks"""
    lab = [i for i, s in enumerate(sizes) for _ in range(s)]
    N = len(lab)
    return [[0 if a == b else (within[lab[a]] ** 2 if lab[a] == lab[b] else cross[tuple(sorted((lab[a], lab[b])))] ** 2)
             for b in range(N)] for a in range(N)]

def check_74_02():
    head('1974_02  n+2 points in E^n with odd integral distances')
    # Lemma 1: odd distances => CM determinant = (-1)^n (n+2) mod 16; Lemma 3: prime to 3 => same mod 3
    for trial in range(400):
        N = random.randint(2, 9); n = N - 2
        D = [[0] * N for _ in range(N)]
        for i in range(N):
            for j in range(i + 1, N):
                D[i][j] = D[j][i] = (2 * random.randint(0, 9) + 1) ** 2
        assert (cayley_menger(D) - (-1) ** n * (n + 2)) % 16 == 0
        for i in range(N):
            for j in range(i + 1, N):
                D[i][j] = D[j][i] = random.choice([1, 2, 4, 5, 7, 8, 10, 11]) ** 2
        assert (cayley_menger(D) - (-1) ** n * (n + 2)) % 3 == 0
    print('  Lemma 1 / Lemma 3: Cayley-Menger determinant = (-1)^n (n+2) mod 16 (odd distances), mod 3 (distances prime to 3): 400 random matrices each')
    # the finer congruence in the proof of Lemma 1: CM = (-1)^n (n+2+a) mod 64, a = 2*sum_{i<j} (d_ij^2 - 1)
    for trial in range(200):
        N = random.randint(2, 8); n = N - 2
        D = [[0] * N for _ in range(N)]
        for i in range(N):
            for j in range(i + 1, N):
                D[i][j] = D[j][i] = (2 * random.randint(0, 9) + 1) ** 2
        a = 2 * sum(D[i][j] - 1 for i in range(N) for j in range(i + 1, N))
        assert (cayley_menger(D) - (-1) ** n * (n + 2 + a)) % 64 == 0
    assert (16 + 2 * (91 * 48 + 28 * 24 + 8)) % 64 == 0      # the 16-point example {7,5,3}
    print('  finer form: CM = (-1)^n (n+2+a) mod 64 with a = 2*sum(d_ij^2-1): 200 random matrices; the {3,5,7} example gives 0 mod 64')
    # Theorem 1 construction: n = 16s-2; regular simplex on n points with edge 8s-1 and two apexes at height 2s-1/2
    for s in range(1, 6):
        n = 16 * s - 2; e = 8 * s - 1
        R2 = F(e * e * (n - 1), 2 * n); h = F(4 * s - 1, 2)
        assert R2 + h * h == (6 * s - 1) ** 2 and 2 * h == 4 * s - 1
        # alternative: simplices with 14s-1 and 2s+1 points, edges 14s-1 and 2s+1, in orthogonal subspaces about one centre
        e1, e2 = 14 * s - 1, 2 * s + 1
        assert F(e1 * e1 * (e1 - 1), 2 * e1) + F(e2 * e2 * (e2 - 1), 2 * e2) == (10 * s - 1) ** 2
    D2 = blocks_D2([14, 1, 1], [7, 0, 0], {(0, 1): 5, (0, 2): 5, (1, 2): 3})
    assert cayley_menger(D2) == 0 and gram_rank_psd(D2) == (14, True)
    D2 = blocks_D2([13, 3], [13, 3], {(0, 1): 9})
    assert cayley_menger(D2) == 0 and gram_rank_psd(D2) == (14, True)
    print('  n = 14: sixteen points with distances {3,5,7} (simplex + two apexes) and with {3,9,13} (two simplices): Gram rank 14, PSD, CM det = 0')
    # Theorem 3: n = 3s+1, simplex edge 4(3s+1), apexes at height 3s-1: distances 4(3s+1), 6s-2, 9s+1 ; prime to 6: n = 48s-2
    for s in range(1, 8):
        n = 3 * s + 1; e = 4 * n
        assert F(e * e * (n - 1), 2 * n) + (3 * s - 1) ** 2 == (9 * s + 1) ** 2
        assert all(x % 3 for x in (e, 6 * s - 2, 9 * s + 1))
        t = 3 * s
        assert all(gcd(x, 6) == 1 for x in (4 * t - 1, 6 * t - 1, 8 * t - 1)) and (16 * t - 2) % 48 == 46
    D2 = blocks_D2([4, 1, 1], [16, 0, 0], {(0, 1): 10, (0, 2): 10, (1, 2): 4})
    assert cayley_menger(D2) == 0 and gram_rank_psd(D2) == (4, True)
    print('  n = 4: six points with distances {4,10,16}, all prime to 3: Gram rank 4, PSD')
    # two-distance examples?  F1: two simplices of edge a (k and v-k points), cross distance b;  F2: simplices of edge a (k points) and b (m points), cross a
    def sq(fr):
        p, q = fr.numerator, fr.denominator
        return (isqrt(p), isqrt(q)) if p > 0 and isqrt(p) ** 2 == p and isqrt(q) ** 2 == q else None
    odd_hits = []; p3_hits = []
    for v in range(4, 2000):
        for k in range(1, v):
            m = v - k
            cands = []
            if k >= 2 or m >= 2:
                cands.append(('F1', F(2 * k * m - v, 2 * k * m)))           # b^2/a^2
            if m >= 2:
                cands.append(('F2', F(k * (m - 1), (k + 1) * m)))            # a^2/b^2
            for name, fr in cands:
                r = sq(fr)
                if r is None or r[0] == r[1]: continue
                if v % 16 == 0 and r[0] % 2 and r[1] % 2:
                    odd_hits.append((name, v, k, r))
                if r[0] % 3 and r[1] % 3 and v % 3 == 0:
                    p3_hits.append((name, v, k, r))
    assert not odd_hits
    print(f'  two-distance sets of n+2 points made of two regular simplices (families F1, F2), n+2 < 2000: odd distances: none;')
    print(f'    both distances prime to 3: {len(p3_hits)} examples, the first few (family, n+2, k, ratio):', p3_hits[:6])
    assert all(any(h[0] == 'F2' and h[1] == 2 * k + 1 and h[2] == k and h[3] == (k, k + 1) for h in p3_hits) for k in range(4, 900, 3))
    D2 = blocks_D2([4, 5], [4, 5], {(0, 1): 4})
    assert gram_rank_psd(D2) == (7, True) and cayley_menger(D2) == 0
    print('    e.g. n = 7: four points at mutual distance 4, five at mutual distance 5, cross distance 4 (Gram rank 7, PSD);')
    print('    in general k points (distance k) and k+1 points (distance k+1), cross distance k, k = 1 mod 3: n = 2k-1 = 6t+1')

# ----------------------------------------------------------------------------
# 1974_03  Performance bounds on the splitting algorithm for binary testing
# ----------------------------------------------------------------------------
def optimal_cost(p, tests):
    """min expected number of tests (unnormalized: sum over objects of p_i * depth_i); objects = range(len(p)); tests = bitmasks"""
    memo = {}
    def rec(S):
        if S & (S - 1) == 0: return F(0)
        if S in memo: return memo[S]
        w = sum(p[i] for i in range(len(p)) if S >> i & 1)
        best = None
        for T in tests:
            a, b = S & T, S & ~T
            if a and b:
                c = w + rec(a) + rec(b)
                if best is None or c < best: best = c
        memo[S] = best
        return best
    return rec((1 << len(p)) - 1)

def splitting_cost(p, tests, pick):
    """cost of the splitting algorithm; pick = min or max over tie-breaking choices"""
    memo = {}
    def rec(S):
        if S & (S - 1) == 0: return F(0)
        if S in memo: return memo[S]
        w = sum(p[i] for i in range(len(p)) if S >> i & 1)
        opts = []
        for T in tests:
            a, b = S & T, S & ~T
            if a and b:
                wa = sum(p[i] for i in range(len(p)) if a >> i & 1)
                opts.append((abs(2 * wa - w), a, b))
        mn = min(o[0] for o in opts)
        seen = set(); vals = []
        for d, a, b in opts:
            if d == mn and (a, b) not in seen and (b, a) not in seen:
                seen.add((a, b)); vals.append(w + rec(a) + rec(b))
        memo[S] = pick(vals)
        return memo[S]
    return rec((1 << len(p)) - 1)

def check_74_03():
    head('1974_03  splitting algorithm for binary testing')
    mask = lambda s: sum(1 << (i - 1) for i in s)
    p = [F(1, 10), F(2, 10), F(3, 10), F(4, 10)]; T = [mask({1, 2}), mask({1, 4}), mask({4})]
    assert splitting_cost(p, T, max) == 2 and optimal_cost(p, T) == F(19, 10)
    print('  p=(.1,.2,.3,.4), tests {1,2},{1,4},{4}: splitting algorithm 2, optimal 1.9')
    p = [F(1, 6)] * 6; T = [mask(s) for s in ({1}, {2}, {5}, {1, 2}, {1, 3}, {2, 4})]
    print(f'  six equiprobable objects, six tests: optimal {optimal_cost(p, T)}, splitting with best/worst tie-breaking {splitting_cost(p, T, min)} / {splitting_cost(p, T, max)}')
    assert optimal_cost(p, T) == F(8, 3) and splitting_cost(p, T, max) == F(17, 6)
    KA = lambda m, n: (n // m) * F((2 ** m - 1) * (2 ** (m - 1) + 1), 2 ** m) + F((2 ** (n % m) - 1) * (2 ** (n % m - 1) + 1) if n % m else 0, 2 ** (n % m))
    KB = lambda m, n: 2 ** m + n - m - F(1, 2) - F(1, 2 ** (m + 1))
    for m, n in ((1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (2, 6), (3, 6), (3, 7)):
        M = 2 ** n; p = [F(1, M)] * M
        tests = set()
        js = sorted(set(list(range(m, n + 1, m)) + [n]))
        for j in js:                       # type A: fixed first j digits (objects written with digit 1 most significant)
            for pre in range(2 ** j):
                tests.add(sum(1 << x for x in range(M) if x >> (n - j) == pre))
        for k in range(1, n - m + 1):      # type B: fixed digits k..n (suffix of length n-k+1 >= m+1)
            ln = n - k + 1
            for suf in range(2 ** ln):
                tests.add(sum(1 << x for x in range(M) if x & (2 ** ln - 1) == suf))
        tests = sorted(tests)
        ka_lo, ka_hi = splitting_cost(p, tests, min), splitting_cost(p, tests, max)
        assert ka_lo == ka_hi == KA(m, n), (m, n, ka_lo, ka_hi, KA(m, n))
        line = f'    P({m},{n}): splitting cost = K_A = {KA(m, n)}; K_B = {KB(m, n)}'
        if n <= 4:
            k0 = optimal_cost(p, tests); assert k0 <= KB(m, n); line += f'; true optimum {k0}'
        print(line)
    print('  K_A formula = cost of the splitting algorithm on P(m,n) for every tie-breaking (cases above)')
    # Theorem 1: n = floor(log2 M), m = floor(log2 n) - 1
    worst = None
    for n in range(8, 20000):
        m = n.bit_length() - 2
        ratio = KA(m, n) / KB(m, n)
        bound = (n + 1) / math.log2(n + 1) / 10
        q = float(ratio) / bound
        if worst is None or q < worst[0]: worst = (q, n)
    lo = min(float(KA(n.bit_length() - 2, n) / KB(n.bit_length() - 2, n)) * math.log2(n) / n for n in range(2 ** 12, 2 ** 14))
    hi = max(float(KA(n.bit_length() - 2, n) / KB(n.bit_length() - 2, n)) * math.log2(n) / n for n in range(2 ** 12, 2 ** 14))
    print(f'  Theorem 1: (K_A/K_B) / ((1/10) log2 M / log2 log2 M) >= {worst[0]:.3f} for 8 <= n < 20000 (least at n = {worst[1]})')
    print(f'    (K_A/K_B) * log2(n)/n oscillates between {lo:.3f} and {hi:.3f} for n in [2^12,2^14): constants 1/10 .. 1/6')
    first_gt1 = next(n for n in range(8, 20000) if KA(n.bit_length() - 2, n) > KB(n.bit_length() - 2, n))
    print(f'    K_A > K_B first at n = {first_gt1}')

# ----------------------------------------------------------------------------
# 1974_04  Worst-case performance bounds for simple one-dimensional packing algorithms
# ----------------------------------------------------------------------------
def W17(a):
    if a <= F(1, 6): return F(6, 5) * a
    if a <= F(1, 3): return F(9, 5) * a - F(1, 10)
    if a <= F(1, 2): return F(6, 5) * a + F(1, 10)
    return F(1)

def check_74_04():
    head('1974_04  one-dimensional packing algorithms')
    # the 5/3 example
    d = F(1, 1000); n = 36
    L = [F(1, 6) - 2 * d] * (n // 3) + [F(1, 3) + d] * (n // 3) + [F(1, 2) + d] * (n // 3)
    assert FF(L) == BF(L) == 5 * n // 9
    # Theorem 2.1: FF = BF = N with L* <= 10N/17 + 1
    for blocks in (1, 2, 3):
        N = 17 * blocks; dl = F(1, 10 ** 6 * 18 ** blocks)
        di = lambda i: dl * 18 ** (blocks - i)
        A = []; B = []
        for i in range(1, blocks + 1):
            x = di(i)
            A += [F(1, 6) + 33 * x, F(1, 6) - 3 * x, F(1, 6) - 7 * x, F(1, 6) - 7 * x, F(1, 6) - 13 * x,
                  F(1, 6) + 9 * x, F(1, 6) - 2 * x, F(1, 6) - 2 * x, F(1, 6) - 2 * x, F(1, 6) - 2 * x]
            B += [F(1, 3) + 46 * x, F(1, 3) - 34 * x, F(1, 3) + 6 * x, F(1, 3) + 6 * x, F(1, 3) + 12 * x,
                  F(1, 3) - 10 * x, F(1, 3) + x, F(1, 3) + x, F(1, 3) + x, F(1, 3) + x]
        Cc = [F(1, 2) + dl] * (10 * blocks)
        L = A + B + Cc
        assert FF(L) == N and BF(L) == N, (FF(L), BF(L), N)
        # the packing into 10N/17 + 1 bins described in the proof
        half = F(1, 2) + dl; bins = []
        for i in range(blocks):
            a = A[10 * i:10 * i + 10]; b = B[10 * i:10 * i + 10]
            for j in range(2, 10): bins.append([half, a[j], b[j]])
            bins.append([half, a[0], b[1]])
            if i + 1 < blocks: bins.append([half, a[1], B[10 * (i + 1)]])
        bins.append([half, B[0]]); bins.append([A[10 * (blocks - 1) + 1]])
        assert all(sum(b) <= 1 for b in bins) and sorted(x for b in bins for x in b) == sorted(L)
        assert len(bins) == 10 * blocks + 1
        print(f'  Thm 2.1 list, N = {N}: FF = BF = {N}, packed into {len(bins)} = 10N/17+1 bins')
    # Claim 2.2.1: a bin's weight is at most 17/10  (grid knapsack with the upper envelope of W)
    G = 420
    # pieces <= 1/2 (W is continuous there), plus at most one piece just above 1/2 (weight 1, leaving less than 1/2)
    small = [W17(F(j, G)) for j in range(G // 2 + 1)]
    best = [F(0)] * (G + 1)
    for c in range(1, G + 1):
        best[c] = max(best[c - j] + small[j] for j in range(1, min(c, G // 2) + 1))
    assert best[G] == F(3, 2) and 1 + best[G // 2] == F(17, 10)
    assert W17(F(1, 2) + F(1, 10 ** 9)) + W17(F(1, 3)) + W17(F(1, 6)) == F(17, 10)
    for _ in range(20000):
        xs = []; tot = F(0)
        while True:
            x = F(random.randint(1, 600), 600)
            if tot + x > 1: break
            xs.append(x); tot += x
        assert sum(W17(x) for x in xs) <= F(17, 10)
    print('  weighting function W: sup of the weight of a legally packed bin = 17/10 (grid 1/420: 3/2 without a piece above 1/2; 17/10 in the limit 1/2+, 1/3, 1/6); 20000 random bins')
    # Fig. 3 = capacity-101 example (already in 1973_08); Theorem 2.3 lists
    for m in (2, 3, 4):
        for k in range(2, 7):
            dl = F(1, 10 ** 4 * m ** (2 * k + 2))
            b = {j: F(1, m + 1) - m ** (2 * j + 1) * dl for j in range(1, k)}
            a = {j: F(1, m + 1) + m ** (2 * j) * dl for j in range(1, k + 1)}
            L = []
            for j in range(k, 0, -1):
                L.append(a[j])
                if j - 1 >= 1: L.append(b[j - 1])
                L += [a[j]] * (m - 1)
            want = -(-(k * (m + 1) - 1) // m)
            assert FF(L) == want and BF(L) == want, (m, k, FF(L), BF(L), want)
            # optimum k: b_j with the m pieces a_{.j}; the pieces a_{.k} alone
            assert all(b[j] + m * a[j] <= 1 for j in range(1, k)) and m * a[k] <= 1 and sum(L) > k - 1
    print('  Thm 2.3 lists (m = 2,3,4; k = 2..6): FF = BF = ceil((k(m+1)-1)/m), optimum k')
    # Fig. 4 (11/9) and Fig. 8 (71/60)
    e = F(1, 1000)
    for N in (1, 2):
        L = [F(1, 2) + e] * (6 * N) + [F(1, 4) + 2 * e] * (6 * N) + [F(1, 4) + e] * (6 * N) + [F(1, 4) - 2 * e] * (12 * N)
        assert FFD(L) == BFD(L) == 11 * N and sum(L) == 9 * N
    e = F(1, 10000); N = 1
    L = [F(8, 29) + e] * (60 * N) + [F(6, 29) + e] * (60 * N) + [F(5, 29) - e] * (180 * N)
    assert FFD(L) == 71 * N and F(8, 29) + e + F(6, 29) + e + 3 * (F(5, 29) - e) <= 1
    print('  Fig. 4: FFD = BFD = 11N against 9N;  Fig. 8: FFD = 71N against 60N with all pieces < 1/3')
    L = [F(1, 4) + e] * 12 + [F(1, 4) - e] * 12
    assert FFD(L) == 7 and sum(L) == 6
    print('  pieces 1/4+e, 1/4-e (12 each): FFD 7 against 6  (the 7/6 lower bound for alpha in (1/4, 8/29])')
    # Theorems 3.4 / 3.5 on random lists
    c1 = c2 = c3 = 0
    for _ in range(30000):
        den = random.choice([30, 60, 120, 210])
        n = random.randint(3, 16)
        L = [F(random.randint(den // 6 if den % 6 == 0 else den // 6 + 1, den), den) for _ in range(n)]
        f, b = FFD(L), BFD(L)
        assert b <= f; c1 += (b < f)
        L5 = [x for x in L if x >= F(1, 5)]
        if L5: assert FFD(L5) == BFD(L5)
        L0 = [F(random.randint(1, den), den) for _ in range(n)]
        f0, b0 = FFD(L0), BFD(L0); c2 += (b0 > f0); c3 += (b0 < f0)
    print(f'  30000 random lists: pieces >= 1/6: BFD <= FFD always (strictly less {c1} times); pieces >= 1/5: BFD = FFD always;')
    print(f'    unrestricted pieces: BFD > FFD {c2} times, BFD < FFD {c3} times')

if __name__ == '__main__':
    check_73_03(); check_73_04(); check_73_05(); check_73_06(); check_73_07(); check_73_08()
    check_74_01(); check_74_02(); check_74_03(); check_74_04()
    print('\nall batch-07 checks passed')
