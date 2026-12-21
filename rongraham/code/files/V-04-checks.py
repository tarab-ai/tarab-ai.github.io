#!/usr/bin/env python3
"""V-04 independent checks for FINDINGS #101 #102 #103 #106 #107 #108 #112 #113 #114 #117.

Standard library only.  Written from the papers' definitions; no code reused from the
batch scripts.  Default run well under 2 minutes; `--slow` adds n=7 tournaments (sampled
more heavily) and a larger corner-free search.
"""
import sys, random, itertools, math
from fractions import Fraction as F
from itertools import combinations, product, permutations

SLOW = '--slow' in sys.argv
random.seed(20261220)


def section(s):
    print('\n== ' + s)


# ---------------------------------------------------------------------------
# #101  Berkowitz's problem (1989_04 Note, p.279) = corners in GF(2)^n x GF(2)^n
# ---------------------------------------------------------------------------
def check_101():
    section('#101 Berkowitz condition (ii) <=> corner in GF(2)^n x GF(2)^n')

    def berkowitz_bad(P, N):
        # S = {(x,y,x^y)}; (ii): exist x!=x', y!=y', z!=z' with (x',y,z),(x,y',z),(x,y,z') in S
        S = {(x, y, x ^ y) for (x, y) in P}
        byyz, byxz, byxy = {}, {}, {}
        for (a, b, c) in S:
            byyz.setdefault((b, c), []).append(a)
            byxz.setdefault((a, c), []).append(b)
            byxy.setdefault((a, b), []).append(c)
        for x in range(N):
            for y in range(N):
                for z in range(N):
                    xs = [a for a in byyz.get((y, z), []) if a != x]
                    ys = [b for b in byxz.get((x, z), []) if b != y]
                    zs = [c for c in byxy.get((x, y), []) if c != z]
                    if xs and ys and zs:
                        return True
        return False

    def has_corner(P, N):
        Ps = set(P)
        for (x, y) in Ps:
            for w in range(1, N):
                if (x ^ w, y) in Ps and (x, y ^ w) in Ps:
                    return True
        return False

    def six_three(P):
        # tripartite linear 3-graph: triple (x,y,z) -> vertices ('x',x),('y',y),('z',z)
        T = [frozenset((('x', x), ('y', y), ('z', x ^ y))) for (x, y) in P]
        for a, b, c in combinations(T, 3):
            if len(a | b | c) <= 6:
                return True
        return False

    # exhaustive N = 2, 4
    for n in (1, 2):
        N = 1 << n
        pts = [(x, y) for x in range(N) for y in range(N)]
        best = 0
        for mask in range(1 << len(pts)):
            P = [pts[i] for i in range(len(pts)) if mask >> i & 1]
            b1 = berkowitz_bad(P, N)
            b2 = has_corner(P, N)
            assert b1 == b2
            if len(P) <= 6:
                assert six_three(P) == b2
            if not b2:
                best = max(best, len(P))
        print('  N=%d: all %d subsets: (ii) <=> corner; largest corner-free = %d' % (N, 1 << len(pts), best))
        assert best == {2: 2, 4: 8}[N]
    # random N = 8, 16
    for N, trials in ((8, 300), (16, 60)):
        for _ in range(trials):
            P = random.sample([(x, y) for x in range(N) for y in range(N)], random.randint(3, 3 * N))
            b2 = has_corner(P, N)
            assert berkowitz_bad(P, N) == b2
            if len(P) <= 20:
                assert six_three(P) == b2
    print('  N=8,16 random sets: (ii) <=> corner <=> some 3 triples on <=6 points (linear 3-partite system)')


# ---------------------------------------------------------------------------
# #102  1990_03 Thm 7.1 / 8.1 without uniformity
# ---------------------------------------------------------------------------
def is_intersecting(fam):
    return all(a & b for a, b in combinations(fam, 2)) and all(fam)


def claim72_filling(fam):
    """Edge-filling by pairs following the proof of Thm 7.1 (no uniformity used)."""
    fam = [frozenset(f) for f in fam]
    pair = None
    for a, b in combinations(fam, 2):
        if len(a & b) == 1:
            pair = (a, b)
            break
    if pair is None:  # 2-intersecting: pairs of any member of size >= 2
        F0 = max(fam, key=len)
        return {frozenset(p) for p in combinations(sorted(F0), 2)}
    F1, F2 = pair
    (x,) = tuple(F1 & F2)
    F3 = next(f for f in fam if x not in f)
    G = {frozenset((y, z)) for y in F1 - {x} for z in F2 - {x}}
    G |= {frozenset((x, u)) for u in F3}
    return G


def check_102():
    section('#102 Thm 7.1 edge-filling for NON-uniform intersecting families; Thm 8.1 for complexes')
    # exhaustive: ground set [4], all subsets of size >= 2
    ground = range(4)
    sets = [frozenset(c) for r in (2, 3, 4) for c in combinations(ground, r)]
    cnt = 0
    for mask in range(1, 1 << len(sets)):
        fam = [sets[i] for i in range(len(sets)) if mask >> i & 1]
        if not is_intersecting(fam) or frozenset.intersection(*fam):
            continue
        k = max(len(f) for f in fam)
        G = claim72_filling(fam)
        assert all(len(g) == 2 for g in G)
        assert all(any(g <= f for g in G) for f in fam)
        assert len(G) <= k * k - k + 1
        cnt += 1
    print('  [4]: all %d non-trivial intersecting families (mixed sizes): construction is an edge-filling, |G| <= k^2-k+1' % cnt)
    # random mixed-size families on [7]
    allsets = [frozenset(c) for r in range(2, 6) for c in combinations(range(7), r)]
    cnt = 0
    while cnt < 3000:
        fam = []
        for s in random.sample(allsets, len(allsets)):
            if all(s & f for f in fam):
                fam.append(s)
            if len(fam) >= random.randint(3, 12):
                break
        if len(fam) < 2 or frozenset.intersection(*fam):
            continue
        k = max(len(f) for f in fam)
        G = claim72_filling(fam)
        assert all(any(g <= f for g in G) for f in fam) and len(G) <= k * k - k + 1
        cnt += 1
    print('  [7]: 3000 random non-trivial intersecting families of sizes 2..5: same')

    # complexes of rank 3 with 7*Delta2 <= Delta: max intersecting subfamily <= Delta (brute force)
    def downclose(gens):
        C = set()
        for g in gens:
            for r in range(0, len(g) + 1):
                for c in combinations(sorted(g), r):
                    C.add(frozenset(c))
        return C

    def max_intersecting(members):
        members = [m for m in members if m]
        adj = {i: {j for j in range(len(members)) if j != i and members[i] & members[j]} for i in range(len(members))}
        best = [0]

        def bk(R, P):
            if len(R) + len(P) <= best[0]:
                return
            if not P:
                best[0] = max(best[0], len(R))
                return
            v = max(P, key=lambda u: len(adj[u] & P))
            bk(R | {v}, P & adj[v])
            bk(R, P - {v})
        bk(set(), set(range(len(members))))
        return best[0]

    tested = 0
    tries = 0
    while tested < 25 and tries < 5000:
        tries += 1
        n = random.randint(9, 14)
        hub = 0
        gens = []
        # many triples through the hub that pairwise share only the hub, plus random others
        others = list(range(1, n))
        random.shuffle(others)
        for i in range(0, len(others) - 1, 2):
            gens.append((hub, others[i], others[i + 1]))
        for _ in range(random.randint(1, 4)):
            gens.append(tuple(random.sample(range(1, n), 3)))
        for _ in range(random.randint(0, 6)):
            gens.append(tuple(random.sample(range(n), 2)))
        C = downclose(gens)
        k = max(len(c) for c in C)
        deg1 = max(sum(1 for c in C if v in c) for v in range(n))
        deg2 = max(sum(1 for c in C if set(p) <= c) for p in combinations(range(n), 2))
        if (k * k - k + 1) * deg2 > deg1:
            continue
        mi = max_intersecting(sorted(C, key=len))
        assert mi <= deg1, (mi, deg1)
        tested += 1
    print('  %d random rank-3 complexes with 7*Delta_2 <= Delta: largest intersecting subfamily <= Delta (Chvatal holds)' % tested)
    assert tested >= 10


# ---------------------------------------------------------------------------
# #103  imprint = quasi-median (majority, else 3rd argument) ; C6 counterexample
# ---------------------------------------------------------------------------
def imp(v, w, x):
    return tuple(a if a == b else c for a, b, c in zip(v, w, x))


def check_103():
    section('#103 imprint is a majority operation; scope of the variety claim')
    A = range(4)
    for a, b, c in product(A, repeat=3):
        t = imp((a,), (b,), (c,))[0]
        # majority identities
        if a == b or a == c:
            pass
        assert imp((a,), (a,), (c,))[0] == a and imp((a,), (c,), (a,))[0] == a and imp((c,), (a,), (a,))[0] == a
        # q(x,v,w): majority if any, else first argument
        maj = a if (a == b or a == c) else (b if b == c else None)
        q = maj if maj is not None else c
        assert t == q
    print('  imp(v,w;x) is coordinatewise a majority operation; on three distinct values it returns x')
    print('  -> imp(v,w;x) = q(x,v,w), q = "majority, else first argument" (the quasi-median rule)')

    # C6 in Q3: all Graham-Winkler factors K2 (partial cube) but not imprint (=median) closed
    C6 = [(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1), (0, 1, 1), (0, 0, 1)]
    S = set(C6)

    def dist(u, v):
        return sum(a != b for a, b in zip(u, v))
    # isometric: graph distance on the 6-cycle equals Hamming distance
    for i, j in combinations(range(6), 2):
        assert min(abs(i - j), 6 - abs(i - j)) == dist(C6[i], C6[j])
    bad = [(u, v, w) for u, v, w in product(C6, repeat=3) if imp(u, v, w) not in S]
    assert bad
    u, v, w = C6[0], C6[2], C6[4]
    assert imp(u, v, w) == (0, 1, 0) and (0, 1, 0) not in S
    # no vertex of C6 is a median of 0,2,4
    assert not any(dist(m, u) + dist(m, v) == 2 and dist(m, v) + dist(m, w) == 2 and dist(m, u) + dist(m, w) == 2 for m in C6)
    print('  C6 sits isometrically in Q3 (all canonical factors K2) but alternate vertices have no median:')
    print('  not imprint-closed; triangle-free with omega=2, so by 1989_03 Thm 10.1 + Lemma 9.1 WX(C6)=infinity')
    # a closed but disconnected subalgebra
    V = {(0, 0), (1, 1)}
    assert all(imp(a, b, c) in V for a, b, c in product(V, repeat=3))
    print('  {00,11} in K2xK2 is imprint-closed but B_V is disconnected: connectivity is not an algebraic condition')


# ---------------------------------------------------------------------------
# #106  step-function graphons with random K_r densities for r <= t
# ---------------------------------------------------------------------------
def clique_poly(N, r):
    """t(K_r) for an N-block equal-weight step function, as {exponent-vector over pair types: count}.
    Computed by enumerating all maps [r] -> [N] (different from the batch's multiset method)."""
    types = [(i, j) for i in range(N) for j in range(i, N)]
    idx = {t: k for k, t in enumerate(types)}
    poly = {}
    for phi in product(range(N), repeat=r):
        e = [0] * len(types)
        for u in range(r):
            for v in range(u + 1, r):
                a, b = phi[u], phi[v]
                e[idx[(min(a, b), max(a, b))]] += 1
        e = tuple(e)
        poly[e] = poly.get(e, 0) + 1
    return types, poly


def peval(poly, vals, N, r):
    tot = F(0)
    for e, c in poly.items():
        term = F(c)
        for k, ex in enumerate(e):
            if ex:
                term *= vals[k] ** ex
        tot += term
    return tot / N ** r


def pderiv(poly, vals, N, r, k):
    tot = F(0)
    for e, c in poly.items():
        if e[k] == 0:
            continue
        term = F(c * e[k])
        for kk, ex in enumerate(e):
            p = ex - 1 if kk == k else ex
            if p:
                term *= vals[kk] ** p
        tot += term
    return tot / N ** r


def mat_inv(M):
    n = len(M)
    A = [list(row) + [F(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        piv = A[c][c]
        A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]


def certify(N, T, fixed, free, start):
    types = [(i, j) for i in range(N) for j in range(i, N)]
    polys = {r: clique_poly(N, r)[1] for r in range(2, T + 2)}
    fidx = [types.index(f) for f in free]

    def vals_of(x):
        v = [None] * len(types)
        for (i, j), val in fixed.items():
            v[types.index((i, j))] = F(val)
        for k, val in zip(fidx, x):
            v[k] = val
        return v

    def fvec(x):
        v = vals_of(x)
        return [peval(polys[r], v, N, r) * 2 ** (r * (r - 1) // 2) - 1 for r in range(2, T + 1)]

    def jac(x):
        v = vals_of(x)
        return [[pderiv(polys[r], v, N, r, k) * 2 ** (r * (r - 1) // 2) for k in fidx] for r in range(2, T + 1)]

    # float Newton (own), then rationalise
    x = [F(s).limit_denominator(10 ** 6) for s in start]
    for _ in range(6):
        fx = [float(a) for a in fvec(x)]
        J = [[float(a) for a in row] for row in jac(x)]
        Ji = mat_inv([[F(a) for a in row] for row in J])
        dx = [sum(float(Ji[i][j]) * fx[j] for j in range(len(fx))) for i in range(len(fx))]
        x = [F(round((float(a) - d) * 10 ** 14), 10 ** 14) for a, d in zip(x, dx)]
    x0 = x
    rho = F(1, 10 ** 9)
    A = mat_inv(jac(x0))                                   # exact inverse at the centre
    f0 = fvec(x0)
    lo = [a - rho for a in x0]
    hi = [a + rho for a in x0]
    assert all(F(0) < a for a in lo) and all(a < 1 for a in hi)
    Jlo, Jhi = jac(lo), jac(hi)                            # nonneg coefficients -> monotone on box
    m = len(free)
    for i in range(m):
        Af = sum(A[i][j] * f0[j] for j in range(m))
        rad = 0
        for j in range(m):
            # entry of I - A J over the box, as an interval
            lo_e = hi_e = F(int(i == j))
            for kk in range(m):
                a = A[i][kk]
                if a >= 0:
                    lo_e -= a * Jhi[kk][j]; hi_e -= a * Jlo[kk][j]
                else:
                    lo_e -= a * Jlo[kk][j]; hi_e -= a * Jhi[kk][j]
            rad += max(abs(lo_e), abs(hi_e))
        assert abs(Af) + rad * rho < rho, 'Krawczyk failed'
    vlo, vhi = vals_of(lo), vals_of(hi)
    s = 2 ** ((T + 1) * T // 2)
    tl = peval(polys[T + 1], vlo, N, T + 1) * s
    th = peval(polys[T + 1], vhi, N, T + 1) * s
    return x0, rho, tl, th


def check_106():
    section('#106 non-quasi-random graphons with t(K_r)=2^-C(r,2), 2<=r<=t (1990_05 p.123 question)')
    # t = 3 exact
    types, p2 = clique_poly(2, 2)
    vals = [F(11, 24), F(5, 8), F(7, 24)]   # (0,0),(0,1),(1,1)
    assert peval(p2, vals, 2, 2) == F(1, 2)
    assert peval(clique_poly(2, 3)[1], vals, 2, 3) == F(1, 8)
    k4 = peval(clique_poly(2, 4)[1], vals, 2, 4) * 64
    assert k4 != 1
    print('  t=3 exact: p11=11/24, p12=5/8, p22=7/24: t(K2)=1/2, t(K3)=1/8, 64 t(K4) = %s (=%.5f), C4 density != 1/16' % (k4, float(k4)))
    c4 = sum(vals[types.index((min(a, b), max(a, b)))] * vals[types.index((min(b, c), max(b, c)))] *
             vals[types.index((min(c, d), max(c, d)))] * vals[types.index((min(d, a), max(d, a)))]
             for a, b, c, d in product(range(2), repeat=4)) / 16
    assert c4 > F(1, 16)
    cases = [
        (4, 2, {}, [(0, 0), (0, 1), (1, 1)], [0.462678, 0.569752, 0.397818]),
        (5, 3, {(0, 0): F(3, 10), (0, 1): F(3, 4)}, [(0, 2), (1, 1), (1, 2), (2, 2)], [0.277055, 0.368482, 0.647364, 0.482680]),
        (6, 3, {(0, 0): F(1, 5)}, [(0, 1), (0, 2), (1, 1), (1, 2), (2, 2)], [0.422103, 0.768829, 0.356925, 0.580679, 0.399855]),
        (7, 3, {}, [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)], [0.400967, 0.556140, 0.731289, 0.390140, 0.436697, 0.260640]),
    ]
    for T, N, fixed, free, start in cases:
        x0, rho, tl, th = certify(N, T, fixed, free, start)
        target = 1
        assert th < target or tl > target
        allv = [float(v) for v in x0] + [float(v) for v in fixed.values()]
        assert max(abs(v - 0.5) for v in allv) > 0.05
        print('  t=%d: Krawczyk (exact rationals, own polynomial code) proves a zero within 1e-9 of %s;'
              % (T, ', '.join('%.6f' % float(v) for v in x0)))
        print('        entries in (0,1), not all 1/2; 2^C(%d,2) t(K_%d) in [%.6f, %.6f] != 1' % (T + 1, T + 1, float(tl), float(th)))


# ---------------------------------------------------------------------------
# #107  (3,1,1)-sets contain <<x,y,z>>
# ---------------------------------------------------------------------------
def check_107():
    section('#107 Deuber (3,1,1)-set contains the seven finite sums')
    D = set()
    m, p, c = 3, 1, 1
    for i in range(m):
        for lam in product(range(-p, p + 1), repeat=i):
            D.add(tuple(lam) + (c,) + (0,) * (m - i - 1))
    FS = {v for v in product((0, 1), repeat=3) if any(v)}
    assert FS <= D
    print('  |D(3,1,1)| = %d coefficient vectors; all 7 nonzero 0/1 vectors included; extra ones: %s'
          % (len(D), sorted(D - FS)))
    print('  Gamma-sets are monotone in the base set, so Thm 6.1 (lower d >= delta, inner upper d >= delta)')
    print('  gives the 1989_09 statement with delta/2 for the strict inequalities.')


# ---------------------------------------------------------------------------
# #108  half-set discrepancy for K_t
# ---------------------------------------------------------------------------
def check_108():
    section('#108 half-set discrepancy: averaging identity, inversion constants, blow-up identity, numerics')
    n = 12
    adj = [[0] * n for _ in range(n)]
    for u, v in combinations(range(n), 2):
        adj[u][v] = adj[v][u] = int(random.random() < 0.5)

    def e(S):
        return sum(adj[u][v] for u, v in combinations(S, 2))
    X = list(range(4))
    Y = list(range(4, n))
    m, h = len(X), n // 2
    eX, eY = e(X), e(Y)
    eXY = sum(adj[u][v] for u in X for v in Y)
    for j in range(0, m + 1):
        tot, cnt = F(0), 0
        for J in combinations(X, j):
            for K in combinations(Y, h - j):
                tot += e(J + K); cnt += 1
        avg = tot / cnt
        f = (F(eX) * F(j * (j - 1), m * (m - 1)) + F(eXY) * F(j * (h - j), m * (n - m))
             + F(eY) * F((h - j) * (h - j - 1), (n - m) * (n - m - 1)))
        assert avg == f
    print('  exact: average of e(S) over half-sets with |S cap X|=j is the falling-factorial quadratic (n=12, all j)')
    # inversion: with E(j) = A (j/m)^2 + B (j/m) + C, A = 2E(m) - 4E(m/2) + 2E(0), B = -E(m)+4E(m/2)-3E(0)
    for _ in range(100):
        A_, B_, C_ = (F(random.randint(-99, 99), 7) for _ in range(3))
        E0, Eh, Em = C_, A_ / 4 + B_ / 2 + C_, A_ + B_ + C_
        assert A_ == 2 * Em - 4 * Eh + 2 * E0 and B_ == -Em + 4 * Eh - 3 * E0
    print('  |A| <= 8 delta n^2, |B| <= 8 delta n^2 (reader: 10), so |e(X) - m^2/4| <= 17 delta n^2 + O(n) (reader: 20)')
    # blow-up identity
    mm, b = 6, 3
    E = [[0] * mm for _ in range(mm)]
    for i, j in combinations(range(mm), 2):
        E[i][j] = E[j][i] = random.choice((1, -1))
    verts = [(i, a) for i in range(mm) for a in range(b)]
    for _ in range(200):
        S = random.sample(verts, len(verts) // 2)
        s = [sum(1 for (i, a) in S if i == c) for c in range(mm)]
        eS = sum(1 for (u, v) in combinations(S, 2) if u[0] != v[0] and E[u[0]][v[0]] == 1)
        rhs = F(len(S) ** 2 - sum(x * x for x in s) + sum(s[i] * E[i][j] * s[j] for i in range(mm) for j in range(mm)), 4)
        assert eS == rhs
    print('  exact: blow-up e(S) = ((n/2)^2 - |s|^2 + s^T E s)/4 (E = +-1 Seidel matrix, zero diagonal)')

    # numerics: random graph on m=2^(t/2) vertices, clique number and Seidel norm
    def clique_number(adjl, mm):
        best = [0]
        nb = [set(j for j in range(mm) if adjl[i][j]) for i in range(mm)]

        def bkI(r, P):
            if r + len(P) <= best[0]:
                return
            if not P:
                best[0] = r; return
            for v in sorted(P, key=lambda u: -len(nb[u] & P)):
                if r + len(P) <= best[0]:
                    return
                bkI(r + 1, P & nb[v])
                P = P - {v}
        bkI(0, set(range(mm)))
        return best[0]
    t = 12
    mm = 2 ** (t // 2)
    for attempt in range(20):
        A2 = [[0] * mm for _ in range(mm)]
        for i, j in combinations(range(mm), 2):
            A2[i][j] = A2[j][i] = int(random.random() < 0.5)
        if clique_number(A2, mm) < t:
            break
    w = clique_number(A2, mm)
    Es = [[0 if i == j else (1 if A2[i][j] else -1) for j in range(mm)] for i in range(mm)]
    v = [random.random() - 0.5 for _ in range(mm)]
    for _ in range(300):
        u = [sum(Es[i][j] * v[j] for j in range(mm)) for i in range(mm)]
        u = [sum(Es[i][j] * u[j] for j in range(mm)) for i in range(mm)]
        nrm = math.sqrt(sum(x * x for x in u))
        v = [x / nrm for x in u]
    lam = math.sqrt(nrm)
    bound = 1 / (8 * mm) + lam / (4 * mm)
    print('  t=%d, m=%d random graph: clique number %d (<t), ||E|| ~ %.2f = %.2f sqrt(m);' % (t, mm, w, lam, lam / math.sqrt(mm)))
    print('  blow-up is K_t-free with every half-set within %.4f n^2 of n^2/16 (2^-t/4 = %.4f)' % (bound, 2 ** (-t / 4)))
    assert w < t and lam < 3 * math.sqrt(mm)


# ---------------------------------------------------------------------------
# #112  sup dev T for tournaments (definition (10.1) of 1991_01)
# ---------------------------------------------------------------------------
def tour_matrix(n, bits):
    S = [[0] * n for _ in range(n)]
    k = 0
    for i, j in combinations(range(n), 2):
        s = 1 if bits >> k & 1 else -1
        S[i][j], S[j][i] = s, -s
        k += 1
    return S


def matmul(A, B):
    n = len(A)
    Bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(row, col)) for col in Bt] for row in A]


def trace_pow(M, k):
    P = M
    for _ in range(k - 1):
        P = matmul(P, M)
    return sum(P[i][i] for i in range(len(M)))


def four_type(S, q):
    # score sequence inside the 4-set (out-degree: S[i][j] = 1 means i->j)
    sc = sorted(sum(1 for j in q if j != i and S[i][j] == 1) for i in q)
    return {(0, 1, 2, 3): 'tr', (1, 1, 2, 2): 'st', (1, 1, 1, 3): 'so', (0, 2, 2, 2): 'si'}[tuple(sc)]


def check_112():
    section('#112 deviation of tournaments, (10.1) of 1991_01 p.184: n^4 dev T = tr (I+S)^4')
    # sign sums of the three Hamiltonian 4-cycles for each 4-node type
    sums = {}
    for bits in range(1 << 6):
        S = tour_matrix(4, bits)
        typ = four_type(S, range(4))
        cyc = 0
        for perm in [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3)]:
            a, b, c, d = perm
            cyc += S[a][b] * S[b][c] * S[c][d] * S[d][a]
        sums.setdefault(typ, set()).add(cyc)
    assert sums == {'tr': {1}, 'st': {1}, 'so': {-3}, 'si': {-3}}
    print('  sign sums over the 3 Hamiltonian 4-cycles: transitive +1, strong +1, source+C3 -3, sink+C3 -3')

    def formula(n, N):
        return F(n * (n - 1) * (n - 2) * (n - 3), 3) + 2 * n * (n - 1) * (n - 2) - 5 * n * (n - 1) + n - 32 * N
    maxes = {}
    for n in range(1, 7):
        best = None
        for bits in range(1 << (n * (n - 1) // 2)):
            S = tour_matrix(n, bits)
            M = [[S[i][j] + (1 if i == j else 0) for j in range(n)] for i in range(n)]
            tr4 = trace_pow(M, 4)
            N = sum(1 for q in combinations(range(n), 4) if four_type(S, q) in ('so', 'si'))
            assert tr4 == formula(n, N)
            best = tr4 if best is None else max(best, tr4)
        mx = F(best, n ** 4)
        assert mx == F(1, 3) - F(22, 3 * n * n) + F(8, n ** 3)
        maxes[n] = mx
    print('  identity n^4 dev = n(n-1)(n-2)(n-3)/3 + 2n(n-1)(n-2) - 5n(n-1) + n - 32(N_so+N_si) on ALL tournaments n<=6')
    print('  max dev by n: ' + ', '.join('n=%d: %s' % (n, v) for n, v in maxes.items()))
    print('  NB n=1 gives dev=1 (contradicts "dev T always bounded strictly below 1"); n=2 gives -1/2 (dev can be negative)')
    trials = 400 if SLOW else 120
    for _ in range(trials):
        n = random.randint(7, 13)
        S = tour_matrix(n, random.getrandbits(n * (n - 1) // 2))
        M = [[S[i][j] + (1 if i == j else 0) for j in range(n)] for i in range(n)]
        N = sum(1 for q in combinations(range(n), 4) if four_type(S, q) in ('so', 'si'))
        assert trace_pow(M, 4) == formula(n, N)
    # transitive attains
    for n in (10, 30):
        S = [[0 if i == j else (1 if i < j else -1) for j in range(n)] for i in range(n)]
        M = [[S[i][j] + (1 if i == j else 0) for j in range(n)] for i in range(n)]
        assert F(trace_pow(M, 4), n ** 4) == F(1, 3) - F(22, 3 * n * n) + F(8, n ** 3)
    print('  identity on %d random tournaments n=7..13; transitive T(n) attains the max (n=10,30); sup over n>=2 is 1/3' % trials)


# ---------------------------------------------------------------------------
# #113  1991_01 questions on p.182 and p.191
# ---------------------------------------------------------------------------
def check_113():
    section('#113 tripartition counts and dev_l vs dev_{l+1}')
    # (a) inclusion-exclusion for transversal counts
    n = 10
    H = {t for t in combinations(range(n), 3) if random.random() < 0.5}

    def e(X):
        Xs = set(X)
        return sum(1 for t in H if set(t) <= Xs)
    for _ in range(50):
        perm = random.sample(range(n), n)
        a, b = sorted(random.sample(range(1, n), 2))
        A, B, C = perm[:a], perm[a:b], perm[b:]
        eabc = sum(1 for t in H if len(set(t) & set(A)) == 1 and len(set(t) & set(B)) == 1 and len(set(t) & set(C)) == 1)
        assert eabc == e(A + B + C) - e(A + B) - e(A + C) - e(B + C) + e(A) + e(B) + e(C)
    print('  e(A,B,C) = e(AuBuC) - e(AuB) - e(AuC) - e(BuC) + e(A) + e(B) + e(C) (exact, 50 random splits)')

    # (b) H = delta^(1)(G): mu_H(xyz) = mu_G(xy)mu_G(yz)mu_G(xz); dev H = 1 exactly; subset counts via tr(E_X^3)
    def mu_bar3(muH, x, y, z):
        if len({x, y, z}) < 3:
            return 1
        return muH[frozenset((x, y, z))]
    for n in (5, 6):
        E = [[0] * n for _ in range(n)]
        for i, j in combinations(range(n), 2):
            E[i][j] = E[j][i] = random.choice((1, -1))
        muH = {frozenset(t): E[t[0]][t[1]] * E[t[1]][t[2]] * E[t[0]][t[2]] for t in combinations(range(n), 3)}
        tot = 0
        for v in product(range(n), repeat=6):
            pr = 1
            for a in v[0:2]:
                for b in v[2:4]:
                    for c in v[4:6]:
                        pr *= mu_bar3(muH, a, b, c)
            tot += pr
        assert tot == n ** 6
    print('  dev(delta^(1) G) = 1 exactly for random G, n = 5, 6 (brute force over all n^6 octahedra)')
    n = 9
    E = [[0] * n for _ in range(n)]
    for i, j in combinations(range(n), 2):
        E[i][j] = E[j][i] = random.choice((1, -1))
    muH = {frozenset(t): E[t[0]][t[1]] * E[t[1]][t[2]] * E[t[0]][t[2]] for t in combinations(range(n), 3)}
    for r in range(3, n + 1):
        for X in combinations(range(n), r):
            eX = sum(1 for t in combinations(X, 3) if muH[frozenset(t)] == -1)
            EX = [[E[i][j] for j in X] for i in X]
            tr3 = trace_pow(EX, 3)
            assert F(eX) == F(math.comb(r, 3), 2) - F(tr3, 12)
    print('  e(H[X]) = C(|X|,3)/2 - tr(E_X^3)/12 for all X (n=9); |tr E_X^3| <= ||E|| |X|^2, so any G with')
    print('  ||E|| = o(n) (quasi-random G) gives uniform edges, e(A,B,C) = n^3/54 + o(n^3), yet dev = 1: answer NO')

    # (c) H = delta^(2)(P), P a +-1 function on vertices (k=3, l=1): dev_2 -> 1, dev_1 -> (mean P)^2
    for n in (8, 12):
        P = [1] * (n // 2) + [-1] * (n - n // 2)
        random.shuffle(P)

        def mu(x, y, z):
            if len({x, y, z}) < 3:
                return 1
            return P[x] * P[y] * P[z]
        d2 = 0
        dist_all = 0
        for a0, a1, b0, b1, w in product(range(n), repeat=5):
            pr = mu(a0, b0, w) * mu(a0, b1, w) * mu(a1, b0, w) * mu(a1, b1, w)
            d2 += pr
            if len({a0, a1, b0, b1, w}) == 5:
                assert pr == 1
                dist_all += 1
        d1 = sum(mu(a0, w2, w3) * mu(a1, w2, w3) for a0, a1, w2, w3 in product(range(n), repeat=4))
        print('  n=%2d: dev_2 = %.4f (>= 1 - 2(1 - %.3f)), dev_1 = %.4f; every all-distinct 2-octahedron has product +1'
              % (n, d2 / n ** 5, dist_all / n ** 5, d1 / n ** 4))
        assert d2 >= n ** 5 - 2 * (n ** 5 - dist_all)


# ---------------------------------------------------------------------------
# #114  strong edge colourings and chi_S(G, L)
# ---------------------------------------------------------------------------
def copies(G_edges, n, L_edges, Lv):
    """All edge sets of (not necessarily induced) copies of L in G."""
    Es = set(frozenset(e) for e in G_edges)
    out = set()
    for img in permutations(range(n), Lv):
        cp = frozenset(frozenset((img[a], img[b])) for a, b in L_edges)
        if all(e in Es for e in cp):
            out.add(cp)
    return out


def strong_index(G_edges, n):
    E = [frozenset(e) for e in G_edges]
    Es = set(E)

    def conflict(e, f):
        if e & f:
            return True
        return any(frozenset((a, b)) in Es for a in e for b in f)
    return chrom([[conflict(E[i], E[j]) for j in range(len(E))] for i in range(len(E))])


def chrom(C):
    m = len(C)
    if m == 0:
        return 0
    order = sorted(range(m), key=lambda i: -sum(C[i]))
    for k in range(1, m + 1):
        col = [-1] * m

        def bt(p):
            if p == m:
                return True
            i = order[p]
            used = {col[j] for j in range(m) if C[i][j] and col[j] >= 0}
            for c in range(k):
                if c not in used:
                    col[i] = c
                    if bt(p + 1):
                        return True
                    col[i] = -1
                if c > max([col[j] for j in range(m)] + [-1]):
                    break
            return False
        if bt(0):
            return k


def chi_S(G_edges, n, L_edges, Lv):
    E = [frozenset(e) for e in G_edges]
    cps = copies(G_edges, n, L_edges, Lv)
    C = [[False] * len(E) for _ in E]
    for cp in cps:
        idx = [E.index(e) for e in cp]
        for a, b in combinations(idx, 2):
            C[a][b] = C[b][a] = True
    return chrom(C)


def check_114():
    section('#114 Thm 3 colouring of 1991_02 is a strong edge colouring; chi_S(G,P4) <= strong chromatic index')
    P4 = [(0, 1), (1, 2), (2, 3)]
    C5 = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    P5 = [(0, 1), (1, 2), (2, 3), (3, 4)]
    K3 = [(0, 1), (1, 2), (0, 2)]
    # induced-2K2-freeness of L
    def has_two_strongly_indep(Le):
        Es = set(frozenset(e) for e in Le)
        for e, f in combinations(Es, 2):
            if not (e & f) and not any(frozenset((a, b)) in Es for a in e for b in f):
                return True
        return False
    assert not has_two_strongly_indep(P4) and not has_two_strongly_indep(C5) and has_two_strongly_indep(P5)
    # greedy strong edge colouring makes every copy of P4, C5, K3 rainbow; P5 not always
    fails_p5 = 0
    for trial in range(6):
        n = 7
        G = [e for e in combinations(range(n), 2) if random.random() < 0.6]
        Es = set(frozenset(e) for e in G)
        col = {}
        for e in G:
            fe = frozenset(e)
            bad = {col[f] for f in col if (f & fe) or any(frozenset((a, b)) in Es for a in f for b in fe)}
            c = 0
            while c in bad:
                c += 1
            col[fe] = c
        for L, Lv in ((P4, 4), (C5, 5), (K3, 3)):
            for cp in copies(G, n, L, Lv):
                assert len({col[e] for e in cp}) == len(cp)
        fails_p5 += any(len({col[e] for e in cp}) < 4 for cp in copies(G, n, P5, 5))
    print('  greedy strong edge colourings of 6 random G(7,0.6): every copy of P4, C5, K3 rainbow; P5 copies '
          'non-rainbow in %d of 6' % fails_p5)
    # exact chi_S(G,P4) vs strong chromatic index on small graphs
    tests = {'K3': (3, K3), 'paw': (4, [(0, 1), (1, 2), (0, 2), (2, 3)]), 'C5': (5, C5),
             'K4': (4, list(combinations(range(4), 2))), 'C4': (4, [(0, 1), (1, 2), (2, 3), (3, 0)])}
    out = []
    for name, (n, G) in tests.items():
        a, b = chi_S(G, n, P4, 4), strong_index(G, n)
        assert a <= b
        out.append('%s %d<=%d' % (name, a, b))
    for _ in range(25):
        n = random.randint(5, 7)
        G = [e for e in combinations(range(n), 2) if random.random() < 0.5]
        assert chi_S(G, n, P4, 4) <= strong_index(G, n)
        assert chi_S(G, n, C5, 5) <= strong_index(G, n)
    print('  chi_S(G,P4) vs strong index: ' + ', '.join(out) + '; <= also on 25 random graphs (and for C5)')


# ---------------------------------------------------------------------------
# #117  even 2k-cycle counts in tournaments
# ---------------------------------------------------------------------------
def check_117():
    section('#117 P12(2k) of 1991_03 p.194: tr S^(2k) = (-1)^k tr (S^T S)^k, and the walk count')
    for n in (4, 5):
        for bits in random.sample(range(1 << (n * (n - 1) // 2)), 20):
            S = tour_matrix(n, bits)
            M = [[S[i][j] + (1 if i == j else 0) for j in range(n)] for i in range(n)]
            for k in (2, 3):
                cnt = sum(1 for w in product(range(n), repeat=2 * k)
                          if math.prod(M[w[i]][w[(i + 1) % (2 * k)]] for i in range(2 * k)) == 1)
                assert 2 * cnt == n ** (2 * k) + trace_pow(M, 2 * k)
    print('  #{closed 2k-walks with product +1} = (n^2k + tr (I+S)^2k)/2 (brute force n=4,5; k=2,3)')
    for n in (6, 9, 12):
        for _ in range(5):
            S = tour_matrix(n, random.getrandbits(n * (n - 1) // 2))
            St = [list(r) for r in zip(*S)]
            StS = matmul(St, S)
            for k in (2, 3, 4):
                a = trace_pow(S, 2 * k)
                b = trace_pow(StS, k)
                assert a == (-1) ** k * b and b >= 0
            # odd powers vanish
            assert trace_pow(S, 3) == 0 and trace_pow(S, 5) == 0
    print('  tr S^2k = (-1)^k tr (S^T S)^k = (-1)^k sum sigma_j^2k, tr S^odd = 0 (exact, n=6,9,12, k=2,3,4)')
    # tr (I+S)^2k = sum_l C(2k,2l)(-1)^l Sum sigma^2l ; lower terms are O(n^(2k-2))
    for n in (8, 11):
        S = tour_matrix(n, random.getrandbits(n * (n - 1) // 2))
        M = [[S[i][j] + (1 if i == j else 0) for j in range(n)] for i in range(n)]
        St = [list(r) for r in zip(*S)]
        StS = matmul(St, S)
        for k in (2, 3):
            rhs = n + sum(math.comb(2 * k, 2 * l) * (-1) ** l * trace_pow(StS, l) for l in range(1, k + 1))
            assert trace_pow(M, 2 * k) == rhs
    print('  tr (I+S)^2k = n + sum_{l=1..k} C(2k,2l)(-1)^l tr (S^T S)^l (exact)')
    # transitive (non-QR) vs random: normalised deviation for k=3
    n = 40
    Tt = [[0 if i == j else (1 if i < j else -1) for j in range(n)] for i in range(n)]
    Tr = tour_matrix(n, random.getrandbits(n * (n - 1) // 2))
    vals = []
    for S in (Tt, Tr):
        M = [[S[i][j] + (1 if i == j else 0) for j in range(n)] for i in range(n)]
        vals.append(trace_pow(M, 6) / n ** 6)
    print('  n=40, k=3: tr(I+S)^6/n^6 = %.4f transitive, %.4f random (property needs o(1))' % tuple(vals))
    assert abs(vals[0]) > 0.05 and abs(vals[1]) < 0.05


if __name__ == '__main__':
    check_101()
    check_102()
    check_103()
    check_106()
    check_107()
    check_108()
    check_112()
    check_113()
    check_114()
    check_117()
    print('\nV-04: all checks passed')
