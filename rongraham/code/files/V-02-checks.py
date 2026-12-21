#!/usr/bin/env python3
"""V-02 adversarial verification checks (FINDINGS #79, #80, #81, #86, #87, #88, #96, #98).

Plain python3, standard library only.  Default run < 2 min; `--slow` adds the
syndrome BFS of the [28,7] code (m=4) and the full 6-vertex scan for #96.
Written independently of the batch-17/18/20 check scripts.
"""
import sys, itertools, random, math
from fractions import Fraction as Fr
from functools import reduce

SLOW = '--slow' in sys.argv
random.seed(20261220)


def section(t):
    print('\n=== ' + t)


def popcount(x):
    return bin(x).count('1')


# ---------------------------------------------------------------- linear algebra (exact)
def det(M):
    """Exact determinant (Fractions), Gaussian elimination."""
    A = [[Fr(x) for x in row] for row in M]
    n = len(A)
    d = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return Fr(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            if A[r][c] != 0:
                f = A[r][c] / A[c][c]
                A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return d


def inverse(M):
    n = len(M)
    A = [[Fr(x) for x in row] + [Fr(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return None
        A[c], A[p] = A[p], A[c]
        pv = A[c][c]
        A[c] = [a / pv for a in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return [row[n:] for row in A]


def rank(M):
    A = [[Fr(x) for x in row] for row in M]
    if not A:
        return 0
    rk, cols = 0, len(A[0])
    for c in range(cols):
        p = next((r for r in range(rk, len(A)) if A[r][c] != 0), None)
        if p is None:
            continue
        A[rk], A[p] = A[p], A[rk]
        for r in range(len(A)):
            if r != rk and A[r][c] != 0:
                f = A[r][c] / A[rk][c]
                A[r] = [a - f * b for a, b in zip(A[r], A[rk])]
        rk += 1
    return rk


def is_psd(G):
    """Exact PSD test of a symmetric rational matrix (LDL^T, zero pivots must have zero rows)."""
    A = [[Fr(x) for x in row] for row in G]
    n = len(A)
    for c in range(n):
        if A[c][c] < 0:
            return False
        if A[c][c] == 0:
            if any(A[c][j] != 0 for j in range(c, n)):
                return False
            continue
        for r in range(c + 1, n):
            if A[r][c] != 0:
                f = A[r][c] / A[c][c]
                for j in range(c, n):
                    A[r][j] -= f * A[c][j]
    return True


def bfs_dist(n, adj):
    D = []
    for s in range(n):
        d = [-1] * n
        d[s] = 0
        Q = [s]
        for u in Q:
            for v in adj[u]:
                if d[v] < 0:
                    d[v] = d[u] + 1
                    Q.append(v)
        D.append(d)
    return D


def graph(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    return adj


# ================================================================ #79
def span(gens):
    S = {0}
    for g in gens:
        S |= {s ^ g for s in S}
    return S


def bits(s):
    return int(s.replace(' ', ''), 2)


def check_79():
    section('#79  1985_01 extended direct sum E({0^7,1^7}, Hamming [7,4]) -- table (79)')
    Hg = [bits('1101000'), bits('0110100'), bits('0011010'), bits('0001101')]  # generator (78)
    B = span(Hg)
    ONE = 0b1111111
    assert len(B) == 16 and ONE in B
    assert min(popcount(b) for b in B if b) == 3          # Hamming code, d=3, R=1

    def eds_generators(m):
        gens = []
        for i in range(m):                                  # the m copies of L = {0^7,1^7}
            gens.append(ONE << (7 * (m - 1 - i)))
        for h in Hg:                                        # B repeated m times
            gens.append(sum(h << (7 * i) for i in range(m)))
        return gens

    # (a) direct covering radius by syndrome BFS on the actual code, m = 1..3 (4 with --slow)
    def covering_radius_bfs(gens, n):
        # parity-check via systematic form: compute coset leaders by BFS over F_2^n / C
        # implemented as BFS over cosets using a reduced basis (pivot elimination).
        basis = []          # (pivot bit, vector)
        for g in gens:
            v = g
            for p, b in basis:
                if v >> p & 1:
                    v ^= b
            if v:
                p = v.bit_length() - 1
                basis = [(q, b ^ v if b >> p & 1 else b) for q, b in basis]
                basis.append((p, v))
        pivots = {p for p, _ in basis}
        k = len(basis)

        def reduce_(x):
            for p, b in basis:
                if x >> p & 1:
                    x ^= b
            return x
        free = [i for i in range(n) if i not in pivots]
        idx = {f: j for j, f in enumerate(free)}

        def key(x):
            r = reduce_(x)
            s = 0
            for f in free:
                if r >> f & 1:
                    s |= 1 << idx[f]
            return s
        unit = [key(1 << i) for i in range(n)]
        N = 1 << (n - k)
        dist = bytearray([255]) * N
        dist[0] = 0
        frontier = [0]
        d = 0
        while frontier:
            nxt = []
            for s in frontier:
                for u in unit:
                    t = s ^ u
                    if dist[t] == 255:
                        dist[t] = d + 1
                        nxt.append(t)
            if nxt:
                d += 1
            frontier = nxt
        return d, k
    direct = {}
    for m in (range(1, 5) if SLOW else range(1, 4)):
        R, k = covering_radius_bfs(eds_generators(m), 7 * m)
        assert k == m + 3
        direct[m] = R
    print('direct BFS covering radius of the code itself:', direct, '(paper "true R": 1,4,6,9)')
    assert [direct[m] for m in sorted(direct)] == [1, 4, 6, 9][:len(direct)]

    # (b) block model: dist(x,E) = min_{b in B} sum_i phi(x_i + b),  phi(y)=min(wt,7-wt)
    reps = sorted(b for b in B if b < b ^ ONE)              # B / <1>, 8 classes
    assert len(reps) == 8

    def phi(y):
        w = popcount(y)
        return min(w, 7 - w)
    vec_of = {}
    for x in range(128):
        vec_of[x] = tuple(phi(x ^ b) for b in reps)
    V = sorted(set(vec_of.values()))
    typeA = [v for v in V if 0 in v]
    typeB = [v for v in V if 0 not in v]
    assert len(V) == 64 and len(typeA) == 8 and len(typeB) == 56
    assert all(sorted(v) == [0] + [3] * 7 for v in typeA)
    assert all(sum(v) == 19 and max(v) == 3 and min(v) == 1 for v in typeB)
    # lower bounds: for each m <= 9 find a block configuration reaching formula(m)
    # (b' type-B blocks + type-A blocks distributed over the 8 classes), then rebuild the
    # actual vector x and measure its distance to the code by brute force over all codewords.
    formula = lambda m: 21 * (m // 8) + (0, 1, 4, 6, 9, 12, 15, 18)[m % 8]
    xA = {v: x for x, v in sorted(vec_of.items(), reverse=True) if v in typeA}
    xB = {v: x for x, v in sorted(vec_of.items(), reverse=True) if v in typeB}

    def find_config(m, T):
        for bp in range(0, max(0, (21 * m - 8 * T) // 2) + 1):
            if bp > m:
                break
            a = m - bp
            for combo in itertools.combinations_with_replacement(range(56), bp):
                g = [sum(typeB[i][c] for i in combo) for c in range(8)]
                caps = [(3 * a + g[c] - T) // 3 for c in range(8)]
                if min(caps) < 0 or sum(caps) < a:
                    continue
                n_c, left = [], a
                for cp in caps:
                    n_c.append(min(cp, left))
                    left -= n_c[-1]
                blocks = [xB[typeB[i]] for i in combo]
                for c in range(8):
                    vA = next(v for v in typeA if v[c] == 0)
                    blocks += [xA[vA]] * n_c[c]
                return blocks
        return None
    for m in range(1, 10):
        blocks = find_config(m, formula(m))
        assert blocks is not None and len(blocks) == m
        code = span(eds_generators(m))
        X = 0
        for x in blocks:
            X = (X << 7) | x
        dX = min(popcount(X ^ c) for c in code)
        assert dX == formula(m), (m, dX)
        if m == 9:
            print('explicit vector at distance', dX, 'from the [63,12] code (blocks', [format(x, '07b') for x in blocks], ')')
    print('lower bounds R(m) >= 1,4,6,9,12,15,18,21,22 (m=1..9) by explicit vectors checked against the code')
    # upper bound for m=6,7,8: averaging floor(21m/8) = 15,18,21 (Theorem 31) -- matches
    assert [(21 * m) // 8 for m in (6, 7, 8)] == [15, 18, 21]

    # (d) all m: upper bound R(8q+r) <= 21q + F_r - 1 for r=1..5, independent of q
    #     (averaging over the 8 classes: sum_c dist(c) = 21a + 19b', a + b' = m)
    for r in range(1, 6):
        Fr_ = (21 * r) // 8
        bmax = (21 * r - 8 * Fr_) // 2
        feasible = False
        for bp in range(0, bmax + 1):
            for combo in itertools.combinations_with_replacement(range(56), bp):
                g = [sum(typeB[i][c] for i in combo) for c in range(8)]
                tot = sum((3 * r - 3 * bp - Fr_ + g[c]) // 3 for c in range(8))
                if tot >= r - bp:
                    feasible = True
                    break
            if feasible:
                break
        assert not feasible, r
    # lower bound: 8 type-A blocks (one per class) add exactly 21 to every class
    assert [sum(col) for col in zip(*typeA)] == [21] * 8
    print('R(8q+r) = 21q + (0,1,4,6,9,12,15,18)_r proved for all q (upper bound q-independent, lower by +21 per 8 blocks)')
    print('=> [63,12] code has R = 22 (printed (77) bound and "record": 23); t[63,12] <= 22, t[64,13] <= 22')


# ================================================================ #80
def cover_dist(S, n):
    """multi-source BFS distance from every point of F_2^n to the set S."""
    d = [-1] * (1 << n)
    Q = list(S)
    for s in Q:
        d[s] = 0
    for u in Q:
        for i in range(n):
            v = u ^ (1 << i)
            if d[v] < 0:
                d[v] = d[u] + 1
                Q.append(v)
    return d


def all_subspaces(n):
    seen = set()
    out = []
    frontier = [frozenset([0])]
    seen.add(frontier[0])
    while frontier:
        nxt = []
        for S in frontier:
            out.append(S)
            for v in range(1, 1 << n):
                if v not in S:
                    T = frozenset(S | {s ^ v for s in S})
                    if T not in seen:
                        seen.add(T)
                        nxt.append(T)
        frontier = nxt
    return out


def check_80():
    section('#80  1985_01 open problem (ii): index-2 subcode radius <= 2R+1, norm <= 3R+1')
    cases = 0
    sharp = 0
    worstN = {}
    for n in range(1, 7):
        for C in all_subspaces(n):
            if len(C) < 2:
                continue
            dC = cover_dist(C, n)
            R = max(dC)
            Cl = sorted(C)
            # hyperplanes of C: kernels of nonzero functionals; enumerate via coordinates-free:
            # index-2 subcodes = subspaces C0 of C with |C0| = |C|/2
            basis = []
            for c in Cl:
                if c and c not in span(basis):
                    basis.append(c)
            k = len(basis)
            for f in range(1, 1 << k):                      # functional on the basis
                C0 = set()
                for mask in range(1 << k):
                    if popcount(mask & f) % 2 == 0:
                        v = 0
                        for j in range(k):
                            if mask >> j & 1:
                                v ^= basis[j]
                        C0.add(v)
                r = max(cover_dist(C0, n))
                assert r <= 2 * R + 1, (n, Cl, C0)
                sharp += (r == 2 * R + 1)
                cases += 1
            # norm per coordinate (coordinates not identically 0 on C)
            for i in range(n):
                C0 = [c for c in C if not c >> i & 1]
                C1 = [c for c in C if c >> i & 1]
                if not C1:
                    continue
                d0, d1 = cover_dist(C0, n), cover_dist(C1, n)
                Ni = max(a + b for a, b in zip(d0, d1))
                assert Ni <= 3 * R + 1
                worstN[R] = max(worstN.get(R, 0), Ni)
    # random longer codes
    for _ in range(400):
        n = random.randint(7, 11)
        k = random.randint(2, min(6, n - 1))
        gens = [random.randrange(1, 1 << n) for _ in range(k)]
        C = span(gens)
        if len(C) < 4:
            continue
        R = max(cover_dist(C, n))
        a = gens[0]
        C0 = span(gens[1:])
        if a in C0:
            continue
        r = max(cover_dist(C0, n))
        assert r <= 2 * R + 1
        cases += 1
    print('linear: %d (code, index-2 subcode) pairs, all R(C0) <= 2R+1; equality in %d; max N^(i) by R (n<=6):' % (cases, sharp), worstN)
    # sharpness family: repetition code of length 2R+1, C0 = {0}
    for R in range(0, 5):
        n = 2 * R + 1
        C = {0, (1 << n) - 1}
        assert max(cover_dist(C, n)) == R and max(cover_dist({0}, n)) == n == 2 * R + 1
    print('sharp: {0^n,1^n}, n=2R+1, C0={0} has radius 2R+1 for R=0..4')
    # Lemma 16 is stated for ANY code C0 (not nec. linear): does 2R+1 survive?
    viol = None
    for _ in range(20000):
        n = random.randint(3, 7)
        s = random.randint(1, 4)
        C0 = set(random.sample(range(1 << n), s))
        a = random.randrange(1, 1 << n)
        C1 = {c ^ a for c in C0}
        if C0 & C1:
            continue
        R = max(cover_dist(C0 | C1, n))
        r = max(cover_dist(C0, n))
        if r > 2 * R + 1:
            viol = (n, sorted(C0), a, R, r)
            break
    if viol:
        print('NONLINEAR C0: bound 2R+1 FAILS, e.g. n=%d C0=%s a=%d: R(C)=%d, R(C0)=%d' % viol)
    else:
        print('nonlinear C0: no violation of 2R+1 in random search')
    return viol


# ================================================================ #81
def check_81():
    section('#81  1985_06 Theorem 6 (with V^2) = Cayley-Menger circumradius identity')
    tested = 0
    Vs = set()
    for _ in range(300):
        n = random.randint(1, 6)
        while True:
            pts = [tuple(random.randint(0, 1) for _ in range(n)) for _ in range(n + 1)]
            M = [[pts[k][j] - pts[0][j] for j in range(n)] for k in range(1, n + 1)]
            Vd = det(M)
            if Vd != 0:
                break
        V = abs(Vd)
        Vs.add(int(V))
        mu = [random.randint(1, 5) for _ in range(n)]
        D = [[sum(mu[k] for k in range(n) if pts[i][k] != pts[j][k]) for j in range(n + 1)] for i in range(n + 1)]
        dD = det(D)
        # Gram of differences from squared distances only
        G = [[Fr(D[i][0] + D[j][0] - D[i][j], 2) for j in range(1, n + 1)] for i in range(1, n + 1)]
        dG = det(G)
        CM = [[0] + [1] * (n + 1)] + [[1] + D[i] for i in range(n + 1)]
        dCM = det(CM)
        rho2 = Fr(sum(mu), 4)
        prod_mu = reduce(lambda a, b: a * b, mu, 1)
        assert dG == V * V * prod_mu                                  # vol^2 = V^2 prod mu
        assert dCM == (-1) ** (n + 1) * 2 ** n * dG                   # Cayley-Menger volume formula
        assert dD == -2 * rho2 * dCM                                  # circumradius identity
        assert dD == (-1) ** n * 2 ** (n - 1) * sum(mu) * prod_mu * V * V   # corrected Theorem 6
        # circumradius computed independently: 1 / (1^T D^-1 1) = 2 rho^2
        Di = inverse(D)
        assert 1 / sum(sum(r) for r in Di) == 2 * rho2
        tested += 1
    print('%d random weighted full-dimensional families: det D = -2 rho^2 det CM = (-1)^n 2^(n-1) (sum mu)(prod mu) V^2; V in %s' % (tested, sorted(Vs)))
    # printed Theorem 4 (no V^2) fails: {000,110,101,011}
    pts = [(0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
    D = [[sum(a != b for a, b in zip(p, q)) for q in pts] for p in pts]
    assert det(D) == -48 and (-1) ** 3 * 3 * 2 ** 2 == -12
    # sign convention in the [GHH] block theorem: cof D(K2)
    K2 = [[0, 1], [1, 0]]
    cof = det(K2) * sum(sum(r) for r in inverse(K2))
    assert det(K2) == -1 and cof == -2
    print('{000,110,101,011}: det = -48 = -12*V^2 with V=2 (printed Thm 4 gives -12)')
    print('cof D(K2) = -2 (1977_01 prints -2; 1985_06 p.532 prints "cof(K2) = 2": sign slip)')


# ================================================================ #86
def check_86():
    section('#86  1983_04 bricks with sum lambda^2 < 4 are sphere-Ramsey (product of Frankl-Wilson blocks)')
    lam2 = [Fr(9, 4), Fr(36, 25)]                 # 1.5 x 1.2 rectangle, sum = 3.69 < 4
    c = 4
    eps = Fr(1, 2 ** c)
    assert sum((1 + eps) * l / 4 for l in lam2) <= 1
    # exact geometry on a concrete instance with q = 16 (N = 17)
    q = 16
    N = int((1 + eps) * q)
    assert (1 + eps) * q == N
    for l in lam2:
        beta2 = l / (8 * q)
        assert 2 * N * beta2 == (1 + eps) * l / 4          # squared norm of a block point
        # two balanced sign vectors whose +sets meet in N-q points differ in 2q coordinates
        assert 2 * q * 4 * beta2 == l
        # N-q is the only admissible intersection = N (mod q) in [0, N-1] since eps < 1
        assert [s for s in range(0, N) if (s - N) % q == 0] == [N - q]
    alpha2 = 1 - sum((1 + eps) * l / 4 for l in lam2)
    assert alpha2 >= 0
    # brick: vertices (alpha, s1 or s1', s2 or s2'); squared distances are subsums of lam2
    for I in itertools.product([0, 1], repeat=2):
        for J in itertools.product([0, 1], repeat=2):
            d2 = sum(l for l, a, b in zip(lam2, I, J) if a != b)
            assert d2 in (0, lam2[0], lam2[1], lam2[0] + lam2[1])
    # inequality (2): C(2N,N) > r * C(2N, q-1) holds for every r once q is large (eps fixed)
    for r in (2, 3, 10, 2 ** 20):
        qq = 2 ** c
        while math.comb(2 * (qq + qq // 2 ** c), qq + qq // 2 ** c) <= r * math.comb(2 * (qq + qq // 2 ** c), qq - 1):
            qq *= 2
        print('  eps=1/16, r=%d: inequality (2) holds at q=%d' % (r, qq))
    # Frankl-Wilson bound on the smallest instance q=2, eps=1/2 (N=3): independence <= C(6,1)=6
    subsets = list(itertools.combinations(range(6), 3))
    adj = {F: [G for G in subsets if len(set(F) & set(G)) == 1] for F in subsets}
    best = 0
    for size in range(1, 8):
        found = False
        for S in itertools.combinations(subsets, size):
            if all(G not in adj[F] for F, G in itertools.combinations(S, 2)):
                found = True
                break
        if found:
            best = size
        else:
            break
    assert best <= 6
    print('  q=2, eps=1/2: 20 points, independence number %d <= C(6,1)=6' % best)
    print('construction consistent: brick lam^2 = (9/4, 36/25) sits on the unit sphere with alpha^2 = %s' % alpha2)


# ================================================================ #87
def int_hnf_rows(rows):
    """Integer row-reduction to a Z-basis of the row lattice."""
    rows = [list(r) for r in rows if any(r)]
    basis = []
    col = 0
    ncols = len(rows[0]) if rows else 0
    while rows and col < ncols:
        nz = [r for r in rows if r[col] != 0]
        z = [r for r in rows if r[col] == 0]
        while len(nz) > 1:
            nz.sort(key=lambda r: abs(r[col]))
            p = nz[0]
            newnz = [p]
            for r in nz[1:]:
                f = r[col] // p[col]
                r2 = [a - f * b for a, b in zip(r, p)]
                if r2[col] != 0:
                    newnz.append(r2)
                elif any(r2):
                    z.append(r2)
            nz = newnz
        if nz:
            basis.append(nz[0])
        rows = z
        col += 1
    return basis


def lattice_type(vectors_gram_fn, gens):
    """gens: list of generator ids; ip(a,b) integer inner products. Returns (rank, det, #roots)."""
    ip = vectors_gram_fn
    G = [[ip(a, b) for b in gens] for a in gens]
    # choose a Q-basis subset
    basis = []
    for i in range(len(gens)):
        if rank([[G[a][b] for b in basis + [i]] for a in basis + [i]]) == len(basis) + 1:
            basis.append(i)
    r = len(basis)
    GB = [[G[a][b] for b in basis] for a in basis]
    GBi = inverse(GB)
    # coordinates of each generator in the Q-basis: c = GB^-1 (inner products with basis)
    coords = []
    for i in range(len(gens)):
        v = [G[i][b] for b in basis]
        coords.append([sum(GBi[a][b] * v[b] for b in range(r)) for a in range(r)])
    L = reduce(lambda x, y: x * y // math.gcd(x, y), [x.denominator for c in coords for x in c], 1)
    rows = [[int(x * L) for x in c] for c in coords]
    Z = int_hnf_rows(rows)
    assert len(Z) == r
    GZ = [[sum(Fr(Z[a][i], L) * GB[i][j] * Fr(Z[b][j], L) for i in range(r) for j in range(r)) for b in range(r)] for a in range(r)]
    dl = det(GZ)
    # roots by reflection closure, coordinates in the Q-basis
    def ipc(x, y):
        return sum(x[i] * GB[i][j] * y[j] for i in range(r) for j in range(r))
    roots = {tuple(c) for c in coords}
    roots |= {tuple(-x for x in c) for c in coords}
    frontier = list(roots)
    while frontier:
        nxt = []
        R = list(roots)
        for a in frontier:
            for b in R:
                for x, y in ((a, b), (b, a)):
                    t = ipc(x, y)
                    if t:
                        z = tuple(yy - t * xx for xx, yy in zip(x, y))
                        if z not in roots:
                            roots.add(z)
                            nxt.append(z)
        frontier = nxt
    assert all(ipc(z, z) == 2 for z in roots)
    return r, dl, len(roots)


def ade_name(r, dl, nroots):
    table = {}
    for n in range(1, 9):
        table[(n, n + 1, n * (n + 1))] = 'A%d' % n
    for n in range(4, 9):
        table[(n, 4, 2 * n * (n - 1))] = 'D%d' % n
    table[(6, 3, 72)] = 'E6'
    table[(7, 2, 126)] = 'E7'
    table[(8, 1, 240)] = 'E8'
    return table.get((r, int(dl), nroots), '?(%d,%s,%d)' % (r, dl, nroots))


def theta_types(n, edges):
    adj = graph(n, edges)
    D = bfs_dist(n, adj)
    if any(x < 0 for row in D for x in row):
        return None
    Gm = [[D[u][0] + D[v][0] - D[u][v] for v in range(1, n)] for u in range(1, n)]
    negtype = is_psd(Gm)
    E = [tuple(e) for e in edges]

    def ip(e, f):
        (x, y), (a, b) = e, f
        return D[x][b] + D[y][a] - D[x][a] - D[y][b]

    # Graham's hat-theta via the sets N(x,y), N(y,x), S(x,y)  vs  non-orthogonality
    def which(w, x, y):
        return (D[w][x] > D[w][y]) - (D[w][x] < D[w][y])
    for e in E:
        for f in E:
            graham = which(f[0], *e) != which(f[1], *e)
            assert graham == (ip(e, f) != 0)
    parent = list(range(len(E)))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    for i in range(len(E)):
        for j in range(i):
            if ip(E[i], E[j]):
                parent[find(i)] = find(j)
    classes = {}
    for i in range(len(E)):
        classes.setdefault(find(i), []).append(E[i])
    if not negtype:
        return False, len(classes), None
    types = []
    for cl in classes.values():
        assert all(ip(e, e) == 2 for e in cl)
        types.append(ade_name(*lattice_type(ip, cl)))
    return True, len(classes), sorted(types)


def canon(n, edges):
    best = None
    for p in itertools.permutations(range(n)):
        t = tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in edges))
        if best is None or t < best:
            best = t
    return best


def check_87():
    section('#87  1984_02 negative type: edges are roots, hat-theta = non-orthogonality, factors are ADE')
    Kn = lambda n: [(i, j) for i in range(n) for j in range(i)]
    tests = {
        'K5-K3 (=K_{1,1,3})': (5, [e for e in Kn(5) if not (e[0] < 3 and e[1] < 3)]),
        'K7-P3 (2 adjacent edges)': (7, [e for e in Kn(7) if e not in [(1, 0), (2, 1)]]),
        'K7-(path with 3 edges)': (7, [e for e in Kn(7) if e not in [(1, 0), (2, 1), (3, 2)]]),
        'K7-e': (7, [e for e in Kn(7) if e != (1, 0)]),
        'C5': (5, [(i, (i + 1) % 5) for i in range(5)]),
        'K_{2,2,2,2}': (8, [e for e in Kn(8) if e[0] // 2 != e[1] // 2]),
        'K3 x K3': (9, [((a, b), (c, d)) for a in range(3) for b in range(3) for c in range(3) for d in range(3)
                        if (a == c) != (b == d) and (a, b) < (c, d)]),
    }
    # relabel K3xK3
    n9, e9 = tests['K3 x K3']
    lab = {(a, b): 3 * a + b for a in range(3) for b in range(3)}
    tests['K3 x K3'] = (9, [(lab[x], lab[y]) for x, y in e9])
    res = {}
    for name, (n, edges) in tests.items():
        res[name] = theta_types(n, edges)
        print('  %-26s negative type=%s, classes=%d, types=%s' % ((name,) + res[name]))
    assert res['K5-K3 (=K_{1,1,3})'] == (True, 1, ['D4'])
    assert res['K7-P3 (2 adjacent edges)'] == (True, 1, ['E6'])
    assert res['K7-e'] == (True, 1, ['D6'])
    assert res['C5'] == (True, 1, ['A4'])
    assert res['K3 x K3'] == (True, 2, ['A2', 'A2'])
    # K5-K3 is not hypermetric: b = (1,1,1,-1,-1) on (a,b,c,u,v)
    n, edges = tests['K5-K3 (=K_{1,1,3})']
    D = bfs_dist(n, graph(n, edges))
    b = [1, 1, 1, -1, -1]
    assert sum(b[i] * b[j] * D[i][j] for i in range(5) for j in range(i)) == 1 > 0
    # all connected graphs on <= 5 vertices: which negative-type graphs have a non-A class?
    nonA = []
    for nv in range(2, 6):
        allE = Kn(nv)
        seen = set()
        for mask in range(1 << len(allE)):
            edges = [allE[i] for i in range(len(allE)) if mask >> i & 1]
            c = canon(nv, edges)
            if c in seen:
                continue
            seen.add(c)
            t = theta_types(nv, edges)
            if t and t[0] and any(not x.startswith('A') for x in t[2]):
                nonA.append((nv, c, t[2]))
    print('  graphs on <=5 vertices of negative type with a non-A class:', nonA)
    # two graphs, both on 5 vertices, both D4: K5-K3 and K5-e (the latter is l1-embeddable)
    assert len(nonA) == 2 and all(x[0] == 5 and x[2] == ['D4'] for x in nonA)
    assert {canon(5, tests['K5-K3 (=K_{1,1,3})'][1]), canon(5, [e for e in Kn(5) if e != (1, 0)])} == {x[1] for x in nonA}
    print('  -> K5-K3 and K5-e are the only ones (both D4); E6 for both readings of K7-P3')


# ================================================================ #88
def check_88():
    section('#88  1984_03 hyperplane problem vs (+1,-1) anti-Hadamard problem')
    exact = {}
    for n in range(1, 5):
        best = Fr(0)
        verts = [v for v in itertools.product([0, 1], repeat=n) if any(v)]
        for rows in itertools.combinations(verts, n):
            Ai = inverse([list(r) for r in rows])
            if Ai is None:
                continue
            c = [sum(Ai[i]) for i in range(n)]            # c = A^{-1} 1, hyperplane c.x = 1
            best = max(best, sum(x * x for x in c))
        exact[n] = best
    print('  exhaustive 1/delta(n)^2, n=1..4:', [int(exact[n]) for n in range(1, 5)])
    assert [exact[n] for n in range(1, 5)] == [1, 2, 3, 7]
    # (+-1) side: (n+1)x(n+1) +-1 matrices M, max over r,j of 4(|M^-1 e_r|^2 - (M^-1)_{jr}^2)
    for n in range(1, 5):
        best = Fr(0)
        rowsset = list(itertools.product([1, -1], repeat=n))
        for rows in itertools.combinations(rowsset, n + 1):
            M = [[1] + list(r) for r in rows]
            Mi = inverse(M)
            if Mi is None:
                continue
            mu = sum(x * x for row in Mi for x in row)
            val = max(4 * (sum(Mi[i][r] ** 2 for i in range(n + 1)) - Mi[j][r] ** 2)
                      for r in range(n + 1) for j in range(n + 1))
            assert val >= Fr(4 * n, (n + 1) ** 2) * mu        # averaging lower bound
            assert val <= 4 * mu                              # converse direction
            best = max(best, val)
        assert best == exact[n], (n, best, exact[n])
    print('  (+-1) identity 1/delta(n)^2 = 4 max_{M,r,j}(|M^-1 e_r|^2 - (M^-1)_{jr}^2) verified n=1..4 (column j normalised)')
    print('  sandwich 4n mu(M)/(n+1)^2 <= value <= 4 mu(M) holds for every M checked')
    # constants: 5.172 ~ 2.274^2; sqrt-n factor
    assert abs(2.274 ** 2 - 5.172) < 0.002
    print('  => delta(n) <= c sqrt(n) 2.274^-n for n = 17*2^k (n+1 = order of Phi(A_k)); 1.618 -> 2.274 only on that sequence')


# ================================================================ #96
def game_value(D):
    """Exact value of the matrix game max_x min_v (x^T D)_v via simplex (Fractions)."""
    n = len(D)
    A = [[Fr(D[i][j] + 1) for j in range(n)] for i in range(n)]   # positive payoff, value+1
    # Red (column player) LP: max sum q s.t. A q <= 1, q >= 0 ; value(A) = 1/max
    # tableau rows: constraints; columns: q_1..q_n, slack_1..slack_n, rhs
    T = [A[i][:] + [Fr(int(i == k)) for k in range(n)] + [Fr(1)] for i in range(n)]
    obj = [Fr(-1)] * n + [Fr(0)] * n + [Fr(0)]
    basis = [n + i for i in range(n)]
    while True:
        col = next((j for j in range(2 * n) if obj[j] < 0), None)   # Bland
        if col is None:
            break
        best = None
        for i in range(n):
            if T[i][col] > 0:
                ratio = T[i][-1] / T[i][col]
                if best is None or ratio < best[0] or (ratio == best[0] and basis[i] < basis[best[1]]):
                    best = (ratio, i)
        i = best[1]
        pv = T[i][col]
        T[i] = [x / pv for x in T[i]]
        for k in range(n):
            if k != i and T[k][col] != 0:
                f = T[k][col]
                T[k] = [a - f * b for a, b in zip(T[k], T[i])]
        f = obj[col]
        obj = [a - f * b for a, b in zip(obj, T[i])]
        basis[i] = col
    return 1 / obj[-1] - 1


def search_value(D):
    """lambda(G): max cycle mean of normalised work functions (Karp), exact Fraction."""
    n = len(D)
    s0 = tuple(D[0])
    idx = {s0: 0}
    states = [s0]
    edges = []
    i = 0
    while i < len(states):
        s = states[i]
        for q in range(n):
            w = [min(s[u] + D[u][v] for u in range(n)) + D[v][q] for v in range(n)]
            m = min(w)
            t = tuple(x - m for x in w)
            # increment: m - min(s) where min(s)=0 by normalisation
            if t not in idx:
                idx[t] = len(states)
                states.append(t)
            edges.append((i, idx[t], m))
        i += 1
    N = len(states)
    NEG = None
    Dk = [[NEG] * N for _ in range(N + 1)]
    Dk[0][0] = 0
    for k in range(1, N + 1):
        prev, cur = Dk[k - 1], Dk[k]
        for a, b, w in edges:
            if prev[a] is not None:
                v = prev[a] + w
                if cur[b] is None or v > cur[b]:
                    cur[b] = v
    best = None
    for v in range(N):
        if Dk[N][v] is None:
            continue
        worst = None
        for k in range(N):
            if Dk[k][v] is not None:
                val = Fr(Dk[N][v] - Dk[k][v], N - k)
                if worst is None or val < worst:
                    worst = val
        if best is None or worst > best:
            best = worst
    return best


def check_96():
    section('#96  det D / cof D (1977_01), lambda_LP (1987_06), v(G) (1988_02); K_{3,3}')
    Kn = lambda n: [(i, j) for i in range(n) for j in range(i)]

    def dist(n, edges):
        return bfs_dist(n, graph(n, edges))
    # lambda_LP is the game value by definition; check the simplex against closed forms
    K33 = (6, [(i, j) for i in range(3) for j in range(3, 6)])
    D33 = dist(*K33)
    vLP = game_value(D33)
    lam = search_value(D33)
    print('  K_{3,3}: lambda_LP = v =', vLP, ' lambda =', lam)
    assert vLP == Fr(7, 6) and lam == 1
    for nn in (2, 3, 4):
        Kb = (2 * nn, [(i, j) for i in range(nn) for j in range(nn, 2 * nn)])
        assert game_value(dist(*Kb)) == Fr(3 * nn - 2, 2 * nn)
    # det D / cof D vs v(G): equal when D^-1 1 > 0, not in general
    def ratio(D):
        Di = inverse(D)
        if Di is None:
            return None, None
        s = [sum(r) for r in Di]
        if sum(s) == 0:                       # det D != 0 but cof D = 0
            return 'inf', False
        return 1 / sum(s), all(x > 0 for x in s)
    star = (4, [(0, 1), (0, 2), (0, 3)])
    Ds = dist(*star)
    rs, pos = ratio(Ds)
    vs = game_value(Ds)
    print('  star K_{1,3}: det D/cof D =', rs, ' v(G) =', vs, ' D^-1 1 > 0:', pos)
    assert rs == Fr(3, 2) and vs == 1 and not pos
    dC4 = det(dist(4, [(0, 1), (1, 2), (2, 3), (3, 0)]))
    assert dC4 == 0
    print('  C4: det D = 0 (ratio undefined), v = %s' % game_value(dist(4, [(0, 1), (1, 2), (2, 3), (3, 0)])))
    # scan connected graphs
    nmax = 6 if SLOW else 5
    agree = disagree = 0
    small_gap = []
    for nv in range(2, nmax + 1):
        allE = Kn(nv)
        seen = set()
        for mask in range(1 << len(allE)):
            edges = [allE[i] for i in range(len(allE)) if mask >> i & 1]
            D = dist(nv, edges)
            if any(x < 0 for r in D for x in r):
                continue
            c = canon(nv, edges)
            if c in seen:
                continue
            seen.add(c)
            v = game_value(D)
            rt, pos = ratio(D)
            if pos:
                assert rt == v
            if rt is not None and not pos:
                disagree += (rt != v)
            if rt == v:
                agree += 1
            lamG = search_value(D)
            assert lamG <= v
            if lamG < v:
                small_gap.append((nv, len(edges), lamG, v))
    print('  connected graphs n<=%d: det/cof = v(G) whenever D^-1 1 > 0; det/cof != v in %d other graphs' % (nmax, disagree))
    print('  graphs with lambda < lambda_LP, n<=%d:' % nmax, small_gap)
    if nmax == 5:
        assert small_gap == []
    else:
        assert len(small_gap) == 3 and min(e for _, e, _, _ in small_gap) == 9
        assert any(e == 9 and l == 1 and v == Fr(7, 6) for _, e, l, v in small_gap)
    # the three 6-vertex exceptions explicitly: K33, K33 + one edge inside a side,
    # K33 + one edge inside EACH side (two disjoint edges; NOT two adjacent edges, which give 1 = 1)
    D = dist(6, K33[1] + [(0, 1), (1, 2)])
    assert game_value(D) == 1 == search_value(D)
    for extra, expect in (([(0, 1)], Fr(11, 10)), ([(0, 1), (3, 4)], Fr(15, 14))):
        n, e = K33
        D = dist(n, e + extra)
        assert game_value(D) == expect and search_value(D) == 1


# ================================================================ #98
def check_98():
    section('#98  1987_07 comparable/compatible arrays = 1985_03 addressings of weighted tournaments')
    def m(x, y):
        return sum(1 for a, b in zip(x, y) if a == '0' and b == '1')

    def comparable(x, y):
        return any({a, b} == {'0', '1'} for a, b in zip(x, y))

    def compatible(x, y):
        L = len(x)
        return not any(x[r] == '1' and y[s] == '1' and x[s] == '0' and y[r] == '0'
                       for r in range(L) for s in range(L) if r != s)
    for L in range(1, 5):
        W = [''.join(w) for w in itertools.product('01*', repeat=L)]
        for x in W:
            for y in W:
                assert comparable(x, y) == (m(x, y) + m(y, x) > 0)
                assert compatible(x, y) == (m(x, y) * m(y, x) == 0)
    print('  comparable <=> m_xy + m_yx > 0 ; compatible <=> m_xy m_yx = 0   (all word pairs, l <= 4)')
    # maximum arrays t(l) and the rank of M
    tl = {}
    for L in range(1, 6 if SLOW else 5):
        W = [''.join(w) for w in itertools.product('01*', repeat=L)]
        ok = {x: {y for y in W if y != x and comparable(x, y) and compatible(x, y)} for x in W}
        best = []

        def bk(R, P, X):
            nonlocal best
            if not P and not X:
                if len(R) > len(best):
                    best = R
                return
            if len(R) + len(P) <= len(best):
                return
            u = max(P | X, key=lambda w: len(ok[w] & P))
            for v in list(P - ok[u]):
                bk(R + [v], P & ok[v], X & ok[v])
                P = P - {v}
                X = X | {v}
        bk([], set(W), set())
        M = [[m(x, y) for y in best] for x in best]
        rk = rank(M)
        assert rk <= L
        tl[L] = (len(best), rk)
    print('  t(l), rank M of a maximum array:', tl)
    assert [tl[L][0] for L in sorted(tl)] == [2, 3, 5, 6, 8][:len(tl)]


if __name__ == '__main__':
    check_79()
    viol = check_80()
    check_81()
    check_86()
    check_87()
    check_88()
    check_96()
    check_98()
    print('\nV-02: all checks passed' + (' (slow mode)' if SLOW else ''))
