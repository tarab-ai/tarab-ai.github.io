#!/usr/bin/env python3
"""Reader computations for batch 15 (1981: 1981_05 ... 1981_13, 1981_15).

Run:  python3 batch-15-checks.py            (about 12 seconds)
      python3 batch-15-checks.py slow       (wider ranges, about 4 minutes)
      python3 batch-15-checks.py 1981_07    (only the checks whose name contains the argument)

Plain Python 3, standard library only.  Every block prints what it checked;
an AssertionError means a statement recorded in the notes is wrong.
The notes cite the blocks as `check_81_05`, `check_81_06`, ...
"""
import sys
import itertools
import random
from fractions import Fraction
from math import comb, gcd, factorial, log, sqrt, exp, floor, ceil
from functools import lru_cache
from itertools import combinations, permutations, product

SLOW = 'slow' in sys.argv[1:]
ONLY = [a for a in sys.argv[1:] if a != 'slow']
random.seed(1981)


def section(name):
    print('\n' + '=' * 78)
    print(name)
    print('=' * 78)


# ---------------------------------------------------------------------------
# generic helpers: graphs on n labelled points as bit masks over the pairs
# ---------------------------------------------------------------------------

class Graphs:
    """All graphs on n labelled points, as masks over the C(n,2) pairs.
    canon[mask] = least mask in the orbit under S_n; reps = the canonical masks."""
    cache = {}

    def __new__(cls, n):
        if n in cls.cache:
            return cls.cache[n]
        self = object.__new__(cls)
        cls.cache[n] = self
        self.n = n
        self.pairs = list(combinations(range(n), 2))
        self.E = len(self.pairs)
        idx = {p: i for i, p in enumerate(self.pairs)}
        self.idx = idx
        # edge permutations induced by vertex permutations
        eperms = []
        for p in permutations(range(n)):
            eperms.append([idx[tuple(sorted((p[a], p[b])))] for a, b in self.pairs])
        self.eperms = eperms
        canon = [-1] * (1 << self.E)
        reps = []
        for mask in range(1 << self.E):
            if canon[mask] >= 0:
                continue
            bits = [i for i in range(self.E) if mask >> i & 1]
            orbit = set()
            for ep in eperms:
                m = 0
                for i in bits:
                    m |= 1 << ep[i]
                orbit.add(m)
            for m in orbit:
                canon[m] = mask
            reps.append(mask)
        self.canon = canon
        self.reps = reps
        self.full = (1 << self.E) - 1
        return self

    def edges(self, mask):
        return [self.pairs[i] for i in range(self.E) if mask >> i & 1]


def bandwidth(n, edges):
    """Exact bandwidth by depth-first search over layouts (positions 0..n-1)."""
    if not edges:
        return 0
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    for k in range(1, n):
        pos = [-1] * n

        def place(i):
            if i == n:
                return True
            for v in range(n):
                if pos[v] >= 0:
                    continue
                ok = True
                for w in adj[v]:
                    if pos[w] >= 0 and i - pos[w] > k:
                        ok = False
                        break
                if not ok:
                    continue
                # every placed vertex with an unplaced neighbour must still be within reach
                pos[v] = i
                good = True
                for u in range(n):
                    if pos[u] >= 0 and i + 1 - pos[u] > k:
                        for w in adj[u]:
                            if pos[w] < 0:
                                good = False
                                break
                        if not good:
                            break
                if good and place(i + 1):
                    pos[v] = -1
                    return True
                pos[v] = -1
            return False

        if place(0):
            return k
    return n - 1


# ---------------------------------------------------------------------------
# 1981_05  Chinn, Chung, Erdos & Graham, On the bandwidths of a graph and its complement
# ---------------------------------------------------------------------------

def check_81_05():
    section('1981_05  b(G) + b(complement of G)')
    # (a) the complements of powers of a path
    top = 11 if SLOW else 9
    print('b(complement of P_n^r) for 0 <= r <= n-1  (the Corollary says n-r-2 "for r > 0"):')
    for n in range(2, top + 1):
        row = []
        for r in range(0, n):
            edges = [(i, j) for i in range(n) for j in range(i + 1, n) if j - i > r]
            row.append(bandwidth(n, edges))
        print('   n = %2d: %s' % (n, row))
        for r in range(1, n - 2):
            assert row[r] == n - r - 2, (n, r)
        if n >= 3:
            assert row[n - 2] == 1 and row[n - 1] == 0 and row[0] == n - 1
        # Theorem 1 through the Fact: min over G of b(G)+b(G-bar) = min_r ( r + b(complement of P_n^r) )
        m = min(r + row[r] for r in range(n))
        assert m == (n - 2 if n >= 4 else n - 1), (n, m)
    print('   => equal to n-r-2 exactly for 1 <= r <= n-3; r = n-2 gives 1 (one edge), r = n-1 gives 0.')
    print('   => min_G [b(G)+b(G-bar)] = min_r [r + b(complement of P_n^r)] = n-2 for 4 <= n <= %d (Theorem 1 is sharp);' % top)
    print('      for n = 3 the minimum is 2, not n-2 = 1: the abstract\'s "for all n >= 3" should read n >= 4.')
    # (b) all graphs on n <= 6 (7 in slow mode) points
    for n in range(2, (7 if SLOW else 6) + 1):
        g = Graphs(n)
        bw = {}
        for mask in g.reps:
            bw[mask] = bandwidth(n, g.edges(mask))
        lo, hi, arg = 10 ** 9, -1, None
        for mask in g.reps:
            s = bw[mask] + bw[g.canon[g.full ^ mask]]
            lo = min(lo, s)
            if s > hi:
                hi, arg = s, mask
            e = bin(mask).count('1')
            b = bw[mask]
            # a graph of bandwidth b has at most b(2n-b-1)/2 <= b(n-1) edges
            assert 2 * e <= b * (2 * n - b - 1)
        deg = sorted((sum(1 for p in g.edges(arg) if v in p) for v in range(n)), reverse=True)
        print('   n = %d: %4d graphs; min of b(G)+b(G-bar) = %d (n-2 = %d); max = %d (2n-2 = %d), e.g. degree sequence %s'
              % (n, len(g.reps), lo, n - 2, hi, 2 * n - 2, deg))
        assert lo == (n - 2 if n >= 4 else n - 1)
    # (c) the closing remark: sum of bandwidths over a decomposition of K_n is at least n/2, and exactly ceil(n/2)
    for n in range(2, 13):
        m = n if n % 2 == 0 else n + 1
        # zigzag hamiltonian paths of K_m (m even): path i visits i, i+1, i-1, i+2, i-2, ...
        used = set()
        forests = []
        for i in range(m // 2):
            seq = [i]
            for t in range(1, m // 2 + 1):
                seq.append((i + t) % m)
                if len(seq) < m:
                    seq.append((i - t) % m)
            seq = seq[:m]
            assert sorted(seq) == list(range(m))
            E = [tuple(sorted((seq[j], seq[j + 1]))) for j in range(m - 1)]
            E = [e for e in E if e[1] < n]          # delete the extra vertex when n is odd
            assert not (set(E) & used)
            used |= set(E)
            forests.append(E)
            deg = [0] * n
            for a, b in E:
                deg[a] += 1
                deg[b] += 1
            assert max(deg) <= 2 and len(E) <= n - 1     # a linear forest: bandwidth 1
        assert len(used) == comb(n, 2) and len(forests) == (n + 1) // 2
    print('   K_n splits into ceil(n/2) linear forests (bandwidth 1 each) for 2 <= n <= 12; with e(G) <= b(G)(n-1)')
    print('   this gives  min sum b(G_i) = ceil(n/2)  exactly (the paper: ">= n/2 + o(n)", "can be achieved").')
    # (d) the two elementary facts behind Theorems 2 and 3, on all graphs with 6 points
    n = 6
    g = Graphs(n)
    for mask in g.reps:
        E = g.edges(mask)
        b = bandwidth(n, E)
        Eset = set(E)
        z = max(len(S) for r in range(n + 1) for S in combinations(range(n), r)
                if all((a, c) not in Eset for a, c in combinations(S, 2)))
        assert b <= n - (z + 1) // 2 if z < n else b == 0
        # largest y with two disjoint y-sets having no edge between them
        y = 0
        for r in range(1, n // 2 + 1):
            for A in combinations(range(n), r):
                rest = [v for v in range(n) if v not in A]
                for B in combinations(rest, r):
                    if all(tuple(sorted((a, c))) not in Eset for a in A for c in B):
                        y = r
                        break
                if y == r:
                    break
        assert b >= n - 2 * (y + 1) + 1
    print('   all 156 graphs on 6 points: b <= n - ceil(z/2) (z = independence number) and b >= n - 2y - 1')
    print('   (y = largest size of two disjoint sets with no edge between them): the two facts used for random graphs.')



# ---------------------------------------------------------------------------
# 1981_06  Chung & Graham, Recent results in graph decompositions (survey)
# ---------------------------------------------------------------------------

def inertia(M):
    """(n_plus, n_minus) of a symmetric integer matrix, by exact congruence diagonalisation."""
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    plus = minus = 0
    alive = list(range(n))
    while alive:
        piv = next((i for i in alive if A[i][i] != 0), None)
        if piv is None:
            pr = next(((i, j) for i in alive for j in alive if i < j and A[i][j] != 0), None)
            if pr is None:
                break
            i, j = pr           # make the diagonal entry nonzero: row_i += row_j, col_i += col_j
            for k in range(n):
                A[i][k] += A[j][k]
            for k in range(n):
                A[k][i] += A[k][j]
            piv = i
        d = A[piv][piv]
        if d > 0:
            plus += 1
        else:
            minus += 1
        for i in alive:
            if i != piv and A[i][piv] != 0:
                f = A[i][piv] / d
                for k in range(n):
                    A[i][k] -= f * A[piv][k]
                for k in range(n):
                    A[k][i] -= f * A[k][piv]
        alive.remove(piv)
    return plus, minus


def biclique_partition_number(n, edges):
    """Least number of edge-disjoint complete bipartite subgraphs covering all edges (exact, by DP over edge sets)."""
    idx = {e: i for i, e in enumerate(edges)}
    E = len(edges)
    if E == 0:
        return 0
    bic = set()
    adj = set(edges)
    for r in range(1, n):
        for A in combinations(range(n), r):
            rest = [v for v in range(n) if v not in A and v > -1]
            common = [v for v in rest if all(tuple(sorted((a, v))) in adj for a in A)]
            for s in range(1, len(common) + 1):
                for B in combinations(common, s):
                    m = 0
                    for a in A:
                        for b in B:
                            m |= 1 << idx[tuple(sorted((a, b)))]
                    bic.add(m)
    bic = sorted(bic)
    full = (1 << E) - 1
    INF = 99
    best = [INF] * (1 << E)
    best[0] = 0
    for mask in range(1, 1 << E):
        low = mask & -mask
        b = INF
        for m in bic:
            if m & low and m & mask == m:
                v = best[mask ^ m] + 1
                if v < b:
                    b = v
        best[mask] = b
    return best[full]


def check_81_06():
    section('1981_06  the eigenvalue bound for decompositions into complete bipartite graphs; alpha(n)')
    worst = None
    cnt = 0
    strict = 0
    for n in range(2, 7):
        g = Graphs(n)
        for mask in g.reps:
            E = g.edges(mask)
            if not E or (n == 6 and len(E) > (15 if SLOW else 10)):
                continue
            A = [[0] * n for _ in range(n)]
            for a, b in E:
                A[a][b] = A[b][a] = 1
            npl, nmi = inertia(A)
            t = biclique_partition_number(n, E)
            cnt += 1
            assert t >= max(npl, nmi), (n, E)
            if t > max(npl, nmi):
                strict += 1
                if worst is None:
                    worst = (n, E, t, npl, nmi)
    print('   all %d graphs with an edge on 2..5 points and on 6 points with at most %d edges:' % (cnt, 15 if SLOW else 10))
    print('   t(G) >= max(n+, n-)  (Graham-Pollak / Hoffman / Witsenhausen); strict in %d cases%s'
          % (strict, '' if worst is None else ', first: n = %d, edges %s: t = %d, (n+, n-) = (%d, %d)' % worst))
    n = 8
    E = [tuple(sorted((i, (i + 1) % n))) for i in range(n)]
    A = [[0] * n for _ in range(n)]
    for a, b in E:
        A[a][b] = A[b][a] = 1
    t = biclique_partition_number(n, sorted(E))
    print('   C_8: t = %d, (n+, n-) = %s  -- a strict case, so the survey\'s printed "t <= max{n+(G), n-(G)}" (p.111) must be ">=".'
          % (t, inertia(A)))
    assert t == 4 and inertia(A) == (3, 3)
    for n in range(2, 7):
        E = list(combinations(range(n), 2))
        A = [[int(i != j) for j in range(n)] for i in range(n)]
        assert inertia(A) == (1, n - 1)
        if n <= 5:
            assert biclique_partition_number(n, E) == n - 1
    print('   K_n: (n+, n-) = (1, n-1) for n <= 6 and t(K_n) = n-1 for n <= 5.')
    # alpha(n): cost = total number of VERTICES of the bicliques; exact values for tiny n
    def alpha_of_graph(n, edges):
        idx = {e: i for i, e in enumerate(edges)}
        E = len(edges)
        adj = set(edges)
        bic = {}
        for r in range(1, n):
            for A in combinations(range(n), r):
                common = [v for v in range(n) if v not in A and all(tuple(sorted((a, v))) in adj for a in A)]
                for s in range(1, len(common) + 1):
                    for B in combinations(common, s):
                        m = 0
                        for a in A:
                            for b in B:
                                m |= 1 << idx[tuple(sorted((a, b)))]
                        bic[m] = min(bic.get(m, 99), r + s)
        items = sorted(bic.items())
        best = [10 ** 9] * (1 << E)
        best[0] = 0
        for mask in range(1, 1 << E):
            low = mask & -mask
            b = 10 ** 9
            for m, c in items:
                if m & low and m & mask == m:
                    v = best[mask ^ m] + c
                    if v < b:
                        b = v
            best[mask] = b
        return best[(1 << E) - 1]
    vals = []
    for n in range(2, 6):
        g = Graphs(n)
        vals.append(max(alpha_of_graph(n, g.edges(m)) for m in g.reps if m))
    print('   alpha(n) = max_G min sum of |V(biclique)| over biclique decompositions: %s for n = 2..5' % vals)
    print('   (with the misprinted cost "sum r_i s_i" every decomposition would cost e(G), so the cost must be sum (r_i + s_i)).')
    # the constants of the Chung-Erdos-Spencer theorem
    print('   lower-bound density 1/e maximises rho*log(1/rho): %.4f at rho = %.4f; integral_0^1 log(1/x) dx = 1.'
          % (max(r / 1000 * log(1000 / r) for r in range(1, 1000)), max(range(1, 1000), key=lambda r: r / 1000 * log(1000 / r)) / 1000))


# ---------------------------------------------------------------------------
# 1981_07  Chung, Graham & Hwang, Efficient realization techniques for network flow patterns
# ---------------------------------------------------------------------------

def flow_vector(p, route):
    x = [0.0] * len(p)
    blocked = 1.0
    for k in route:
        x[k] = blocked * (1 - p[k])
        blocked *= p[k]
    return x


def ham_circuit_exists(sig, dl, tol=1e-12):
    n = len(sig)
    for perm in permutations(range(1, n)):
        c = (0,) + perm
        if all(sig[c[(k + 1) % n]] >= dl[c[k]] - tol for k in range(n)):
            return c
    return None


def criterion4(sig, dl, tol=1e-12):
    n = len(sig)
    order = sorted(range(n), key=lambda i: -sig[i])
    for k in range(2, n + 1):
        s = sig[order[k - 1]]
        if sum(1 for i in range(n) if s >= dl[i] - tol) < n - k + 2:
            return False
    return True


def intervals_connected(sig, dl, tol=1e-12):
    iv = sorted(zip(dl, sig))
    reach = iv[0][1]
    for lo, hi in iv[1:]:
        if lo > reach + tol:
            return False
        reach = max(reach, hi)
    return True


def poly_area(P):
    return abs(sum(P[i][0] * P[(i + 1) % len(P)][1] - P[(i + 1) % len(P)][0] * P[i][1] for i in range(len(P)))) / 2


def clip(subject, tri):
    """Sutherland-Hodgman: intersection of a convex polygon with a convex polygon (both counter-clockwise)."""
    out = subject
    for i in range(len(tri)):
        a, b = tri[i], tri[(i + 1) % len(tri)]
        inp, out = out, []
        if not inp:
            break
        def side(q):
            return (b[0] - a[0]) * (q[1] - a[1]) - (b[1] - a[1]) * (q[0] - a[0])
        for j in range(len(inp)):
            cur, nxt = inp[j], inp[(j + 1) % len(inp)]
            sc, sn = side(cur), side(nxt)
            if sc >= 0:
                out.append(cur)
            if (sc > 0 and sn < 0) or (sc < 0 and sn > 0):
                t = sc / (sc - sn)
                out.append((cur[0] + t * (nxt[0] - cur[0]), cur[1] + t * (nxt[1] - cur[1])))
    return out


def ccw(P):
    a = sum(P[i][0] * P[(i + 1) % len(P)][1] - P[(i + 1) % len(P)][0] * P[i][1] for i in range(len(P)))
    return P if a > 0 else P[::-1]


def cyclic_fraction_n3(p):
    """Exact (floating) fraction of the hexagon of realizable flows covered by the two cyclic triangles."""
    F = {pi: flow_vector(p, pi)[:2] for pi in permutations(range(3))}
    t1 = ccw([tuple(F[(0, 1, 2)]), tuple(F[(1, 2, 0)]), tuple(F[(2, 0, 1)])])
    t2 = ccw([tuple(F[(0, 2, 1)]), tuple(F[(2, 1, 0)]), tuple(F[(1, 0, 2)])])
    pts = [tuple(v) for v in F.values()]
    cx = sum(q[0] for q in pts) / 6
    cy = sum(q[1] for q in pts) / 6
    from math import atan2
    hexa = sorted(pts, key=lambda q: atan2(q[1] - cy, q[0] - cx))
    inter = clip(t1, t2)
    union = poly_area(t1) + poly_area(t2) - (poly_area(inter) if len(inter) >= 3 else 0.0)
    return union / poly_area(hexa)


def check_81_07():
    section('1981_07  flow vectors, cyclic routes, the Hamiltonian-circuit criterion, the volume question')
    rnd = random.Random(7)
    # (a) the closed form for the coefficients of a cyclic family of routes
    for _ in range(300):
        n = rnd.randint(2, 6)
        p = [rnd.uniform(0.05, 0.95) for _ in range(n)]
        c = list(range(n))
        rnd.shuffle(c)
        al = [rnd.random() for _ in range(n)]
        s = sum(al)
        al = [a / s for a in al]
        x = [0.0] * n
        for j in range(n):
            F = flow_vector(p, [c[(j + t) % n] for t in range(n)])
            for k in range(n):
                x[k] += al[j] * F[k]
        P = 1.0
        for v in p:
            P *= v
        sig = [x[k] / (1 - p[k]) for k in range(n)]
        dl = [p[k] * sig[k] for k in range(n)]
        for j in range(n):
            # the route starting at c[j] gets (sigma_{c[j]} - delta_{c[j-1]}) / (1 - p_1...p_n)
            assert abs(al[j] - (sig[c[j]] - dl[c[j - 1]]) / (1 - P)) < 1e-9
        assert abs(sum(x) - (1 - P)) < 1e-12
    print('   coefficients of a cyclic family: alpha(route starting at c_j) = (sigma_{c_j} - delta_{c_{j-1}})/(1 - p_1...p_n)  [300 random cases]')
    # (b) criterion (4) <=> a Hamiltonian circuit exists <=> the intervals [delta_k, sigma_k] have connected union
    agree = 0
    for _ in range(4000):
        n = rnd.randint(2, 7)
        p = [rnd.choice([rnd.uniform(0.02, 0.98), rnd.uniform(0.6, 0.99)]) for _ in range(n)]
        sig = [rnd.uniform(0.1, 1.0) for _ in range(n)]
        dl = [p[k] * sig[k] for k in range(n)]
        h = ham_circuit_exists(sig, dl) is not None
        assert h == criterion4(sig, dl) == intervals_connected(sig, dl), (p, sig)
        agree += h
    print('   Hamiltonian circuit <=> condition (4) <=> union of the intervals [p_k sigma_k, sigma_k] is an interval')
    print('   [4000 random instances, 2 <= n <= 7; %d of them realizable]' % agree)
    # (c) the tables of the paper
    def cyc(p, x):
        sig = [x[k] / (1 - p[k]) for k in range(len(p))]
        dl = [p[k] * sig[k] for k in range(len(p))]
        return sig, dl, ham_circuit_exists(sig, dl, 1e-9)
    p2 = [0.7, 0.7, 0.6, 0.5, 0.3]
    P = 1.0
    for v in p2:
        P *= v
    print('   Example 2: with p = (0.7,0.7,0.6,0.5,0.3) the blocking is %.4f, so the flows sum to %.4f (text: 0.956);' % (P, 1 - P))
    print('              with the printed p_4 = 0.6 it would be %.5f.' % (1 - 0.7 * 0.7 * 0.6 * 0.6 * 0.3))
    assert abs((1 - P) - 0.9559) < 1e-9
    # (d) the polytope: F(pi) satisfy x(S) <= 1 - prod_{S} p, with equality on initial segments (greedy vertices)
    for _ in range(200):
        n = rnd.randint(2, 6)
        p = [rnd.uniform(0.05, 0.95) for _ in range(n)]
        def f(S):
            r = 1.0
            for i in S:
                r *= p[i]
            return 1 - r
        # submodularity
        for _ in range(20):
            A = {i for i in range(n) if rnd.random() < 0.5}
            B = {i for i in range(n) if rnd.random() < 0.5}
            assert f(A) + f(B) >= f(A | B) + f(A & B) - 1e-12
        pi = list(range(n))
        rnd.shuffle(pi)
        F = flow_vector(p, pi)
        for r in range(1, n + 1):
            for S in combinations(range(n), r):
                assert sum(F[i] for i in S) <= f(S) + 1e-12
            assert abs(sum(F[i] for i in pi[:r]) - f(pi[:r])) < 1e-12
    print('   f(S) = 1 - prod_{i in S} p_i is submodular; F(pi) is the greedy vertex of its base polytope')
    print('   (x(S) <= f(S), equality on the initial segments of pi)  [200 random cases]')
    # (e) n = 3: the fraction of the hexagon covered by the two cyclic triangles
    lo, arg, hi = 9, None, 0
    grid = [0.02, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 0.98, 0.999]
    for p in product(grid, repeat=3):
        fr = cyclic_fraction_n3(p)
        if fr < lo:
            lo, arg = fr, p
        hi = max(hi, fr)
    print('   n = 3: fraction of the hexagon covered by cyclic routes over a grid of (p1,p2,p3): min %.6f at %s, max %.6f' % (lo, arg, hi))
    print('          equal p: ' + ', '.join('p=%.3f: %.5f' % (q, cyclic_fraction_n3((q, q, q))) for q in (0.001, 0.1, 0.5, 0.9, 0.999)))
    for q in (0.05, 0.3, 0.6, 0.9, 0.99):
        assert abs(cyclic_fraction_n3((q, q, q)) - 2 * (1 + q + q * q) / ((1 + 2 * q) * (2 + q))) < 1e-9
    print('          equal p: the fraction is exactly 2(1+p+p^2)/((1+2p)(2+p)), decreasing from 1 (p=0) to 2/3 (p=1).')
    assert lo > 2 / 3 - 1e-9
    assert abs(cyclic_fraction_n3((0.9999, 0.9999, 0.9999)) - 2 / 3) < 1e-3
    # (f) all p_i = p -> 1: the polytope tends to the permutohedron, the cyclic region to {sorted gaps <= 1}
    print('   limit p_i -> 1 (permutohedron on 0..n-1; cyclic region = all sorted gaps <= 1): Monte Carlo against (n-1)!/n^(n-2)')
    N = 400000 if SLOW else 120000
    for n in range(3, 8 if SLOW else 7):
        tot = n * (n - 1) / 2
        acc = hit = 0
        for _ in range(N):
            y = [rnd.uniform(0, n - 1) for _ in range(n - 1)]
            last = tot - sum(y)
            if last < 0 or last > n - 1:
                continue
            y.append(last)
            y.sort()
            s = 0.0
            ok = True
            for k in range(n - 1):
                s += y[k]
                if s < k * (k + 1) / 2:
                    ok = False
                    break
            if not ok:
                continue
            acc += 1
            if all(y[k + 1] - y[k] <= 1 for k in range(n - 1)):
                hit += 1
            else:
                continue
        exact = factorial(n - 1) / n ** (n - 2)
        est = hit / acc
        se = sqrt(est * (1 - est) / acc)
        print('      n = %d: estimate %.4f +- %.4f; (n-1)!/n^(n-2) = %.4f; acceptance %.3f (n^(n-2)/(n-1)^(n-1) = %.3f)'
              % (n, est, se, exact, acc / N, n ** (n - 2) / (n - 1) ** (n - 1)))
        assert abs(est - exact) < 5 * se + 1e-3
        assert abs(acc / N - n ** (n - 2) / (n - 1) ** (n - 1)) < 0.01
    # gaps <= 1 and the right sum imply membership in the permutohedron
    for _ in range(20000):
        n = rnd.randint(2, 8)
        g = [rnd.random() for _ in range(n - 1)]
        y = [0.0]
        for v in g:
            y.append(y[-1] + v)
        sh = (n * (n - 1) / 2 - sum(y)) / n
        y = [v + sh for v in y]
        s = 0.0
        for k in range(n - 1):
            s += y[k]
            assert s >= k * (k + 1) / 2 - 1e-9
    print('      (sorted gaps <= 1 with the right sum always lies in the permutohedron: 20000 random checks)')
    # (g) finite p: direct Monte Carlo in the true polytope
    print('   finite equal p, Monte Carlo in the true polytope (fraction of volume reached by cyclic routes):')
    M = 60000 if SLOW else 25000
    for n in (4, 5):
        row = []
        for q in (0.3, 0.6, 0.9, 0.97):
            p = [q] * n
            fS = {}
            for r in range(1, n):
                for S in combinations(range(n), r):
                    fS[S] = 1 - q ** r
            total = 1 - q ** n
            lo_x = total - (1 - q ** (n - 1))        # x_k >= f(N) - f(N \ k)
            hi_x = 1 - q
            acc = hit = 0
            while acc < M // 10 and hit + acc < 10 ** 7:
                x = [rnd.uniform(lo_x, hi_x) for _ in range(n - 1)]
                last = total - sum(x)
                if last < lo_x or last > hi_x:
                    continue
                x.append(last)
                xs = sorted(x, reverse=True)
                s = 0.0
                ok = True
                for r in range(1, n):
                    s += xs[r - 1]
                    if s > 1 - q ** r + 1e-15:
                        ok = False
                        break
                if not ok:
                    continue
                acc += 1
                sig = [v / (1 - q) for v in x]
                if intervals_connected(sig, [q * v for v in sig]):
                    hit += 1
            row.append('p=%.2f: %.3f' % (q, hit / acc))
        print('      n = %d: %s   (limit p -> 1: %.3f)' % (n, ', '.join(row), factorial(n - 1) / n ** (n - 2)))
    print('   => the fraction tends to (n-1)!/n^(n-2) -> 0 as p -> 1: cyclic routes do NOT span a positive')
    print('      fraction of the volume independent of n (the question on p.1786).')



# ---------------------------------------------------------------------------
# 1981_08  Chung & Graham, On Steiner trees for bounded point sets
# ---------------------------------------------------------------------------

def rectilinear_steiner_length(points):
    """Exact minimum rectilinear Steiner tree length (Hanan grid + Dreyfus-Wagner), small point sets."""
    xs = sorted({q[0] for q in points})
    ys = sorted({q[1] for q in points})
    nodes = [(x, y) for x in xs for y in ys]
    idx = {q: i for i, q in enumerate(nodes)}
    V = len(nodes)
    d = [[abs(a[0] - b[0]) + abs(a[1] - b[1]) for b in nodes] for a in nodes]   # grid metric = L1 on the Hanan grid
    T = [idx[q] for q in points]
    k = len(T)
    INF = Fraction(10 ** 9)
    dp = [[INF] * V for _ in range(1 << k)]
    for i, t in enumerate(T):
        for v in range(V):
            dp[1 << i][v] = d[t][v]
    for S in range(1, 1 << k):
        if S & (S - 1) == 0:
            continue
        row = dp[S]
        sub = (S - 1) & S
        while sub:
            if sub < S ^ sub:
                a, b = dp[sub], dp[S ^ sub]
                for v in range(V):
                    c = a[v] + b[v]
                    if c < row[v]:
                        row[v] = c
            sub = (sub - 1) & S
        best = list(row)
        for v in range(V):
            m = min(row[u] + d[u][v] for u in range(V))
            best[v] = m
        dp[S] = best
    return min(dp[(1 << k) - 1])


def check_81_08():
    section('1981_08  Steiner trees for n points in the unit square')
    print('   hexagonal-lattice constant (3/4)^(1/4) = %.5f; Few: n^(1/2) + 7/4' % 0.75 ** 0.25)
    # the savings per point in the 0.99995 argument: beta = alpha/100
    al = 1.0
    be = al / 100
    s1 = al / 2 + be / 4 - sqrt((7 * be / 8) ** 2 + (sqrt(3) * be / 8 + al / 2) ** 2)
    print('   s_1 = a/2 + b/4 - sqrt((7b/8)^2 + (sqrt3 b/8 + a/2)^2) with b = a/100: s_1 = %.8f a, s_1/2 = %.8f a (paper: 0.0001294 a)' % (s1, s1 / 2))
    assert abs(s1 / 2 - 0.0001294) < 5e-8
    c = 2 * sqrt(1 - 0.0001294)
    print('   min_m [m + (n/m)(1 - 0.0001294)] = %.6f n^(1/2) < 1.9999 n^(1/2): one of the two trees is shorter than %.6f n^(1/2)' % (c, c / 2))
    assert c < 1.9999
    # the optimum of beta/alpha for this construction
    best = max(((lambda r: (0.5 + r / 4 - sqrt((7 * r / 8) ** 2 + (sqrt(3) * r / 8 + 0.5) ** 2)) / 2)(r / 100000), r / 100000) for r in range(1, 20000))
    print('   (the choice b = a/100 is nearly optimal for this estimate: max of s_1/2a over b/a is %.7f at b/a = %.4f)' % best)
    # rectilinear case: the bound (17) for the unit square and Table I
    printed_bound = {2: Fraction(5, 2), 3: Fraction(11, 4), 4: Fraction(3), 5: Fraction(13, 4), 6: Fraction(7, 2),
                     7: Fraction(11, 3), 8: Fraction(23, 6), 9: Fraction(4), 10: Fraction(17, 4)}
    printed_star = {2: Fraction(2), 3: Fraction(2), 4: Fraction(3), 5: Fraction(4), 6: Fraction(10, 3),
                    7: Fraction(7, 2), 8: Fraction(11, 3), 9: Fraction(4), 10: Fraction(4)}
    print('   n: min_t (2 + t + n/t)/2 [printed]   bound (19)   printed s*(n)')
    for n in range(2, 11):
        b17 = min(Fraction(2 * t + t * t + n, 2 * t) for t in range(1, 2 * n))
        r = max(r for r in range(1, n + 1) if r * r - r < n)      # n = r^2 + m with -r < m <= r
        m = n - r * r
        b19 = r + 1 + Fraction(m, 2 * r)
        flag = ''
        if b17 != printed_bound[n]:
            flag += '  <-- printed bound differs'
        if printed_star[n] > min(b17, b19):
            flag += '  <-- printed s* exceeds the upper bound'
        print('   %2d: %-6s [%-5s]   %-6s   %-5s%s' % (n, b17, printed_bound[n], b19, printed_star[n], flag))
        assert b19 <= sqrt(n) + 1 + Fraction(1, 2 * r) and -r < m <= r
    # exact rectilinear Steiner trees of the natural extremal configurations
    F = Fraction
    conf = {2: [(0, 0), (1, 1)], 3: [(0, 0), (1, 0), (0, 1)], 4: [(0, 0), (1, 0), (0, 1), (1, 1)],
            5: [(0, 0), (1, 0), (0, 1), (1, 1), (F(1, 2), F(1, 2))],
            9: [(F(i, 2), F(j, 2)) for i in range(3) for j in range(3)]}
    for n, pts in sorted(conf.items()):
        L = rectilinear_steiner_length([(F(a), F(b)) for a, b in pts])
        print('   n = %d: lattice-like configuration has rectilinear Steiner length %s (printed s*(%d) = %s)' % (n, L, n, printed_star[n]))
        assert L == (3 if n == 5 else printed_star[n])
    # a crude random search for n = 5 and n = 6 (lower bounds only)
    rnd = random.Random(8)
    for n, tries in ((5, 300), (6, 150)):
        best = 0
        for _ in range(tries):
            pts = [(F(rnd.randint(0, 6), 6), F(rnd.randint(0, 6), 6)) for _ in range(n)]
            if len(set(pts)) < n:
                continue
            best = max(best, rectilinear_steiner_length(pts))
        print('   n = %d: largest length found among %d random sets on the 1/6-grid: %s' % (n, tries, best))
        assert best <= min(Fraction(2 * t + t * t + n, 2 * t) for t in range(1, 2 * n))
    six = [(F(0), F(0)), (F(1), F(0)), (F(0), F(1)), (F(1), F(1)), (F(1, 3), F(2, 3)), (F(2, 3), F(1, 3))]
    print('   n = 6: corners + (1/3,2/3) + (2/3,1/3) has length %s (printed s*(6) = 10/3)' % rectilinear_steiner_length(six))
    assert rectilinear_steiner_length(six) == Fraction(10, 3)
    print('   => Table I: s*(5) = 4 is a misprint for 3 (the bound is 13/4); the bound for n = 10 is 25/6, not 17/4.')


# ---------------------------------------------------------------------------
# 1981_09  Chung, Diaconis, Graham & Mallows, Permanents of complements of direct sums of identity matrices
# ---------------------------------------------------------------------------

@lru_cache(maxsize=None)
def N_ab(a, b):
    """N(a;b) = permanent of the n x n 0-1 matrix with a_i rows of type i, b_i columns that are 0 on type i,
    and n - |b| columns of ones.  DP over the columns; rows of one type are interchangeable."""
    n = sum(a)
    if sum(b) > n:
        return 0
    cols = []
    for i, bi in enumerate(b):
        cols += [i] * bi
    cols += [-1] * (n - sum(b))

    @lru_cache(maxsize=None)
    def rec(j, rem):
        if j == n:
            return 1
        t = 0
        for i, r in enumerate(rem):
            if r and i != cols[j]:
                t += r * rec(j + 1, rem[:i] + (r - 1,) + rem[i + 1:])
        return t
    return rec(0, tuple(a))


def kaplansky(a, b):
    n = sum(a)
    tot = 0
    for i in product(*[range(min(x, y) + 1) for x, y in zip(a, b)]):
        term = factorial(n - sum(i))
        for ak, bk, ik in zip(a, b, i):
            term *= comb(ak, ik) * comb(bk, ik) * factorial(ik)
        tot += (-1) ** sum(i) * term
    return tot


def ryser_form(a, b):
    n = sum(a)
    aa = tuple(a) + (0,)
    bb = tuple(b) + (n - sum(b),)
    tot = 0
    for i in product(*[range(x + 1) for x in bb]):
        term = 1
        for ak, bk, ik in zip(aa, bb, i):
            term *= comb(bk, ik) * (sum(i) - ik) ** ak
        tot += (-1) ** (n - sum(i)) * term
    return tot


def permanent(M):
    n = len(M)
    @lru_cache(maxsize=None)
    def rec(j, used):
        if j == n:
            return 1
        t = 0
        for i in range(n):
            if not used >> i & 1 and M[i][j]:
                t += M[i][j] * rec(j + 1, used | 1 << i)
        return t
    return rec(0, 0)


def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for x in range(total + 1):
        for rest in compositions(total - x, parts - 1):
            yield (x,) + rest


def check_81_09():
    section('1981_09  N(a;b): permanents of complements of direct sums')
    rnd = random.Random(9)
    # the three formulas agree
    cases = 0
    for n in range(1, 8):
        for r in range(1, 4):
            for a in compositions(n, r):
                if min(a) == 0:
                    continue
                for b in product(range(n + 1), repeat=r):
                    if sum(b) > n:
                        continue
                    v = N_ab(a, b)
                    assert v == kaplansky(a, b), (a, b)
                    if n <= 6:
                        assert v == ryser_form(a, b), (a, b)
                    # Theorem 1 (Hall): N = 0 iff some a_i + b_i > n
                    assert (v == 0) == any(x + y > n for x, y in zip(a, b))
                    # divisibility
                    q = 1
                    for x in a:
                        q *= factorial(x)
                    assert v % q == 0
                    cases += 1
    print('   DP permanent = Kaplansky (9) = Ryser form (10\') ; N = 0 iff some a_i + b_i > n ; prod a_i! divides N   [%d cases, n <= 7]' % cases)
    # recurrence (4)
    for _ in range(2000):
        r = rnd.randint(1, 3)
        a = tuple(rnd.randint(1, 3) for _ in range(r))
        n = sum(a)
        b = tuple(rnd.randint(0, 2) for _ in range(r))
        k = rnd.randrange(r)
        if sum(b) + 1 > n:
            continue
        bk = b[:k] + (b[k] + 1,) + b[k + 1:]
        ak = a[:k] + (a[k] - 1,) + a[k + 1:]
        # N(a;b) = N(a; b+d_k) + a_k N(a-d_k; b)   (the smaller deck has n-1 cards)
        low = N_ab(ak, b) if sum(b) <= n - 1 else 0
        assert N_ab(a, b) == N_ab(a, bk) + a[k] * low, (a, b, k)
    print('   recurrence (4): N(a;b) = N(a;b+d_k) + a_k N(a-d_k;b)   [random cases]')
    # the appendix
    table = {'000': 362880, '001': 241920, '002': 151200, '003': 86400, '004': 43200, '005': 17280, '006': 4320,
             '011': 166320, '012': 108000, '013': 64800, '014': 34560, '015': 15120, '016': 4320, '022': 73440,
             '023': 46656, '024': 26784, '025': 12960, '026': 4320, '033': 31752, '034': 19872, '035': 10800,
             '036': 4320, '044': 13824, '045': 8640, '111': 116640, '112': 77760, '113': 48284, '114': 27216,
             '115': 12960, '116': 4320, '122': 53568, '123': 34776, '124': 20736, '125': 10800, '126': 4320,
             '133': 23760, '134': 15120, '135': 8640, '144': 10368, '222': 37584, '223': 25056, '224': 15552,
             '225': 8640, '233': 17280, '234': 11232, '333': 12096}
    bad = []
    for key, val in sorted(table.items()):
        b = tuple(int(ch) for ch in key)
        v = N_ab((3, 3, 3), b)
        if v != val:
            bad.append((key, val, v))
    print('   Appendix, a = (3,3,3): %d entries checked; discrepancies (b, printed, computed): %s' % (len(table), bad))
    assert bad == [('113', 48284, 48384)]
    # Theorem 3: N(1;b) is Schur-CONCAVE (a transfer from a larger to a smaller b_i does not decrease it)
    strict_fail = []
    for n in range(2, 8):
        ones = (1,) * n
        for b in product(range(n + 1), repeat=n):
            if sum(b) > n:
                continue
            for i in range(n):
                for j in range(n):
                    if b[i] >= b[j] + 2:
                        c = list(b)
                        c[i] -= 1
                        c[j] += 1
                        v, w = N_ab(ones, b), N_ab(ones, tuple(c))
                        assert w >= v, (b, c)
                        if w == v and v > 0 and n >= 4 and len(strict_fail) < 3 and tuple(sorted(b)) not in [tuple(sorted(x[0])) for x in strict_fail]:
                            strict_fail.append((b, tuple(c), v))
    print('   Theorem 3: N(1;b) never decreases under a transfer making b more equal (n <= 7): Schur-concave, though the paper says "convex".')
    print('   "strict for n >= 4" fails, e.g. (b, b\', common value): %s' % strict_fail)
    assert N_ab((1, 1, 1), (1, 1, 1)) == 2 == N_ab((1, 1, 1), (0, 1, 2))
    # Theorem 4, (12)
    viol = tot = 0
    for _ in range(6000):
        r = rnd.randint(2, 3)
        a = sorted(rnd.randint(0, 3) for _ in range(r))
        b = [rnd.randint(0, 3) for _ in range(r)]
        if b[0] > b[1]:
            b[0], b[1] = b[1], b[0]
        a, b = tuple(a), tuple(b)
        n = sum(a)
        d1 = (1,) + (0,) * (r - 1)
        d2 = (0, 1) + (0,) * (r - 2)
        add = lambda u, v, sgn=1: tuple(x + sgn * y for x, y in zip(u, v))
        if sum(b) <= n + 1 and b[1] >= 1:
            tot += 1
            lhs = N_ab(add(a, d1), b) - N_ab(add(a, d2), b)
            rhs = (b[1] - b[0]) * N_ab(a, add(b, d2, -1))
            viol += lhs < rhs
        if sum(b) + 1 <= n and a[1] >= 1:
            tot += 1
            lhs = N_ab(a, add(b, d1)) - N_ab(a, add(b, d2))
            rhs = (a[1] - a[0]) * N_ab(add(a, d2, -1), b)
            viol += lhs < rhs
    print('   Theorem 4 (12), as read by this reader: %d violations in %d random cases' % (viol, tot))
    # Theorem 6: log-concavity in k of N(a; b + k d_1), and the example
    cnt = 0
    for n in range(2, 9):
        for r in range(1, 4):
            for a in compositions(n, r):
                if min(a) == 0:
                    continue
                for b in product(range(n + 1), repeat=r):
                    if b[0] != 0 or sum(b) > n:
                        continue
                    seq = [N_ab(a, (k,) + b[1:]) for k in range(n - sum(b) + 1)]
                    for k in range(1, len(seq) - 1):
                        assert seq[k] ** 2 >= seq[k - 1] * seq[k + 1], (a, b, seq)
                    cnt += 1
    print('   Theorem 6: N(a; b + k d_1) is log-concave in k   [%d sequences, n <= 8]' % cnt)
    a = (1, 1, 1)
    ex = [N_ab(a, (0, 0, 1)), N_ab(a, (1, 0, 1)), N_ab(a, (0, 1, 1)), N_ab(a, (1, 1, 1))]
    print('   Example p.135: N(b), N(b+d1), N(b+d2), N(b+d1+d2) for a = 111, b = 001: %s' % ex)
    assert ex == [4, 3, 3, 2]
    # Alexandrov's inequality for permanents: per(C,x,y)^2 >= per(C,x,x) per(C,y,y)  (columns of C and y nonnegative)
    worst = 9.0
    for _ in range(3000):
        n = rnd.randint(2, 5)
        cols = [[rnd.choice([0, 0, 1, 1, 2, 3]) for _ in range(n)] for _ in range(n - 2)]
        x = [rnd.randint(-3, 3) for _ in range(n)]
        y = [rnd.randint(0, 3) for _ in range(n)]
        def per_with(u, v):
            return permanent(tuple(tuple(c[i] for c in cols) + (u[i], v[i]) for i in range(n)))
        pxy, pxx, pyy = per_with(x, y), per_with(x, x), per_with(y, y)
        assert pxy * pxy >= pxx * pyy, (cols, x, y)
    print('   Alexandrov inequality per(C,x,y)^2 >= per(C,x,x) per(C,y,y) on 3000 random integer matrices, n <= 5.')
    print('   With x = (0 on type 1, 1 elsewhere), y = all ones it is exactly Theorem 6;')
    # consequences not in the paper: mixed log-concavity, and log-concavity for an arbitrary set of rows
    cnt = 0
    for n in range(2, 8):
        for r in range(2, 4):
            for a in compositions(n, r):
                if min(a) == 0:
                    continue
                for b in product(range(n + 1), repeat=r):
                    if sum(b) + 2 > n:
                        continue
                    d = lambda i: tuple(int(t == i) for t in range(r))
                    add = lambda u, v: tuple(x + y for x, y in zip(u, v))
                    for i in range(r):
                        for j in range(i + 1, r):
                            m = N_ab(a, add(add(b, d(i)), d(j)))
                            assert m * m >= N_ab(a, add(add(b, d(i)), d(i))) * N_ab(a, add(add(b, d(j)), d(j))), (a, b, i, j)
                            # and against the free column: N(b+d_i)^2 >= N(b) N(b+2d_i) is Theorem 6
                            cnt += 1
    print('   with x, y the columns of types i and j: N(a;b+d_i+d_j)^2 >= N(a;b+2d_i) N(a;b+2d_j)   [%d cases, n <= 7]' % cnt)
    # which b with |b| = n maximises N(a;b)?
    print('   maximisers of N(a;b) over |b| = n (a sorted increasingly; all maximisers listed):')
    pattern_ok = True
    for a in [(1, 2), (1, 3), (2, 2), (2, 3), (1, 1, 2), (1, 2, 2), (1, 1, 3), (1, 2, 3), (2, 2, 2), (1, 1, 1, 2), (2, 2, 3), (1, 3, 3),
              (1, 1, 4), (1, 2, 4), (2, 3, 3), (3, 3, 3), (1, 1, 1, 1, 2), (1, 1, 2, 2), (2, 2, 2, 2), (1, 2, 2, 3)]:
        n = sum(a)
        best, arg = -1, []
        for b in compositions(n, len(a)):
            v = N_ab(a, b)
            if v > best:
                best, arg = v, [b]
            elif v == best:
                arg.append(b)
        print('      a = %-16s max = %-8d at b = %s' % (a, best, arg))
        pattern_ok &= tuple(a) in arg or tuple(reversed(a)) in arg
    print('      b = a (suitably ordered) is among the maximisers in every case above: %s' % pattern_ok)
    # the rule suggested by the table: b_i = n - (r-1) a_i whenever this is nonnegative
    tested = 0
    for n in range(2, 10 if SLOW else 9):
        for r in range(2, 5):
            for a in compositions(n, r):
                if min(a) == 0 or list(a) != sorted(a) or n - (r - 1) * a[-1] < 0:
                    continue
                rule = tuple(n - (r - 1) * x for x in a)
                assert N_ab(a, rule) == max(N_ab(a, b) for b in compositions(n, r)), a
                tested += 1
    print('      rule b_i = n - (r-1) a_i (when nonnegative) is a maximiser in all %d cases with r <= 4 types, n <= %d.' % (tested, 9 if SLOW else 8))
    # the persistence conjecture for yes/no feedback, small decks
    # state: full composition A (cards not yet identified), wrong-guess counts B, and position; consistent arrangements
    # of the unidentified cards over (wrong-guess positions + future positions) number N(A; B) up to a constant factor.
    @lru_cache(maxsize=None)
    def W(A, B):
        """(best value, best value among strategies that repeat the last wrong guess `last`)"""
        n = sum(A)
        fut = n - sum(B)          # positions still to come
        if fut == 0:
            return Fraction(0)
        tot = N_ab(A, B)
        best = Fraction(-1)
        for i in range(len(A)):
            if A[i] == 0:
                continue
            Bw = B[:i] + (B[i] + 1,) + B[i + 1:]
            wrong = N_ab(A, Bw)                 # next card is not of type i
            right = tot - wrong
            v = Fraction(0)
            if right:
                Ar = A[:i] + (A[i] - 1,) + A[i + 1:]
                v += Fraction(right, tot) * (1 + W(Ar, B))
            if wrong:
                v += Fraction(wrong, tot) * W(A, Bw)
            best = max(best, v)
        return best

    @lru_cache(maxsize=None)
    def Wp(A, B, last):
        """best value when, after a wrong guess of type `last`, the guesser must guess `last` again (last = -1: free)"""
        n = sum(A)
        fut = n - sum(B)
        if fut == 0:
            return Fraction(0)
        tot = N_ab(A, B)
        best = Fraction(-1)
        choices = [last] if last >= 0 and A[last] > 0 else [i for i in range(len(A)) if A[i] > 0]
        for i in choices:
            Bw = B[:i] + (B[i] + 1,) + B[i + 1:]
            wrong = N_ab(A, Bw)
            right = tot - wrong
            v = Fraction(0)
            if right:
                Ar = A[:i] + (A[i] - 1,) + A[i + 1:]
                v += Fraction(right, tot) * (1 + Wp(Ar, B, -1))
            if wrong:
                v += Fraction(wrong, tot) * Wp(A, Bw, i)
            best = max(best, v)
        return best
    decks = [(1, 1), (2, 2), (3, 3), (4, 4), (1, 2), (2, 3), (1, 1, 1), (2, 2, 2), (3, 3, 3), (1, 2, 3), (2, 2, 3), (1, 1, 1, 1), (2, 2, 2, 2), (1, 2, 2, 3)]
    allok = True
    out = []
    for a in decks:
        z = (0,) * len(a)
        v, w = W(a, z), Wp(a, z, -1)
        allok &= v == w
        out.append('%s: %s%s' % (''.join(map(str, a)), v, '' if v == w else ' (persistent only %s)' % w))
    print('   yes/no feedback, optimal expected number of correct guesses [optimal = best persistent?]:')
    print('      ' + '; '.join(out))
    print('      a persistent strategy is optimal for every deck above: %s' % allok)
    assert allok



# ---------------------------------------------------------------------------
# 1981_10  Graham, Li & Paul, Homogeneous collinear sets in partitions of Z^n
# ---------------------------------------------------------------------------

def check_81_10():
    section('1981_10  binomial coefficients mod p and colourings of Z^n without long monochromatic runs')
    # Theorem 1 (ii): g_a(x) = C(x,a) mod p has period p^(t+1) where p^t <= a < p^(t+1)
    for p in (2, 3, 5):
        for a in range(0, 30):
            t = 0
            while p ** (t + 1) <= a:
                t += 1
            per = p ** (t + 1) if a > 0 else 1
            vals = [comb(x, a) % p for x in range(4 * per + 60)]
            assert all(vals[x] == vals[x + per] for x in range(len(vals) - per))
            if a > 0:
                assert not all(vals[x] == vals[x + per // p] for x in range(len(vals) - per))
    print('   g_a(x) = C(x,a) mod p has least p-power period p^(t+1), p^t <= a < p^(t+1)   [p = 2,3,5; a < 30]')
    # Lemma 4: g = sum_{i<=r} alpha_i g_i with alpha_r != 0 takes at most r consecutive equal values
    for p, rmax in ((2, 9), (3, 5), (5, 3)):
        worst = {}
        for r in range(1, rmax + 1):
            per = 1
            while per <= r:
                per *= p
            tab = [[comb(x, i) % p for x in range(per)] for i in range(r + 1)]
            longest = 0
            for coef in product(range(p), repeat=r):          # alpha_1..alpha_{r-1} free, alpha_0 irrelevant, alpha_r = 1
                al = (0,) + coef[:r - 1] + (1,)
                seq = [sum(c * tab[i][x] for i, c in enumerate(al) if c) % p for x in range(per)]
                seq2 = seq + seq
                run = best = 1
                for x in range(1, len(seq2)):
                    run = run + 1 if seq2[x] == seq2[x - 1] else 1
                    best = max(best, run)
                assert best <= r, (p, al)
                longest = max(longest, best)
            worst[r] = longest
        print('   Lemma 4, p = %d: longest run of equal values of a combination with top index r: %s  (bound r, attained by g_r itself)' % (p, worst))
    # the colouring for p = 2, M = 2 on Z^3:  chi = C(x1,3) + x1 C(x2,2) + C(x2,3) + C(x3,4)  (mod 2); longest run <= 4
    def chi(x):
        return (comb(x[0] % 8, 3) + (x[0] % 8) * comb(x[1] % 8, 2) + comb(x[1] % 8, 3) + comb(x[2] % 8, 4)) % 2
    table = {x: chi(x) for x in product(range(8), repeat=3)}
    longest = 0
    for d in product(range(8), repeat=3):
        if all(v % 2 == 0 for v in d):
            continue
        for c in product(range(8), repeat=3):
            seq = [table[tuple((c[i] + t * d[i]) % 8 for i in range(3))] for t in range(16)]
            run = best = 1
            for t in range(1, 16):
                run = run + 1 if seq[t] == seq[t - 1] else 1
                best = max(best, run)
            longest = max(longest, best)
    print('   p = 2, M = 2: chi = C(x1,3) + x1 C(x2,2) + C(x2,3) + C(x3,4) mod 2 on Z^3: longest monochromatic run over all')
    print('   lines whose direction is not divisible by 2 = %d  (bound Mp = 4; so rho_2(3) <= 4, against Paul\'s 2n-1 = 5)' % longest)
    assert longest <= 4
    # dimensions used by the construction: n(M) = sum_{M < m <= Mp} (digit sum of m in base p)
    def dsum(m, p):
        t = 0
        while m:
            t += m % p
            m //= p
        return t
    for p in (2, 3):
        row = [(M, sum(dsum(m, p) for m in range(M + 1, M * p + 1)), M * p) for M in range(1, 9)]
        print('   p = %d: (M, dimension n, run bound Mp): %s' % (p, row))
    M = 2 ** 14
    n = sum(dsum(m, 2) for m in range(M + 1, 2 * M + 1))
    print('   p = 2, M = 2^14: n = %d, n / (M log M / (2 log 2)) = %.4f  (the asymptotic (12) with (p-1)^2/(2 log p))' % (n, n / (M * log(M) / (2 * log(2)))))
    # rho_2(2): every 2-colouring of a k x k grid has 3 consecutive collinear points of one colour?
    def has_free_colouring(k):
        cells = [(x, y) for x in range(k) for y in range(k)]
        dirs = [(dx, dy) for dx in range(0, k) for dy in range(-k + 1, k) if (dx, dy) != (0, 0) and gcd(dx, abs(dy)) == 1 and (dx > 0 or dy > 0)]
        triples_at = {c: [] for c in cells}
        for (x, y) in cells:
            for dx, dy in dirs:
                pts = [(x + t * dx, y + t * dy) for t in range(3)]
                if all(0 <= a < k and 0 <= b < k for a, b in pts):
                    last = max(pts, key=lambda q: cells.index(q))
                    triples_at[last].append(pts)
        col = {}
        def rec(i):
            if i == len(cells):
                return True
            c = cells[i]
            for v in ((0,) if i == 0 else (0, 1)):
                col[c] = v
                if all(not (col[a] == col[b] == col[d]) for a, b, d in triples_at[c]):
                    if rec(i + 1):
                        return True
            del col[c]
            return False
        return rec(0)
    res = {k: has_free_colouring(k) for k in range(3, 8)}
    print('   2-colourings of the k x k grid with no 3 consecutive collinear lattice points of one colour exist: %s' % res)
    kk = min(k for k in res if not res[k])
    print('   => rho_2(2) = 3 exactly (forced already on the %d x %d grid; Paul\'s bound 2n-1 = 3 is attained for n = 2).' % (kk, kk))


# ---------------------------------------------------------------------------
# 1981_13 and 1981_11  Chung, Erdos & Graham: U_k(n), U(n,e), unavoidable graphs
# ---------------------------------------------------------------------------

class SubTable:
    """For each canonical graph on n points: {canonical subgraph H: set of canonical remainders G - H}."""
    cache = {}

    def __new__(cls, n):
        if n in cls.cache:
            return cls.cache[n]
        self = object.__new__(cls)
        cls.cache[n] = self
        g = Graphs(n)
        self.g = g
        self.sub = {}
        for G in g.reps:
            d = {}
            S = G
            while True:
                if S:
                    d.setdefault(g.canon[S], set()).add(g.canon[G ^ S])
                if S == 0:
                    break
                S = (S - 1) & G
            self.sub[G] = d
        return self


def U_family(n, family, cap=99):
    """Least r such that all graphs of the family (canonical masks, equally many edges) can be cut into r parts,
    the i-th parts being mutually isomorphic.  Breadth-first search over multisets of remainders."""
    st = SubTable(n)
    start = tuple(sorted(set(family)))
    if start == (0,):
        return 0
    frontier = {start}
    seen = {start}
    r = 0
    while frontier and r < cap:
        r += 1
        nxt = set()
        for state in frontier:
            common = set(st.sub[state[0]])
            for G in state[1:]:
                common &= set(st.sub[G])
            for H in common:
                opts = [sorted(st.sub[G][H]) for G in state]
                for combo in product(*opts):
                    ns = tuple(sorted(set(combo)))
                    if ns == (0,):
                        return r
                    if ns not in seen:
                        seen.add(ns)
                        nxt.add(ns)
        frontier = nxt
    return None


def check_81_13():
    section('1981_13 / 1981_11  U_k(n), U(n,e) and unavoidable graphs for small n')
    rnd = random.Random(13)
    # Lemma 1 of 1981_13 for k = 3: the mean over pairs of bijections of |G1 ^ sG2 ^ tG3| is e1 e2 e3 / C(n,2)^2
    n = 5
    g = Graphs(n)
    for _ in range(5):
        Gs = [rnd.sample(range(g.E), rnd.randint(2, 8)) for _ in range(3)]
        m1 = sum(1 << i for i in Gs[0])
        tot = best = 0
        im2 = [sum(1 << ep[i] for i in Gs[1]) for ep in g.eperms]
        im3 = [sum(1 << ep[i] for i in Gs[2]) for ep in g.eperms]
        for x in im2:
            y1 = m1 & x
            if not y1:
                continue
            for z in im3:
                c = bin(y1 & z).count('1')
                tot += c
                if c > best:
                    best = c
        mean = Fraction(tot, len(g.eperms) ** 2)
        assert mean == Fraction(len(Gs[0]) * len(Gs[1]) * len(Gs[2]), g.E ** 2)
        assert best >= mean
    print('   Lemma 1 (k = 3): mean over pairs of bijections of the common part = e1 e2 e3 / C(n,2)^2 exactly   [5 random triples, n = 5]')
    # Lemmas 3 and 4 on all graphs with at most 6 points
    def invariants(n, E):
        deg = [0] * n
        for a, b in E:
            deg[a] += 1
            deg[b] += 1
        adj = [set() for _ in range(n)]
        for a, b in E:
            adj[a].add(b)
            adj[b].add(a)
        @lru_cache(maxsize=None)
        def match(avail):
            if avail == 0:
                return 0
            v = (avail & -avail).bit_length() - 1
            best = match(avail & ~(1 << v))
            for w in adj[v]:
                if avail >> w & 1:
                    best = max(best, 1 + match(avail & ~(1 << v) & ~(1 << w)))
            return best
        @lru_cache(maxsize=None)
        def cherries(avail):          # max number of disjoint paths with two edges
            if avail == 0:
                return 0
            v = (avail & -avail).bit_length() - 1
            rest = avail & ~(1 << v)
            best = cherries(rest)
            nb = [w for w in adj[v] if rest >> w & 1]
            for i in range(len(nb)):
                for j in range(i + 1, len(nb)):       # v is the centre
                    best = max(best, 1 + cherries(rest & ~(1 << nb[i]) & ~(1 << nb[j])))
                for u in adj[nb[i]]:                   # v is an end, nb[i] the centre
                    if u != v and rest >> u & 1:
                        best = max(best, 1 + cherries(rest & ~(1 << nb[i]) & ~(1 << u)))
            return best
        full = (1 << n) - 1
        return max(deg) if E else 0, match(full), cherries(full)
    checked = 0
    for n in range(2, 7):
        g = Graphs(n)
        for mask in g.reps:
            E = g.edges(mask)
            e = len(E)
            D, nu, ch = invariants(n, E)
            for d in range(1, n):
                for t in range(1, n):
                    if e >= 2 * d * t:
                        assert D >= d or nu >= t
                    if 2 * e >= n + 6 * d * t:
                        assert D >= d or ch >= t
                    checked += 1
    print('   Lemma 3 (e >= 2dt forces S_d or tS_1) and Lemma 4 (e >= n/2 + 3dt forces S_d or tS_2): all graphs with <= 6 points')
    # U_2, U_3 and U(n,e) for n <= 5
    for n in range(2, 6):
        g = Graphs(n)
        by_e = {}
        for m in g.reps:
            by_e.setdefault(bin(m).count('1'), []).append(m)
        U2 = U3 = Uall = 0
        rowe = []
        arg3 = None
        for e, fam in sorted(by_e.items()):
            if e == 0:
                continue
            ue = U_family(n, fam)
            rowe.append(ue)
            Uall = max(Uall, ue)
            U2 = max(U2, 1)
            for pair in combinations(fam, 2):
                U2 = max(U2, U_family(n, pair))
            for tr in combinations(fam, 3):
                u = U_family(n, tr)
                if u > U3:
                    U3, arg3 = u, tr
        print('   n = %d: U_2 = %d, U_3 = %d, max_e U(n,e) = %d;  U(n,e) for e = 1..%d: %s' % (n, U2, max(U3, U2), Uall, g.E, rowe))
        if n == 5:
            degs = [sorted((sum(1 for q in g.edges(m) if v in q) for v in range(n)), reverse=True) for m in arg3]
            print('          a triple attaining U_3(5): degree sequences %s' % degs)
    if SLOW:
        n = 6
        g = Graphs(n)
        by_e = {}
        for m in g.reps:
            by_e.setdefault(bin(m).count('1'), []).append(m)
        U2 = 0
        for e, fam in sorted(by_e.items()):
            if e == 0:
                continue
            for pair in combinations(fam, 2):
                U2 = max(U2, U_family(n, pair))
        print('   n = 6: U_2 = %d (batch 12 found 3)' % U2)
    # counting bound valid for ANY parts: each graph is determined by r embeddings, so (n!)^r >= C(C(n,2), e)
    for n in range(3, 6):
        g = Graphs(n)
        by_e = {}
        for m in g.reps:
            by_e.setdefault(bin(m).count('1'), []).append(m)
        for e, fam in by_e.items():
            if e:
                lb = ceil(log(comb(g.E, e)) / log(factorial(n)) - 1e-12)
                assert U_family(n, fam) >= lb
    for n in (10 ** 2, 10 ** 3, 10 ** 4):
        e = n * n // 8
        from math import lgamma
        lc = lgamma(n * (n - 1) / 2 + 1) - lgamma(e + 1) - lgamma(n * (n - 1) / 2 - e + 1)
        print('      counting bound for e = n^2/8, n = %6d: U(n,e) >= log C(C(n,2),e) / log n! = %.4f n/log n' % (n, lc / lgamma(n + 1) / (n / log(n))))
    print('   => U(n, c n^2) >= c\' n/log n for arbitrary parts (not only unavoidable ones): with Theorem 2, U(n,cn^2) = Theta(n/log n).')
    # tuples containing a star S_e and a graph of maximum degree 2: all parts are S_1 or S_2, so
    # U = e - min_i p(G_i), p(G) = sum over components of floor(e_c/2); the best third graph is K_s plus a matching (plus K_3's)
    def M(n):
        best = (0, None)
        s_ = 0
        while comb(s_, 2) <= n - 1 and s_ <= n:
            for t in range(0, (n - s_) // 3 + 1):
                a = min((n - s_ - 3 * t) // 2, n - 1 - 3 * t - comb(s_, 2))     # parts grow with a
                if a < 0:
                    break
                e = a + 3 * t + comb(s_, 2)
                if e >= 1:
                    parts = e - (t + comb(s_, 2) // 2)
                    if parts > best[0]:
                        best = (parts, (s_, t, a))
            s_ += 1
        return best
    assert [M(n)[0] for n in (2, 3, 4, 5)] == [1, 1, 2, 3]
    for n in (5, 10, 100, 10 ** 3, 10 ** 4):
        v, (sq, t, a) = M(n)
        print('      star + degree-2 graph + (K_%d, %d triangles, %d edges) on %5d points: U >= %d = 3n/4 - %.3f sqrt(n)' % (sq, t, a, n, v, (0.75 * n - v) / sqrt(n)))
    print('   => U_3(n) >= 3n/4 - c sqrt(n) with c between 1/4 and 1/2 (clique of about sqrt(n)+1 points, star with n-1 edges);')
    print('      the paper\'s example (star with n - sqrt(n) edges) gives 3n/4 - 3 sqrt(n)/4.')
    # unavoidable graphs: f(n,e) = most edges of a graph contained in every graph with n points and e edges
    for n in range(3, 7):
        st = SubTable(n)
        g = st.g
        by_e = {}
        for m in g.reps:
            by_e.setdefault(bin(m).count('1'), []).append(m)
        row = []
        for e in range(1, g.E + 1):
            common = None
            for G in by_e[e]:
                subs = set(st.sub[G])
                common = subs if common is None else common & subs
            row.append(max(bin(h).count('1') for h in common))
        print('   n = %d: f(n,e) for e = 1..%d: %s' % (n, g.E, row))
        for e in range(1, g.E + 1):
            if e <= n // 2:
                assert row[e - 1] == 1
            elif e <= n - 1 or (e == n and n >= 6):
                assert row[e - 1] == 2, (n, e)
            elif e == n:
                assert row[e - 1] == 3
    print('   => f(n,e) = 1 for e <= floor(n/2) and = 2 for floor(n/2) < e <= n-1; at e = n it is 3 for n = 3,4,5 and 2 for n = 6')
    print('      (the quoted "f(n,e) = 2 for floor(n/2) < e <= n" needs n >= 6 at the end point e = n).')
    # the extremal triple: star, triangles, K_s plus a matching on s^2 points: every part is S_1 or S_2, and the S_2 parts
    # of the third graph lie in K_s, so the number of parts is at least (matching edges) + ceil(C(s,2)/2)
    for sq in (6, 30, 100, 1000):
        n = sq * sq
        match_edges = (n - sq) // 2
        parts = match_edges + (comb(sq, 2) + 1) // 2
        print('      n = %8d: K_%d plus %d disjoint edges needs at least %d parts = %.4f n   (3n/4 - 3 sqrt(n)/4)' % (n, sq, match_edges, parts, parts / n))
        assert abs(parts - (0.75 * n - 0.75 * sq)) <= 1


# ---------------------------------------------------------------------------
# 1981_12 (and the announcement 1981_03)  Chung & Graham, On irregularities of distribution
# ---------------------------------------------------------------------------

def even_fib_digits(n, F2):
    """Greedy digits of n in the base F_2 = 1, F_4 = 3, F_6 = 8, ... (least significant first)."""
    d = [0] * len(F2)
    for i in range(len(F2) - 1, -1, -1):
        d[i], n = divmod(n, F2[i])
    assert n == 0
    return d


def u_of_perm(pi, w):
    """max over index sets i_1 < ... < i_t of sum w[|pi(i_{k+1}) - pi(i_k)|]   (w[d] = L/d)."""
    best = [0] * len(pi)
    top = 0
    for j in range(1, len(pi)):
        b = 0
        pj = pi[j]
        for i in range(j):
            v = best[i] + w[abs(pj - pi[i])]
            if v > b:
                b = v
        best[j] = b
        if b > top:
            top = b
    return top


def check_81_12():
    section('1981_12 / 1981_03  irregularities of distribution: alpha, the even-Fibonacci sequence x*, the numbers u_m')
    F = [0, 1]
    while len(F) < 60:
        F.append(F[-1] + F[-2])
    alpha = 1 / (1 + sum(1 / F[2 * k] for k in range(1, 29)))
    print('   alpha = (1 + sum 1/F_2k)^(-1) = %.10f  (paper: 0.39441967...);  1/alpha = %.6f;  1/log 4 = %.5f' % (alpha, 1 / alpha, 1 / log(4)))
    assert abs(alpha - 0.39441967) < 1e-8
    # Lemma 1: unique representation n = sum eps_i F_2i, eps in {0,1,2}, a 0 between any two 2's; it is the greedy one
    F2 = [F[2 * i] for i in range(1, 9)]          # 1, 3, 8, 21, 55, 144, 377, 987
    count = {}
    def gen(i, digits, value, pending2):
        if i < 0:
            count[value] = count.get(value, 0) + 1
            return
        for e in (0, 1, 2):
            if e == 2 and pending2:
                continue
            gen(i - 1, digits + [e], value + e * F2[i], (pending2 and e != 0) or e == 2)
    gen(len(F2) - 1, [], 0, False)
    top = F[18] - 1
    assert sorted(count) == list(range(top + 1)) and set(count.values()) == {1}
    for n in range(0, 2584, 7):
        d = even_fib_digits(n, F2)
        seen2 = False
        for e in reversed(d):
            assert e in (0, 1, 2) and not (e == 2 and seen2)
            if e == 2:
                seen2 = True
            elif e == 0:
                seen2 = False
    print('   Lemma 1: every 0 <= n < F_18 = 2584 has exactly one admissible representation, and it is the greedy one')
    print('   (greedy base-tau^2 numeration; tau^2 has the expansion of 1 equal to 2 1 1 1 ...).')
    # the Theorem on p.212: |(a-b)(y(a)-y(b))| >= 1, y(n) = sum eps_i(n)/F_2i ; hence inf n|x*_{m+n} - x*_m| = alpha
    Nmax = 2583 if SLOW else 1200
    y = []
    for n in range(Nmax + 1):
        d = even_fib_digits(n, F2)
        y.append(sum(Fraction(e, f) for e, f in zip(d, F2)))
    yf = [float(v) for v in y]
    worst = (10.0, None)
    eq = 0
    for a in range(Nmax + 1):
        ya = yf[a]
        for b in range(a):
            v = (a - b) * abs(ya - yf[b])
            if v < 1 + 1e-9:
                exact = (a - b) * abs(y[a] - y[b])
                assert exact >= 1, (a, b)
                if exact == 1:
                    eq += 1
                if exact < worst[0]:
                    worst = (exact, (b, a))
    print('   |(a-b)(y(a)-y(b))| >= 1 for all 0 <= b < a <= %d; equality in %d pairs, e.g. %s' % (Nmax, eq, worst[1]))
    # x* is nowhere dense / order-isomorphic to multiples of the golden ratio
    tau = (1 + sqrt(5)) / 2
    N = 600
    xs = [alpha * yf[n] for n in range(N + 1)]
    for name, th, k0 in (('{k tau}, k >= 0', tau, 0), ('{k tau}, k >= 1', tau, 1), ('{-k tau}, k >= 0', -tau, 0)):
        seq = [(k * th) % 1.0 for k in range(k0, k0 + N + 1)]
        o1 = sorted(range(N + 1), key=lambda i: xs[i])
        o2 = sorted(range(N + 1), key=lambda i: seq[i])
        agree = 0
        while agree <= N:
            m = agree + 1                     # compare the orders of the first m terms
            if [i for i in o1 if i < m] != [i for i in o2 if i < m]:
                break
            agree += 1
        print('   x*_0..x*_m and %-18s are order-isomorphic for all m < %d%s' % (name, agree, ' (all tested)' if agree > N else ''))
    print('   max of x*_n, n <= %d: %.6f; sup x* = alpha (2/F_2 + sum_{i>=2} 1/F_2i) = 1, so x* lies in [0,1)' % (N, max(xs)))
    assert max(xs) < 1
    # C for the golden multiples: inf_n n ||n tau|| = (3 - sqrt 5)/2, liminf = 1/sqrt 5
    vals = [n * min((n * tau) % 1, 1 - (n * tau) % 1) for n in range(1, 5000)]
    print('   {n tau}: inf_n n||n tau|| = %.6f = (3 - sqrt5)/2 = %.6f (at n = 1) < alpha; liminf = %.6f -> 1/sqrt5 = %.6f'
          % (min(vals), (3 - sqrt(5)) / 2, min(vals[1000:]), 1 / sqrt(5)))
    assert abs(min(vals) - (3 - sqrt(5)) / 2) < 1e-9
    # Theorem 3: the numbers u_m
    def formula(m):
        t = 0
        while not (F[2 * t + 3] <= m < F[2 * t + 5]):
            t += 1
        v = 1 + sum(Fraction(1, F[2 * k]) for k in range(1, t + 1))
        if m >= F[2 * t + 4]:
            v += Fraction(1, F[2 * t + 3])
        return v
    print('   Theorem 3 formula: ' + ', '.join('u_%d=%s' % (m, formula(m)) for m in (2, 3, 5, 8, 13, 21, 34, 55)))
    from math import lcm
    top = 12 if SLOW else 10
    for m in range(2, top + 1):
        L = lcm(*range(1, m)) if m > 2 else 1
        w = [0] + [L // d for d in range(1, m)]
        T = formula(m) * L
        assert T.denominator == 1
        T = int(T)
        # depth-first search over permutations with pruning at the conjectured value
        cnt = 0
        below = 0
        used = [False] * (m + 1)
        pi = []
        best = []
        def rec():
            nonlocal cnt, below
            if len(pi) == m:
                cnt += 1
                if max(best) < T:
                    below += 1
                return
            for v in range(1, m + 1):
                if used[v]:
                    continue
                b = 0
                for i in range(len(pi)):
                    c = best[i] + w[abs(v - pi[i])]
                    if c > b:
                        b = c
                if b > T:
                    continue
                used[v] = True
                pi.append(v)
                best.append(b)
                rec()
                pi.pop()
                best.pop()
                used[v] = False
        rec()
        assert below == 0 and cnt > 0
        print('   m = %2d: u_m = %-5s  (no permutation does better; %d permutations attain it)' % (m, formula(m), cnt))
    # the golden permutation: positions sorted by {k tau}
    row = []
    okall = True
    for m in list(range(2, 61)) + [89, 144, 233]:
        L = 1
        order = sorted(range(1, m + 1), key=lambda k: (k * tau) % 1.0)
        best = [Fraction(0)] * m
        topv = Fraction(0)
        for j in range(1, m):
            b = max(best[i] + Fraction(1, abs(order[j] - order[i])) for i in range(j))
            best[j] = b
            topv = max(topv, b)
        okall &= topv == formula(m)
        if topv != formula(m):
            row.append((m, str(topv), str(formula(m))))
    print('   golden permutation rho_m (indices k = 1..m sorted by {k tau}): u(rho_m) = the formula for all tested m: %s %s' % (okall, row[:6]))
    # Lemma-type spot check: the optimal chain uses differences 1 (twice), then F_4, F_6, ...
    print('   partial sums 1 + sum_{k<=t} 1/F_2k: ' + ', '.join('%.5f' % (1 + sum(1 / F[2 * k] for k in range(1, t + 1))) for t in range(0, 8)) + ' -> %.5f' % (1 / alpha))


# ---------------------------------------------------------------------------
# 1981_15  Chung, Graham & Shearer, Universal caterpillars
# ---------------------------------------------------------------------------

def check_81_15():
    section('1981_15  Z_n-coverings: lambda(n) for small n; the lower-bound count')
    def necklaces(total, n):
        """compositions of `total` into n cyclically arranged parts, one representative per rotation class"""
        out = []
        for c in compositions(total, n):
            if c == max(c[i:] + c[:i] for i in range(n)):
                out.append(c)
        return out
    def covers(f, g, n):
        for a in range(n):
            if all(f[x] >= g[(x + a) % n] for x in range(n)):
                return True
        return False
    lam = {}
    for n in range(1, 8 if SLOW else 7):
        gs = necklaces(n, n)
        gs.sort(key=lambda g: -max(g))
        W = n
        found = None
        while found is None:
            for f in necklaces(W, n):
                if f[0] < n or min(f) < 1 and n > 1:
                    continue
                if all(covers(f, g, n) for g in gs):
                    found = f
                    break
            if found is None:
                W += 1
        lam[n] = (W, found)
        print('   n = %d: lambda(n) = %2d, e.g. f = %s   (%d functions g up to rotation)' % (n, W, found, len(gs)))
    # the count in the lower bound: translation classes of t-subsets of Z_n number about C(n,t)/n, not C(n,t) t/n
    for n, t in ((4, 2), (6, 2), (6, 3), (9, 3), (10, 4)):
        classes = len({min(tuple(sorted((x + a) % n for x in T)) for a in range(n)) for T in combinations(range(n), t)})
        print('      n = %2d, t = %d: %3d classes of t-sets under translation; C(n,t)/n = %.1f, C(n,t) t/n = %.1f' % (n, t, classes, comb(n, t) / n, comb(n, t) * t / n))
        assert comb(n, t) / n <= classes < comb(n, t) * t / n
    print('   (the paper\'s "at least C(n,t)(t/n)" classes has a factor t too many; harmless: s >= n^(1-1/t) still follows)')
    # single t against the layer-cake sum over all t:  w(f) >= sum_t n^(1-1/t) (floor(n/t) - floor(n/(t+1)))
    for n in (10 ** 2, 10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6):
        single = max(n ** (1 - 1 / t) * (n // t) for t in range(1, 200))
        cake = sum(n ** (1 - 1 / t) * (n // t - n // (t + 1)) for t in range(1, n + 1))
        print('      n = %-8d single t: %.4f n^2/log n;  all t (layer cake): %.4f n^2/log n' % (n, single / (n * n / log(n)), cake / (n * n / log(n))))
        assert cake >= single
    print('   (single t tends to 1/e = %.4f; the layer-cake sum tends to 1: integral_0^inf e^(-1/c) c^(-2) dc = 1)' % exp(-1))
    for n in sorted(lam):
        cake = sum(n ** (1 - 1 / t) * (n // t - n // (t + 1)) for t in range(1, n + 1))
        assert lam[n][0] >= cake - 1e-9
    # trivial bounds: n log n-type harmonic lower bound sum floor(n/t) and the upper bound n^2
    print('   lambda(n) versus sum_{t<=n} floor(n/t) (sorted values of f dominate n, n/2, n/3, ...): '
          + ', '.join('%d:%d>=%d' % (n, lam[n][0], sum(n // t for t in range(1, n + 1))) for n in sorted(lam)))
    for n in lam:
        assert lam[n][0] >= sum(n // t for t in range(1, n + 1))


CHECKS = [('1981_05', check_81_05), ('1981_06', check_81_06), ('1981_07', check_81_07), ('1981_08', check_81_08),
          ('1981_09', check_81_09), ('1981_10', check_81_10), ('1981_13', check_81_13), ('1981_11', check_81_13),
          ('1981_12', check_81_12), ('1981_03', check_81_12), ('1981_15', check_81_15)]

if __name__ == '__main__':
    import time
    done = set()
    for name, fn in CHECKS:
        if ONLY and not any(o in name for o in ONLY):
            continue
        if fn in done:
            continue
        done.add(fn)
        t0 = time.time()
        fn()
        print('[%s: %.1f s]' % (name, time.time() - t0))
    print('\nall requested checks passed')
