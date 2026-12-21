#!/usr/bin/env python3
"""Reader computations for batch 20 (1987_06 ... 1987_10, 1988_01 ... 1988_06).

Run:  python3 batch-20-checks.py            (about 13 seconds)
      python3 batch-20-checks.py slow       (adds the larger enumerations, about 70 seconds)
      python3 batch-20-checks.py 88_01      (only the checks whose name contains the argument)

Plain Python 3, standard library only.  Every block prints what it checked;
an AssertionError means a statement recorded in the notes is wrong.
The notes cite the blocks as `check_87_06`, ..., `check_88_06`.
"""
import sys
import random
from fractions import Fraction as F
from math import comb, gcd, log, sqrt, pi, isqrt
from itertools import combinations, permutations, product

SLOW = 'slow' in sys.argv[1:]
ONLY = [a for a in sys.argv[1:] if a != 'slow']
random.seed(1988)
sys.setrecursionlimit(100000)


def section(name):
    print('\n' + '=' * 78)
    print(name)
    print('=' * 78)


# ---------------------------------------------------------------------------
# shared tools: exact linear programming, matrix games, small graphs
# ---------------------------------------------------------------------------

def simplex_max(A, b, c):
    """max c.x  subject to  A x <= b, x >= 0  (b >= 0), exactly, Bland's rule.
    Returns (value, x, y) with y an optimal dual solution."""
    m, n = len(A), len(c)
    T = [[F(A[i][j]) for j in range(n)] + [F(1) if k == i else F(0) for k in range(m)] + [F(b[i])]
         for i in range(m)]
    z = [-F(cj) for cj in c] + [F(0)] * (m + 1)
    basis = [n + i for i in range(m)]
    while True:
        col = next((j for j in range(n + m) if z[j] < 0), None)
        if col is None:
            break
        row, best = None, None
        for i in range(m):
            if T[i][col] > 0:
                r = T[i][-1] / T[i][col]
                if best is None or r < best or (r == best and basis[i] < basis[row]):
                    best, row = r, i
        assert row is not None, 'unbounded'
        p = T[row][col]
        T[row] = [v / p for v in T[row]]
        Tr = T[row]
        for i in range(m):
            f = T[i][col]
            if i != row and f != 0:
                T[i] = [a - f * bb for a, bb in zip(T[i], Tr)]
        f = z[col]
        z = [a - f * bb for a, bb in zip(z, Tr)]
        basis[row] = col
    x = [F(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = T[i][-1]
    return z[-1], x, z[n:n + m]


def game_value(M):
    """Value of the matrix game M (positive value; row player = Blue maximises,
    column player = Red minimises).  Returns (v, blue strategy, red strategy)."""
    m, n = len(M), len(M[0])
    val, red, blue = simplex_max(M, [1] * m, [1] * n)
    v = 1 / val
    return v, [t * v for t in blue], [t * v for t in red]


def solve(A, b):
    """Exact solution of a nonsingular square system."""
    n = len(A)
    M = [[F(x) for x in row] + [F(bb)] for row, bb in zip(A, b)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for r in range(n):
            f = M[r][c]
            if r != c and f != 0:
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[r][n] for r in range(n)]


def det(A):
    n = len(A)
    M = [[F(x) for x in row] for row in A]
    d = F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return F(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            if f != 0:
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return d


INF = 10 ** 9


def dist_matrix(n, edges, directed=False):
    d = [[INF] * n for _ in range(n)]
    for i in range(n):
        d[i][i] = 0
    for a, b in edges:
        d[a][b] = 1
        if not directed:
            d[b][a] = 1
    for k in range(n):
        dk = d[k]
        for i in range(n):
            dik = d[i][k]
            if dik >= INF:
                continue
            di = d[i]
            for j in range(n):
                if dik + dk[j] < di[j]:
                    di[j] = dik + dk[j]
    return d


def cycle(n):
    return [(i, (i + 1) % n) for i in range(n)]


def path(n):
    return [(i, i + 1) for i in range(n - 1)]


def complete(n):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def complete_bipartite(m, n):
    return [(i, m + j) for i in range(m) for j in range(n)]


def _canon(n, adj):
    deg = [bin(a).count('1') for a in adj]

    def bfs(s):
        dist = [-1] * n
        dist[s] = 0
        fr = [s]
        while fr:
            nf = []
            for u in fr:
                for v in range(n):
                    if adj[u] >> v & 1 and dist[v] < 0:
                        dist[v] = dist[u] + 1
                        nf.append(v)
            fr = nf
        return dist
    inv = []
    for v in range(n):
        nb = sorted(deg[u] for u in range(n) if adj[v] >> u & 1)
        tri = sum(bin(adj[v] & adj[u]).count('1') for u in range(n) if adj[v] >> u & 1)
        inv.append((deg[v], tuple(nb), tuple(sorted(bfs(v))), tri))
    order = sorted(range(n), key=lambda v: inv[v])
    groups = []
    for v in order:
        if groups and inv[groups[-1][0]] == inv[v]:
            groups[-1].append(v)
        else:
            groups.append([v])
    best = None
    for perm in product(*[permutations(g) for g in groups]):
        p = [v for g in perm for v in g]
        code = 0
        for i in range(n):
            a = adj[p[i]]
            for j in range(i + 1, n):
                code = code << 1 | (a >> p[j] & 1)
        if best is None or code > best:
            best = code
    return (tuple(sorted(inv)), best)


_GRAPHS = {}


def connected_graphs(nmax):
    """n -> list of edge lists, one per isomorphism class of connected graphs on n vertices."""
    if not _GRAPHS:
        _GRAPHS[1] = [[0]]
    top = max(_GRAPHS)
    for n in range(top + 1, nmax + 1):
        seen = {}
        for adj in _GRAPHS[n - 1]:
            for S in range(1, 1 << (n - 1)):
                new = [adj[v] | ((S >> v & 1) << (n - 1)) for v in range(n - 1)] + [S]
                c = _canon(n, new)
                if c not in seen:
                    seen[c] = new
        _GRAPHS[n] = list(seen.values())
    return {n: [[(i, j) for i in range(n) for j in range(i + 1, n) if adj[i] >> j & 1] for adj in _GRAPHS[n]]
            for n in range(1, nmax + 1)}


# ---------------------------------------------------------------------------
# 1987_06  Chung-Graham-Saks, Dynamic search in graphs
# ---------------------------------------------------------------------------
# Cost of serving requests q_1, q_2, ... with pebble positions p_0, p_1, ...:
#   sum_i d(p_{i-1}, p_i) + d(p_i, q_i);  lambda(G) = sup over request sequences
# of the limiting optimal cost per request.
# Work function w_i(v) = least cost of serving q_1..q_i ending with the pebble at v:
#   w_i(v) = d(v, q_i) + min_u [ w_{i-1}(u) + d(u, v) ].
# w_i is 1-Lipschitz, so w_i - min w_i takes finitely many values; lambda(G) is the
# maximum mean weight of a cycle in the finite graph of normalised work functions
# (edge weight = increase of the minimum).

def work_function_graph(d):
    n = len(d)
    start = tuple([0] * n)
    idx = {start: 0}
    states = [start]
    trans = []
    i = 0
    while i < len(states):
        w = states[i]
        row = []
        for q in range(n):
            new = [d[v][q] + min(w[u] + d[u][v] for u in range(n)) for v in range(n)]
            m = min(new)
            t = tuple(x - m for x in new)
            j = idx.get(t)
            if j is None:
                j = len(states)
                idx[t] = j
                states.append(t)
            row.append((j, m, q))
        trans.append(row)
        i += 1
    return states, trans


def max_mean_cycle(trans):
    """Howard's policy iteration, exact.  trans[v] = list of (next, reward, label), nonempty."""
    S = len(trans)
    pol = [max(range(len(trans[v])), key=lambda k: trans[v][k][1]) for v in range(S)]
    while True:
        eta = [None] * S
        x = [None] * S
        color = [0] * S
        for s in range(S):
            if color[s]:
                continue
            pth = []
            v = s
            while color[v] == 0:
                color[v] = 1
                pth.append(v)
                v = trans[v][pol[v]][0]
            if color[v] == 1:
                k = pth.index(v)
                cyc = pth[k:]
                m = F(sum(trans[u][pol[u]][1] for u in cyc), len(cyc))
                i0 = cyc.index(min(cyc))
                cyc = cyc[i0:] + cyc[:i0]
                eta[cyc[0]] = m
                x[cyc[0]] = F(0)
                for u in reversed(cyc[1:]):
                    nxt = trans[u][pol[u]][0]
                    eta[u] = m
                    x[u] = trans[u][pol[u]][1] - m + x[nxt]
                rest = pth[:k]
            else:
                rest = pth
            for u in reversed(rest):
                nxt = trans[u][pol[u]][0]
                eta[u] = eta[nxt]
                x[u] = trans[u][pol[u]][1] - eta[u] + x[nxt]
            for u in pth:
                color[u] = 2
        changed = False
        for v in range(S):
            best, be = pol[v], eta[trans[v][pol[v]][0]]
            for k, (j, r, _) in enumerate(trans[v]):
                if eta[j] > be:
                    be, best = eta[j], k
            if best != pol[v]:
                pol[v] = best
                changed = True
        if changed:
            continue
        for v in range(S):
            best = pol[v]
            j0, r0, _ = trans[v][best]
            bv = r0 - eta[v] + x[j0]
            for k, (j, r, _) in enumerate(trans[v]):
                if eta[j] == eta[v]:
                    val = r - eta[v] + x[j]
                    if val > bv:
                        bv, best = val, k
            if best != pol[v]:
                pol[v] = best
                changed = True
        if not changed:
            return max(eta)


def search_value(n, edges):
    d = dist_matrix(n, edges)
    return max_mean_cycle(work_function_graph(d)[1])


def diametral_search_value(n, edges):
    """Same, when consecutive requests must be at distance diam(G)."""
    d = dist_matrix(n, edges)
    diam = max(max(r) for r in d)
    states, trans = work_function_graph(d)
    S = len(states)
    tr2 = [[(j * n + q, r, q) for (j, r, q) in trans[s] if d[last][q] == diam]
           for s in range(S) for last in range(n)]
    alive = [len(r) > 0 for r in tr2]
    ch = True
    while ch:
        ch = False
        for i in range(len(tr2)):
            if alive[i]:
                tr2[i] = [e for e in tr2[i] if alive[e[0]]]
                if not tr2[i]:
                    alive[i] = False
                    ch = True
    mp = {}
    for i in range(len(tr2)):
        if alive[i]:
            mp[i] = len(mp)
    tr3 = [[(mp[j], r, q) for (j, r, q) in tr2[i]] for i in range(len(tr2)) if alive[i]]
    return max_mean_cycle(tr3)


# G_11 (Fig. 4 of 1987_06 = Fig. 1 of 1988_02), vertices 1..11 as in 1988_02
G11 = [(1, 4), (4, 6), (6, 10), (10, 11), (11, 2), (4, 5), (5, 6), (5, 7), (7, 8), (7, 3), (8, 3), (8, 9),
       (9, 10), (9, 11)]
G11 = [(a - 1, b - 1) for a, b in G11]


def check_87_06():
    section('1987_06  Chung-Graham-Saks: dynamic search in graphs')
    # --- Lemma 11 (cycles), Lemma 10 (trees), examples of the concluding remarks
    for m in range(1, 5):
        assert search_value(2 * m + 1, cycle(2 * m + 1)) == F(m * (m + 1), 2 * m + 1)
        if m >= 2:
            assert search_value(2 * m, cycle(2 * m)) == F(m, 2)
    for n in range(2, 8):
        assert search_value(n, path(n)) == F(n - 1, 2)
        if n <= 6:
            assert search_value(n, complete(n)) == F(n - 1, n)
    c5plus = cycle(5) + [(0, 2)]
    assert search_value(5, c5plus) == F(7, 6)
    assert search_value(5, complete_bipartite(2, 3)) == 1
    assert search_value(11, G11) == F(8, 3)
    assert diametral_search_value(11, G11) == F(5, 2)
    print('   lambda(C_2m) = m/2, lambda(C_2m+1) = m(m+1)/(2m+1) for cycles up to C_9; lambda(P_n) = (n-1)/2;')
    print('   lambda(K_n) = (n-1)/n; lambda(C_5 + chord) = 7/6; lambda(K_2,3) = 1; lambda(G_11) = 8/3,')
    print('   and 5/2 when consecutive requests of G_11 must be diametral (remark (iii)).')

    # --- lambda <= lambda_LP, and lambda_LP is the value of the distance-matrix game of 1988_02
    top = 7 if SLOW else 6
    graphs = connected_graphs(top)
    strict_counts, qmax, nondiam_counts, best_ratio, qlam = {}, {}, {}, {}, {}
    smallest_strict = None
    for n in range(2, top + 1):
        strict, nondiam, q = [], 0, 1
        best_ratio[n] = F(1)
        for E in graphs[n]:
            d = dist_matrix(n, E)
            lam = max_mean_cycle(work_function_graph(d)[1])
            v = game_value(d)[0]
            ecc = [max(r) for r in d]
            diam, rad = max(ecc), min(ecc)
            assert F(diam, 2) <= lam <= v <= rad <= diam          # Lemma 9 and the LP bound
            if len(E) == n - 1:                                   # trees (Lemma 10)
                assert lam == v == F(diam, 2)
            if lam < v:
                strict.append((E, lam, v))
            best_ratio[n] = max(best_ratio[n], v / lam)
            if lam.denominator > q:
                qlam[n] = lam
            q = max(q, lam.denominator)
            if n <= 6 and diametral_search_value(n, E) < lam:
                nondiam += 1
        strict_counts[n], qmax[n], nondiam_counts[n] = len(strict), q, nondiam
        if strict and smallest_strict is None:
            smallest_strict = (n, strict)
    assert [strict_counts[n] for n in range(2, 7)] == [0, 0, 0, 0, 3]
    assert [qmax[n] for n in range(2, 7)] == [2, 3, 4, 6, 9]
    assert [nondiam_counts[n] for n in range(2, 7)] == [0, 0, 0, 0, 4]
    n0, strict = smallest_strict
    k33 = sorted(complete_bipartite(3, 3))
    assert n0 == 6 and any(len(E) == 9 and lam == 1 and v == F(7, 6) for E, lam, v in strict)
    assert sorted((lam, v) for E, lam, v in strict) == [(1, F(15, 14)), (1, F(11, 10)), (1, F(7, 6))]
    print('   all connected graphs on <= %d vertices: diam/2 <= lambda <= v = lambda_LP <= rad; trees have' % top)
    print('   lambda = v = diam/2.  lambda < lambda_LP first happens on 6 vertices, for exactly 3 graphs:')
    for E, lam, v in strict:
        print('      %d edges, lambda = %s, lambda_LP = %s' % (len(E), lam, v))
    print('   largest denominator q(n) of lambda, n = 2..6: 2, 3, 4, 6, 9; graphs where diametral request')
    print('   sequences are not extremal: none on <= 5 vertices, 4 on 6 vertices (G_11 is not the smallest).')
    assert qlam[5] == F(7, 6) and qlam[6] == F(11, 9) and best_ratio[6] == F(7, 6)
    # the pentagon with a pendant vertex: diametral requests give 3/2, the search value is 11/7
    pent = cycle(5) + [(0, 5)]
    assert search_value(6, pent) == F(11, 7) and diametral_search_value(6, pent) == F(3, 2)
    assert game_value(dist_matrix(7, complete_bipartite(3, 4)))[0] == F(6, 5)
    if SLOW:
        assert strict_counts[7] == 13 and qmax[7] == 21 and qlam[7] == F(26, 21) and best_ratio[7] == F(6, 5)
        print('   7 vertices: 13 graphs with lambda < lambda_LP; q(7) = 21 (lambda = 26/21).')

    # --- complete bipartite graphs: lambda = 1 but lambda_LP(K_n,n) = (3n-2)/(2n) -> 3/2
    for (a, b) in ((2, 2), (2, 3), (3, 3), (3, 4), (4, 4), (2, 5)):
        assert search_value(a + b, complete_bipartite(a, b)) == 1
    for n in range(2, 7):
        assert game_value(dist_matrix(2 * n, complete_bipartite(n, n)))[0] == F(3 * n - 2, 2 * n)
    # the run strategy of the note: on the first request of a run sit on it, afterwards sit on the
    # first request of the next run; cost = number of requests (+O(1)) on random sequences
    rnd = random.Random(7)
    for trial in range(200):
        a, b = rnd.randint(2, 5), rnd.randint(2, 5)
        side = lambda v: 0 if v < a else 1
        Q = [rnd.randrange(a + b) for _ in range(60)]
        runs = []
        for q in Q:
            if runs and side(runs[-1][0]) == side(q):
                runs[-1].append(q)
            else:
                runs.append([q])
        dd = lambda u, v: 0 if u == v else (1 if side(u) != side(v) else 2)
        cost, pos = 0, runs[0][0]
        for j, run in enumerate(runs):
            nxt = runs[j + 1][0] if j + 1 < len(runs) else (a if side(run[0]) == 0 else 0)
            for i, q in enumerate(run):
                new = run[0] if i == 0 else nxt
                cost += dd(pos, new) + dd(new, q)
                pos = new
        assert cost <= len(Q) + 1
    print('   lambda(K_m,n) = 1 for six small cases (and cost <= N+1 by the run strategy on 200 random')
    print('   request sequences), while lambda_LP(K_n,n) = (3n-2)/(2n) for n <= 6: K_3,3 has 1 < 7/6.')

    # --- the PG(3,5) example: 156 points, uniform weights give 279/156 > 5/3
    q = 5
    pts = []
    for vec in product(range(q), repeat=4):
        nz = next((x for x in vec if x), None)
        if nz == 1:
            pts.append(vec)
    assert len(pts) == 156
    adj = [[int(i != j and sum(a * b for a, b in zip(pts[i], pts[j])) % q == 0) for j in range(156)]
           for i in range(156)]
    degs = sorted(set(map(sum, adj)))
    iso = sum(1 for p in pts if sum(a * a for a in p) % q == 0)
    assert degs == [30, 31] and iso == 36
    assert min(31 + 2 * 124, 30 + 2 * 125) == 279
    # diameter 2: two points always have a common neighbour (their perps meet in a line)
    nb = [set(j for j in range(156) if adj[i][j]) for i in range(156)]
    assert all(adj[i][j] or nb[i] & nb[j] for i in range(156) for j in range(i))
    print('   PG(3,5) graph: 156 vertices, degrees 31 (120 vertices) and 30 (the 36 isotropic points; the')
    print('   printed "13" is 31), diameter 2, uniform weights give min column sum 279/156 > 5/3.')

    # --- Lemma 8: the printed request block S = 0 0 2 4 1 4 (2 4 1 3 0)^w z on C_5
    d = dist_matrix(5, cycle(5))

    def block_matrix(Q, allowed3=None):
        M = []
        for s in range(5):
            W = [INF] * 5
            W[s] = 0
            for i, qq in enumerate(Q, 1):
                W = [min(W[u] + d[u][v] for u in range(5)) + d[v][qq] for v in range(5)]
                if allowed3 is not None and i == 3:
                    W = [W[v] if v in allowed3 else INF for v in range(5)]
            M.append(W)
        return M
    for w in (2, 3, 5):
        for z in (0, 2):
            S = [0, 0, 2, 4, 1, 4] + [2, 4, 1, 3, 0] * w + [z]
            M = block_matrix(S)
            assert min(M[0]) == (6 * (w + 1) - 1 if z == 0 else 6 * (w + 1) + 1)
            # p_3 in {0,4} loses nothing, for every start and end position and both endings
            assert block_matrix(S, {0, 4}) == M
        assert min(block_matrix([0, 0, 2, 4, 1, 4] + [2, 4, 1, 3, 0] * w + [0], {1, 2, 3})[0]) == 6 * (w + 1)
    print('   Lemma 8: optimum of the printed block is 6(w+1)-1 for z = 0 and 6(w+1)+1 for z = 2 (as printed),')
    print('   but p_3 in {0,4} is optimal for BOTH endings (all start/end positions): the printed "one more')
    print('   than the optimal cost" in the second case does not hold for this block.')


# ---------------------------------------------------------------------------
# 1988_02  Chung-Cohen-Graham, Pursuit-evasion games on graphs
# ---------------------------------------------------------------------------

def check_88_02():
    section('1988_02  Chung-Cohen-Graham: pursuit-evasion games on graphs')
    top = 7 if SLOW else 6
    graphs = connected_graphs(top)
    fact4_fails = []
    for n in range(2, top + 1):
        for E in graphs[n]:
            d = dist_matrix(n, E)
            v = game_value(d)[0]
            ecc = [max(r) for r in d]
            is_complete = len(E) == n * (n - 1) // 2
            is_path = len(E) == n - 1 and max(sum(1 for e in E if x in e) for x in range(n)) <= 2
            if is_complete:
                assert v == F(n - 1, n)                       # Fact 2(i)
            else:
                assert 1 <= v <= min(ecc)                     # Fact 2(ii)
            assert v < max(ecc)                               # Fact 3
            if is_path:
                assert v == F(n - 1, 2)                       # Fact 4(i)
            elif v > F(n - 2, 2):                             # Fact 4(ii) ...
                fact4_fails.append((n, len(E), v))
    assert fact4_fails == [(3, 3, F(2, 3))]                   # ... fails only for the triangle
    for p in range(3, 10):
        assert game_value(dist_matrix(p, cycle(p)))[0] == F(p * p - (p % 2), 4 * p)   # Fact 1
    for p in range(4, 40):                                    # cycles (missed by the printed proof) are fine
        assert F(p * p - (p % 2), 4 * p) <= F(p - 2, 2)
    print('   Facts 1-3 and 4(i) on all connected graphs with <= %d vertices; v(C_p) = (p^2 - [p odd])/(4p), p <= 9.' % top)
    print('   Fact 4(ii), v <= (p-2)/2 for G != P_p, fails exactly once: the triangle has v = 2/3 > 1/2')
    print('   (the proof assumes a spanning tree with a vertex of degree >= 3, which cycles lack; C_p, p >= 4, obey it).')

    # Fig. 1 = G_11: support on the perimeter {1,2} gives at most 5/2, v = 8/3
    d = dist_matrix(11, G11)
    v, blue, red = game_value(d)
    assert v == F(8, 3)
    assert max(F(d[i][5] + d[i][9], 2) for i in (0, 1)) == F(5, 2)       # Red on vertices 6 and 10
    assert all(d[x][0] + d[x][1] + d[x][2] >= 8 for x in range(11))
    # Fig. 2: path 1-4-5-2 with 3 joined to 4 and 5
    fig2 = [(0, 3), (3, 4), (4, 1), (2, 3), (2, 4)]
    d = dist_matrix(5, fig2)
    assert game_value(d)[0] == F(3, 2)
    ecc = [max(r) for r in d]
    assert [i + 1 for i in range(5) if ecc[i] == min(ecc)] == [3, 4, 5]
    col = [F(d[0][j] + d[1][j], 2) for j in range(5)]          # Blue plays 1, 2 with probability 1/2
    assert min(col) == F(3, 2) and col[2] == 2                 # so Red never uses the central vertex 3
    # Fig. 3: 13-cycle 2,10,6,12,4,14,8,7,13,3,11,5,9 with centre 1 joined to 2, 3, 4
    cyc = [2, 10, 6, 12, 4, 14, 8, 7, 13, 3, 11, 5, 9]
    fig3 = [(cyc[i] - 1, cyc[(i + 1) % 13] - 1) for i in range(13)] + [(0, 1), (0, 2), (0, 3)]
    d = dist_matrix(14, fig3)
    ecc = [max(r) for r in d]
    assert [i + 1 for i in range(14) if ecc[i] == min(ecc)] == [1]
    assert game_value(d)[0] == F(14, 5)
    red = {2: F(1, 5), 3: F(2, 5), 4: F(2, 5)}
    assert max(sum(p * d[i][j - 1] for j, p in red.items()) for i in range(14)) == F(14, 5)
    blue = {5: F(3, 10), 6: F(3, 10), 7: F(2, 10), 8: F(2, 10)}
    f = [sum(p * d[i - 1][j] for i, p in blue.items()) for j in range(14)]
    assert min(f) == F(14, 5) and f[0] == 3
    assert [f[1], f[2], f[3], f[8], f[9], f[4], f[5], f[12], f[13]] == \
        [F(14, 5)] * 3 + [F(16, 5)] * 2 + [3, 3, 3, 3] and f[10] > 3 and f[11] > 3
    print('   Fig. 1: v = 8/3 > 5/2; Fig. 2: v = 3/2 and no optimal Red strategy uses the central vertex 3;')
    print('   Fig. 3: centre = {1}, v = 14/5, f(1) = 3 > 14/5 so every optimal Red strategy avoids the centre.')

    # Fig. 4 digraph: arcs 1->2, 1->3, 1->4, 4->1, 2->3, 3->4
    arcs = [(0, 1), (0, 2), (0, 3), (3, 0), (1, 2), (2, 3)]
    D = dist_matrix(4, arcs, directed=True)
    assert D == [[0, 1, 1, 1], [3, 0, 1, 2], [2, 3, 0, 1], [1, 2, 2, 0]]
    v, blue, red = game_value(D)
    assert v == F(7, 6)
    x, y = [0, F(1, 2), F(1, 6), F(1, 3)], [0, F(1, 4), F(1, 3), F(5, 12)]
    assert min(sum(x[i] * D[i][j] for i in range(4)) for j in range(4)) == F(7, 6)
    assert max(sum(D[i][j] * y[j] for j in range(4)) for i in range(4)) == F(7, 6)
    DT = [list(r) for r in zip(*D)]
    assert game_value(DT)[0] == 1
    # Fact 5 on all strongly connected digraphs with p <= 4 vertices
    for p in (2, 3, 4):
        pairs = [(i, j) for i in range(p) for j in range(p) if i != j]
        least = None
        for mask in range(1 << len(pairs)):
            A = [pairs[k] for k in range(len(pairs)) if mask >> k & 1]
            Dg = dist_matrix(p, A, directed=True)
            if any(Dg[i][j] >= INF for i in range(p) for j in range(p)):
                continue
            v = game_value(Dg)[0]
            if len(A) == len(pairs):
                assert v == F(p - 1, p)
            else:
                assert v >= F(p, p + 1)
                least = v if least is None else min(least, v)
        assert p == 2 or least == F(p, p + 1)
    print('   Fig. 4: Fetch = 7/6 with the printed strategies, Seek = 1.  Fact 5 on all strongly connected')
    print('   digraphs with p <= 4: v = 1 - 1/p for the complete digraph, otherwise v >= 1 - 1/(p+1), attained.')

    # value = 1/(sum of entries of D^{-1}) when D^{-1} 1 > 0;  trees: D^{-1} 1 = (2 - deg)/(n-1)
    mixed = {}
    for n in range(2, top + 1):
        for E in graphs[n]:
            d = dist_matrix(n, E)
            if det(d) == 0:
                continue
            u = solve(d, [1] * n)
            if len(E) == n - 1:
                deg = [sum(1 for e in E if x in e) for x in range(n)]
                assert u == [F(2 - deg[x], n - 1) for x in range(n)]
                assert sum(u) == F(2, n - 1)
                # nonnegative only for paths, strictly positive only for P_2
                assert (min(u) >= 0) == (max(deg) <= 2) and (min(u) > 0) == (n == 2)
            if min(u) > 0:
                assert game_value(d)[0] == 1 / sum(u)
                mixed[n] = mixed.get(n, 0) + 1
                # no cut vertex: deleting any vertex leaves the graph connected
                for c in range(n):
                    rest = [x for x in range(n) if x != c]
                    seen, stack = {rest[0]}, [rest[0]]
                    while stack:
                        a = stack.pop()
                        for e in E:
                            if c not in e and a in e:
                                w = e[0] + e[1] - a
                                if w not in seen:
                                    seen.add(w)
                                    stack.append(w)
                    assert len(seen) == n - 1 or n == 2
    assert [mixed[n] for n in range(2, 7)] == [1, 1, 1, 2, 4] and (not SLOW or mixed[7] == 20)
    print('   graphs with D^{-1} 1 > 0 (completely mixed game, v = det D/cof D): 1, 1, 1, 2, 4%s on 2..%d vertices,'
          % (', 20' if SLOW else '', top))
    print('   none of them with a cut vertex.')
    for n in (3, 4, 5, 6):                                    # a path: Blue on the two ends, Red in the middle
        d = dist_matrix(n, path(n))
        assert min(F(d[0][j] + d[n - 1][j], 2) for j in range(n)) == F(n - 1, 2)
        mid = [(n - 1) // 2, n // 2]
        assert max(F(d[i][mid[0]] + d[i][mid[1]], 2) for i in range(n)) == F(n - 1, 2)
    print('   D^{-1} 1 = (2 - deg)/(n-1) for every tree with <= %d vertices (sum 2/(n-1)); it is >= 0 exactly' % top)
    print('   for paths and > 0 only for P_2; on P_n Blue plays the two ends and Red the middle vertex/vertices,')
    print('   so for n >= 3 the game on a path is not completely mixed in the sense of p.160.')

    # det/cof (= 1/(sum of entries of D^-1)) is additive over blocks (Graham-Hoffman-Hosoya): glue at a vertex
    def det_cof(n, E):
        d = dist_matrix(n, E)
        dt = det(d)
        return dt, det([[x + 1 for x in r] for r in d]) - dt
    pieces = [(2, path(2)), (3, complete(3)), (4, complete(4)), (5, cycle(5)), (3, path(3)),
              (5, cycle(5) + [(0, 2)])]
    assert det_cof(2, path(2)) == (-1, -2) and det_cof(3, complete(3)) == (2, 3)
    for (n1, E1), (n2, E2) in product(pieces, repeat=2):
        d1, c1 = det_cof(n1, E1)
        d2, c2 = det_cof(n2, E2)
        for a in range(n1):
            # identify vertex a of the first piece with vertex 0 of the second
            glue = E1 + [((a if x == 0 else n1 + x - 1), (a if y == 0 else n1 + y - 1)) for x, y in E2]
            assert det_cof(n1 + n2 - 1, glue) == (d1 * c2 + d2 * c1, c1 * c2)
    bow = complete(3) + [(0, 3), (0, 4), (3, 4)]
    db, cb = det_cof(5, bow)
    assert db / cb == F(4, 3) and game_value(dist_matrix(5, bow))[0] == 1
    assert solve(dist_matrix(5, bow), [1] * 5)[0] == F(-1, 4)
    print('   det D/cof D is additive when two graphs are glued at a vertex (36 pairs, all gluing points);')
    print('   two triangles sharing a vertex: det/cof = 2/3 + 2/3 = 4/3, but the cut vertex gets weight -1/4 and v = 1.')

    # fair game: the game D - rho I has value 0 at the Perron root (numerical)
    for E, n in ((path(4), 4), (cycle(5) + [(0, 2)], 5), (G11, 11)):
        d = dist_matrix(n, E)
        x = [1.0] * n
        for _ in range(2000):
            y = [sum(d[i][j] * x[j] for j in range(n)) for i in range(n)]
            s = sum(y)
            x = [t / s for t in y]
        rho = sum(d[0][j] * x[j] for j in range(n)) / x[0]
        pay = [sum(x[i] * (d[i][j] - (rho if i == j else 0)) for i in range(n)) for j in range(n)]
        assert max(abs(t) for t in pay) < 1e-9
    print('   fair game: the normalised Perron vector equalises D - rho I at 0 (three graphs, numerically).')


# ---------------------------------------------------------------------------
# 1987_07  Tang-Golomb-Graham, comma-free codes of even word length
# ---------------------------------------------------------------------------
# Rows are words over {0,1,*}.  x, y are comparable if some column has {0,1};
# compatible if not both orientations occur.  Writing x -> y when x has 0 where y
# has 1, an admissible array is a tournament whose arcs are covered by the
# "directed bicliques" (zeros of a column) -> (ones of a column).

def cf_rel(x, y):
    a = any(p == '0' and q == '1' for p, q in zip(x, y))
    b = any(p == '1' and q == '0' for p, q in zip(x, y))
    if a and b:
        return 2
    return 1 if a else (-1 if b else 0)


def cf_admissible(words):
    return all(cf_rel(words[i], words[j]) in (1, -1) for i in range(len(words)) for j in range(i))


def max_clique(adj):
    n = len(adj)
    best = [0, []]

    def expand(R, P):
        cols, verts = [], []
        Q, c = P, 0
        while Q:
            c += 1
            X = Q
            while X:
                v = (X & -X).bit_length() - 1
                X &= ~adj[v]
                X &= ~(1 << v)
                Q &= ~(1 << v)
                verts.append(v)
                cols.append(c)
        for i in range(len(verts) - 1, -1, -1):
            if len(R) + cols[i] <= best[0]:
                return
            v = verts[i]
            R.append(v)
            NP = P & adj[v]
            if NP:
                expand(R, NP)
            elif len(R) > best[0]:
                best[0], best[1] = len(R), R[:]
            R.pop()
            P &= ~(1 << v)
    expand([], (1 << n) - 1)
    return best


def cf_t(l):
    """t(l): an optimal array may be assumed to contain 00..0 and 11..1, and then every
    other row contains both a 0 and a 1."""
    if l == 1:
        return 2
    words = [''.join(w) for w in product('01*', repeat=l) if '0' in w and '1' in w]
    n = len(words)
    adj = [0] * n
    for i in range(n):
        for j in range(i):
            if cf_rel(words[i], words[j]) in (1, -1):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    size, members = max_clique(adj)
    arr = ['0' * l, '1' * l] + [words[i] for i in members]
    assert cf_admissible(arr)
    return size + 2


def css_words(n):
    """Collins-Shor-Stembridge base words of length n^2+n+1 (Table 5)."""
    out = []
    for i in range(1, n + 1):
        w = '1'
        for j in range(1, n + 1):
            w += ('0' * (n + 1 - j) + '*' * j) if i <= j else ('*' * (n - j) + '1' * (j + 1))
        out.append(w)
    return out


def check_87_07():
    section('1987_07  Tang-Golomb-Graham: comma-free codes of even word length')
    # the brute-force definition of t(l) for l <= 3 (no normalisation)
    for l, want in ((1, 2), (2, 3), (3, 5)):
        words = [''.join(w) for w in product('01*', repeat=l)]
        adj = [0] * len(words)
        for i in range(len(words)):
            for j in range(i):
                if cf_rel(words[i], words[j]) in (1, -1):
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
        assert max_clique(adj)[0] == want == cf_t(l)
    top = 6 if SLOW else 5
    vals = [cf_t(l) for l in range(1, top + 1)]
    assert vals[:5] == [2, 3, 5, 6, 8]
    if SLOW:
        assert vals[5] == 11
    print('   t(1..%d) = %s  (Table 2 has 2, 3, 5 and ">= 6"; so t(4) = 6 exactly, t(5) = 8%s).'
          % (top, vals, ', t(6) = 11' if SLOW else '; t(6) = 11 in slow mode'))
    # f(t) of Table 1: f(2..6) = 1, 2, 3, 3, 4 follows from t(1..4) = 2, 3, 5, 6
    f = {t: next(l for l in range(1, 6) if vals[l - 1] >= t) for t in range(2, 9)}
    assert [f[t] for t in range(2, 7)] == [1, 2, 3, 3, 4] and f[7] == f[8] == 5
    # Theorem 2.3: the staircase array with t rows and t-1 columns (a transitive tournament)
    for t in range(2, 9):
        rows = ['0' * (t - 1 - i) + ('1' if i else '') + '*' * max(0, i - 1) for i in range(t)]
        assert all(len(r) == t - 1 for r in rows) and cf_admissible(rows)
        # a transitive tournament cannot do better: consecutive vertices need their own column
        assert all(sum(1 for c in range(t - 1) if rows[i][c] == '0' and rows[i + 1][c] == '1') == 1
                   for i in range(t - 1))
    # Collins-Shor-Stembridge: all cyclic shifts of n words of length l = n^2+n+1, plus 0 and 1
    for n in range(1, 7):
        l = n * n + n + 1
        base = css_words(n)
        arr = ['0' * l, '1' * l] + [w[s:] + w[:s] for w in base for s in range(l)]
        assert len(set(arr)) == n * l + 2 and cf_admissible(arr)
    assert css_words(1) == ['10*'] and css_words(2) == ['100*0**', '1*110**']
    assert cf_admissible(['000', '111', '1*0', '*01', '01*'])     # the word printed for n = 1 is 1*0
    assert css_words(3) == ['1000*00**0***', '1**1100**0***', '1**11*1110***']
    # the array printed in the text for l = 7 (1/0 at position 0, 0/* on the residues {1,2,4})
    text7 = ['100*0**', '0**1*11']
    arr = ['0' * 7, '1' * 7] + [w[s:] + w[:s] for w in text7 for s in range(7)]
    assert len(set(arr)) == 16 and cf_admissible(arr)
    # ... which is the quadratic-residue (Paley) tournament of Graham-Spencer 1971: for a prime p = 3 mod 4,
    # w = 1 at 0, 0 on the residues, * on the non-residues;  u = 0 at 0, 1 on the non-residues, * on the residues
    def paley_words(p):
        qr = {x * x % p for x in range(1, p)}
        return (''.join('1' if i == 0 else '0' if i in qr else '*' for i in range(p)),
                ''.join('0' if i == 0 else '*' if i in qr else '1' for i in range(p)))
    assert list(paley_words(7)) == text7
    for p_ in (7, 11, 19, 23, 31):
        arr = ['0' * p_, '1' * p_] + [w[s:] + w[:s] for w in paley_words(p_) for s in range(p_)]
        assert len(set(arr)) == 2 * p_ + 2 and cf_admissible(arr)
        # the 7 (p) shifts of w alone: a -> b iff b - a is a quadratic residue
        qr = {x * x % p_ for x in range(1, p_)}
        w = paley_words(p_)[0]
        sh = [w[-a:] + w[:-a] if a else w for a in range(p_)]          # sh[a] has its 1 at position a
        assert all(sh[a][a] == '1' for a in range(p_))
        assert all(cf_rel(sh[a], sh[b]) == (1 if (b - a) % p_ in qr else -1)
                   for a in range(p_) for b in range(p_) if a != b)
    arr3 = ['000', '111'] + [w[s:] + w[:s] for w in paley_words(3) for s in range(3)]
    assert not cf_admissible(arr3)                                     # QR + QR misses a residue class for p = 3
    # the addressed matrix m_ij = #{columns with 0 in row i and 1 in row j} is a tournament with multiplicities
    # of rank <= l (0/1 factorisation, 1985_03 Theorem 4); in all these arrays the rank is exactly l
    def addressed(arr):
        return [[sum(1 for c in range(len(x)) if x[c] == '0' and y[c] == '1') for y in arr] for x in arr]
    def rank(M):
        M = [[F(x) for x in r] for r in M]
        r = 0
        for c in range(len(M[0])):
            piv = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
            if piv is None:
                continue
            M[r], M[piv] = M[piv], M[r]
            for i in range(len(M)):
                if i != r and M[i][c] != 0:
                    fac = M[i][c] / M[r][c]
                    M[i] = [a - fac * b for a, b in zip(M[i], M[r])]
            r += 1
        return r
    for n in range(1, 5):
        l = n * n + n + 1
        arr = ['0' * l, '1' * l] + [w[s:] + w[:s] for w in css_words(n) for s in range(l)]
        M = addressed(arr)
        assert all((M[i][j] == 0) != (M[j][i] == 0) for i in range(len(arr)) for j in range(i))
        assert rank(M) == l
    for p_ in (7, 11, 19):
        arr = ['0' * p_, '1' * p_] + [w[s:] + w[:s] for w in paley_words(p_) for s in range(p_)]
        assert rank(addressed(arr)) == p_
    print('   the l = 7 array of the text is the Paley tournament on Z_7 (rows 1/0 at a, 0/1 on a + residues/non-')
    print('   residues); the same recipe gives 2p+2 admissible rows for p = 7, 11, 19, 23, 31 and fails for p = 3.')
    print('   addressed matrices (tournaments with multiplicities): rank exactly l for the Collins-Shor-Stembridge')
    print('   arrays n = 1..4 (86 rows, rank 21) and the Paley arrays p = 7, 11, 19.')
    print('   Collins-Shor-Stembridge words give n(n^2+n+1)+2 admissible rows for n = 1..6:')
    print('   5, 16, 41, 86, 157, 260 rows of lengths 3, 7, 13, 21, 31, 43 (so the arrays printed under')
    print('   "n=4, t(21) >= 86" and "n=5, t(31) >= 157", being 5x31 and 6x43, are those of n = 5 and n = 6).')
    # t(ml) >= m(t(l)-1)+1 is consistent with the exact values
    for l in range(1, top + 1):
        for m in range(2, top // l + 1):
            assert vals[m * l - 1] >= m * (vals[l - 1] - 1) + 1
    # Table 3 and the constants of Theorem 3.7
    from math import exp, floor
    jiggs = lambda k: 2 ** (k // 2) + k // 2
    new = lambda k: floor((k / 2) ** (log(k / 2) / 0.71)) + k // 2
    assert [jiggs(k) for k in (8, 10, 20)] == [20, 37, 1034] and [new(k) for k in (8, 10, 20)] == [18, 43, 1760]
    assert abs(new(30) / 3.06e4 - 1) < 0.01 and abs(jiggs(30) / 3.28e4 - 1) < 0.01
    worse = [k for k in range(8, 60, 2) if new(k) > jiggs(k)]
    assert worse == list(range(10, 30, 2))
    q = lambda t: 4 + log(t / 6) / log(2)
    T0 = lambda c: max(t for t in range(100000, 260000) if q(t) >= exp(sqrt(c * log(t))))
    assert T0(0.71) == 208562 and T0(0.72) == 132282          # printed: 132,284
    assert round(exp(log(4) ** 2 / 0.71)) == 15 and round(exp(log(5) ** 2 / 0.71)) == 38      # l^(log l/0.71)
    print('   Table 3 reproduced; the new bound is weaker than Jiggs\' for k = 10, 12, ..., 28 and stronger for')
    print('   k = 8 and k >= 30.  T_0(0.71) = 208562 as printed; T_0(0.72) = 132282 (printed 132,284).')


# ---------------------------------------------------------------------------
# 1987_08  Graham, A similarity measure for graphs (expository)
# ---------------------------------------------------------------------------

def all_graphs_by_edges(n, e):
    """isomorphism classes of graphs with n vertices and e edges (brute force, small n)."""
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    seen = set()
    out = []
    for E in combinations(pairs, e):
        deg = [0] * n
        for a, b in E:
            deg[a] += 1
            deg[b] += 1
        key = None
        for perm in permutations(range(n)):
            code = tuple(sorted((min(perm[a], perm[b]), max(perm[a], perm[b])) for a, b in E))
            if key is None or code < key:
                key = code
        if key not in seen:
            seen.add(key)
            out.append((E, max(deg)))
    return out


def check_87_08():
    section('1987_08  Graham: a similarity measure for graphs')
    # Fig. 8: a d-rayed star is (n,e)-unavoidable iff e > n(d-1)/2
    g45 = all_graphs_by_edges(4, 5)
    assert len(g45) == 1 and g45[0][1] >= 3
    g44 = all_graphs_by_edges(4, 4)
    assert any(md < 3 for E, md in g44)                       # C_4: the box title "(n, n(d-1)/2)" is off by one
    if SLOW:
        g610 = all_graphs_by_edges(6, 10)
        assert len(g610) == 15 and all(md >= 4 for E, md in g610)
        g612 = all_graphs_by_edges(6, 12)
        assert any(md == 4 for E, md in g612)
        print('   15 graphs with 6 vertices and 10 edges (the caption says "all four"), each with a vertex of')
        print('   degree >= 4; the octahedron (6 vertices, 12 edges) has none of degree 5.')
    assert 2 * 10 > 6 * 3 and 2 * 12 == 6 * 4
    # arithmetic of the Fig. 7 example and of the greedy bound
    for k in range(1, 30):
        assert F(3 * k * (3 * k - 1), 2) + F(3 * k * (3 * k + 1), 2) == 9 * k * k
        assert 2 * F(3 * k * (3 * k - 1), 2) != 9 * k * k
        assert F(3, 4) * k * (3 * k - 1) + F(3, 2) * k * (3 * k + 1) == F(3, 4) * (9 * k * k + k)
    # greedy removal: the edge density x_j (in units of C(n,2)) obeys x_{j+1} <= x_j - x_j^2, and
    # x -> x - x^2 is increasing on [0, 1/2], so x_j <= 1/(j+1) follows from f(1/(j+1)) <= 1/(j+2)
    for j in range(1, 2000):
        x = F(1, j + 1)
        assert x - x * x <= F(1, j + 2)
    # k common subgraphs + at most n(n-1)/(2k) single edges: about sqrt(2) n parts at k = n/sqrt(2)
    for n in (50, 200, 1000):
        best = min(k + n * (n - 1) / (2 * k) for k in range(1, 3 * n))
        assert abs(best / n - sqrt(2)) < 0.03
    print('   (4,5)-unavoidability of the 3-star; C_4 shows the box title of Fig. 8 needs "more than n(d-1)/2 edges";')
    print('   Fig. 7: 3k(3k-1)/2 + 3k(3k+1)/2 = 9k^2; greedy removal leaves a fraction <= 1/(j+1) of the edges after j steps.')


# ---------------------------------------------------------------------------
# 1987_09  Frankl-Graham, The Radon transform on abelian groups
# ---------------------------------------------------------------------------

def cyclotomic(m, _cache={}):
    """Phi_m as a list of integer coefficients, low degree first."""
    if m in _cache:
        return _cache[m]
    num = [-1] + [0] * (m - 1) + [1]
    for dd in range(1, m):
        if m % dd == 0:
            den = cyclotomic(dd)
            quo = [0] * (len(num) - len(den) + 1)
            num = num[:]
            for i in range(len(quo) - 1, -1, -1):
                quo[i] = num[i + len(den) - 1] // den[-1]
                for j, c in enumerate(den):
                    num[i + j] -= quo[i] * c
            assert not any(num)
            num = quo
    _cache[m] = num
    return num


def power_residues(m):
    """R[j] = coefficient vector of x^j mod Phi_m, j = 0..m-1."""
    phi = cyclotomic(m)
    deg = len(phi) - 1
    R = []
    cur = [1] + [0] * (deg - 1) if deg > 0 else []
    for j in range(m):
        R.append(tuple(cur))
        nxt = [0] + cur                                     # multiply by x
        top = nxt[deg]
        cur = [nxt[i] - top * phi[i] for i in range(deg)]
    return R


def lcm(a, b):
    return a * b // gcd(a, b)


def radon_census(moduli, direct_rank=False):
    """For the group Z_{n1} x ... x Z_{nk}: number of nonempty subsets B that are not unique
    inversion sets, and number that are uniformly distributed modulo some maximal subgroup."""
    elems = list(product(*[range(n) for n in moduli]))
    size = len(elems)
    N = 1
    for n in moduli:
        N = lcm(N, n)
    chars = {}
    for dvec in elems:
        if not any(dvec):
            continue
        ex = [sum(di * bi * (N // n) for di, bi, n in zip(dvec, b, moduli)) % N for b in elems]
        g = N
        for e in ex:
            g = gcd(g, e)
        m = N // g                                           # order of the character
        j = tuple((e // g) % m for e in ex)
        # one representative of each cyclic subgroup of the dual group
        key = min(tuple((u * t) % m for t in j) for u in range(1, m) if gcd(u, m) == 1)
        chars[key] = m
    prime_chars = [(j, m) for j, m in chars.items() if all(m % p for p in range(2, m))]
    other_chars = [(j, m) for j, m in chars.items() if not all(m % p for p in range(2, m))]
    full = 1 << size

    def zero_sets(j, m):
        R = power_residues(m)
        zero = [0] * len(R[0])
        vec = [None] * full
        vec[0] = tuple(zero)
        res = bytearray(full)
        for mask in range(1, full):
            low = (mask & -mask).bit_length() - 1
            prev = vec[mask & (mask - 1)]
            r = R[j[low]]
            v = tuple(a + b for a, b in zip(prev, r))
            vec[mask] = v
            if not any(v):
                res[mask] = 1
        return res
    ud = bytearray(full)
    for j, m in prime_chars:
        # uniformly distributed modulo the kernel: the m coset counts are equal
        z = zero_sets(j, m)
        for mask in range(1, full):
            if z[mask]:
                ud[mask] = 1
        if size <= 9:                                       # the definition itself, on small groups
            for mask in range(1, full):
                cnt = [0] * m
                for b in range(size):
                    if mask >> b & 1:
                        cnt[j[b]] += 1
                assert (len(set(cnt)) == 1) == bool(z[mask])
    non = bytearray(ud)
    for j, m in other_chars:
        z = zero_sets(j, m)
        for mask in range(1, full):
            if z[mask]:
                non[mask] = 1
    if direct_rank:
        idx = {e: i for i, e in enumerate(elems)}
        for mask in range(1, full):
            B = [elems[b] for b in range(size) if mask >> b & 1]
            M = [[0] * size for _ in range(size)]
            for a in elems:
                for b in B:
                    M[idx[a]][idx[tuple((x + y) % n for x, y, n in zip(a, b, moduli))]] = 1
            assert (det(M) == 0) == bool(non[mask])
    n_non = sum(non) - 0
    n_ud = sum(ud)
    witness = next((mask for mask in range(1, full) if non[mask] and not ud[mask]), None)
    w = None if witness is None else [elems[b] for b in range(size) if witness >> b & 1]
    return n_non, n_ud, w


def check_87_09():
    section('1987_09  Frankl-Graham: the Radon transform on abelian groups')
    good = [((2, 2, 2), True), ((3, 3), False), ((5,), True), ((7,), True), ((6,), True), ((10,), False),
            ((14,), False), ((15,), False)]
    bad = [(4,), (8,), (9,), (2, 4), (12,), (2, 6)]
    if SLOW:
        good += [((2, 2, 2, 2), False)]
        bad += [(16,), (4, 4), (2, 8), (2, 2, 4), (18,)]
    for moduli, direct in good:
        n_non, n_ud, w = radon_census(moduli, direct_rank=direct)
        assert n_non == n_ud and w is None
        print('   %-12s nonempty subsets that are not unique inversion sets: %6d = uniformly distributed mod a maximal subgroup'
              % ('Z_' + 'x'.join(map(str, moduli)), n_non))
    for moduli in bad:
        n_non, n_ud, w = radon_census(moduli, direct_rank=(moduli in ((4,), (8,), (2, 4))))
        assert n_non > n_ud and w is not None
        print('   %-12s %6d not unique, only %6d uniformly distributed; e.g. B = %s'
              % ('Z_' + 'x'.join(map(str, moduli)), n_non, n_ud, [b[0] if len(b) == 1 else b for b in w]))
    print('   => Theorem 1.1 holds on Z_2^3, Z_3^2, Z_5, Z_7 and on Z_pq = Z_6, Z_10, Z_14, Z_15 (Problem 2.4, Cameron),')
    print('      and fails on every other group tried, as the paper asserts.')
    # the Z_30 example: B = {0,15} u {1,11,21}; dimension of the image = number of non-vanishing characters
    B = [0, 1, 11, 15, 21]
    nonzero = 0
    for dd in range(30):
        m = 30 // gcd(30, dd)
        if m == 1:
            nonzero += 1
            continue
        R = power_residues(m)
        v = [0] * len(R[0])
        for b in B:
            r = R[(dd * b // (30 // m)) % m]
            v = [a + c for a, c in zip(v, r)]
        nonzero += any(v)
    assert nonzero == 20
    M = [[1 if (j - i) % 30 in B else 0 for j in range(30)] for i in range(30)]
    rank = 0
    Mf = [[F(x) for x in r] for r in M]
    for c in range(30):
        p = next((r for r in range(rank, 30) if Mf[r][c] != 0), None)
        if p is None:
            continue
        Mf[rank], Mf[p] = Mf[p], Mf[rank]
        for r in range(30):
            if r != rank and Mf[r][c] != 0:
                f = Mf[r][c] / Mf[rank][c]
                Mf[r] = [a - f * b for a, b in zip(Mf[r], Mf[rank])]
        rank += 1
    assert rank == 20
    for p in (2, 3, 5):                                      # not uniformly distributed mod any maximal subgroup
        assert len(set(sum(1 for b in B if b % p == j) for j in range(p))) > 1
    print('   Z_30, B = {0,1,11,15,21}: rank 20 (as printed), not uniformly distributed mod 2, 3 or 5.')
    # Problem 2.5 for Z_pq, the reader's argument: Phi_pq | g (0/1 coefficients) forces the 0/1 array
    # e(a,b) on Z_p x Z_q to be constant along one of the two directions.
    for p, q in ((2, 3), (2, 5), (3, 5), (2, 7)):
        n = p * q
        R = power_residues(n)
        zero = tuple([0] * len(R[0]))
        vec = {0: zero}
        cnt = 0
        for mask in range(1, 1 << n):
            low = (mask & -mask).bit_length() - 1
            v = tuple(a + b for a, b in zip(vec[mask & (mask - 1)], R[low]))
            vec[mask] = v
            if v == zero:
                cnt += 1
                S = set(i for i in range(n) if mask >> i & 1)
                union_q = all(((i + q) % n in S) for i in S)   # union of cosets of the subgroup of order p
                union_p = all(((i + p) % n in S) for i in S)   # union of cosets of the subgroup of order q
                assert union_p or union_q
        assert cnt == 2 ** p + 2 ** q - 3
    print('   Z_pq (pq = 6, 10, 15, 14): the nonempty 0/1 polynomials divisible by Phi_pq are exactly the')
    print('   2^p + 2^q - 3 unions of cosets of one of the two subgroups, so Phi_p or Phi_q divides them too.')
    # random subsets of Z_p^n: expected number of maximal subgroups modulo which B is uniformly distributed
    def expected(p, n):
        m = p ** (n - 1)
        return F((p ** n - 1) // (p - 1) * sum(comb(m, k) ** p for k in range(m + 1)), 2 ** (p * m))
    e3 = [float(expected(3, n)) for n in range(2, 7)]
    assert abs(e3[-1] - sqrt(3) / pi) < 2e-3 and all(a < b < sqrt(3) / pi for a, b in zip(e3, e3[1:]))
    e2 = [float(expected(2, n)) for n in range(2, 11)]
    assert all(b > a for a, b in zip(e2, e2[1:])) and e2[-1] > 20
    e5 = [float(expected(5, n)) for n in range(1, 5)]
    assert all(b < a for a, b in zip(e5[1:], e5[2:])) and e5[-1] < 1e-2
    print('   random B in Z_p^n, expected number of "balanced" maximal subgroups: p = 2 grows (%.1f at n = 10);'
          % e2[-1])
    print('   p = 3 tends to sqrt(3)/pi = %.4f (n = 2..6: %s); p = 5 tends to 0 (%.4f at n = 4).'
          % (sqrt(3) / pi, ', '.join('%.4f' % a for a in e3), e5[-1]))


# ---------------------------------------------------------------------------
# 1988_01  Chung-Furedi-Garey-Graham, fractional covering number of hypergraphs
# ---------------------------------------------------------------------------

def tau_star(edges, nv=None):
    """tau* = nu*: max total weight on edges with every vertex carrying at most 1.
    Returns (value, matching weights, cover weights)."""
    if nv is None:
        nv = 1 + max(max(e) for e in edges)
    M = [[1 if x in e else 0 for e in edges] for x in range(nv)]
    return simplex_max(M, [1] * nv, [1] * len(edges))


def H2(k):
    """Example 3.2: 4k+2 edges; returns edges, printed matching, printed cover."""
    N = 2 ** (k + 1) - 1
    x = lambda i: i - 1                     # x_1..x_3k
    a = lambda i: 3 * k + i - 1             # a_1..a_k
    e0, e1 = 4 * k, 4 * k + 1
    edges, lam = [], []
    for i in range(1, k + 1):
        edges.append({x(3 * i - 2), a(i)}); lam.append(F(2 ** (k - i), N))              # A_{2i-1}
        edges.append({x(3 * i - 1), a(i)}); lam.append(F(N - 2 ** (k - i), N))          # A_{2i}
        edges.append({x(3 * i - 2), x(3 * i - 1), x(3 * i)}); lam.append(F(2 ** (k - i), N))   # B_{2i-1}
        if i <= k - 1:
            edges.append({x(3 * i), x(3 * i + 1)}); lam.append(F(N - 2 ** (k - i), N))  # B_{2i}
    edges.append({x(1), x(3 * k), e1}); lam.append(F(N - 2 ** k, N))                    # B_0
    edges.append({x(3 * k), e0}); lam.append(F(2 ** k - 1, N))                          # E_0
    edges.append({e0, e1}); lam.append(F(2 ** k, N))                                    # E_1
    t = [None] * (4 * k + 2)
    for i in range(1, k + 1):
        t[a(i)] = F(N - 2 ** (i - 1), N)
        t[x(3 * i - 2)] = t[x(3 * i - 1)] = F(2 ** (i - 1), N)
        t[x(3 * i)] = F(N - 2 ** i, N)
    t[e1], t[e0] = F(2 ** k - 1, N), F(2 ** k, N)
    return edges, lam, t


def H3(k):
    """Example 3.3: 2k-1 edges on x_1..x_k, y_1..y_k."""
    x = lambda i: i - 1
    y = lambda i: k + i - 1
    edges, w = [], []
    for i in range(1, k):
        wi = F(1, 3) + F((-1) ** (i - 1), 3 * 2 ** i)
        edges.append({x(i), y(i), x(i + 1)}); w.append(wi)
        edges.append({x(i), y(i), y(i + 1)}); w.append(wi)
    edges.append({x(k), y(k)}); w.append(F(2, 3) + F((-1) ** (k - 1), 3 * 2 ** (k - 1)))
    t = [None] * (2 * k)
    for i in range(1, k + 1):
        t[x(i)] = t[y(i)] = F(1, 3) + F((-1) ** (k - i), 3 * 2 ** (k + 1 - i))
    return edges, w, t


def feasible(edges, w, t):
    nv = len(t)
    return (min(w) >= 0 and min(t) >= 0
            and all(sum(w[j] for j, e in enumerate(edges) if v in e) <= 1 for v in range(nv))
            and all(sum(t[v] for v in e) >= 1 for e in edges))


def band_hypergraph(n):
    """edges {i-1, i, i+2} cut down to {0..n-1}, i = 0..n-1."""
    return [set(v for v in (i - 1, i, i + 2) if 0 <= v < n) for i in range(n)]


def band_solve(n, transpose=False):
    """Solve A u = 1 exactly for the 0/1 matrix A (rows = edges, columns = vertices) of the band hypergraph."""
    A = [[0] * n for _ in range(n)]
    for i, e in enumerate(band_hypergraph(n)):
        for v in e:
            if transpose:
                A[v][i] = 1
            else:
                A[i][v] = 1
    # no pivoting is needed: the leading k x k minor is the matrix of B_k (determinant a(k) > 0)
    p, q = (2, 1) if transpose else (1, 2)                  # lower and upper bandwidth
    M = [[F(x) for x in row] for row in A]
    rhs = [F(1)] * n
    for c in range(n):
        pv = M[c][c]
        assert pv != 0
        for r in range(c + 1, min(n, c + p + 1)):
            if M[r][c] != 0:
                f = M[r][c] / pv
                for k in range(c, min(n, c + q + 1)):
                    M[r][k] -= f * M[c][k]
                rhs[r] -= f * rhs[c]
    sol = [F(0)] * n
    for c in range(n - 1, -1, -1):
        sol[c] = (rhs[c] - sum(M[c][k] * sol[k] for k in range(c + 1, min(n, c + q + 1)))) / M[c][c]
    assert all(sum(A[r][c] * sol[c] for c in range(n)) == 1 for r in range(n))
    return sol


def check_88_01():
    section('1988_01  Chung-Furedi-Garey-Graham: fractional covering number of hypergraphs')
    # Examples 3.2 and 3.3 with the printed matchings and covers
    for k in range(1, 6):
        edges, lam, t = H2(k)
        N = 2 ** (k + 1) - 1
        assert len(edges) == 4 * k + 2 and feasible(edges, lam, t)
        assert sum(lam) == sum(t) == 2 * k + F(2 ** k, N)
        if k <= 3:
            assert tau_star(edges)[0] == 2 * k + F(2 ** k, N)
    for k in range(2, 9):
        edges, w, t = H3(k)
        val = F(2 * k, 3) + F(2, 9) + F((-1) ** (k - 1), 9 * 2 ** (k - 1))
        assert len(edges) == 2 * k - 1 and feasible(edges, w, t) and sum(w) == sum(t) == val
        assert val.denominator == 2 ** (k - 1) and val.numerator % 2 == 1
        if k <= 5:
            assert tau_star(edges)[0] == val
    print('   Example 3.2: tau* = 2k + 2^k/(2^(k+1)-1), k <= 5; Example 3.3: tau* = 2k/3 + 2/9 + (-1)^(k-1)/(9 2^(k-1)),')
    print('   an odd integer over 2^(k-1), k <= 8 (printed matchings and covers are feasible and equal).')
    # Theorem 3.1: fractional parts of the unions
    frac = lambda q: q - (q.numerator // q.denominator)
    t3 = lambda k: F(2 * k, 3) + F(2, 9) + F((-1) ** (k - 1), 9 * 2 ** (k - 1))
    t2 = lambda k: 2 * k + F(2 ** k, 2 ** (k + 1) - 1)
    phi = lambda b: sum(1 for i in range(1, b + 1) if gcd(i, b) == 1)
    for a in range(0, 9):
        base = 9 * t3(a + 1) if a % 2 == 0 else 18 * t3(a + 2)
        assert frac(base) == F(1, 2 ** a) % 1
    for b in range(3, 40, 2):
        mult = 2 * (2 ** phi(b) - 1) // b
        assert (2 ** phi(b) - 1) % b == 0 and frac(mult * t2(phi(b) - 1)) == F(1, b)
    print('   Theorem 3.1: 9 H3(a+1) (a even) or 18 H3(a+2) (a odd) has fractional part 2^-a, and')
    print('   2((2^phi(b)-1)/b) H2(phi(b)-1) has fractional part 1/b (odd b < 40).')
    # Fig. 2 and Proposition 4.4
    fig2 = [(['1'], F(1)), (['1110', '1101', '1011', '0111'], F(4, 3)), (['110', '101', '011'], F(3, 2)),
            (['1100', '1010', '1001', '0111'], F(5, 3)),
            (['11000', '10110', '01110', '10101', '01011'], F(7, 4)),
            (['11000', '10100', '01110', '01101', '10011'], F(9, 5)), (['10', '01'], F(2))]
    for rows, val in fig2:
        edges = [set(i for i, c in enumerate(r) if c == '1') for r in rows]
        assert tau_star(edges, len(rows[0]))[0] == val
    # every hypergraph of rank <= 3 with at most 5 edges on 5 vertices (antichains suffice: an edge
    # containing another edge is redundant for covering)
    sets = [frozenset(c) for r in (1, 2, 3) for c in combinations(range(5), r)]
    memo = {}
    values = set()
    dmax = {}
    crit_checked = 0

    def val_of(fam):
        if fam not in memo:
            memo[fam] = tau_star([set(e) for e in fam], 5)[0]
        return memo[fam]
    for m in range(1, 6):
        for fam in combinations(sets, m):
            if any(a < b or b < a for a, b in combinations(fam, 2)):
                continue
            # normalise a little: the used vertices form an initial segment
            used = set().union(*fam)
            if used != set(range(len(used))):
                continue
            v = val_of(fam)
            values.add(v)
            dmax[m] = max(dmax.get(m, 1), v.denominator)
            assert v == 1 or v * 3 * log(3) >= 2 * log(v.denominator)            # Theorem 4.1 (r = 3)
            if m >= 2 and all(val_of(tuple(x for x in fam if x != e)) < v for e in fam):
                crit_checked += 1
                assert m <= len(used) and m <= 3 * v                             # Lemmas 4.2 and 4.3
    assert sorted(v for v in values if v <= 2) == [1, F(4, 3), F(3, 2), F(5, 3), F(7, 4), F(9, 5), 2]
    assert [dmax[m] for m in range(1, 6)] == [1, 1, 2, 3, 5]
    print('   Fig. 2 values reproduced.  All antichains of <= 5 edges of size <= 3 on 5 points: the values <= 2')
    print('   are exactly 1, 4/3, 3/2, 5/3, 7/4, 9/5, 2 (Proposition 4.4); Lemmas 4.2, 4.3 hold for the %d' % crit_checked)
    print('   tau*-critical ones; largest denominators with 1..5 edges: 1, 1, 2, 3, 5.')
    # Remark 5.3: the band hypergraph with edges {i-1, i, i+2}
    nar = [1, 1, 1]
    while len(nar) < 130:
        nar.append(nar[-1] + nar[-3])
    top = 120 if SLOW else 60
    full, beat, best_ratio, worst_cof = [], [], 0, 1
    record = {}
    for n in range(7, top + 1):
        t = band_solve(n)
        w = band_solve(n, transpose=True)
        assert min(t) > 0 and min(w) > 0 and sum(t) == sum(w)        # so tau* = sum(t), certified both ways
        val = sum(t)
        assert nar[n] % val.denominator == 0
        cof = nar[n] // val.denominator
        worst_cof = max(worst_cof, cof)
        if cof == 1:
            full.append(n)
        if val.denominator ** 2 > 2 ** n:
            beat.append(n)
        record[n] = val
        if n <= 14:
            assert tau_star(band_hypergraph(n), n)[0] == val
            # det of the incidence matrix (rows = edges, columns = vertices) is Narayana's number a(n)
            inc = [[1 if v in e else 0 for v in range(n)] for e in band_hypergraph(n)]
            assert abs(det(inc)) == nar[n]
            # 3-uniform version: pad the three short edges with private new vertices (tau* does not change)
            padded, nxt = [], n
            for e in band_hypergraph(n):
                e = set(e)
                while len(e) < 3:
                    e.add(nxt)
                    nxt += 1
                padded.append(e)
            assert nxt == n + 3 and all(len(e) == 3 for e in padded) and tau_star(padded, nxt)[0] == val
    assert record[14] == F(650, 129) and record[30] == F(606509, 58425) and record[57].denominator == 1773314929
    assert beat[0] == 14 and 57 in beat and 1773314929 ** 2 > 21 * 2 ** 57
    assert len(full) >= (top - 6) // 2
    # against Example 3.3 itself (2k-1 <= n edges, denominator 2^(k-1) = 2^((n-1)/2) for odd n)
    assert 6.6 < record[57].denominator / 2 ** 28 < 6.61
    ratios = {n: record[n].denominator / 2 ** (n / 2) for n in record}
    nbest = max(ratios, key=ratios.get)
    assert (nbest, round(ratios[nbest], 2)) == ((120, 44.20) if SLOW else (57, 4.67)), (nbest, ratios[nbest])
    if SLOW:
        assert record[120].denominator == nar[120] and 88 < nar[120] / 2 ** 59 < 89
    rate = log(record[57].denominator) / 57
    assert rate > 0.373 > log(2) / 2 + 0.026
    rho = max(x for x in [1.4 + i * 1e-6 for i in range(100000)] if x ** 3 - x ** 2 - 1 < 0)
    assert abs(rho - 1.465571) < 1e-5 and rho > sqrt(2)
    print('   band hypergraph B_n (edges {i-1,i,i+2} in {0..n-1}), 7 <= n <= %d: the all-tight cover and matching are' % top)
    print('   positive, so tau*(B_n) = 1^T A^-1 1; its denominator divides the Narayana number a(n) (a(n) = a(n-1) + a(n-3),')
    print('   growth 1.46557 > sqrt 2) and equals it for %d of the %d values (largest cofactor %d).' % (len(full), top - 6, worst_cof))
    print('   denominator > 2^(n/2) first at n = 14 (650/129) and for %d values of n <= %d; n = 57: 1773314929 = 4.67 x 2^28.5,' % (len(beat), top))
    print('   ln(denominator)/n = %.4f against ln(sqrt 2) = 0.3466.' % rate)
    print('   against Example 3.3 with at most 57 edges (denominator 2^28): 6.6 times larger%s.'
          % ('; n = 120: denominator a(120) = 44.2 x 2^60, 88 times that of Example 3.3' if SLOW else ''))
    print('   the three short edges can be padded with private vertices: the 3-uniform version has the same tau* (n <= 14).')
    # Hadamard's 3^(n/2) is not the truth for determinants either, and large determinants need not give large
    # denominators: the Fano plane has determinant 24 (24^(1/7) = 1.5746 > 1.4656) but tau* = 7/3
    fano = [{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}]
    assert abs(det([[1 if v in e else 0 for v in range(7)] for e in fano])) == 24
    assert tau_star(fano, 7)[0] == F(7, 3) and 1.574 < 24 ** (1 / 7) < 1.575
    print('   Fano plane: determinant 24 = 1.5746^7, but tau* = 7/3.')
    # explicit hypergraphs found by hill climbing (lower bounds for d_3(n), n = 6..10)
    found = {6: ([[0, 2, 3], [2, 4, 5], [0, 4, 5], [1, 4], [0, 1, 2], [1, 3, 5]], F(15, 7)),
             7: ([[1, 6], [2, 3, 6], [2, 4, 6], [0, 3, 4], [3, 4, 5], [0, 1, 2], [0, 5, 6]], F(27, 11)),
             8: ([[1, 2, 4], [3, 4, 6], [2, 3, 7], [0, 2, 5], [1, 5, 7], [0, 7], [2, 6, 7], [1, 3, 6]], F(45, 16)),
             9: ([[0, 5, 8], [1, 3, 7], [0, 3, 6], [2, 7, 8], [5, 6, 7], [0, 1, 4], [0, 2, 5], [3, 4], [1, 6, 8]],
                 F(68, 21)),
             10: ([[3, 8, 9], [0, 7, 8], [5, 9], [4, 5, 8], [2, 6, 9], [2, 3, 4], [0, 3, 6], [1, 4, 9], [3, 6, 7],
                   [1, 2, 5]], F(112, 33))}
    for n, (edges, val) in found.items():
        assert len(edges) == n and tau_star([set(e) for e in edges], n)[0] == val
    print('   hill-climbed examples with n = 6..10 edges: tau* = 15/7, 27/11, 45/16, 68/21, 112/33,')
    print('   so d_3(n) >= 7, 11, 16, 21, 33 (Example 3.3 gives 4, 8, 8, 16, 16; the band 3, 9, 13, 19, 28).')


# ---------------------------------------------------------------------------
# 1988_03  Graham, Isometric embeddings of graphs (survey)
# ---------------------------------------------------------------------------

def sym_inertia(M):
    """(n_+, n_-, n_0) of a symmetric rational matrix by congruence diagonalisation."""
    n = len(M)
    A = [[F(x) for x in row] for row in M]
    pos = neg = zero = 0
    alive = list(range(n))
    while alive:
        p = next((i for i in alive if A[i][i] != 0), None)
        if p is None:
            pair = next(((i, j) for i in alive for j in alive if i < j and A[i][j] != 0), None)
            if pair is None:
                zero += len(alive)
                break
            i, j = pair                       # replace row/col i by i + j: diagonal becomes 2 A[i][j]
            for k in range(n):
                A[i][k] += A[j][k]
            for k in range(n):
                A[k][i] += A[k][j]
            continue
        d = A[p][p]
        if d > 0:
            pos += 1
        else:
            neg += 1
        for i in alive:
            if i != p and A[i][p] != 0:
                f = A[i][p] / d
                for k in range(n):
                    A[i][k] -= f * A[p][k]
                for k in range(n):
                    A[k][i] -= f * A[k][p]
        alive.remove(p)
    return pos, neg, zero


def check_88_03():
    section('1988_03  Graham: isometric embeddings of graphs (survey)')
    # Lemma 4.5 (Graham-Lovasz): D^{-1} = -L/2 + (2-rho)(2-rho)^T / (2(p-1)) for trees
    graphs = connected_graphs(7 if SLOW else 6)
    cnt = 0
    for p in graphs:
        for E in graphs[p]:
            if len(E) != p - 1 or p < 2:
                continue
            D = dist_matrix(p, E)
            rho = [sum(1 for e in E if x in e) for x in range(p)]
            adj = [[int((i, j) in E or (j, i) in E) for j in range(p)] for i in range(p)]
            inv = [[F((2 - rho[i]) * (2 - rho[j]), 2 * (p - 1)) + (F(adj[i][j], 2) if i != j else -F(rho[i], 2))
                    for j in range(p)] for i in range(p)]
            prod = [[sum(D[i][k] * inv[k][j] for k in range(p)) for j in range(p)] for i in range(p)]
            assert prod == [[int(i == j) for j in range(p)] for i in range(p)]
            assert det(D) == (-1) ** (p - 1) * (p - 1) * 2 ** (p - 2)          # Theorem 4.1
            cnt += 1
    print('   Lemma 4.5 and det D(T) = (-1)^(p-1) (p-1) 2^(p-2) on all %d trees with <= %d vertices.' % (cnt, max(graphs)))
    # K_{2,5} + e (= K_{1,1,5}): one positive eigenvalue but not of negative type;  K_{2,3}: n_+ = 2
    k25e = complete_bipartite(2, 5) + [(0, 1)]
    D = dist_matrix(7, k25e)
    assert sym_inertia(D)[0] == 1
    # negative type <=> the matrix (d(0,i) + d(0,j) - d(i,j)) is positive semidefinite
    G = [[D[0][i] + D[0][j] - D[i][j] for j in range(1, 7)] for i in range(1, 7)]
    assert sym_inertia(G)[1] > 0
    for m in range(2, 5):                                       # K_{2,m} + e for m < 5 is of negative type
        Dm = dist_matrix(2 + m, complete_bipartite(2, m) + [(0, 1)])
        Gm = [[Dm[0][i] + Dm[0][j] - Dm[i][j] for j in range(1, 2 + m)] for i in range(1, 2 + m)]
        assert sym_inertia(Gm)[1] == 0
    D = dist_matrix(5, complete_bipartite(2, 3))
    assert sym_inertia(D)[:2] == (2, 3)
    print('   K_2,5 + e has n_+ = 1 and is not of negative type (K_2,m + e is, for m <= 4); n_+(K_2,3) = 2, n_- = 3.')
    # Theorem 4.3 (with V^2): p points of {0,1}^(p-1); V = volume of the parallelepiped on a_k - a_1
    rnd = random.Random(3)
    nonzero = 0
    for trial in range(300):
        p = rnd.randint(2, 7)
        pts = [tuple(rnd.randint(0, 1) for _ in range(p - 1)) for _ in range(p)]
        Dm = [[sum(a != b for a, b in zip(x, y)) for y in pts] for x in pts]
        vecs = [[a - b for a, b in zip(x, pts[0])] for x in pts[1:]]
        V = det(vecs)
        assert det(Dm) == (-1) ** (p - 1) * (p - 1) * 2 ** (p - 2) * V * V
        nonzero += V != 0
    assert nonzero > 30
    print('   Theorem 4.3: det(d_H(a_i,a_j)) = (-1)^(p-1) (p-1) 2^(p-2) V^2 for p points of {0,1}^(p-1), V the')
    print('   (p-1)-dimensional volume (300 random point sets, %d non-degenerate).' % nonzero)
    # Babai-Godsil (p.148): n_+ and n_- are both (1/2 + o(1))|G| for almost all graphs.  For diameter 2,
    # D = 2(J - I) - A, and in these samples n_+(D) = 1 + #{adjacency eigenvalues < -2}: far from n/2 for small n
    seen = {}
    for n in (24, 32):
        rnd = random.Random(88)
        seen[n] = []
        for trial in range(6):
            while True:
                E = [(i, j) for i in range(n) for j in range(i + 1, n) if rnd.random() < 0.5]
                D = dist_matrix(n, E)
                if max(max(r) for r in D) == 2:
                    break
            A2 = [[(1 if D[i][j] == 1 else 0) + (2 if i == j else 0) for j in range(n)] for i in range(n)]
            pos, neg, zero = sym_inertia(D)
            assert zero == 0 and pos == 1 + sym_inertia(A2)[1]
            seen[n].append((pos, neg))
    assert sorted(set(seen[24])) == [(7, 17), (8, 16)] and sorted(set(seen[32])) == [(11, 21), (12, 20)]
    print('   six random graphs (p = 1/2, diameter 2): inertia of D is (8,16) or (7,17) on 24 vertices and (11,21) or')
    print('   (12,20) on 32 vertices; always n_+ = 1 + #{adjacency eigenvalues < -2}.')


# ---------------------------------------------------------------------------
# 1988_05  Frankl-Graham-Rodl, Quantitative theorems for regular systems of equations
# ---------------------------------------------------------------------------

def sum_free_partitions(m, k, limit=1):
    """partitions of Z_m minus {0} into k classes none of which contains x, y, x+y (mod m)."""
    colour = [None] * m
    found = []

    def ok(x, c):
        for y in range(1, m):
            if colour[y] == c or y == x:
                z = (x + y) % m
                if z and (colour[z] == c or z == x) and (colour[y] == c or y == x):
                    return False
                z = (x - y) % m                       # y + z = x with y, z in class c
                if z and colour[z] == c and colour[y] == c:
                    return False
                z = (y - x) % m                       # x + z = y
                if z and (colour[z] == c or z == x) and colour[y] == c:
                    return False
        return True

    def rec(x, used):
        if len(found) >= limit:
            return
        if x == m:
            found.append(colour[:])
            return
        for c in range(min(used + 1, k)):
            if ok(x, c):
                colour[x] = c
                rec(x + 1, max(used, c + 1))
                colour[x] = None
    rec(1, 0)
    return found


def schur_number(k):
    """largest N such that [1,N] splits into k sum-free classes."""
    best = [0]
    colour = {}

    def rec(x, used):
        best[0] = max(best[0], x - 1)
        for c in range(min(used + 1, k)):
            if all(not (colour[y] == c and colour.get(x - y) == c) for y in range(1, x)):
                colour[x] = c
                rec(x + 1, max(used, c + 1))
                del colour[x]
    rec(1, 0)
    return best[0]


def check_88_05():
    section('1988_05  Frankl-Graham-Rodl: quantitative theorems for regular systems')
    # x + y = 3z is not partition regular: last non-zero digit in base 5
    def chi(n):
        while n % 5 == 0:
            n //= 5
        return n % 5
    col = [0] + [chi(n) for n in range(1, 3001)]
    assert not any(col[x] == col[z] == col[3 * z - x] for z in range(1, 1001) for x in range(1, 3 * z))
    print('   x + y = 3z: the 4-colouring "last non-zero base-5 digit" has no monochromatic solution with z <= 1000.')
    # the base-15 colouring printed in the concluding remarks
    classes15 = [{1, 14, 5, 10}, {2, 13, 3, 12, 7, 8}, {4, 11, 6, 9}]
    bad = [(c, x, y) for c, S in enumerate(classes15) for x in S for y in S if (x + y) % 15 in S]
    assert bad and all(c == 0 for c, x, y in bad) and (0, 5, 5) in bad
    assert sum_free_partitions(15, 3) == [] and schur_number(1) == 1 and schur_number(2) == 4
    assert schur_number(3) == 13
    classes14 = [{1, 13, 4, 10}, {2, 12, 3, 11}, {5, 9, 6, 8, 7}]
    assert all((x + y) % 14 not in S for S in classes14 for x in S for y in S)
    assert sum_free_partitions(14, 3) != [] and all((x + y) % 5 not in S for S in ({1, 4}, {2, 3}) for x in S for y in S)

    def colouring(n, m, classes, levels):
        mu = 0
        while n % m == 0:
            n //= m
            mu += 1
        if mu >= levels:
            return 0
        return len(classes) * mu + 1 + next(i for i, S in enumerate(classes) if n % m in S)

    def mono(N, m, classes, levels):
        col = [0] + [colouring(n, m, classes, levels) for n in range(1, N + 1)]
        zero = other = 0
        for x in range(1, N + 1):
            for y in range(x, N - x + 1):
                if col[x] == col[y] == col[x + y]:
                    if col[x] == 0:
                        zero += 1
                    else:
                        other += 1
        return zero, other
    z15, o15 = mono(1500, 15, classes15, 2)
    z14, o14 = mono(1500, 14, classes14, 2)
    assert o15 > 0 and o14 == 0
    assert colouring(5, 15, classes15, 2) == colouring(20, 15, classes15, 2) == colouring(25, 15, classes15, 2) == 1
    # only colour 0 survives: about (N/m^L)^2/4 unordered solutions against N^2/4 in all
    total = sum(1 for x in range(1, 1501) for y in range(x, 1501 - x))
    assert z14 == sum(1 for x in range(1, 1500 // 196 + 1) for y in range(x, 1500 // 196 - x + 1))
    print('   printed base-15 classes: {+-1,+-5} is not sum-free (5 + 5 = 10; 5 + 20 = 25 is monochromatic); with two')
    print('   levels and N = 1500 there are %d monochromatic solutions of a non-zero colour.  No partition of Z_15 - {0}' % o15)
    print('   into 3 sum-free classes exists (S(3) = 13).  Z_14: {+-1,+-4}, {+-2,+-3}, {+-5,+-6,7} works: only colour 0')
    print('   is monochromatic (%d of %d solutions), i.e. a fraction m^(-2r/k) = 14^(-2r/3) = %.3f^-r, not 15^-r.'
          % (z14, total, 14 ** (2 / 3)))
    assert abs(14 ** (2 / 3) - 5.809) < 1e-3 and 15 ** (2 / 3) < 6.1 < 15
    # Fact 2 for r = 2 on small N: the least number of monochromatic solutions (compare N^2/22)
    def min_mono_schur(N):
        best = None
        for mask in range(1 << (N - 1)):
            c = [0, 0] + [(mask >> i) & 1 for i in range(N - 1)]       # colour of 1 fixed
            cnt = sum(1 for x in range(1, N + 1) for y in range(x, N - x + 1) if c[x] == c[y] == c[x + y])
            best = cnt if best is None else min(best, cnt)
        return best
    mins = [min_mono_schur(N) for N in range(4, 15 if SLOW else 13)]
    assert mins[:9] == [0, 1, 1, 2, 2, 3, 4, 5, 6]
    print('   least number of monochromatic x + y = z (x <= y) in 2-colourings of [N], N = 4..%d: %s'
          % (3 + len(mins), mins))
    # why a third canonical type is needed (Theorem 5): colour n by its 2-adic valuation
    v2 = lambda n: (n & -n).bit_length() - 1
    kinds = set()
    for z in range(2, 401):
        for x in range(1, z):
            y = z - x
            cols = (v2(x), v2(y), v2(z))
            assert len(set(cols)) == 2                       # never monochromatic, never rainbow
            if cols[0] < cols[1]:
                assert cols[2] == cols[0]
            elif cols[0] == cols[1]:
                assert cols[2] > cols[0]
    print('   x + y = z coloured by 2-adic valuation (z <= 400): every solution has exactly two colours.')


# ---------------------------------------------------------------------------
# 1988_06  Chung-Furedi-Graham-Seymour, induced subgraphs of the cube
# ---------------------------------------------------------------------------

def check_88_06():
    section('1988_06  Chung-Furedi-Graham-Seymour: induced subgraphs of the cube')
    popc = [bin(x).count('1') for x in range(1 << 16)]

    def construction(n, blocks):
        masks = [sum(1 << i for i in b) for b in blocks]
        X = set()
        for S in range(1 << n):
            contains = any(S & m == m for m in masks)
            if (popc[S] % 2 == 0) == contains:
                X.add(S)
        return X

    def max_degree(n, X):
        return max(sum(1 for i in range(n) if S ^ (1 << i) in X) for S in X)
    rows = []
    for n, sizes in ((4, [2, 2]), (6, [3, 3]), (6, [2, 2, 2]), (8, [3, 3, 2]), (9, [3, 3, 3]), (10, [3, 3, 4]),
                     (12, [3, 3, 3, 3]), (12, [4, 4, 4]), (16, [4, 4, 4, 4])):
        if n == 16 and not SLOW:
            continue
        blocks, s = [], 0
        for b in sizes:
            blocks.append(list(range(s, s + b)))
            s += b
        k = len(sizes)
        X = construction(n, blocks)
        comp = set(range(1 << n)) - X
        assert len(X) == 2 ** (n - 1) + (1 if (n + k) % 2 == 1 else -1)           # Claim 3.1
        dX, dC = max_degree(n, X), max_degree(n, comp)
        assert dX <= max(k, max(sizes)) and dC <= max(k, max(sizes))             # Proposition 3.3
        big = dX if len(X) > 2 ** (n - 1) else dC
        assert big * big >= n                                                    # Huang's theorem, numerically
        rows.append((n, sizes, len(X) - 2 ** (n - 1), dX, dC))
    for r in rows:
        print('   n = %2d, blocks %-13s |X| = 2^(n-1) %+d, max degree of G[X] = %d, of the complement = %d' % r)
    # Lemma 4.1 from Graham's 1970 edge bound W(|V|-1) <= (|V|/2) log2 |V|
    W, tot = [0], 0
    for kk in range(1, 1 << 14):
        tot += popc[kk]
        W.append(tot)
    assert all(2 * W[v - 1] <= v * log(v, 2) + 1e-9 for v in range(1, 1 << 14))
    assert all(W[2 ** j - 1] == j * 2 ** (j - 1) for j in range(1, 14))
    # ... and directly: every subgraph of Q_4 has |V| >= 2^(average degree); enough to take induced ones
    nb = [[S ^ (1 << i) for i in range(4)] for S in range(16)]
    worst = 0
    for mask in range(1, 1 << 16):
        V = popc[mask]
        e2 = sum(1 for S in range(16) if mask >> S & 1 for T in nb[S] if mask >> T & 1)
        assert e2 <= V * log(V, 2) + 1e-9 and e2 // 2 <= W[V - 1]
    print('   Lemma 4.1: |V| >= 2^(average degree) for all vertex subsets of Q_4; it is the edge bound')
    print('   e <= W(|V|-1) <= (|V|/2) log2 |V| of 1970_04 / 1975_01 (checked up to |V| = 2^14).')
    # smallest maximum degree of an induced subgraph on 2^(n-1)+1 vertices, n <= 4
    res = []
    for n in (2, 3, 4):
        best = n
        for V in combinations(range(1 << n), 2 ** (n - 1) + 1):
            Vs = set(V)
            d = max(sum(1 for i in range(n) if S ^ (1 << i) in Vs) for S in V)
            best = min(best, d)
        res.append(best)
    assert res == [2, 2, 2]
    print('   least possible maximum degree on 2^(n-1)+1 vertices: 2, 2, 2 for n = 2, 3, 4 (= ceil(sqrt n)).')


if __name__ == '__main__':
    blocks = [(name, fn) for name, fn in sorted(globals().items())
              if name.startswith('check_8') and callable(fn)]
    for name, fn in blocks:
        if ONLY and not any(a in name for a in ONLY):
            continue
        fn()
    print('\nall requested checks passed')
