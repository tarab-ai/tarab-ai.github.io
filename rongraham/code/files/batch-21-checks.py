#!/usr/bin/env python3
"""Reader computations for batch 21 (papers 1989_02 ... 1990_03).

Run:  python3 batch-21-checks.py            (all blocks, about two minutes)
      python3 batch-21-checks.py slow       (adds the longer runs)
      python3 batch-21-checks.py check_90_01 [...]   (selected blocks)
Standard library only.  Every block asserts what the notes quote and prints a
one-line summary; the file ends with "all requested checks passed".
"""
import sys, math, cmath, itertools, random
from fractions import Fraction
from functools import lru_cache

SLOW = 'slow' in sys.argv[1:]
PHI = (math.sqrt(5) - 1) / 2          # the golden ratio conjugate of 1989_08


# ---------------------------------------------------------------------------
# 1989_02  Steiner trees on a checkerboard
# ---------------------------------------------------------------------------
def _canon_labels(labels):
    m = {}
    out = []
    for x in labels:
        if x not in m:
            m[x] = len(m)
        out.append(m[x])
    return tuple(out)


def xtrees(a, b, limit=3):
    """All sets of unit cells of the a x b point array whose X's (full Steiner
    trees of the four corners of a cell) form a spanning tree of the array."""
    N = a * b
    if (N - 1) % 3:
        return []
    need = (N - 1) // 3
    cells = [(i, j) for i in range(a - 1) for j in range(b - 1)]
    occ = {}
    sols = []

    def find(x, par):
        while par[x] != x:
            x = par[x]
        return x

    def rec(idx, cnt, par):
        if len(sols) >= limit or cnt + (len(cells) - idx) < need:
            return
        if idx == len(cells):
            if cnt == need:
                sols.append(frozenset(c for c in cells if occ.get(c)))
            return
        i, j = cells[idx]
        for val in (1, 0):
            if val:
                if cnt == need or occ.get((i, j - 1)) or occ.get((i - 1, j)):
                    continue
                pts = [i * b + j, i * b + j + 1, (i + 1) * b + j, (i + 1) * b + j + 1]
                roots = [find(p, par) for p in pts]
                if len(set(roots)) < 4:
                    continue
                par2 = par[:]
                for r in roots[1:]:
                    par2[r] = roots[0]
            else:
                par2 = par
                # the point (i, j) gets its last chance to be covered here
                if not (occ.get((i - 1, j - 1)) or occ.get((i - 1, j)) or occ.get((i, j - 1))):
                    continue
                if j == b - 2 and not occ.get((i - 1, j)):
                    continue
                if i == a - 2 and not occ.get((i, j - 1)):
                    continue
                if i == a - 2 and j == b - 2:
                    continue
            occ[(i, j)] = val
            rec(idx + 1, cnt + val, par2)
            occ[(i, j)] = 0

    rec(0, 0, list(range(N)))
    return sols


def _column_transitions(m):
    """state (partition of one column of m points) -> {next state: least number of E's}"""
    cache = {}
    pieces = [('X', (i, i + 1, m + i, m + i + 1)) for i in range(m - 1)]
    pieces += [('E', (i, m + i)) for i in range(m)]
    pieces += [('E', (m + i, m + i + 1)) for i in range(m - 1)]

    def trans(state):
        if state in cache:
            return cache[state]
        best = {}
        lab0 = list(state) + [max(state) + 1 + i for i in range(m)]

        def rec(k, lab, cost):
            if k == len(pieces):
                new = lab[m:]
                keep = set(new)
                if any(x not in keep for x in lab[:m]):
                    return                      # a component would be cut off
                s = _canon_labels(new)
                if cost < best.get(s, 1 << 30):
                    best[s] = cost
                return
            kind, pts = pieces[k]
            rec(k + 1, lab, cost)
            ls = [lab[p] for p in pts]
            if len(set(ls)) == len(ls):         # no cycle
                t, s = ls[0], set(ls)
                rec(k + 1, [t if x in s else x for x in lab], cost + (kind == 'E'))

        rec(0, lab0, 0)
        cache[state] = best
        return best
    return trans


def min_edges(m, nmax):
    """e(m,n), n = 1..nmax: least number of unit edges E in a spanning tree of the
    m x n array built from X's and E's (1989_02, concluding remarks, Fig. 13)."""
    trans = _column_transitions(m)
    cur = {}
    for mask in range(1 << (m - 1)):
        lab = [0] * m
        for i in range(1, m):
            lab[i] = lab[i - 1] if (mask >> (i - 1)) & 1 else lab[i - 1] + 1
        s, c = _canon_labels(lab), bin(mask).count('1')
        cur[s] = min(c, cur.get(s, 1 << 30))
    res, one = [], tuple([0] * m)
    for n in range(1, nmax + 1):
        res.append(cur.get(one))
        nxt = {}
        for s, c in cur.items():
            for s2, c2 in trans(s).items():
                if c + c2 < nxt.get(s2, 1 << 30):
                    nxt[s2] = c + c2
        cur = nxt
    return res


class Q23:
    """elements of Q(sqrt2, sqrt3) on the basis 1, r2, r3, r6"""
    def __init__(self, a=0, b=0, c=0, d=0):
        self.v = (Fraction(a), Fraction(b), Fraction(c), Fraction(d))

    def __add__(self, o):
        return Q23(*[x + y for x, y in zip(self.v, o.v)])

    def __mul__(self, o):
        a, b, c, d = self.v
        e, f, g, h = o.v
        return Q23(a*e + 2*b*f + 3*c*g + 6*d*h, a*f + b*e + 3*c*h + 3*d*g,
                   a*g + c*e + 2*b*h + 2*d*f, a*h + d*e + b*g + c*f)


def check_89_02():
    r3 = math.sqrt(3)
    x, t, l = 1 + r3, (1 + r3) / math.sqrt(2), math.sqrt(35 + 20 * r3)
    assert abs(t - 1.93185) < 1e-5 and abs(x - 2.73205) < 1e-5 and abs(l - 8.34512) < 1e-5
    # Fig. 5: (number of X, extra pieces) and the printed lengths
    fig5 = {2: (1, '', 2.73205), 3: (2, 'EE', 7.46410), 4: (5, '', 13.66025), 5: (7, 'EEE', 22.12436),
            6: (11, 'T', 31.98441), 7: (15, 'EEE', 43.98076), 8: (21, '', 57.37307), 9: (26, 'EE', 73.03332),
            10: (30, 'L', 90.30664), 11: (39, 'EEE', 109.54998), 12: (47, 'T', 130.33824),
            13: (55, 'EEE', 153.26279), 14: (62, 'L', 177.73227)}
    wt = {'E': (1, 1.0), 'T': (2, t), 'L': (9, l)}      # (edges of the array it replaces, length)
    for n, (nx, extra, printed) in fig5.items():
        assert 3 * nx + sum(wt[c][0] for c in extra) == n * n - 1, n
        assert abs(nx * x + sum(wt[c][1] for c in extra) - printed) < 6e-6, n

    def general(n):                 # the six formulas for n = 6k + r as corrected in the note
        k, r = divmod(n, 6)
        return [(12*k*k - 1, 'T'), (12*k*k + 4*k - 1, 'EEE'), (12*k*k + 8*k - 2, 'L'),
                (12*k*k + 12*k + 2, 'EE'), (12*k*k + 16*k + 2, 'L'), (12*k*k + 20*k + 7, 'EEE')][r]
    for n in range(6, 400):
        nx, extra = general(n)
        assert 3 * nx + sum(wt[c][0] for c in extra) == n * n - 1, n     # every point is spanned
    for n in (6, 7, 9, 10, 11, 12, 13, 14):
        assert general(n) == fig5[n][:2], n
    # powers of two: the X-tree with (4^t - 1)/3 X's beats the general formula by l - 3x
    assert 0.148 < l - 3 * x < 0.150
    for tt in (2, 3, 4, 5, 6):
        n = 2 ** tt
        nx, extra = general(n) if n >= 6 else (2, 'L')
        assert extra == 'L' and nx + 3 == (n * n - 1) // 3
    # the printed formula for n = 6k, "(12k^2 - x + t)", cannot be meant: it is not even increasing in k
    # Theorem: only 2^t x 2^t arrays have X-trees -- exhaustive search, and uniqueness
    M = 13
    found = {}
    for a in range(2, M + 1):
        for b in range(a, M + 1):
            s = xtrees(a, b)
            if s:
                found[(a, b)] = len(s)
    assert found == {(2, 2): 1, (4, 4): 1, (8, 8): 1}, found
    # least number of E's: exact values e(m,n)
    NM = 26
    e = {m: min_edges(m, NM) for m in range(1, 9 if SLOW else 8)}
    for m, row in e.items():
        for n, v in enumerate(row, 1):
            assert (v - (m * n - 1)) % 3 == 0          # 3 #X + #E = mn - 1
    assert e[1] == [n - 1 for n in range(1, NM + 1)]
    assert e[2] == [n // 2 - 1 if n % 2 == 0 else (n + 1) // 2 for n in range(1, NM + 1)]
    assert e[3] == [2] * NM
    assert e[4][1:] == [{0: n // 4 - 1, 1: (n + 11) // 4, 2: (n + 2) // 4, 3: (n + 5) // 4}[n % 4]
                        for n in range(2, NM + 1)]
    assert e[5] == [(4, 3, 2)[(n - 1) % 3] for n in range(1, NM + 1)]
    assert e[6][1:] == [2] * (NM - 1)
    assert e[7][2:] == [(2, 3, 4)[(n - 3) % 3] for n in range(3, NM + 1)]
    wrong2 = [n for n in range(2, NM + 1) if e[2][n - 1] != (n - 1) // 2]
    wrong4 = [n for n in range(4, NM + 1) if e[4][n - 1] != (n - 1) // 4]
    assert wrong2 == list(range(3, NM + 1, 2)) and all(n % 4 for n in wrong4) and len(wrong4) == 17
    if SLOW:
        assert e[8][7] == 0 and e[8][8:] == [(2, 1, 3, 2, 4, 3)[(n - 9) % 6] for n in range(9, NM + 1)]
    # "any Steiner tree has length sqrt(a + b sqrt3)": false for the conjectured 6 x 6 tree 11x + t
    X, T = Q23(1, 0, 1, 0), Q23(0, Fraction(1, 2), 0, Fraction(1, 2))     # t = (r2 + r6)/2
    L = Q23(11) * X + T
    sq = L * L
    assert sq.v[1] != 0 and sq.v[3] != 0            # r2 and r6 survive in the square
    assert abs(math.sqrt(float(sq.v[0]) + float(sq.v[1]) * math.sqrt(2) + float(sq.v[2]) * r3
                         + float(sq.v[3]) * math.sqrt(6)) - 31.98441) < 1e-5
    print("check_89_02: Fig. 5 lengths and piece counts; X-trees only for 2,4,8 (sides <= %d), unique; "
          "e(m,n) for m <= %d; Fig. 13 counts wrong for 2 x odd and 4 x (n != 0 mod 4)" % (M, max(e)))


# ---------------------------------------------------------------------------
# 1989_03  A dynamic location problem for graphs
# ---------------------------------------------------------------------------
def _graph(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    D = [[None] * n for _ in range(n)]
    for s in range(n):
        D[s][s] = 0
        q = [s]
        for u in q:
            for v in adj[u]:
                if D[s][v] is None:
                    D[s][v] = D[s][u] + 1
                    q.append(v)
    return n, adj, D


def has_P2(n, adj, D):
    """(P2) of Theorem 4.1: (a) common neighbourhoods of non-adjacent vertices are empty, one
    vertex or two non-adjacent vertices; (b) every spike has an external median."""
    for u in range(n):
        for v in range(u + 1, n):
            if v not in adj[u]:
                c = sorted(adj[u] & adj[v])
                if len(c) > 2 or (len(c) == 2 and c[1] in adj[c[0]]):
                    return False
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(n):
                if c in (a, b) or D[a][c] < 2 or D[b][c] != D[a][c]:
                    continue
                m = D[a][c]
                if not ((b in adj[a]) or any(D[e][c] == m + 1 for e in adj[a] & adj[b])):
                    continue
                tot = D[a][b] + 2 * m
                if not any(y not in (a, b, c) and 2 * (D[a][y] + D[b][y] + D[c][y]) <= tot + 1
                           for y in range(n)):
                    return False
    return True


def method_B(n, adj, D):
    """Section 9 (B): the Djokovic-Winkler classes E_i; if every quotient G/(E - E_i) is a
    clique return the largest quotient order, otherwise None ('windex infinite')."""
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    par = list(range(len(edges)))

    def find(p, x):
        while p[x] != x:
            p[x] = p[p[x]]
            x = p[x]
        return x
    for i, (u, v) in enumerate(edges):
        for j in range(i + 1, len(edges)):
            a, b = edges[j]
            if D[u][a] + D[v][b] != D[u][b] + D[v][a]:
                par[find(par, i)] = find(par, j)
    classes = {}
    for i, e in enumerate(edges):
        classes.setdefault(find(par, i), set()).add(e)
    best = 0
    for cl in classes.values():
        p = list(range(n))
        for e in edges:
            if e not in cl:
                p[find(p, e[0])] = find(p, e[1])
        comps = {find(p, v) for v in range(n)}
        pairs = {frozenset((find(p, u), find(p, v))) for u, v in cl}
        if len(pairs) != len(comps) * (len(comps) - 1) // 2:
            return None
        best = max(best, len(comps))
    return best


def _clique_number(n, adj):
    best = 1
    for r in range(2, n + 1):
        if not any(all(S[j] in adj[S[i]] for i in range(r) for j in range(i + 1, r))
                   for S in itertools.combinations(range(n), r)):
            break
        best = r
    return best


def _canon_graph(n, adj):
    es = [(u, v) for u in range(n) for v in adj[u] if u < v]
    return min(tuple(sorted((min(p[u], p[v]), max(p[u], p[v])) for u, v in es))
               for p in itertools.permutations(range(n)))


def windex_census(n):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    fin, falseB = {}, {}
    for mask in range(1 << len(pairs)):
        g = _graph(n, [pairs[k] for k in range(len(pairs)) if (mask >> k) & 1])
        if any(d is None for d in g[2][0]):
            continue
        B = method_B(*g)
        if has_P2(*g):
            w = _clique_number(g[0], g[1])
            assert B == w                    # on graphs with (P2) the recipe (B) is right
            fin.setdefault(_canon_graph(g[0], g[1]), w)
        elif B is not None:
            falseB.setdefault(_canon_graph(g[0], g[1]), B)
    return fin, falseB


def _first_costs(n, D, seq):
    """f(u) = least cost of serving requests seq = a_0 ... a_k when the first location is u
    (the start is free: this is f_rho of Lemma 3.8 with the last request playing v)."""
    g = [0] * n
    for i in range(len(seq) - 2, 0, -1):
        a = seq[i + 1]
        h = [D[b][a] + g[b] for b in range(n)]
        g = [min(D[u][b] + h[b] for b in range(n)) for u in range(n)]
    return [D[u][seq[0]] + D[u][seq[1]] + g[u] for u in range(n)]


def _common_first(n, D, rho, L):
    """locations that begin an optimal response to rho.sigma for EVERY continuation sigma, |sigma| <= L"""
    S = set(range(n))
    for ln in range(L + 1):
        for sig in itertools.product(range(n), repeat=ln):
            f = _first_costs(n, D, list(rho) + list(sig))
            mn = min(f)
            S &= {u for u in range(n) if f[u] == mn}
            if not S:
                return S
    return S


def _window_ok(g, k, L):
    n, _, D = g
    return all(_common_first(n, D, rho, L) for rho in itertools.product(range(n), repeat=k + 1))


def check_89_03():
    K = lambda n: _graph(n, [(i, j) for i in range(n) for j in range(i + 1, n)])
    cyc = lambda n: _graph(n, [(i, (i + 1) % n) for i in range(n)])
    house = _graph(5, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (3, 4)])
    prism = _graph(6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)])
    K4e = _graph(4, [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])
    K23 = _graph(5, [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)])
    paw = _graph(4, [(0, 1), (1, 2), (0, 2), (2, 3)])
    P4 = _graph(4, [(0, 1), (1, 2), (2, 3)])
    # Theorem 4.1 on named graphs: (P2) and the value omega(G)
    for g, p2 in ((K(4), True), (cyc(4), True), (P4, True), (paw, True), (prism, True),
                  (cyc(5), False), (cyc(6), False), (K4e, False), (K23, False), (house, False)):
        assert has_P2(*g) == p2
    # Section 9, method (B), taken alone is wrong: C_6 and the house pass it
    assert method_B(*cyc(6)) == 2 and method_B(*house) == 3 and method_B(*prism) == 3
    assert method_B(*cyc(5)) is None and method_B(*K4e) is None and method_B(*K23) is None
    counts = {}
    for n in range(2, 7 if SLOW else 6):
        fin, falseB = windex_census(n)
        byw = {}
        for w in fin.values():
            byw[w] = byw.get(w, 0) + 1
        counts[n] = (len(fin), dict(sorted(byw.items())), len(falseB))
    assert counts[2] == (1, {2: 1}, 0) and counts[3] == (2, {2: 1, 3: 1}, 0)
    assert counts[4] == (5, {2: 3, 3: 1, 4: 1}, 0) and counts[5] == (10, {2: 4, 3: 4, 4: 1, 5: 1}, 1)
    if SLOW:
        assert counts[6] == (29, {2: 11, 3: 12, 4: 4, 5: 1, 6: 1}, 6)
    # the definition itself (Lemma 3.8): a window of k works only if every rho = a_0..a_k has a first
    # location that is optimal for every continuation
    for n in (2, 3, 4):
        assert _window_ok(K(n), n, 2) and not _window_ok(K(n), n - 1, 1)       # WX(K_n) = n
    assert _window_ok(P4, 2, 3) and not _window_ok(P4, 1, 1)
    assert _window_ok(cyc(4), 2, 3) and _window_ok(paw, 3, 2) and not _window_ok(paw, 2, 1)
    assert _window_ok(prism, 3, 1) and not _window_ok(prism, 2, 1)
    # infinite windex: the request sequences of Reductions 1-4 defeat every window tried
    tests = [(cyc(5), lambda j: [0, 2, 4] + [2, 0] * j), (K4e, lambda j: [2, 3] + [0, 1] * j),
             (K23, lambda j: [2, 3, 4] * j), (cyc(6), lambda j: [1, 0, 3] + [5, 3, 1] * j),
             (house, lambda j: [3, 2, 4] + [2, 3] * j)]
    for g, mk in tests:
        for j in range(1, 6):
            assert not _common_first(g[0], g[2], mk(j), 1)
    print("check_89_03: (P2) census of connected graphs:", counts,
          "; method (B) alone accepts C_6 (says 2) and the house (says 3), both of infinite windex")


# ---------------------------------------------------------------------------
# 1989_04  Maximal anti-Ramsey graphs and the strong chromatic number
# ---------------------------------------------------------------------------
def _chromatic_number(nv, conflicts):
    """exact chromatic number of a small conflict graph by DSATUR-style backtracking"""
    adj = [set() for _ in range(nv)]
    for u, v in conflicts:
        adj[u].add(v)
        adj[v].add(u)
    order = sorted(range(nv), key=lambda v: -len(adj[v]))
    best = [nv]
    col = {}

    def rec(i, used):
        if used >= best[0]:
            return
        if i == nv:
            best[0] = used
            return
        v = order[i]
        forb = {col[u] for u in adj[v] if u in col}
        for c in range(used + 1):
            if c not in forb:
                col[v] = c
                rec(i + 1, max(used, c + 1))
                del col[v]
    rec(0, 0)
    return best[0]


def _copies(n, edges, k, cycle):
    """edge sets of all paths (cycle=False) or cycles (cycle=True) with k vertices"""
    E = {frozenset(e) for e in edges}
    out = set()
    for seq in itertools.permutations(range(n), k):
        if seq[0] > seq[-1]:
            continue
        es = [frozenset((seq[i], seq[i + 1])) for i in range(k - 1)]
        if cycle:
            es.append(frozenset((seq[-1], seq[0])))
        if all(e in E for e in es):
            out.add(frozenset(es))
    return out


def _strong_chromatic(n, edges, k, cycle):
    """least number of colours making every copy totally multicoloured (this graph only)"""
    idx = {frozenset(e): i for i, e in enumerate(edges)}
    conf = set()
    for cp in _copies(n, edges, k, cycle):
        for a, b in itertools.combinations(sorted(idx[e] for e in cp), 2):
            conf.add((a, b))
    return _chromatic_number(len(edges), conf)


def _corner_free_max(nbits):
    """largest subset of A x A, A = GF(2)^nbits, with no (x,y), (x+w,y), (x,y+w), w != 0"""
    N = 1 << nbits
    pts = [(x, y) for x in range(N) for y in range(N)]
    idx = {p: i for i, p in enumerate(pts)}
    corners = [(idx[(x, y)], idx[(x ^ w, y)], idx[(x, y ^ w)]) for x in range(N) for y in range(N)
               for w in range(1, N)]
    at = [[] for _ in pts]
    for c in corners:
        at[max(c)].append(c)
    best = [0]
    chosen = [False] * len(pts)

    def rec(i, size):
        if size + len(pts) - i <= best[0]:
            return
        if i == len(pts):
            best[0] = size
            return
        if all(not (chosen[a] and chosen[b]) for c in at[i] for a, b in [[q for q in c if q != i]]):
            chosen[i] = True
            rec(i + 1, size + 1)
            chosen[i] = False
        rec(i + 1, size)
    rec(0, 0)
    return best[0]


def check_89_04():
    # Theorem 4.1, upper bound: K_{ceil(n/2), floor(n/2)} plus one edge uv in the larger side;
    # colours: uv; all edges at u; all edges at v; edge (a,b) gets the colour of b.
    for n in range(5, 11):
        A = list(range((n + 1) // 2))
        B = list(range((n + 1) // 2, n))
        u, v = A[0], A[1]
        edges = [(a, b) for a in A for b in B] + [(u, v)]
        colour = {frozenset((a, b)): ('u' if a == u else 'v' if a == v else ('b', b)) for a in A for b in B}
        colour[frozenset((u, v))] = 'uv'
        assert len(edges) == (n * n) // 4 + 1 and len(set(colour.values())) == n // 2 + 3
        c5 = _copies(n, edges, 5, True)
        assert c5 and all(len({colour[e] for e in cp}) == 5 for cp in c5)
        if n <= 8:
            assert _strong_chromatic(n, edges, 5, True) == n // 2 + 3      # optimal for this graph
    # Theorem 5.1 and the question "c = 1/8?": two disjoint cliques of sizes n/2 +- s, s^2 >= n/2 + 1, have more
    # than t_2(n) edges and need only C(n/2 + s, 2) = (1 + o(1)) n^2/8 colours for any cycle length;
    # the complete bipartite graph plus an edge needs about n^2/4 for C_7
    for n in range(20, 2000, 2):
        s_ = math.isqrt(n // 2 + 1) + 1
        assert math.comb(n // 2 + s_, 2) + math.comb(n // 2 - s_, 2) >= n * n // 4 + 1
    assert abs(math.comb(10 ** 6 // 2 + 708, 2) / (10 ** 12 / 8) - 1) < 0.01
    assert _strong_chromatic(7, list(itertools.combinations(range(7), 2)), 7, True) == 21
    K44 = [(a, b) for a in range(4) for b in range(4, 8)] + [(0, 1)]
    assert _strong_chromatic(8, K44, 7, True) >= 8                 # the 8 edges off u, v pairwise conflict
    # Theorem 3.2 at e = C(n,2): every triangle totally multicoloured = proper edge colouring of K_n
    for n in range(3, 8):
        es = list(itertools.combinations(range(n), 2))
        assert _strong_chromatic(n, es, 3, True) == (n if n % 2 else n - 1)
    # P_3 (two edges): proper edge colouring; P_4: also no 2-coloured path of three edges
    for n in range(4, 7):
        es = list(itertools.combinations(range(n), 2))
        assert _strong_chromatic(n, es, 3, False) == (n if n % 2 else n - 1)
        assert _strong_chromatic(n, es, 4, False) == n * (n - 1) // 2     # K_n needs all colours for P_4
    # Berkowitz's problem is the corner problem in GF(2)^n x GF(2)^n
    rng = random.Random(1)
    for nb in (1, 2, 3):
        N = 1 << nb
        for _ in range(300):
            S = {(x, y) for x in range(N) for y in range(N) if rng.random() < 0.45}
            T = {(x, y, x ^ y) for x, y in S}                       # x + y + z = 0
            berk = any((y ^ z, y, z) in T and (x, x ^ z, z) in T and x != y ^ z
                       for (x, y, _) in T for z in range(N) if z != x ^ y)
            corner = any((x ^ w, y) in S and (x, y ^ w) in S for (x, y) in S for w in range(1, N))
            assert berk == corner
    mx = {nb: _corner_free_max(nb) for nb in (1, 2)}
    assert mx == {1: 2, 2: 8}                       # = N^(3/2) for N = 4
    # N = 8: the search is too long; a seeded random greedy gives 24 > 8^(3/2) = 22.6
    rng, N, best = random.Random(7), 8, 0
    pts = [(x, y) for x in range(N) for y in range(N)]
    for _ in range(2000):
        rng.shuffle(pts)
        S = set()
        for (x, y) in pts:
            if not any(((x ^ w, y) in S and (x, y ^ w) in S) or ((x ^ w, y) in S and (x ^ w, y ^ w) in S)
                       or ((x, y ^ w) in S and (x ^ w, y ^ w) in S) for w in range(1, N)):
                S.add((x, y))
        assert not any((x ^ w, y) in S and (x, y ^ w) in S for (x, y) in S for w in range(1, N))
        best = max(best, len(S))
    assert best == 24
    mx[3] = '>= 24'
    print("check_89_04: Theorem 4.1 colouring with floor(n/2)+3 colours (optimal for that graph, n <= 8); "
          "K_3 case = chromatic index; Berkowitz = corners in GF(2)^n; largest corner-free sets", mx)


# ---------------------------------------------------------------------------
# 1989_05  Quasi-random graphs
# ---------------------------------------------------------------------------
def _matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]


def _top_eig(M, iters=300, seed=3):
    """largest |eigenvalue| of a symmetric matrix by power iteration on M^2"""
    rng = random.Random(seed)
    n = len(M)
    v = [rng.random() - 0.5 for _ in range(n)]
    lam = 0.0
    for _ in range(iters):
        w = [sum(r[j] * v[j] for j in range(n)) for r in M]
        w = [sum(r[j] * w[j] for j in range(n)) for r in M]
        nrm = math.sqrt(sum(x * x for x in w))
        lam = math.sqrt(nrm / math.sqrt(sum(x * x for x in v)))
        v = [x / nrm for x in w]
    return lam


def check_89_05():
    # Paley graphs: s(x,y) = #{z : a(x,z) = a(y,z)} without character-sum estimates
    for p in (13, 17, 29, 37, 41):
        qr = {(i * i) % p for i in range(1, p)}
        a = [[1 if (x - z) % p in qr else 0 for z in range(p)] for x in range(p)]
        for x in range(p):
            for y in range(x + 1, p):
                s = sum(1 for z in range(p) if a[x][z] == a[y][z])
                inner = sum(1 for z in range(p) if z not in (x, y) and a[x][z] == a[y][z])
                assert inner == (p - 3) // 2                       # the value printed in the paper
                assert s == (p - 3) // 2 + (0 if a[x][y] else 2)   # literal definition, z = x, y included
        # eigenvalues (p-1)/2 and (-1 +- sqrt p)/2; labelled 4-cycles from the spectrum
        eig = [sum(cmath.exp(2j * math.pi * k * r / p) for r in qr).real for k in range(p)]
        assert abs(eig[0] - (p - 1) / 2) < 1e-9
        assert all(min(abs(e - (-1 + math.sqrt(p)) / 2), abs(e - (-1 - math.sqrt(p)) / 2)) < 1e-9 for e in eig[1:])
        tr4 = sum(e ** 4 for e in eig)
        A2 = _matmul(a, a)
        assert abs(tr4 - sum(A2[i][j] ** 2 for i in range(p) for j in range(p))) < 1e-6
    # G*(4n): limit matrix on the four blocks; odd cycles look random, C_4 does not
    half = Fraction(1, 2)
    W = [[1, 0, half, half], [0, 1, half, half], [half, half, 0, 1], [half, half, 1, 0]]
    assert all(sum(r) == 2 for r in W)                              # regular of degree n/2 (P_0)
    P = [[Fraction(int(i == j)) for j in range(4)] for i in range(4)]
    dens = {}
    for k in range(1, 12):
        P = _matmul(P, W)
        tr = sum(P[i][i] for i in range(4))
        assert tr == 2 ** k + 1 + (-1) ** k                         # eigenvalues 2, 1, -1, 0
        dens[k] = tr / Fraction(4 ** k)
    assert all(dens[k] == Fraction(1, 2 ** k) for k in (3, 5, 7, 9, 11))
    assert dens[4] == Fraction(18, 256) and all(dens[k] > Fraction(1, 2 ** k) for k in (4, 6, 8, 10))
    # triangle density through two vertices of an edge etc.: P_1(3) holds too (induced 3-vertex counts)
    ind = {}
    for pat in itertools.product((0, 1), repeat=3):                  # edges 01, 02, 12 present?
        tot = Fraction(0)
        for b in itertools.product(range(4), repeat=3):
            pr = Fraction(1)
            for (i, j), e in zip(((0, 1), (0, 2), (1, 2)), pat):
                w = Fraction(W[b[i]][b[j]])
                pr *= w if e else 1 - w
            tot += pr
        ind[pat] = tot / 64
    assert all(v == Fraction(1, 8) for v in ind.values())
    # a triangle with one distinguished vertex is not forcing: two disjoint G_p(n/2), p = 2^(-1/3)
    p = 2 ** (-1 / 3)
    assert abs((0.5 ** 2) * p ** 3 / 2 - 1 / 16) < 1e-12 and abs(p / 2 - 0.5) > 0.1
    # n-subsets of [2n], adjacent iff the intersection is even: the sign matrix is a principal
    # submatrix of the Sylvester matrix (-1)^<x,y> of order 4^n, so its norm is at most 2^n
    out = []
    for n in (3, 4, 5):
        V = [frozenset(c) for c in itertools.combinations(range(2 * n), n)]
        M = [[(-1) ** len(u & v) for v in V] for u in V]
        lam = _top_eig(M, 120)
        assert lam <= 2 ** n + 1e-6
        out.append((n, len(V), round(lam, 3)))
    # the star: L(n) (star of degree n/2 plus isolated vertices) has largest eigenvalue sqrt(n/2), not n/2;
    # the eigenvalue example that works is H(n) = K_{n/2} + isolated vertices
    for n in (20, 40):
        star = [[1 if (i == 0) != (j == 0) and max(i, j) <= n // 2 else 0 for j in range(n)] for i in range(n)]
        assert abs(_top_eig(star, 60) - math.sqrt(n / 2)) < 1e-6
        Hn = [[1 if i != j and max(i, j) < n // 2 else 0 for j in range(n)] for i in range(n)]
        assert abs(_top_eig(Hn, 60) - (n / 2 - 1)) < 1e-6
    print("check_89_05: Paley s(x,y) = (p-3)/2 (+2 for non-adjacent pairs, literally); G*(4n): tr W^k = 2^k+1+(-1)^k, "
          "C_4 density 18/256; even-intersection graphs (n, vertices, norm):", out,
          "; star L(n) has lambda_1 = sqrt(n/2)")


# ---------------------------------------------------------------------------
# 1989_08  On the improbability of reaching Byzantine agreements
# ---------------------------------------------------------------------------
def _a0_worst(p, q):
    """Worst-case success probability of the three-processor protocol A_0(p,q):
    G_1 adopts the bit a it received with probability p and tells G_2 its decision;
    G_2 (bit b from G_0, a' from G_1) decides b if a' = b, and b with probability q otherwise.
    One faulty processor, which sees everything sent before it acts."""
    cases = []
    cases.append(p)                               # nobody faulty: G_1 must keep v, then G_2 agrees
    cases.append(p + (1 - p) * (1 - q))           # G_0 faulty, sends the same bit to both
    cases.append(p * (1 - q) + (1 - p))           # G_0 faulty, sends different bits
    cases.append(min(1.0, q))                     # G_1 faulty: tells G_2 the truth or the opposite
    cases.append(p)                               # G_2 faulty: only G_1 has to be right
    return min(cases)


def _a0_simulate(p, q):
    """the same five numbers by explicit enumeration of the protocol tree"""
    def run(a, b, lie1=None):
        # returns distribution over (decision of G_1, decision of G_2)
        out = {}
        for d1, pr1 in ((a, p), (1 - a, 1 - p)):
            said = d1 if lie1 is None else lie1
            for d2, pr2 in (((b, 1.0),) if said == b else ((b, q), (1 - b, 1 - q))):
                out[(d1, d2)] = out.get((d1, d2), 0) + pr1 * pr2
        return out
    res = []
    for v in (0, 1):
        d = run(v, v)
        res.append(sum(pr for (d1, d2), pr in d.items() if d1 == v and d2 == v))          # no fault
        res.append(sum(pr for (d1, d2), pr in d.items() if d1 == v))                      # G_2 faulty
        for lie in (0, 1):                                                                # G_1 faulty
            d = run(v, v, lie)
            res.append(sum(pr for (d1, d2), pr in d.items() if d2 == v))
    for a in (0, 1):                                                                      # G_0 faulty
        for b in (0, 1):
            d = run(a, b)
            res.append(sum(pr for (d1, d2), pr in d.items() if d1 == d2))
    return min(res)


def check_89_08():
    assert abs(PHI * PHI + PHI - 1) < 1e-15
    assert abs(_a0_worst(PHI, PHI) - PHI) < 1e-12 and abs(_a0_simulate(PHI, PHI) - PHI) < 1e-12
    # within the two-parameter family, (phi, phi) is the optimum: min(p, q, 1 - pq) <= phi
    best = max((_a0_simulate(i / 200, j / 200), i, j) for i in range(201) for j in range(201))
    assert best[0] <= PHI + 1e-12 and abs(best[1] / 200 - PHI) < 0.005 and abs(best[2] / 200 - PHI) < 0.005
    for i in range(0, 201, 7):
        for j in range(0, 201, 7):
            assert abs(_a0_simulate(i / 200, j / 200) - _a0_worst(i / 200, j / 200)) < 1e-12
    # deterministic relaying (p = 1) never beats 1/2; the simultaneous model allows 2/3 > phi
    assert max(_a0_simulate(1.0, j / 200) for j in range(201)) == 0.5
    # the three-level cost tree: sup min{1-y, 1-z, x, xy + (1-x)(1-z)} = phi, at x = 1-y = phi, z = 0
    f = lambda x, y, z: min(1 - y, 1 - z, x, x * y + (1 - x) * (1 - z))
    assert abs(f(PHI, 1 - PHI, 0) - PHI) < 1e-12
    G = 60
    grid = max(f(i / G, j / G, k / G) for i in range(G + 1) for j in range(G + 1) for k in range(G + 1))
    assert grid <= PHI + 1e-12 and grid > PHI - 0.01
    rng = random.Random(5)
    for _ in range(20000):
        x, y, z, r, s = (rng.random() for _ in range(5))
        assert f(x, y, z) <= PHI + 1e-12                      # m <= 1 - m^2
        lhs = x * (y * r + 1 - y) + (1 - x) * (z * s + 1 - z)  # the collapsing step of Lemma 1
        rhs = 1 - x * (1 - r) - (1 - x) * (1 - s) + (x * (1 - r) + (1 - x) * (1 - s)) * (1 - min(y, z))
        assert lhs <= rhs + 1e-12
    # Theorem 2: the threshold 1 - log sqrt(1-eps) / log(1 - sqrt(1-eps)) for t/n
    thr = lambda e: 1 - math.log(math.sqrt(1 - e)) / math.log(1 - math.sqrt(1 - e))
    vals = {e: round(thr(e), 4) for e in (0.75, 0.5, 0.25, 0.1, 0.01)}
    assert abs(thr(0.75)) < 1e-12 and vals[0.5] == 0.7178 and vals[0.1] > 0.98
    assert all(thr(e) > 1 - e for e in (0.5, 0.25, 0.1, 0.01))        # needs t/n very close to 1
    assert abs((1 - thr(1e-6)) / (1e-6 / (2 * math.log(2 / 1e-6))) - 1) < 0.01
    print("check_89_08: A_0 succeeds with probability exactly phi = %.6f against every single fault; "
          "phi is optimal in the family (p,q); T_3 cost sup = phi; Theorem 2 thresholds" % PHI, vals)


# ---------------------------------------------------------------------------
# 1989_09  On the distribution of monochromatic configurations
# ---------------------------------------------------------------------------
def _mono_union_triples(N, th):
    """ordered pairs of disjoint non-empty A, B in [N] with A, B, A u B on the same side of the
    threshold th (class 'small': size <= th)"""
    f = [math.factorial(i) for i in range(N + 1)]
    tot = 0
    for a in range(1, N + 1):
        for b in range(1, N + 1 - a):
            if (a <= th and b <= th and a + b <= th) or (a > th and b > th):
                tot += f[N] // (f[a] * f[b] * f[N - a - b])
    return tot


def _min_schur(N):
    """least number of monochromatic x + y = z, x < y, over 2-colourings of [1, N] (exhaustive)"""
    best = [10 ** 9]
    col = [0] * (N + 1)

    def rec(z, cnt):
        if cnt >= best[0]:
            return
        if z > N:
            best[0] = cnt
            return
        for c in ((0,) if z == 1 else (0, 1)):
            col[z] = c
            add = sum(1 for x in range(1, (z + 1) // 2) if col[x] == c and col[z - x] == c)
            rec(z + 1, cnt + add)
    rec(1, 0)
    return best[0]


def check_89_09():
    H = lambda *ps: -sum(p * math.log2(p) for p in ps if p > 0)
    # the paper's example (threshold 1/2): 2^(3N/2) monochromatic {A, B, A u B} out of 3^N
    assert abs(H(0.5, 0.5) + 0.5 - 1.5) < 1e-12 and math.log2(3) > 1.58
    # a threshold theta N does better: balance  H(theta) + theta  against  H(theta, theta, 1 - 2 theta)
    small = lambda th: H(th, 1 - th) + th
    large = lambda th: H(th, th, 1 - 2 * th)
    lo, hi = 0.34, 0.5
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if small(mid) < large(mid) else (lo, mid)
    theta, rate = lo, small(lo)
    assert abs(theta - 0.43595) < 1e-5 and abs(rate - 1.42409) < 1e-5 and abs(2 ** rate - 2.6834) < 1e-4
    # exact counts confirm it
    for N in (60, 120, 240):
        c = {th: _mono_union_triples(N, th) for th in range(N // 3, N // 2 + 1)}
        best = min(c, key=c.get)
        assert abs(best / N - theta) < 0.03
        assert c[best] < c[N // 2] and abs(math.log2(c[N // 2]) / N - 1.5) < 0.1
        if N == 240:
            got = (best, round(math.log2(c[best]) / N, 4), round(math.log2(c[N // 2]) / N, 4))
    assert got == (104, 1.4059, 1.4862)
    # Schur's equation, two colours: exhaustive minima and the 4:6:1 colouring (N^2/22)
    mins = [_min_schur(N) for N in range(1, (25 if SLOW else 21))]
    assert mins[:20] == [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12]
    def count(N, colour):
        return sum(1 for x in range(1, N + 1) for y in range(x + 1, N + 1 - x)
                   if colour(x) == colour(y) == colour(x + y))
    N = 1100
    c461 = count(N, lambda x: 0 if (x <= 4 * N // 11 or x > 10 * N // 11) else 1)
    assert abs(c461 / N ** 2 - 1 / 22) < 0.002
    assert abs(count(N, lambda x: x % 2) / N ** 2 - 1 / 16) < 0.002     # odd/even: N^2/16, worse
    total = count(N, lambda x: 0)
    assert abs(total / N ** 2 - 1 / 4) < 0.002
    print("check_89_09: threshold colouring: best theta = %.4f, rate 2^%.4f = %.3f^N against 2^1.5 = 2.828^N "
          "(exact, N = 240: threshold %d, exponents %.4f vs %.4f); min monochromatic Schur triples N = 1..%d: %s; "
          "4:6:1 colouring gives %.5f N^2 (1/22 = %.5f)"
          % (theta, rate, 2 ** rate, got[0], got[1], got[2], len(mins), mins, c461 / N ** 2, 1 / 22))


# ---------------------------------------------------------------------------
# 1990_01  Penny-packing and two-dimensional codes
# ---------------------------------------------------------------------------
# lattice A_2 in oblique coordinates <r,s> = r(1,0) + s(1/2, sqrt3/2); |<a,b>|^2 = a^2 + ab + b^2
_NB = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
_SYM = []
for _k in range(6):
    def _rot(p, k=_k):
        r, s = p
        for _ in range(k):
            r, s = -s, r + s
        return (r, s)
    _SYM.append(_rot)
    _SYM.append(lambda p, f=_rot: f((p[1], p[0])))


def _norm(a, b):
    return a * a + a * b + b * b


def _canon_cluster(S):
    best = None
    for g in _SYM:
        pts = sorted(g(p) for p in S)
        r0, s0 = pts[0]
        t = tuple((r - r0, s - s0) for r, s in pts)
        if best is None or t < best:
            best = t
    return best


def _nU(S):
    """n * U for a finite subset of A_2 (an integer)"""
    n = len(S)
    mr = sum(r for r, s in S)
    ms = sum(s for r, s in S)
    return n * sum(_norm(r, s) for r, s in S) - _norm(mr, ms)


def greedy_classes(nmax):
    """all packings the greedy algorithm can produce, up to congruence; returns
    {n: number of classes} and {n: sorted list of the values U of these packings}"""
    states = {((0, 0),): {(0, 0)}}
    nclass, U = {1: 1}, {1: [Fraction(0)]}
    for n in range(1, nmax):
        new = []
        for S in states.values():
            mr = sum(r for r, s in S)
            ms = sum(s for r, s in S)
            front = {(r + dr, s + ds) for r, s in S for dr, ds in _NB} - S
            # a free point nearest the centroid touches the set unless it is a corner of the centroid's cell
            fr, fs = mr // n, ms // n
            front |= {p for p in ((fr, fs), (fr + 1, fs), (fr, fs + 1), (fr + 1, fs + 1)) if p not in S}
            d = {p: _norm(n * p[0] - mr, n * p[1] - ms) for p in front}
            m = min(d.values())
            new.append([S | {p} for p in front if d[p] == m])
        if len(new) == 1 and len(new[0]) == 1:
            states = {None: new[0][0]}
        else:
            states = {}
            for lst in new:
                for S in lst:
                    states.setdefault(_canon_cluster(S), S)
        vals = sorted({Fraction(_nU(S), n + 1) for S in states.values()})
        nclass[n + 1], U[n + 1] = len(states), vals
    return nclass, U


def _improve(S):
    """swap the farthest member for a nearer free lattice point while that lowers U"""
    S = set(S)
    n = len(S)
    while True:
        mr = sum(r for r, s in S)
        ms = sum(s for r, s in S)
        d = lambda p: _norm(n * p[0] - mr, n * p[1] - ms)
        front = {(r + dr, s + ds) for r, s in S for dr, ds in _NB} - S
        far, near = max(S, key=d), min(front, key=d)
        T = (S - {far}) | {near}
        if _nU(T) < _nU(S):
            S = T
        else:
            return S


def best_lattice_clusters(nmax, K):
    """least U found among subsets of A_2: circular clusters about the centres <i/K, j/K> of the
    fundamental triangle 0 <= s <= r, 2r + s <= 1, followed by local improvement"""
    R = int(math.sqrt(nmax)) + 4
    pts = [(r, s) for r in range(-R, R + 1) for s in range(-R, R + 1)]
    best = {}
    for i in range(K // 2 + 1):
        for j in range(i + 1):
            if 2 * i + j > K:
                continue
            order = sorted(pts, key=lambda p: (_norm(K * p[0] - i, K * p[1] - j), p))
            mr = ms = q = 0
            for n, (r, s) in enumerate(order[:nmax], 1):
                mr += r
                ms += s
                q += _norm(r, s)
                v = Fraction(n * q - _norm(mr, ms), n)
                if n not in best or v < best[n][0]:
                    best[n] = (v, (i, j))
    out = {}
    for n in range(1, nmax + 1):
        v, (i, j) = best[n]
        order = sorted(pts, key=lambda p: (_norm(K * p[0] - i, K * p[1] - j), p))
        S = _improve(order[:n])
        out[n] = (Fraction(_nU(S), n), Fraction(i, K), Fraction(j, K))
    return out


_TABLE_1990_01 = [0, 0.5, 1, 2, 3.4, 4.833, 6, 8.625, 11, 13.5,
                  16.455, 19, 23, 26.5, 30.933, 35, 39.294, 43.778, 48, 54.65,
                  60.714, 66.5, 72.478, 78.958, 85.48, 92.423, 99, 107.04, 115.38, 123.5,
                  132, 140.72, 149.18, 157.94, 167.23, 176.75, 186, 197.68, 209.08, 220.33,
                  231.41, 242, 254.05, 265.75, 277.91, 290.46, 303.40, 316, 329.96, 343.54,
                  358.04, 372.25, 387.08, 400.76, 414, 429.71, 445.16, 460.90, 477.19, 493.73,
                  510, 528.69, 546.81, 564, 581.97, 599.77, 617.36, 635.41, 653, 673.04,
                  692.75, 712.88, 732.95, 753.34, 773.48, 794, 816.45, 838.42, 859.90, 881.36,
                  903, 925.10, 947.02, 968.75, 990, 1014.7, 1039.1, 1063.9, 1089.2, 1114.7,
                  1140, 1165.9, 1191.2, 1216.4, 1243.0, 1269, 1295.8, 1322.4, 1349.0, 1375.4]


def check_90_01():
    # two pennies, triangle, the rhombus family for n = 4, and the trapezoid for n = 5
    assert Fraction(_nU({(0, 0), (1, 0)}), 2) == Fraction(1, 2) and _nU({(0, 0), (1, 0), (0, 1)}) == 3
    for deg in range(60, 121, 5):
        a = math.radians(deg)
        P = [(0, 0), (1, 0), (math.cos(a), math.sin(a)), (1 + math.cos(a), math.sin(a))]
        cx, cy = sum(p[0] for p in P) / 4, sum(p[1] for p in P) / 4
        assert abs(sum((p[0] - cx) ** 2 + (p[1] - cy) ** 2 for p in P) - 2) < 1e-12
    assert Fraction(_nU({(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)}), 5) == Fraction(17, 5)       # U(5) = 3.4
    # hexagonal clusters about a lattice point
    for n, u in ((7, 6), (19, 48), (37, 186), (61, 510)):
        pts = sorted(((r, s) for r in range(-6, 7) for s in range(-6, 7)), key=lambda p: _norm(*p))[:n]
        assert _nU(pts) == n * u
    # the greedy algorithm, all branches, up to congruence
    nmax = 1000 if SLOW else 500
    nclass, U = greedy_classes(nmax)
    split = [n for n in range(2, nmax + 1) if nclass[n] > 1]
    assert [n for n in split if n <= 500] == [77, 314, 315, 316, 355, 427, 428]
    assert U[76] == [794] and len(U[77]) == 1 and len(U[315]) == 2 and len(U[316]) == 2 and U[313] == [13488]
    assert [round(float(u), 4) for u in U[315]] == [13668.8476, 13668.8540]
    # where the greedy packing is a complete circular cluster about a lattice point; the regular hexagon
    # with 3k^2+3k+1 points is such a cluster only for k <= 5 (k = 6: U = 2226 against greedy 2222.70)
    disc = sorted(((r, s) for r in range(-22, 23) for s in range(-22, 23)), key=lambda p: _norm(*p))
    hit = [n for n in range(1, nmax + 1) if _norm(*disc[n - 1]) < _norm(*disc[n])
           and Fraction(_nU(disc[:n]), n) in U[n]]
    assert [n for n in hit if n <= 500] == [1, 7, 19, 37, 61, 91, 313]
    if nmax >= 1000:
        assert hit == [1, 7, 19, 37, 61, 91, 313, 517, 769, 955]
    hexagon = [(r, s) for r in range(-6, 7) for s in range(-6, 7) if abs(r + s) <= 6]
    assert len(hexagon) == 127 and _nU(hexagon) == 127 * 2226 and float(U[127][0]) < 2222.71
    # Table 1(a): every entry reproduced by the greedy algorithm or a circular cluster in A_2
    bl = best_lattice_clusters(100, 60)
    greedy_best, centres = [], {}
    for n in range(1, 101):
        tb = _TABLE_1990_01[n - 1]
        g, c = float(U[n][0]), float(bl[n][0])
        tol = 0.06 if tb >= 1000 else 0.006 if tb >= 100 else 0.0006
        assert abs(min(g, c) - tb) <= tol, (n, tb, g, c)
        if g <= c + 1e-9:
            greedy_best.append(n)
    assert greedy_best[:21] == list(range(1, 22)) and 22 not in greedy_best
    assert float(bl[22][0]) == 66.5 and (bl[22][1], bl[22][2]) != (0, 0)
    # a few entries of Table 1(b)
    bl2 = best_lattice_clusters(361, 12)
    assert bl2[121][0] == 2010 and bl2[361][0] == 17952 and bl2[313][0] == 13488
    assert abs(float(U[350][0]) - 16881.57) < 0.01 and float(U[361][0]) > 17952
    # Theorem 2 (Oler): lower bound, and U(n) ~ sqrt3 n^2 / (4 pi)
    low = lambda n: sum((math.sqrt(math.sqrt(3) / (2 * math.pi) * (k - 1) + 3 / 16) - math.sqrt(3) / 4) ** 2
                        for k in range(1, n + 1))
    assert all(low(n) <= _TABLE_1990_01[n - 1] + 1e-9 for n in range(1, 101))
    ratio = [round(low(n) / _TABLE_1990_01[n - 1], 3) for n in (5, 20, 100)]
    assert abs(_TABLE_1990_01[99] / (math.sqrt(3) * 1e4 / (4 * math.pi)) - 1) < 0.01
    assert abs(low(100000) / (math.sqrt(3) * 1e10 / (4 * math.pi)) - 1) < 0.01
    print("check_90_01: greedy branches (n with two inequivalent greedy packings, n <= %d): %s; 76-point packing unique; "
          "Table 1(a) reproduced for all n <= 100; greedy attains it for %d of them; Oler bound / U at n = 5, 20, 100: %s"
          % (nmax, split, len(greedy_best), ratio))


# ---------------------------------------------------------------------------
# 1990_02  Asymptotic analysis of a random walk on a hypercube with many dimensions
# ---------------------------------------------------------------------------
def _weight_chain(n, N):
    """distribution of the Hamming weight after N steps of the walk Q = uniform on the ball of radius 1"""
    pi = [0.0] * (n + 1)
    pi[0] = 1.0
    for _ in range(N):
        new = [0.0] * (n + 1)
        for k, p in enumerate(pi):
            if p:
                new[k] += p / (n + 1)
                if k:
                    new[k - 1] += p * k / (n + 1)
                if k < n:
                    new[k + 1] += p * (n - k) / (n + 1)
        pi = new
    return pi


def _binom_weights(n):
    lg = [math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1) - n * math.log(2) for k in range(n + 1)]
    return [math.exp(x) for x in lg], lg


def _tv(n, N):
    pi = _weight_chain(n, N)
    u, _ = _binom_weights(n)
    return 0.5 * sum(abs(a - b) for a, b in zip(pi, u))


def _exact_P(n, N):
    """P_N(k) (probability of one given point of weight k) in exact arithmetic, small n"""
    pi = [Fraction(0)] * (n + 1)
    pi[0] = Fraction(1)
    for _ in range(N):
        new = [Fraction(0)] * (n + 1)
        for k, p in enumerate(pi):
            new[k] += p / (n + 1)
            if k:
                new[k - 1] += p * k / (n + 1)
            if k < n:
                new[k + 1] += p * (n - k) / (n + 1)
        pi = new
    return [pi[k] / math.comb(n, k) for k in range(n + 1)]


def check_90_02():
    # Lemma 1 (Krawtchouk expansion), Lemma 2 (monotone in the weight), P_N(N) = N!/(n+1)^N
    for n, N in ((6, 4), (9, 7), (12, 5), (12, 30)):
        P = _exact_P(n, N)
        for w in range(n + 1):
            kr = sum(Fraction(n + 1 - 2 * j, n + 1) ** N *
                     sum((-1) ** i * math.comb(w, i) * math.comb(n - w, j - i) for i in range(j + 1))
                     for j in range(n + 1)) / 2 ** n
            assert kr == P[w]
        assert all(P[w] >= P[w + 1] for w in range(n))
        if N <= n:
            assert P[N] == Fraction(math.factorial(N), (n + 1) ** N) and all(P[w] == 0 for w in range(N + 1, n + 1))
    # the step is the radius-1 ball average of 1985_04; its Fourier transform 1 - 2j/(n+1) vanishes iff n is odd
    for n in range(2, 12):
        assert any(n + 1 - 2 * j == 0 for j in range(n + 1)) == (n % 2 == 1)
    # Theorem 1: variation distance at N = n log n / 4 + c n  versus  Erf(e^{-2c} / sqrt 8)
    rows = []
    for n in ((100, 1000, 2000) if SLOW else (100, 1000)):
        for c in (-0.5, 0.0, 0.5, 1.0):
            N = round(n * math.log(n) / 4 + c * n)
            tv, lim = _tv(n, N), math.erf(math.exp(-2 * c) / math.sqrt(8))
            rows.append((n, c, round(tv, 4), round(lim, 4)))
            assert abs(tv - lim) < (0.05 if n == 100 else 0.012)
    # Theorem 0 (Diaconis-Shahshahani bound) at N = (n+1)(log n + c)/4
    for c in (0.5, 1.0, 2.0):
        n = 200
        tv = _tv(n, math.ceil((n + 1) * (math.log(n) + c) / 4))
        assert tv ** 2 <= 0.5 * (math.exp(math.exp(-c)) - 1)
    # Remark B: Erf(e^{-2c}/sqrt8) ~ e^{-2c}/sqrt(2 pi) for large c
    assert abs(math.erf(math.exp(-8) / math.sqrt(8)) / (math.exp(-8) / math.sqrt(2 * math.pi)) - 1) < 1e-6
    # Lemma 3 (Poonen): alpha 2^(1/alpha) = e; the crossover W equals N exactly when N!/(n+1)^N >= 2^-n
    lo, hi = 0.2, 0.5
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if mid * 2 ** (1 / mid) > math.e else (lo, mid)
    alpha = lo
    assert abs(alpha - 0.32756) < 1e-5
    n = 400
    _, lgu = _binom_weights(n)
    Ws = {}
    for lam in (0.1, 0.2, 0.3, 0.36, 0.5, 1.0, 2.0):
        N = round(lam * n)
        pi = _weight_chain(n, N)
        # P_N(w) >= 2^-n  <=>  pi(w) >= C(n,w) 2^-n
        W = max(w for w in range(n + 1) if pi[w] > 0 and math.log(pi[w]) >= lgu[w])
        Ws[lam] = round(W / n, 4)
        assert (W == N) == (lam < alpha)
    assert abs(Ws[2.0] - (0.5 - 0.5 * math.exp(-4))) < 0.02       # rho ~ 1/2 - e^{-2 lambda}/2 for large lambda
    print("check_90_02: Krawtchouk formula and monotonicity exact; cutoff (n, c, exact TV, Erf limit):", rows,
          "; alpha = %.5f; crossover W/n for N = lambda n (n = 400):" % alpha, Ws)


# ---------------------------------------------------------------------------
# 1990_03  Old and new proofs of the Erdos-Ko-Rado theorem
# ---------------------------------------------------------------------------
_FANO = [frozenset(l) for l in ((0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5))]


def _min_pair_filling(family, bound=None):
    """least number of pairs such that every member of the family contains one of them"""
    fam = [frozenset(f) for f in family]
    pairs = sorted({frozenset(p) for f in fam for p in itertools.combinations(sorted(f), 2)}, key=sorted)
    cover = {p: frozenset(i for i, f in enumerate(fam) if p <= f) for p in pairs}
    best = [len(fam) if bound is None else bound]

    def rec(unc, used, start):
        if not unc:
            best[0] = min(best[0], used)
            return
        if used + 1 >= best[0] and len(unc) > 0:
            if used + 1 > best[0] or not any(unc <= cover[p] for p in pairs):
                return
        i = min(unc)                                   # some pair inside member i must be chosen
        for p in itertools.combinations(sorted(fam[i]), 2):
            p = frozenset(p)
            rec(unc - cover[p], used + 1, 0)
    rec(frozenset(range(len(fam))), 0, 0)
    return best[0]


def _maximal_cliques(nv, adj):
    out = []

    def bk(R, P, X):
        if not P and not X:
            out.append(R)
            return
        u = max(P | X, key=lambda v: len(adj[v] & P))
        for v in list(P - adj[u]):
            bk(R | {v}, P & adj[v], X & adj[v])
            P = P - {v}
            X = X | {v}
    bk(frozenset(), frozenset(range(nv)), frozenset())
    return out


def check_90_03():
    # Section 5 (Lovasz): eigenvalues of the Kneser graph, checked through the traces of powers
    for n, k in ((5, 2), (6, 2), (7, 2), (7, 3), (8, 3)):
        V = [frozenset(c) for c in itertools.combinations(range(n), k)]
        A = [[int(not (u & v)) for v in V] for u in V]
        eig = [((-1) ** i * math.comb(n - k - i, k - i), math.comb(n, i) - (math.comb(n, i - 1) if i else 0))
               for i in range(k + 1)]
        assert sum(m for _, m in eig) == len(V)
        P = [[int(i == j) for j in range(len(V))] for i in range(len(V))]
        for power in range(1, 2 * k + 3):
            P = [[sum(P[i][t] * A[t][j] for t in range(len(V))) for j in range(len(V))] for i in range(len(V))]
            assert sum(P[i][i] for i in range(len(V))) == sum(m * lam ** power for lam, m in eig)
        # normalised as in the paper (b_ij = 1/C(n-k-1,k-1)): largest (n-k)/k, smallest -1; Hoffman bound = C(n-1,k-1)
        d = math.comb(n - k - 1, k - 1)
        assert Fraction(eig[0][0], d) == Fraction(n - k, k) and Fraction(eig[1][0], d) == -1
        assert Fraction(len(V) * d, eig[0][0] + d) == math.comb(n - 1, k - 1)
    # Section 7: edge-fillings.  Claim 7.2 and the projective-plane remark for k = 3
    assert _min_pair_filling(_FANO) == 7 and _min_pair_filling(_FANO[:6]) == 6
    K5 = list(itertools.combinations(range(5), 3))
    assert _min_pair_filling(K5) == 4
    T = [frozenset(c) for c in itertools.combinations(range(7), 3)]
    adj = [frozenset(j for j, g in enumerate(T) if j != i and f & g) for i, f in enumerate(T)]
    worst = {}
    nontrivial = 0
    for cl in _maximal_cliques(len(T), adj):
        fam = [T[i] for i in cl]
        if frozenset.intersection(*fam):
            continue                                    # a star: the trivial case
        nontrivial += 1
        m = _min_pair_filling(fam, 8)
        assert m <= 7
        worst[m] = worst.get(m, 0) + 1
        if m == 7:
            assert len(fam) == 7 and all(len(f & g) == 1 for f in fam for g in fam if f != g)   # a Fano plane
        # Claim 7.2 whenever two members meet in one point x and a third misses x
        done = False
        for F1 in fam:
            for F2 in fam:
                if len(F1 & F2) == 1 and not done:
                    x = next(iter(F1 & F2))
                    F3 = next(f for f in fam if x not in f)
                    G = {frozenset((y, z)) for y in F1 - {x} for z in F2 - {x}} | {frozenset((x, u)) for u in F3}
                    assert len(G) == 7 and all(any(g <= f for g in G) for f in fam)
                    done = True
    assert worst[7] == 30                              # the 30 Fano planes on seven points
    # Section 8: (k^2-k+1) Delta_2 <= Delta_1 gives the bound Delta; sharpness example for k = 3
    for k in range(2, 8):
        n0 = (k - 1) * (k * k - k + 1)
        for n in range(2 * k, n0 + 12):
            assert ((k * k - k + 1) * math.comb(n - 2, k - 2) <= math.comb(n - 1, k - 1)) == (n > n0)
    H = [frozenset((i, j) for j in l) for i in range(7) for l in _FANO] + \
        [frozenset((i, j) for i in l) for j in range(7) for l in _FANO]
    pts = [(i, j) for i in range(7) for j in range(7)]
    deg1 = {p: sum(1 for h in H if p in h) for p in pts}
    deg2 = max(sum(1 for h in H if p in h and q in h) for p, q in itertools.combinations(pts, 2))
    assert len(H) == 2 * 49 and set(deg1.values()) == {6} and deg2 == 1 and 7 * deg2 > 6
    adjH = [frozenset(j for j, g in enumerate(H) if j != i and h & g) for i, h in enumerate(H)]
    sizes = sorted(len(c) for c in _maximal_cliques(len(H), adjH))
    assert sizes[-1] == 7 and sizes.count(7) == 14      # the 14 planes are the only intersecting 7-families
    # reader's inference recorded under Chvatal's conjecture: the proof of Theorem 7.1 needs no uniformity, so in a
    # complex of rank k every non-trivial intersecting subfamily has at most (k^2-k+1) Delta_2 members
    rng = random.Random(1990)
    for trial in range(40):
        gens = [frozenset(rng.sample(range(7), 3)) for _ in range(6)]
        cx = sorted({frozenset(c) for g in gens for r in (1, 2, 3) for c in itertools.combinations(sorted(g), r)},
                    key=lambda f: (len(f), sorted(f)))
        d1 = max(sum(1 for h in cx if x in h) for x in range(7))
        d2 = max(sum(1 for h in cx if x in h and y in h) for x, y in itertools.combinations(range(7), 2))
        adjC = [frozenset(j for j, g in enumerate(cx) if j != i and h & g) for i, h in enumerate(cx)]
        for c in _maximal_cliques(len(cx), adjC):
            fam = [cx[i] for i in c]
            if frozenset.intersection(*fam):
                assert len(fam) <= d1
            else:
                assert _min_pair_filling(fam, 8) <= 7 and len(fam) <= 7 * d2
    for k in range(2, 9):                              # all sets of size <= k on n >= k^3 points are "spread"
        for n in (k ** 3, k ** 3 + 1, 2 * k ** 3):
            D1 = sum(math.comb(n - 1, i) for i in range(k))
            D2 = sum(math.comb(n - 2, i) for i in range(k - 1))
            assert (k * k - k + 1) * D2 <= D1
    print("check_90_03: Kneser spectra by traces; pair-fillings of the %d maximal non-trivial intersecting triple "
          "systems on 7 points: %s (7 only for the 30 Fano planes); sharpness example: 98 triples, degree 6, "
          "pair-degree 1, largest intersecting subfamily 7" % (nontrivial, dict(sorted(worst.items()))))


BLOCKS = [(k, v) for k, v in sorted(globals().items()) if k.startswith('check_') and callable(v)]
ORDER = ['check_89_02', 'check_89_03', 'check_89_04', 'check_89_05', 'check_89_08',
         'check_89_09', 'check_90_01', 'check_90_02', 'check_90_03']

if __name__ == '__main__':
    want = [a for a in sys.argv[1:] if a.startswith('check_')]
    table = dict(BLOCKS)
    for name in ORDER:
        if name in table and (not want or name in want):
            table[name]()
    print("all requested checks passed")
