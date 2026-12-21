#!/usr/bin/env python3
"""Reader computations for batch 23 (mis_10_encyclopedia, 1991_01_quasi_set, 1991_02_anti_ramsey).

Run:  python3 batch-23-checks.py            (about 3 seconds)
      python3 batch-23-checks.py 91_01      (only the checks whose name contains the argument)

Plain Python 3, standard library only.  Every block prints what it checked;
an AssertionError means a statement recorded in the notes is wrong.
The notes cite the blocks as `check_mis10`, `check_91_01`, `check_91_02`
(with the letter of the sub-block, e.g. `check_91_01`(h)).
"""
import sys
import random
from fractions import Fraction as F
from math import comb, factorial, log
from itertools import combinations, permutations, product

ONLY = sys.argv[1:]
random.seed(1991)


def section(name):
    print('\n' + '=' * 78)
    print(name)
    print('=' * 78)


# ----------------------------------------------------------------------------
# small helpers
# ----------------------------------------------------------------------------
def matmul(A, B):
    n, m, r = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(r)] for i in range(n)]


def trace4(M):
    """Tr(M^4) for a square integer matrix."""
    n = len(M)
    M2 = matmul(M, M)
    return sum(M2[i][j] * M2[j][i] for i in range(n) for j in range(n))


def sign_matrix(n, edges):
    """mu = -1 on edges, +1 on non-edges and on the diagonal (the paper's convention)."""
    M = [[1] * n for _ in range(n)]
    for (a, b) in edges:
        M[a][b] = M[b][a] = -1
    return M


def dev_graph(n, edges):
    return F(trace4(sign_matrix(n, edges)), n ** 4)


def gf2_rank(masks):
    basis = {}
    for m in masks:
        while m:
            h = m.bit_length() - 1
            if h in basis:
                m ^= basis[h]
            else:
                basis[h] = m
                break
    return len(basis)


def rank_rational(rows):
    rows = [[F(x) for x in r] for r in rows]
    rk = 0
    ncol = len(rows[0])
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        pr = rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i][c] != 0:
                f = rows[i][c] / pr[c]
                rows[i] = [a - f * b for a, b in zip(rows[i], pr)]
        rk += 1
    return rk


def octahedron_masks(n, k):
    """All n^(2k) tuples (v_1(0), v_1(1), ..., v_k(0), v_k(1)).  For each, the set of k-subsets
    {v_1(e_1), ..., v_k(e_k)} with distinct entries that occur an odd number of times, as a
    bitmask over the list of k-subsets.  (mu-bar = 1 on tuples with a repeated entry.)
    Returns (index of k-subsets, {mask: multiplicity})."""
    idx = {c: i for i, c in enumerate(combinations(range(n), k))}
    eps_list = list(product((0, 1), repeat=k))
    counts = {}
    for tup in product(range(n), repeat=2 * k):
        m = 0
        for eps in eps_list:
            e = tuple(sorted(tup[2 * i + eps[i]] for i in range(k)))
            if all(e[i] < e[i + 1] for i in range(k - 1)):
                m ^= 1 << idx[e]
        counts[m] = counts.get(m, 0) + 1
    return idx, counts


def proper_octahedron_masks_3(n):
    """Octahedra on six distinct vertices, k = 3."""
    idx = {c: i for i, c in enumerate(combinations(range(n), 3))}
    masks = set()
    for six in combinations(range(n), 6):
        a = six[0]
        rest = six[1:]
        for b in rest:
            r2 = [x for x in rest if x != b]
            c = r2[0]
            for d in r2[1:]:
                e, f = [x for x in r2[1:] if x != d]
                m = 0
                for x in (a, b):
                    for y in (c, d):
                        for z in (e, f):
                            m |= 1 << idx[tuple(sorted((x, y, z)))]
                masks.add(m)
    return idx, masks


def coboundary(n, k, H, i):
    """delta^(i): the (k+i)-sets containing an odd number of edges of the k-graph H."""
    H = set(H)
    out = set()
    for X in combinations(range(n), k + i):
        if sum(1 for e in combinations(X, k) if e in H) % 2:
            out.add(X)
    return out


def dev_l(n, k, l, mu):
    """l-deviation (3.2) of a k-graph given as {sorted k-tuple: +-1}; mu-bar = 1 on repeated arguments."""
    tot = 0
    eps_list = list(product((0, 1), repeat=l))
    for tup in product(range(n), repeat=2 * l + (k - l)):
        w = list(tup[2 * l:])
        pr = 1
        for eps in eps_list:
            e = sorted([tup[2 * i + eps[i]] for i in range(l)] + w)
            if all(e[i] < e[i + 1] for i in range(k - 1)):
                pr *= mu[tuple(e)]
        tot += pr
    return F(tot, n ** (k + l))


def sign_coboundary(n, l, mul, k):
    """mu of delta^(k-l) of an l-graph given by its sign function mul."""
    out = {}
    for X in combinations(range(n), k):
        pr = 1
        for Z in combinations(X, l):
            pr *= mul[Z]
        out[X] = pr
    return out


# ----------------------------------------------------------------------------
# 1991_01  Quasi-random set systems
# ----------------------------------------------------------------------------
def check_91_01():
    section('check_91_01  Chung-Graham, Quasi-random set systems')

    # (a) Fact 4.0 (dev of the complement) with the convention mu-bar = 1 on repeated arguments
    for n in range(2, 9):
        Kn = list(combinations(range(n), 2))
        assert dev_graph(n, Kn) == F((n - 2) ** 4 + 16 * (n - 1), n ** 4)
        assert dev_graph(n, []) == 1
    for r, s in ((1, 3), (2, 2), (2, 5), (3, 4)):
        n = r + s
        Krs = [(i, j) for i in range(r) for j in range(r, n)]
        co = [e for e in combinations(range(n), 2) if e not in Krs]
        assert dev_graph(n, Krs) == 1
        assert dev_graph(n, co) == F((n - 2) ** 4 + 16 * (n - 1), n ** 4) < 1
    print('(a) dev(empty) = 1, dev(K_n) = ((n-2)^4 + 16(n-1))/n^4 (K_4: 1/4), n = 2..8;')
    print('    dev(K_{r,s}) = 1 but dev(complement of K_{r,s}) = dev(K_n) < 1:')
    print('    Fact 4.0 "dev(complement) = dev" is exact only up to O(1/n).')

    # (b) dev G >= 1/n, equality iff J - 2A is a symmetric Hadamard matrix with diagonal 1
    for n in (3, 4, 5):
        pairs = list(combinations(range(n), 2))
        best, arg = None, []
        for bits in range(1 << len(pairs)):
            edges = [pairs[i] for i in range(len(pairs)) if bits >> i & 1]
            d = dev_graph(n, edges)
            assert d >= F(1, n)
            if best is None or d < best:
                best, arg = d, [edges]
            elif d == best:
                arg.append(edges)
        if n == 4:
            assert best == F(1, 4)
            shapes = sorted(sorted(sum(1 for e in ed if v in e) for v in range(4)) for ed in arg)
            # triangle + isolated vertex (4 labellings), K_4, and the perfect matchings (3)
            assert shapes.count([0, 2, 2, 2]) == 4 and shapes.count([3, 3, 3, 3]) == 1
            for ed in arg:
                M = sign_matrix(4, ed)
                MM = matmul(M, M)
                assert all(MM[i][j] == (4 if i == j else 0) for i in range(4) for j in range(4))
            print('(b) n = 4: min dev = 1/4, attained by %d graphs, all with J-2A Hadamard:' % len(arg))
            print('    degree sequences', shapes)
        else:
            assert best > F(1, n)
            print('(b) n = %d: min dev = %s > 1/%d (no Hadamard matrix of order %d)' % (n, best, n, n))
    # G_4 box G_4 on 16 vertices: sign matrix is the Kronecker square, Hadamard of order 16, dev = 1/16
    M4 = sign_matrix(4, [(0, 1), (0, 2), (1, 2)])
    M16 = [[M4[i // 4][j // 4] * M4[i % 4][j % 4] for j in range(16)] for i in range(16)]
    assert all(M16[i][i] == 1 for i in range(16))
    P = matmul(M16, M16)
    assert all(P[i][j] == (16 if i == j else 0) for i in range(16) for j in range(16))
    assert F(trace4(M16), 16 ** 4) == F(1, 16)
    print('    G_4 = triangle + point; the product G_4 x G_4 (16 vertices) has dev = 1/16 = 1/n.')

    # (c) Theorems 9.1(i), 9.3(i),(ii) exhaustively for n <= 5 and at random; 9.3(iii) at alpha = 0
    def closed4(n, edges):
        A = [[0] * n for _ in range(n)]
        for a, b in edges:
            A[a][b] = A[b][a] = 1
        return trace4(A)

    def inj_c4(n, edges):
        E = set(edges) | {(b, a) for a, b in edges}
        return sum(1 for q in permutations(range(n), 4)
                   if (q[0], q[1]) in E and (q[1], q[2]) in E and (q[2], q[3]) in E and (q[3], q[0]) in E)

    tested = 0
    cases = []
    for n in (4, 5):
        pairs = list(combinations(range(n), 2))
        for bits in range(1 << len(pairs)):
            cases.append((n, [pairs[i] for i in range(len(pairs)) if bits >> i & 1]))
    for n in (8, 11, 14):
        pairs = list(combinations(range(n), 2))
        for _ in range(40):
            p = random.random()
            cases.append((n, [e for e in pairs if random.random() < p]))
    for n, edges in cases:
        d = float(dev_graph(n, edges))
        q = d ** 0.25
        e = len(edges)
        assert abs(n * n - 4 * e) <= n * n * q + 1e-9              # 9.1(i)
        assert e >= n * n / 4 * (1 - q) - 1e-9                      # 9.3(i)
        assert closed4(n, edges) <= n ** 4 / 16 * (1 + q) ** 4 + 1e-6  # 9.3(ii), closed 4-walks
        tested += 1
    print('(c) Theorems 9.1(i), 9.3(i), 9.3(ii) hold on %d graphs (all graphs on 4, 5 vertices; random on 8-14).' % tested)
    C4 = [(0, 1), (1, 2), (2, 3), (3, 0)]
    assert len(C4) == 4 * 4 // 4 and inj_c4(4, C4) == 8 <= 4 ** 4 // 16 and dev_graph(4, C4) == 1
    assert closed4(4, C4) == 32 > 16
    print('    9.3(iii) at alpha = 0: C_4 = K_{2,2} has n^2/4 edges, 8 <= n^4/16 = 16 labelled 4-cycles')
    print('    (but 32 closed 4-walks) and dev = 1: the statement needs closed walks or an O(1/n) term.')

    # (d) the bisection example of p.180: clique on A, nothing on B, random bipartite between
    n = 60
    A = range(n // 2)
    edges = list(combinations(A, 2)) + [(a, b) for a in A for b in range(n // 2, n) if random.random() < 0.5]
    d = float(dev_graph(n, edges))
    assert abs(d - 0.125) < 0.03
    print('(d) clique + random bipartite graph, n = 60: dev = %.4f (limit 1/8, printed as 1/2).' % d)
    # every bisection cuts n^2/8 in expectation: a(n/2-a) + (a^2 + (n/2-a)^2)/2 = n^2/8
    for nn in (8, 20):
        for a in range(nn // 2 + 1):
            assert F(a * (nn // 2 - a)) + F(a * a + (nn // 2 - a) ** 2, 2) == F(nn * nn, 8)

    # (e) Theorem 9.4: the matrices M_{r,t} and M*; (9.8), (9.13); rank drop exactly at t = 2r
    def mats(r, t):
        Is = list(combinations(range(t), r))
        es = list(combinations(range(t), 2))
        M = [[1 if len(set(e) & set(I)) == 1 else 0 for e in es] for I in Is]
        val = {0: -(r - 1) * (r * (t - 2 * r) + 2 * (r - 1)),
               1: (r - 1) * (t - r - 1) * (t - 2 * r),
               2: -(t - r - 1) * ((t - r) * (t - 2 * r) - 2 * (t - r - 1))}
        Ms = [[val[len(set(e) & set(I))] for I in Is] for e in es]
        return Is, es, M, Ms

    done = []
    for r, t in ((2, 5), (2, 6), (2, 7), (3, 5), (3, 7), (3, 8), (4, 6), (4, 9)):
        Is, es, M, Ms = mats(r, t)
        c = F(2 * (t - 2 * r) * factorial(t - 2), factorial(r - 2) * factorial(t - r - 2))
        Pm = matmul(Ms, M)
        assert all(Pm[i][j] == (c if i == j else 0) for i in range(len(es)) for j in range(len(es))), (r, t)
        c1 = c / (r * (t - r))
        assert all(sum(row) == c1 for row in Ms), (r, t)
        done.append((r, t))
    print('(e) (9.8) M*M = 2(t-2r)(t-2)!/((r-2)!(t-r-2)!) I and (9.13) hold for (r,t) in', done)
    for r in (2, 3):
        Is, es, M, Ms = mats(r, 2 * r)
        assert rank_rational(M) == comb(2 * r - 1, 2) < comb(2 * r, 2)
        Is, es, M, Ms = mats(r, 2 * r + 1)
        assert rank_rational(M) == comb(2 * r + 1, 2)
    print('    rank M_{r,2r} = C(2r-1,2) (r = 2, 3), full rank C(t,2) at t = 2r+1.')
    # the kernel at t = 2r is exactly {p(i,j) = f(i) + f(j), sum f = 0} (dimension t - 1)
    for r in (2, 3):
        t = 2 * r
        Is, es, M, Ms = mats(r, t)
        assert comb(t, 2) - rank_rational(M) == t - 1
        for v in range(1, t):
            f = [0] * t
            f[0], f[v] = 1, -1
            pvec = [f[a] + f[b] for a, b in es]
            assert all(sum(x * y for x, y in zip(row, pvec)) == 0 for row in M)
    print('    kernel of M_{r,2r} = {f(i)+f(j) : sum f = 0}: densities 1/2 + f(u) + f(v) have all bisections right.')
    # deviation of the graphon 1/2 + f(x) + f(y): kernel -2(f(x)+f(y)) has eigenvalues +-2||f||_2,
    # so dev -> 32 (int f^2)^2 <= 32/256 = 1/8, with equality for f = +-1/4 (the example of p.180)
    K2 = [[F(-2) * (fx + fy) for fy in (F(1, 4), F(-1, 4))] for fx in (F(1, 4), F(-1, 4))]
    half = [[x / 2 for x in row] for row in K2]          # two blocks of measure 1/2
    assert trace4(half) == F(1, 8) == 32 * F(1, 16) ** 2

    # (f) Fact 11.1: delta^(a) delta^(b) = delta^(a+b) if a, b are disjoint base 2, trivial otherwise
    for a in range(0, 40):
        for b in range(0, 40):
            assert (comb(a + b, a) % 2 == 1) == (a & b == 0)
    n = 7
    for k, a, b in ((1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2), (2, 1, 1), (2, 1, 2), (2, 2, 1), (1, 1, 3), (1, 3, 1)):
        H = [e for e in combinations(range(n), k) if random.random() < 0.5]
        lhs = coboundary(n, k + b, coboundary(n, k, H, b), a)
        if a & b == 0:
            assert lhs == coboundary(n, k, H, a + b)
        else:
            assert lhs == set()
    print('(f) Fact 11.1 checked on random k-graphs (n = 7) and C(a+b,a) odd iff a & b = 0 for a, b < 40.')

    # (g) Theorem 11.1.  With mu-bar = 1 on repeated arguments, dev H = 1 exactly iff H = delta^(1)(G)
    #     iff every (k+1)-set contains an even number of edges.  k = 3.
    for n in (4, 5):
        idx, counts = octahedron_masks(n, 3)
        trip = list(idx)
        total = n ** 6
        assert sum(counts.values()) == total
        pairs = list(combinations(range(n), 2))
        image = set()
        for bits in range(1 << len(pairs)):
            G = [pairs[i] for i in range(len(pairs)) if bits >> i & 1]
            image.add(sum(1 << idx[X] for X in coboundary(n, 2, G, 1)))
        assert len(image) == 2 ** comb(n - 1, 2)
        ones, mind = set(), None
        for H in range(1 << len(trip)):
            s = sum(c if bin(m & H).count('1') % 2 == 0 else -c for m, c in counts.items())
            d = F(s, total)
            assert d >= 1 - F(n - 1, n) ** 2            # Fact 4.2 for k = 3
            mind = d if mind is None or d < mind else mind
            if s == total:
                ones.add(H)
            even4 = all(sum(H >> idx[X] & 1 for X in combinations(Y, 3)) % 2 == 0
                        for Y in combinations(range(n), 4))
            assert (s == total) == even4 == (H in image)
        assert ones == image
        print('(g) k = 3, n = %d: dev = 1 for exactly %d of %d 3-graphs = the coboundaries delta^(1)(G)'
              % (n, len(ones), 1 << len(trip)))
        print('    = the 3-graphs with an even number of edges in every 4-set (two-graphs); min dev = %s' % mind)
        # delta^(2) of a set of points: triples meeting S in an odd number of points
        S = {0}
        H2 = sum(1 << idx[X] for X in trip if len(S & set(X)) % 2)
        s = sum(c if bin(m & H2).count('1') % 2 == 0 else -c for m, c in counts.items())
        assert s < total
        print('    delta^(2)({0}) (triples through one point): dev = %s < 1' % F(s, total))
    # kernel dimensions: all octahedra (paper's convention) versus proper octahedra only
    for n in (5, 6, 7):
        idx, counts = octahedron_masks(n, 3)
        assert comb(n, 3) - gf2_rank(counts) == comb(n - 1, 2)
    out = []
    for n in (6, 7, 8, 9):
        idx, masks = proper_octahedron_masks_3(n)
        dim = comb(n, 3) - gf2_rank(masks)
        # the family of Theorem 11.1 for k = 3: delta^(1)(graphs) + delta^(2)(point sets) + delta^(3)
        gens = [sum(1 << idx[X] for X in idx if set(e) <= set(X)) for e in combinations(range(n), 2)]
        gens += [sum(1 << idx[X] for X in idx if v in X) for v in range(n)]
        gens += [(1 << len(idx)) - 1]
        assert all(bin(g & m).count('1') % 2 == 0 for g in gens for m in masks)
        assert gf2_rank(gens) == dim == comb(n, 2)
        out.append((n, dim))
    print('    GF(2)-dimension of {H : all octahedra even}: C(n-1,2) with degenerate octahedra (n = 5, 6, 7);')
    print('    with proper octahedra only it is C(n,2) (n, dim):', out, 'and equals the span of')
    print('    delta^(1)(graphs), delta^(2)(point sets), delta^(3): Theorem 11.1 is the proper-octahedron statement')
    print('    (the two images meet in the complete 3-graph = delta^(1)(K_n) = delta^(2)(V)).')

    # (h) tournaments: n^4 dev T = n(n-1)(n-2)(n-3)/3 + 2n(n-1)(n-2) - 5n(n-1) + n - 32 (N_so + N_si)
    def tour(n, bits):
        S = [[0] * n for _ in range(n)]
        for i, (a, b) in enumerate(combinations(range(n), 2)):
            s = 1 if bits >> i & 1 else -1
            S[a][b], S[b][a] = s, -s
        return S

    def n4dev(n, S):
        M = [row[:] for row in S]
        for i in range(n):
            M[i][i] = 1
        return trace4(M)

    def count_types(n, S):
        cnt = {'TT': 0, 'ST': 0, 'so': 0, 'si': 0}
        for Q in combinations(range(n), 4):
            sc = tuple(sorted(sum(1 for y in Q if y != x and S[x][y] == 1) for x in Q))
            cnt[{(0, 1, 2, 3): 'TT', (1, 1, 2, 2): 'ST', (1, 1, 1, 3): 'so', (0, 2, 2, 2): 'si'}[sc]] += 1
        return cnt

    def main_term(n):
        return n * (n - 1) * (n - 2) * (n - 3) // 3 + 2 * n * (n - 1) * (n - 2) - 5 * n * (n - 1) + n

    # sign sums over the three Hamiltonian 4-cycles of each 4-node tournament type
    seen = {}
    for bits in range(64):
        S = tour(4, bits)
        t = [k for k, v in count_types(4, S).items() if v][0]
        tot = sum(S[q[0]][q[1]] * S[q[1]][q[2]] * S[q[2]][q[3]] * S[q[3]][q[0]] for q in permutations(range(4)))
        seen.setdefault(t, set()).add(tot // 8)
    assert seen == {'TT': {1}, 'ST': {1}, 'so': {-3}, 'si': {-3}}
    for n in (1, 2, 3, 4, 5):
        best = None
        for bits in range(1 << comb(n, 2)):
            S = tour(n, bits)
            c = count_types(n, S)
            N = c['so'] + c['si']
            v = n4dev(n, S)
            assert v == main_term(n) - 32 * N
            best = v if best is None or v > best else best
        assert best == main_term(n)
        assert F(best, n ** 4) == F(1, 3) - F(22, 3 * n * n) + F(8, n ** 3)
    for n in (6, 7, 9, 12):
        for _ in range(60):
            S = tour(n, random.getrandbits(comb(n, 2)))
            c = count_types(n, S)
            assert n4dev(n, S) == main_term(n) - 32 * (c['so'] + c['si'])
    print('(h) identity n^4 dev T = n(n-1)(n-2)(n-3)/3 + 2n(n-1)(n-2) - 5n(n-1) + n - 32(N_so + N_si):')
    print('    all tournaments on n <= 5 nodes, 240 random ones on 6-12 nodes.')
    vals = []
    for n in range(2, 16):
        S = tour(n, (1 << comb(n, 2)) - 1)                      # transitive
        c = count_types(n, S)
        assert c['so'] + c['si'] == 0 and n4dev(n, S) == main_term(n)
        if n % 2:                                               # circular: i -> i+1, ..., i+(n-1)/2
            C = [[0] * n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    if i != j:
                        C[i][j] = 1 if (j - i) % n <= (n - 1) // 2 else -1
            cc = count_types(n, C)
            assert cc['so'] + cc['si'] == 0 and n4dev(n, C) == main_term(n)
        v = F(main_term(n), n ** 4)
        assert v == F(1, 3) - F(22, 3 * n * n) + F(8, n ** 3) < F(1, 3)
        vals.append(v)
    assert all(vals[i] < vals[i + 1] for i in range(len(vals) - 1))
    print('    max over n-node tournaments = 1/3 - 22/(3n^2) + 8/n^3 (n = 2..5 exhaustively: %s),'
          % ', '.join(str(v) for v in vals[:4]))
    print('    attained by the transitive and the circular tournaments; increasing to 1/3 = rho.')
    # T*: three random parts X -> Y -> Z -> X
    Cm = [[0, 1, -1], [-1, 0, 1], [1, -1, 0]]
    assert F(trace4(Cm), 3 ** 4) == F(2, 9)
    n = 60
    part = [i * 3 // n for i in range(n)]
    S = [[0] * n for _ in range(n)]
    for a, b in combinations(range(n), 2):
        if part[a] == part[b]:
            s = random.choice((1, -1))
        else:
            s = 1 if (part[b] - part[a]) % 3 == 1 else -1
        S[a][b], S[b][a] = s, -s
    d = n4dev(n, S) / n ** 4
    c = count_types(n, S)
    assert abs(d - 2 / 9) < 0.03
    print('    T* (n = 60): dev = %.4f (limit 2/9 = 0.2222); fraction of 4-sets "3-cycle + source/sink" = %.4f (limit 1/12)'
          % (d, (c['so'] + c['si']) / comb(n, 4)))
    # random tournament: that fraction is about 1/4, the largest possible
    S = tour(40, random.getrandbits(comb(40, 2)))
    c = count_types(40, S)
    fr = (c['so'] + c['si']) / comb(40, 4)
    assert abs(fr - 0.25) < 0.02 and abs(n4dev(40, S) / 40 ** 4 - 2 / 40) < 0.02
    print('    random tournament (n = 40): fraction %.4f (1/4), dev = %.4f (about 2/n)' % (fr, n4dev(40, S) / 40 ** 4))


    # (i) the question of p.191: dev_l = o(1) and dev_(l+1) = 1 + o(1)?  The paper's own
    #     G_l = delta^(k-l)(P^(l)) does it: every proper (l+1)-octahedron product is +1.
    def paley_sign(p, l):
        qr = {x * x % p for x in range(1, p)}
        return {e: (1 if sum(e) % p in qr or sum(e) % p == 0 else -1) for e in combinations(range(p), l)}

    k = 3
    vals = {}
    for p in (7, 11):
        G1 = sign_coboundary(p, 1, paley_sign(p, 1), k)      # l = 1: triples with an odd number of non-residues
        G2 = sign_coboundary(p, 2, paley_sign(p, 2), k)      # l = 2: delta^(1) of the Paley sum graph
        vals[p] = (dev_l(p, k, 1, G1), dev_l(p, k, 2, G1), dev_l(p, k, 2, G2))
    assert vals[11][0] < vals[7][0] < F(1, 4) and vals[11][2] < vals[7][2] < F(1, 4)     # dev_l -> 0
    assert vals[7][1] < vals[11][1] and 1 - vals[11][1] < F(6, 11) and 1 - vals[7][1] < F(6, 7)
    assert dev_l(7, k, 3, sign_coboundary(7, 2, paley_sign(7, 2), k)) == 1
    # structural reason, for an arbitrary l-graph: on distinct vertices each l-subset lies in an even
    # number of the 2^(l+1) k-sets of an (l+1)-octahedron
    n = 9
    for l in (1, 2):
        mul = {e: random.choice((1, -1)) for e in combinations(range(n), l)}
        G = sign_coboundary(n, l, mul, k)
        for _ in range(3000):
            tup = random.sample(range(n), 2 * (l + 1) + (k - l - 1))
            w = tup[2 * (l + 1):]
            pr = 1
            for eps in product((0, 1), repeat=l + 1):
                pr *= G[tuple(sorted([tup[2 * i + eps[i]] for i in range(l + 1)] + w))]
            assert pr == 1
    print('(i) k = 3, G_l = delta^(3-l)(Paley l-graph), p = 7, 11:')
    print('    l = 1: dev_1 = %.3f, %.3f   dev_2 = %.3f, %.3f (= 1 - O(1/p))' %
          (vals[7][0], vals[11][0], vals[7][1], vals[11][1]))
    print('    l = 2: dev_2 = %.3f, %.3f   dev_3 = 1 exactly' % (vals[7][2], vals[11][2]))
    print('    all proper (l+1)-octahedra of delta^(k-l)(any l-graph) are even: dev_(l+1) = 1 - O(1/n).')

    # (j) the question of p.182: do balanced tripartition counts force dev = o(1) for 3-graphs?  No.
    n = 12
    trip = list(combinations(range(n), 3))
    H = {e for e in trip if random.random() < 0.5}

    def inside(X):
        Xs = set(X)
        return sum(1 for e in H if Xs.issuperset(e))

    for _ in range(50):
        perm = random.sample(range(n), n)
        a, b = random.randint(1, 5), random.randint(1, 5)
        A, B, C = perm[:a], perm[a:a + b], perm[a + b:]
        direct = sum(1 for e in H if len(set(e) & set(A)) == 1 and len(set(e) & set(B)) == 1 and len(set(e) & set(C)) == 1)
        assert direct == (inside(A + B + C) - inside(A + B) - inside(A + C) - inside(B + C)
                          + inside(A) + inside(B) + inside(C))
    print('(j) e(A,B,C) = e(ABC) - e(AB) - e(AC) - e(BC) + e(A) + e(B) + e(C): transversal counts are')
    print('    determined by the edge counts of vertex subsets (property Q_6 / dev_2 = o(1)).')
    # Spencer's example delta^(1)(random graph): dev = 1, tripartition counts random-like
    n = 30
    g = {e: random.choice((1, -1)) for e in combinations(range(n), 2)}
    worst = 0
    for _ in range(300):
        perm = random.sample(range(n), n)
        A, B, C = perm[:10], perm[10:20], perm[20:]
        cnt = sum(1 for x in A for y in B for z in C
                  if g[tuple(sorted((x, y)))] * g[tuple(sorted((x, z)))] * g[tuple(sorted((y, z)))] == -1)
        worst = max(worst, abs(cnt - 500))
    assert worst < 80
    print('    delta^(1)(G_1/2), n = 30: over 300 balanced tripartitions |e(A,B,C) - n^3/54| <= %d (n^3/54 = 500);' % worst)
    print('    its deviation is exactly 1 (block (g)).')
    # a second obstruction at equal thirds, with the wrong density on a half: p = 1/2 + f(x)+f(y)+f(z)
    n = 12
    f = [F(1, 6)] * (n // 2) + [F(-1, 6)] * (n // 2)
    for _ in range(200):
        perm = random.sample(range(n), n)
        A, B, C = perm[:4], perm[4:8], perm[8:]
        assert sum(F(1, 2) + f[x] + f[y] + f[z] for x in A for y in B for z in C) == F(n ** 3, 54)
    assert F(1, 2) + 3 * F(1, 6) == 1 and F(1, 2) - 3 * F(1, 6) == 0
    print('    edge probabilities 1/2 + f(x)+f(y)+f(z), f = +-1/6 on two halves: every balanced tripartition')
    print('    has expected count exactly n^3/54, while one half is complete and the other empty.')


    # (k) Theorem 8.1 for k = 2.  (i) disc <= dev^(1/4) is sharp (density shift); (ii) improves to a
    #     linear bound: n^4 dev <= 4 n^2 R, R = max over rectangles S x T of |sum mu-bar|, and
    #     R <= 5.5 n^2 disc + n, so dev <= 22 disc + 4/n  (the paper has dev <= 16 disc^(1/4)).
    def rect_and_disc(n, M):
        R = 0
        D = 0
        for Smask in range(1 << n):
            S = [x for x in range(n) if Smask >> x & 1]
            col = [sum(M[x][y] for x in S) for y in range(n)]
            R = max(R, sum(c for c in col if c > 0), -sum(c for c in col if c < 0))
            D = max(D, abs(sum(M[x][y] for x in S for y in S if x != y)))
        return R, D          # disc = D / n^2

    cases = []
    for n in (3, 4, 5):
        pairs = list(combinations(range(n), 2))
        for bits in range(1 << len(pairs)):
            cases.append((n, [pairs[i] for i in range(len(pairs)) if bits >> i & 1]))
    for n in (8, 10):
        pairs = list(combinations(range(n), 2))
        for _ in range(15):
            pr = random.random()
            cases.append((n, [e for e in pairs if random.random() < pr]))
    for n, edges in cases:
        M = sign_matrix(n, edges)
        R, D = rect_and_disc(n, M)
        t4 = trace4(M)
        assert t4 <= 4 * n * n * R
        assert 2 * R <= 11 * D + 2 * n
        # (i) holds with an additive 1/n: sum_{x != y in W} mu <= |W| (||M|| + 1)
        assert F(D, n * n) <= float(F(t4, n ** 4)) ** 0.25 + 1 / n + 1e-12
        assert F(t4, n ** 4) <= 22 * F(D, n * n) + F(4, n)                   # improved (ii)
    print('(k) k = 2, %d graphs: disc <= dev^(1/4) + 1/n;  n^4 dev <= 4 n^2 R;  R <= 5.5 n^2 disc + n;' % len(cases))
    print('    hence dev <= 22 disc + 4/n (linear), against dev <= 16 disc^(1/4) in Theorem 8.1(ii).')
    # the literal (i) fails for complete graphs under the convention mu-bar = 1 on the diagonal
    for n in range(4, 40):
        disc = F(n - 1, n)
        dev = F((n - 2) ** 4 + 16 * (n - 1), n ** 4)
        assert disc ** 4 > dev
    print('    Theorem 8.1(i) as printed fails for K_n, n >= 4: disc = 1 - 1/n > dev^(1/4) (K_4: 0.75 > 0.707).')


# ----------------------------------------------------------------------------
# 1991_02  Further results on maximal anti-Ramsey graphs
# ----------------------------------------------------------------------------
def check_91_02():
    section('check_91_02  Burr-Erdos-Frankl-Graham-Sos, Further results on maximal anti-Ramsey graphs')

    def path(k):
        return k, [(i, i + 1) for i in range(k - 1)]

    def cycle(k):
        return k, [tuple(sorted((i, (i + 1) % k))) for i in range(k)]

    def complete(k):
        return k, list(combinations(range(k), 2))

    def bip(s, t):
        return s + t, [(i, s + j) for i in range(s) for j in range(t)]

    def adjset(edges):
        return set(edges) | {(b, a) for a, b in edges}

    def strongly_independent_pair(edges):
        E = adjset(edges)
        for e, f in combinations(edges, 2):
            if set(e) & set(f):
                continue
            if not any((x, y) in E for x in e for y in f):
                return True
        return False

    # (a) which small graphs contain two strongly independent edges (= an induced 2K_2)
    table = {'P3': path(3), 'P4': path(4), 'P5': path(5), 'P6': path(6), 'C4': cycle(4), 'C5': cycle(5),
             'C6': cycle(6), 'C7': cycle(7), 'K3': complete(3), 'K4': complete(4), 'K5': complete(5),
             'K_{2,3}': bip(2, 3), 'K_{3,3}': bip(3, 3), 'K_{1,4}': bip(1, 4), '2K2': (4, [(0, 1), (2, 3)])}
    res = {name: strongly_independent_pair(g[1]) for name, g in table.items()}
    assert [k for k, v in res.items() if v] == ['P5', 'P6', 'C6', 'C7', '2K2']
    print('(a) two strongly independent edges:', [k for k, v in res.items() if v])
    print('    none:', [k for k, v in res.items() if not v])

    # (b) a strong edge colouring (colour classes induced matchings) makes every copy of every L
    #     without two strongly independent edges totally multicoloured
    def strong_colouring(n, edges):
        E = adjset(edges)
        col = {}
        for e in edges:
            used = set()
            for f, c in col.items():
                if set(e) & set(f) or any((x, y) in E for x in e for y in f):
                    used.add(c)
            c = 0
            while c in used:
                c += 1
            col[e] = c
        return col

    def copies_tmc(n, edges, col, L):
        k, Ledges = L
        E = adjset(edges)
        ncop = 0
        for q in permutations(range(n), k):
            if all((q[a], q[b]) in E for a, b in Ledges):
                ncop += 1
                cs = [col[tuple(sorted((q[a], q[b])))] for a, b in Ledges]
                if len(set(cs)) < len(cs):
                    return ncop, False
        return ncop, True

    tot = 0
    for _ in range(12):
        n = 7
        edges = [e for e in combinations(range(n), 2) if random.random() < 0.6]
        col = strong_colouring(n, edges)
        for name in ('P4', 'C4', 'C5', 'K4', 'K_{2,3}', 'K_{1,4}'):
            ncop, ok = copies_tmc(n, edges, col, table[name])
            assert ok, name
            tot += ncop
    print('(b) 12 random graphs on 7 vertices with greedy strong edge colourings: all %d labelled copies' % tot)
    print('    of P4, C4, C5, K4, K_{2,3}, K_{1,4} are totally multicoloured.')
    n5, e5 = path(5)
    col = {e5[0]: 0, e5[1]: 1, e5[2]: 2, e5[3]: 0}       # a strong colouring of P5 with 3 colours
    E = adjset(e5)
    assert not any((x, y) in E for x in e5[0] for y in e5[3])
    assert not copies_tmc(5, e5, col, path(5))[1]
    print('    P5 itself has a strong edge colouring with 3 colours, which is not TMC for P5.')

    # (c) chi_S(G, P4) versus the strong chromatic index: equal unless two adjacent edges lie on no P4
    def chi_S(n, edges, L, maxc=6):
        for c in range(1, maxc + 1):
            for assign in product(range(c), repeat=len(edges)):
                col = dict(zip(edges, assign))
                if copies_tmc(n, edges, col, L)[1]:
                    return c
        return None

    def strong_index(n, edges, maxc=6):
        E = adjset(edges)
        conf = [(i, j) for i, j in combinations(range(len(edges)), 2)
                if set(edges[i]) & set(edges[j]) or any((x, y) in E for x in edges[i] for y in edges[j])]
        for c in range(1, maxc + 1):
            for assign in product(range(c), repeat=len(edges)):
                if all(assign[i] != assign[j] for i, j in conf):
                    return c
        return None

    paw = [(0, 1), (0, 2), (1, 2), (0, 3)]
    assert chi_S(4, paw, path(4)) == 3 and strong_index(4, paw) == 4
    assert chi_S(3, complete(3)[1], path(4)) == 1 and strong_index(3, complete(3)[1]) == 3
    c5 = cycle(5)[1]
    assert chi_S(5, c5, path(4)) == 5 == strong_index(5, c5)
    k4 = complete(4)[1]
    assert chi_S(4, k4, path(4)) == 6 == strong_index(4, k4)
    print('(c) chi_S(G,P4) = strong chromatic index for C5 (5) and K4 (6); but triangle: 1 < 3, paw: 3 < 4')
    print('    (two adjacent edges need a common P4): in general chi_S(G,P4) <= strong chromatic index.')

    # (d) 2K_2 shows the hypothesis "maximum degree >= 2" of Theorem 1 is needed:
    #     colour classes of an anti-Ramsey colouring for 2K_2 are stars or triangles, and stars suffice
    for n in (4, 5):
        pairs = list(combinations(range(n), 2))
        for bits in range(1, 1 << len(pairs)):
            cls = [pairs[i] for i in range(len(pairs)) if bits >> i & 1]
            pairwise_meet = all(set(e) & set(f) for e, f in combinations(cls, 2))
            verts = set(v for e in cls for v in e)
            star = any(all(v in e for e in cls) for v in verts)
            tri = len(cls) == 3 and len(verts) == 3
            assert pairwise_meet == (star or tri)
    print('(d) pairwise intersecting edge sets are stars or triangles (n <= 5): chi_S(n, eps n^2, 2K_2) = Theta(n).')

    # (e) Lemma 1 (Koenig): a bipartite graph with max degree < m and no m independent edges has
    #     at most (m-1)^2 edges; m-1 disjoint stars K_{1,m-1} show this is sharp.
    for m in range(2, 8):
        stars = [((i, 0), (i, j)) for i in range(m - 1) for j in range(1, m)]
        assert len(stars) == (m - 1) ** 2
        deg = {}
        for u, v in stars:
            deg[u] = deg.get(u, 0) + 1
            deg[v] = deg.get(v, 0) + 1
        assert max(deg.values()) == m - 1            # no vertex of degree m
        assert len({u for u, v in stars}) == m - 1   # the centres cover all edges: no m independent edges
    # Lemma 7: C(a+b, a) < n for a <= x log n, b <= y log n, y <= f(x) = 1/(x+2)
    def expo(x, y, base):
        # exponent of n in C((x+y) log n, x log n), up to o(1)
        s = x + y
        h = -(x / s) * log(x / s) - (y / s) * log(y / s)      # nats
        return s * h / log(base)

    worst_e = max(expo(x / 50, 1 / (x / 50 + 2), 2.718281828459045) for x in range(1, 2001))
    worst_2 = max(expo(x / 50, 1 / (x / 50 + 2), 2) for x in range(1, 2001))
    assert worst_e < 0.82 and worst_2 > 1
    for N in (10 ** 6, 10 ** 12, 10 ** 30):
        for x10 in range(1, 80):
            x = x10 / 10
            a = int(x * log(N))
            b = int(log(N) / (x + 2))
            assert comb(a + b, a) < N
    print('(e) Lemma 7 with natural logarithms: C(a+b,a) <= n^%.3f (checked for n = 1e6, 1e12, 1e30);' % worst_e)
    print('    with logarithms to base 2 the exponent would reach %.3f > 1.' % worst_2)


# ----------------------------------------------------------------------------
# mis_10_encyclopedia   Frankl-Graham, A brief survey of combinatorics
# ----------------------------------------------------------------------------
def check_mis10():
    section('check_mis10  Frankl-Graham survey: items (49) graph theory, (28) and (25) Ramsey theory')

    # (a) Chung-Garey, item (49): adding t edges to G gives d(G') >= (d(G) - t)/(t + 1).
    def diameter(n, adj):
        worst = 0
        for s in range(n):
            dist = [-1] * n
            dist[s] = 0
            queue = [s]
            for u in queue:
                for v in adj[u]:
                    if dist[v] < 0:
                        dist[v] = dist[u] + 1
                        queue.append(v)
            worst = max(worst, max(dist))
        return worst

    rows = []
    for t, nmax in ((1, 14), (2, 11), (3, 8)):
        for n in range(4, nmax + 1):
            non = [(a, b) for a, b in combinations(range(n), 2) if b - a > 1]
            best = n
            for add in combinations(non, t):
                adj = [[] for _ in range(n)]
                for i in range(n - 1):
                    adj[i].append(i + 1)
                    adj[i + 1].append(i)
                for a, b in add:
                    adj[a].append(b)
                    adj[b].append(a)
                best = min(best, diameter(n, adj))
            d = n - 1
            lower = -((-(d - t)) // (t + 1))       # ceil((d - t)/(t + 1))
            assert best >= lower
            rows.append((t, n, best, lower))
    for t in (1, 2, 3):
        print('(a) t = %d: (vertices of the path, least diameter after adding t edges, ceil((d-t)/(t+1))):' % t)
        print('   ', [(n, b, l) for tt, n, b, l in rows if tt == t])
    eq = [(t, n) for t, n, b, l in rows if b == l]
    print('    the bound holds; equality in', len(eq), 'of', len(rows), 'cases:', eq)

    # (b) item (28) for r = 1: two colours, every triangle with exactly two colours: n <= 5
    pairs = list(combinations(range(5), 2))
    pent = {e: (0 if (e[1] - e[0]) % 5 in (1, 4) else 1) for e in pairs}
    assert all(len({pent[(a, b)], pent[(a, c)], pent[(b, c)]}) == 2 for a, b, c in combinations(range(5), 3))
    pairs6 = list(combinations(range(6), 2))
    tri6 = [tuple(pairs6.index(p) for p in ((a, b), (a, c), (b, c))) for a, b, c in combinations(range(6), 3)]
    for bits in range(1 << 15):
        assert any((bits >> i & 1) == (bits >> j & 1) == (bits >> k & 1) for i, j, k in tri6)
    # r = 2: the product colouring of K_25 with 4 colours
    V = [(a, b) for a in range(5) for b in range(5)]

    def col(u, v):
        if u[0] != v[0]:
            return pent[tuple(sorted((u[0], v[0])))]
        return 2 + pent[tuple(sorted((u[1], v[1])))]

    assert all(len({col(u, v), col(u, w), col(v, w)}) == 2 for u, v, w in combinations(V, 3))
    print('(b) item (28): pentagon colouring of K_5 (r = 1) and its product on K_25 (r = 2, four colours):')
    print('    every triangle has exactly two colours; every 2-colouring of K_6 has a one-coloured triangle.')

    # (c) item (25), Cameron's problem as printed: for EVERY sequence A of nonzero integers there is a
    #     sum-free subsequence of relative density >= 1/3:  B = {a in A : frac(theta a) in (1/3, 2/3)}.
    q = 10007                                   # prime, q = 2 (mod 3); theta = j/q
    mid = [r for r in range(1, q) if q < 3 * r < 2 * q]
    assert len(mid) == 3336 and 3 * len(mid) > q - 1
    midset = set(mid)
    seqs = {'powers of 2': [2 ** i for i in range(1, 201)],
            'squares': [i * i for i in range(1, 201) if i % q],
            'factorial-like': [],
            'random gaps': []}
    x = 1
    for i in range(2, 202):
        x = x * i + 1
        if x % q:
            seqs['factorial-like'].append(x)
    x = 0
    for i in range(200):
        x += random.randint(1, 10 ** 6)
        if x % q:
            seqs['random gaps'].append(x)
    for name, A in seqs.items():
        res = [a % q for a in A]
        assert all(res)
        tot, best, bestj = 0, -1, None
        for j in range(1, q):
            c = sum(1 for r in res if (j * r) % q in midset)
            tot += c
            if c > best:
                best, bestj = c, j
        assert tot == len(A) * len(mid)          # each a contributes exactly 3336 values of j
        assert 3 * best >= len(A)
        B = [a for a in A if (bestj * a) % q in midset]
        Bs = set(B)
        assert not any((u + v) in Bs for u in B for v in B)
        print('(c) %-15s %d terms: theta = %d/%d gives a sum-free subsequence with %d terms (>= n/3)'
              % (name + ':', len(A), bestj, q, best))
    print('    (averaging over theta: mean relative size exactly 3336/10006 > 1/3 for every finite prefix;')
    print('    reverse Fatou / Weyl give one theta for the whole sequence).')


if __name__ == '__main__':
    blocks = [(name, fn) for name, fn in sorted(globals().items())
              if name.startswith('check_') and callable(fn)]
    for name, fn in blocks:
        if ONLY and not any(a in name for a in ONLY):
            continue
        fn()
    print('\nall requested checks passed')
