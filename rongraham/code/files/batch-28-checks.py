#!/usr/bin/env python3
"""Reader computations for batch 28 (1999_03, 2000_01, 2000_02, 2001_01, 2001_03,
2001_04, 2001_05, 2001_06, 2001_07).

Run:  python3 batch-28-checks.py            (about 10 s)
      python3 batch-28-checks.py 01_06      (only the checks whose name contains the argument)
      python3 batch-28-checks.py slow       (adds the u+w = 3 entries of Table 1 of 2001_04, ~5-10 min,
                                             and the maximal intersecting families on 7 points, ~30 s)

Plain Python 3, standard library only.  Every block prints what it checked;
an AssertionError means a statement recorded in the notes is wrong.
The notes cite the blocks as `check_99_03`, `check_00_01`, `check_00_02`, `check_01_01`,
`check_01_03`, `check_01_04`, `check_01_05`, `check_01_06`, `check_01_07`.
"""
import sys
import random
import itertools
from collections import deque
from fractions import Fraction as F
from math import comb, factorial, log, log2, sqrt, gcd, isqrt

ARGS = sys.argv[1:]
SLOW = 'slow' in ARGS
ONLY = [a for a in ARGS if a != 'slow']
random.seed(2001)


def section(name):
    print('\n' + '=' * 78)
    print(name)
    print('=' * 78)


# =============================================================== 1999_03
def H3(b, c, N):
    """g(b)=c, g(n+1)=floor((n+1) g(n)/(n-2)) (cubic case, alpha=3, a=2); returns g(N)/C(N,3)."""
    g = c
    for n in range(b, N):
        g = (n + 1) * g // (n - 2)
    return F(g, comb(N, 3))


def cval(p, q, beta, i):
    return (p * comb(i, 2) + 3 * beta) % q


def balanced_at(p, q, beta):
    return sum(2 * beta - cval(p, q, beta, i) for i in range(1, 2 * q + 1)) == 0


def almost_balanced_at(p, q, beta):
    s = sum(2 * beta - cval(p, q, beta, i) for i in range(0, 2 * q))
    z = sum(1 for i in range(0, 2 * q) if cval(p, q, beta, i) == 0)
    return s == q * z


def betas(p, q, fn=balanced_at):
    # sum of c_i <= 2q(q-1) forces beta <= (q-1)/2 for balance; search a safe range
    return [b for b in range(0, q + 1) if fn(p, q, b)]


def check_99_03():
    section('check_99_03  Graham-Yan, limit of g(n+1)=floor((1+alpha/(n-a))g(n))')
    # (a) quadratic case, Theorem 4: initial values g(m)=0..C(m,2)-1 give the fractions p/q,
    #     0<=p<q<m (unreduced, with multiplicity) in increasing order
    for m in range(3, 9):
        lim = []
        for c in range(comb(m, 2)):
            g = c
            for n in range(m, 20000):
                g = (n + 1) * g // (n - 1)
            lim.append(F(g, comb(20000, 2)).limit_denominator(2 * m))
        assert lim == sorted(F(p, q) for q in range(1, m) for p in range(q)), m
    print('(a) Theorem 4 (quadratic case) reproduced for m = 3..8: limits are the p/q, 0<=p<q<m, in order.')
    # (b) Table I (cubic case)
    table = [(4, 1, F(4, 23), (4, 23), 4), (4, 2, F(6, 13), (6, 13), 4), (4, 3, F(2, 3), (6, 9), 1),
             (5, 1, F(6, 109), (6, 109), 28), (5, 2, F(4, 23), (4, 23), 4), (5, 3, F(4, 15), (12, 45), 14),
             (5, 5, F(6, 13), (6, 13), 4), (5, 6, F(4, 7), (4, 7), 2), (5, 7, F(2, 3), (6, 9), 1),
             (5, 9, F(6, 7), (6, 7), 1), (6, 7, F(15, 47), (15, 47), 14), (6, 9, F(9, 22), (18, 44), 9),
             (6, 11, F(11, 21), (33, 63), 10), (6, 15, F(3, 5), (3, 5), 1), (6, 17, F(4, 5), (4, 5), 1),
             (6, 19, F(10, 11), (10, 11), 2)]
    N = 60000
    wrong = []
    for b, c, lim, (p, q), beta in table:
        assert balanced_at(p, q, beta), (p, q, beta)
        assert F(p, q) == lim
        h = H3(b, c, N)
        if abs(float(h) - float(lim)) > 1e-3:
            wrong.append((b, c, float(h)))
    assert wrong == [(6, 15, wrong[0][2])] and abs(wrong[0][2] - 0.70907746) < 1e-4
    assert abs(float(H3(6, 13, N)) - 0.6) < 1e-4
    print('(b) Table I: every balanced-pair claim holds; 15 of 16 limits reproduced (N = %d). Row g(6)=15'
          ' printed 3/5 is wrong: g(6)=15 gives %.8f; g(6)=13 gives 3/5.' % (N, wrong[0][2]))
    extra = {(4, 23): betas(4, 23), (12, 45): betas(12, 45), (15, 47): betas(15, 47), (33, 63): betas(33, 63)}
    assert extra == {(4, 23): [4, 6], (12, 45): [8, 14], (15, 47): [12, 14], (33, 63): [10, 16]}
    print('    all balancing betas:', extra)
    # (c) unknown limits (paper: H(5,4), H(5,8) unknown) and Applegate's value
    N1 = 200000
    vals = {(5, 4): float(H3(5, 4, N1)), (5, 8): float(H3(5, 8, N1)),
            (6, 3): float(H3(6, 3, N1)), (6, 5): float(H3(6, 5, N1))}
    A = 296320242506846883118138491
    NA = 1674700005
    app = A / comb(NA, 3)
    assert abs(app - vals[(5, 4)]) < 1e-8
    print('(c) H(5,4) ~ %.11f, H(5,8) ~ %.11f, H(6,3) ~ %.11f, H(6,5) ~ %.11f (N = %d); Applegate\'s'
          ' g(1674700005) / C(N,3) = %.12f, consistent.' % (vals[(5, 4)], vals[(5, 8)], vals[(6, 3)],
                                                           vals[(6, 5)], N1, app))
    # (d) Example 2: (6,47) not balanced, almost balanced at 11 only; zeros c_i; g(493)=2534050 -> 6/47
    assert betas(6, 47) == [] and betas(6, 47, almost_balanced_at) == [11]
    assert [i for i in range(94) if cval(6, 47, 11, i) == 0] == [23, 25, 70, 72]
    h = H3(493, 2534050, 300000)
    assert abs(float(h) - 6 / 47) < 1e-6
    print('(d) Example 2: (6,47) almost balanced only at beta=11, c_i=0 at i=23,25,70,72;'
          ' g(493)=2534050 gives %.9f vs 6/47 = %.9f.' % (float(h), 6 / 47))
    # (e) Conjecture 1 "(k,k+1) balanced for prime k": false as printed (k=2,3,5,...); the reading
    #     "(q-1,q) balanced for prime q" (fits Table II, q<=19) fails first at q=37
    def balanced_up_to_scaling(p, q):
        i = gcd(q, 6)          # Theorem 6: (tp,tq) balanced for some t iff (ip,iq) is
        return bool(betas(i * p, i * q))
    lit = [k for k in (2, 3, 5, 7, 11, 13) if balanced_up_to_scaling(k, k + 1)]
    assert lit == [2, 5]
    primes = [q for q in range(5, 110) if all(q % d for d in range(2, isqrt(q) + 1))]
    fails = [q for q in primes if not betas(q - 1, q)]
    assert fails[:4] == [37, 43, 61, 67]
    assert betas(30, 31) == [8, 9] and betas(28, 29) == [8]
    print('(e) Conjecture 1 as printed: among k = 2,3,5,7,11,13 only k = 2, 5 give a balanced pair even after'
          ' Theorem-6 scaling ((2,3) itself is not balanced; Table II uses (6,9)). Reading (q-1,q), q prime: true for'
          ' q <= 31, false for q =', fails[:8], '...')
    # (f) Conjecture 2 consistency: no balanced pair (after scaling) for p/2^t, p odd, other than 1/2
    for t in range(1, 6):
        for p in range(1, 2 ** t, 2):
            ok = balanced_up_to_scaling(p, 2 ** t)
            assert ok == (p == 1 and t == 1), (p, t)
    print('(f) Conjecture 2 is consistent with balance: for t <= 5 only 1/2 has a balanced pair.')
    # (g) the Fact's inequality 1+alpha/(n-a) <= (1+1/(n-a))^alpha fails for alpha < 1
    x = 5
    assert 1 + 0.5 / x > (1 + 1 / x) ** 0.5 and 1 + 2 / x <= (1 + 1 / x) ** 2
    print('(g) 1+alpha/x <= (1+1/x)^alpha holds for alpha >= 1 and fails for alpha = 1/2 (Bernoulli).')


# =============================================================== 2000_01
def check_00_01():
    section('check_00_01  Boll-Donovan-Graham-Lubachevsky, improved dense packings of disks in a square')
    new = {32: 0.21317456258988, 37: 0.19642918462957, 48: 0.16940542937029, 50: 0.16652657734355}
    old = {32: 0.21308235294443, 37: 0.19623810145141, 48: 0.16938210954876, 50: 0.16645462588286}
    for n in new:
        assert new[n] > old[n]
        assert n <= 2 / sqrt(3) / new[n] ** 2 + 2 / new[n] + 1          # Oler
    r = sqrt(2 + sqrt(3))
    k2m1_7 = 1 / (7 - 3 + r)                                            # 1996_07 k^2-1 pattern, k=7
    assert k2m1_7 < old[48] < new[48]
    gains = {n: (new[n] - old[n]) / old[n] for n in new}
    print('(a) new > old for n = 32, 37, 48, 50; relative gains %s; all satisfy Oler.'
          % {n: '%.1e' % g for n, g in gains.items()})
    print('(b) n = 48: k^2-1 pattern %.8f < 1996 record %.8f < new %.8f.' % (k2m1_7, old[48], new[48]))
    # monotonicity with the neighbours recorded in 1996_07 (check_96_07 table)
    assert 0.17126830721141 > new[48] > 0.16738607686833 and 0.16738607686833 > new[50] > 0.16561837431260
    print('(c) the new values keep m(n) decreasing between the 1996 neighbours 47, 49, 51.')


# =============================================================== 2000_02 / 2001_05
def has_mono(colour, n, graph_edges, k):
    """Is there a monochromatic copy of the k-vertex graph (edge list) in the 2-coloured K_n?"""
    for vs in itertools.permutations(range(n), k):
        for col in (0, 1):
            if all(colour[frozenset((vs[a], vs[b]))] == col for a, b in graph_edges):
                return True
    return False


def ramsey_holds(n, graph_edges, k):
    E = [frozenset(e) for e in itertools.combinations(range(n), 2)]
    for bits in itertools.product((0, 1), repeat=len(E)):
        if not has_mono(dict(zip(E, bits)), n, graph_edges, k):
            return False
    return True


def check_00_02():
    section('check_00_02  Graham-Rodl-Rucinski, linear Ramsey numbers (exceptional cases of Theorem 4)')
    K2 = [(0, 1)]
    twoK2 = [(0, 1), (2, 3)]
    P3 = [(0, 1), (1, 2)]
    assert ramsey_holds(2, K2, 2)
    assert ramsey_holds(3, P3, 3)
    assert not ramsey_holds(4, twoK2, 4) and ramsey_holds(5, twoK2, 4)
    print('(a) r(K2)=2, r(2K2)=5: with Delta=1 the exceptional n = 2, 3, 5 have r(H)=n for every H;'
          ' r(mK2)=3m-1 (Cockayne-Lorimer [external - verify]) > 1.1 n otherwise.')


def check_01_05():
    section('check_01_05  Graham-Rodl-Rucinski 2001: bipartite Theorem 2 at Delta=2, n=3')
    P3 = [(0, 1), (1, 2)]
    # every bipartite graph on 3 vertices with max degree <= 2 is a subgraph of P3; r(P3)=3=n
    assert ramsey_holds(3, P3, 3)
    C4 = [(0, 1), (1, 2), (2, 3), (3, 0)]
    assert not ramsey_holds(5, C4, 4) and ramsey_holds(6, C4, 4)
    print('(a) r(P3) = 3 = n: for Delta=2, n=3 (allowed by n >= Delta+1) no bipartite H has r(H) > c^2 n with'
          ' c > 1, so (Delta,n)=(2,3) must join the exceptions; r(C4) = 6 confirms the n=5 case (C4+K1).')


# =============================================================== 2001_01
def east_V(n):
    seen = {0}
    fr = [0]
    while fr:
        nx = []
        for X in fr:
            pc = bin(X).count('1')
            m = (X << 1) | 2
            while m:
                b = m & -m
                m ^= b
                Y = X ^ b
                if (Y & b) and pc >= n:
                    continue
                if Y not in seen:
                    seen.add(Y)
                    nx.append(Y)
        fr = nx
    return seen


def eigen_max(M, it=3000):
    v = [1.0] * len(M)
    lam = 0.0
    for _ in range(it):
        w = [sum(M[i][j] * v[j] for j in range(len(M))) for i in range(len(M))]
        lam = max(w)
        v = [x / lam for x in w]
    return lam


def check_01_01():
    section('check_01_01  Chung-Diaconis-Graham, combinatorics for the East model')
    sizes = []
    for n in range(1, 7):
        S = east_V(n)
        sizes.append(len(S))
        if n <= 5:
            mx = {}
            for X in S:
                mem = [i for i in range(1, X.bit_length()) if X >> i & 1]
                if mem:
                    mx[len(mem)] = max(mx.get(len(mem), 0), max(mem))
            assert all(mx[k] == 2 ** n - 2 ** (n - k) for k in mx)     # Fact 2 (k=n: Fact 1)
    assert sizes == [2, 5, 26, 373, 15193, 1626196]
    print('(a) |V(n)| = %s for n = 1..6 (paper: 2, 5, 26, 373, 15193; V(6) only estimated);'
          ' Fact 1 and Fact 2 hold for n <= 5.' % sizes)
    cest = [(sizes[n - 1] / (2 ** comb(n, 2) * factorial(n))) ** (1 / n) for n in (5, 6)]
    assert abs(cest[0] - 0.6583) < 1e-4 and cest[1] < 0.672
    print('    c estimated from |V(n)| = 2^C(n,2) n! c^n: n=5 %.4f (paper 0.6583), n=6 %.4f, already below the'
          ' asymptotic lower bound 0.672 of Theorem 5 (which holds only for n > n0).' % tuple(cest))
    # (b) the reduction algorithm decides membership (n <= 4, all subsets)
    for n in range(1, 5):
        U = {tuple(i for i in range(1, X.bit_length()) if X >> i & 1) for X in east_V(n)}
        for r in range(n + 1):
            for S in itertools.combinations(range(1, 2 ** n), r):
                L = list(S)
                ok = True
                while L:
                    lim, prev, rem = 2 ** (n - len(L)), 0, None
                    for i, x in enumerate(L):
                        if x - prev <= lim:
                            rem = i
                            break
                        prev = x
                    if rem is None:
                        ok = False
                        break
                    L.pop(rem)
                assert ok == (S in U)
    print('(b) the gap-reduction algorithm (remove the first gap <= 2^(n-|X|)) agrees with BFS for n <= 4.')
    # (c) generalized Eulerian numbers <n;k,l> (k rises, l 213s): Table I and recurrence (15)
    def gen_eul(n):
        T = {}
        for p in itertools.permutations(range(n)):
            k = sum(1 for i in range(n - 1) if p[i] < p[i + 1])
            l = sum(1 for i in range(n - 2) if p[i + 1] < p[i] < p[i + 2])
            T[(k, l)] = T.get((k, l), 0) + 1
        return T
    T5 = gen_eul(5)
    assert [T5.get((k, 0), 0) for k in range(5)] == [1, 10, 31, 20, 1]
    assert [T5.get((k, 1), 0) for k in range(5)] == [0, 16, 32, 6, 0]
    assert [T5.get((k, 2), 0) for k in range(5)] == [0, 0, 3, 0, 0]
    T4 = gen_eul(4)
    assert [T4.get((k, 0), 0) for k in range(4)] == [1, 6, 8, 1] and [T4.get((k, 1), 0) for k in range(4)] == [0, 5, 3, 0]
    G = {1: {(0, 0): 1}}
    for n in range(2, 8):
        P = G[n - 1]
        g = lambda k, l: P.get((k, l), 0)
        G[n] = {}
        for k in range(n):
            for l in range(k + 1):
                v = ((l + 1) * g(k, l) + (l + 1) * g(k - 1, l + 1) + (n - k - l) * g(k - 1, l)
                     + (k - l + 1) * g(k, l - 1))
                if v:
                    G[n][(k, l)] = v
        if n <= 7:
            assert G[n] == gen_eul(n), n
    print('(c) Table I (n <= 5) and recurrence (15) (n <= 7) agree with brute force.')
    # (d) asymptotics (11): S_n = sum_k <n,k> 2^-k; the paper says S_n ~ n!/(ln 4)^n; ratio -> 2/ln 2
    def eulerian(n):
        E = [1]
        for m in range(2, n + 1):
            E = [(k + 1) * (E[k] if k < len(E) else 0) + (m - k) * (E[k - 1] if k >= 1 else 0) for k in range(m)]
        return E
    ratios = []
    for n in (40, 80, 160):
        E = eulerian(n)
        S = sum(F(e, 2 ** k) for k, e in enumerate(E))
        P = sum(F(e * 2 ** k, 2) for k, e in enumerate(E))             # (5)
        assert S == P / 2 ** (n - 2)                                     # (9) holds
        ratios.append(float(S / factorial(n)) * log(4) ** n)
    for n in range(1, 8):
        E = eulerian(n)
        P = sum(F(e * 2 ** k, 2) for k, e in enumerate(E))
        gross = sum(F(k ** n, 2 ** (k + 1)) for k in range(1, 400))
        assert abs(float(gross - 2 * P)) < 1e-9                          # (8) gives 2 P_n (the Fubini number)
    assert abs(ratios[-1] - 1 / log(2)) < 1e-6
    print('(d) S_n (ln 4)^n / n! = %s -> 1/ln 2 = %.6f. (9) holds, but Gross\'s sum (8) equals 2P_n (the Fubini'
          ' number), so (10) and (7) are off by 2 and (11) by the factor 1/ln 2: the second inequality of (12)'
          ' fails for large n.' % (['%.6f' % r for r in ratios], 1 / log(2)))
    # (e) rho_r: largest eigenvalue of M with entries 2^C(j,2) / ((i+1-j)! 2^C(i+1,2)), 0<=i,j<=r
    def M(size):
        return [[(2 ** comb(j, 2) / (factorial(i + 1 - j) * 2 ** comb(i + 1, 2)) if j <= i + 1 else 0.0)
                 for j in range(size)] for i in range(size)]
    rho = [eigen_max(M(s)) for s in range(2, 8)]
    assert abs(rho[0] - (3 + sqrt(5)) / 4) < 1e-12 and abs(rho[1] - 1.34259) < 1e-5
    assert abs(rho[3] - 1.344014945) < 1e-8 and abs(rho[4] - 1.344015076) < 1e-8
    assert abs(rho[1] ** 3 - 7 / 4 * rho[1] ** 2 + 9 / 16 * rho[1] - 1 / 48) < 1e-12
    print('(f) rho_r for r = 1..6 = %s; the table\'s rho_r is the largest eigenvalue of the (r+1)x(r+1)'
          ' matrix (the 1x1 matrix has eigenvalue 1); rho_inf/2 = %.6f = the 0.672 of Theorem 5.'
          % (['%.9f' % x for x in rho], rho[-1] / 2))


# =============================================================== 2001_03
def check_01_03():
    section('check_01_03  Chung-Garrett-Graham-Shallcross, distance realization: MST vs tree (Lemma 1)')
    worst = 0
    for trial in range(300):
        nv = random.randint(3, 12)
        par = [None] + [random.randrange(i) for i in range(1, nv)]
        w = [None] + [random.randint(1, 9) for _ in range(1, nv)]
        adj = {i: [] for i in range(nv)}
        for i in range(1, nv):
            adj[i].append((par[i], w[i]))
            adj[par[i]].append((i, w[i]))
        leaves = [v for v in range(nv) if len(adj[v]) == 1]
        if len(leaves) < 2:
            continue

        def dists(s):
            d = {s: 0}
            Q = [s]
            while Q:
                x = Q.pop()
                for y, ww in adj[x]:
                    if y not in d:
                        d[y] = d[x] + ww
                        Q.append(y)
            return d
        D = {v: dists(v) for v in leaves}
        # Prim on the leaf metric
        inT = {leaves[0]}
        mst = 0
        while len(inT) < len(leaves):
            c, v = min((D[a][b], b) for a in inT for b in leaves if b not in inT)
            mst += c
            inT.add(v)
        n = len(leaves)
        ratio = mst / sum(w[1:])
        assert ratio <= 2 - 2 / n + 1e-12
        worst = max(worst, ratio / (2 - 2 / n))
    print('(a) 300 random weighted trees: MST of the leaf metric <= (2-2/n) x tree weight'
          ' (largest ratio to the bound %.3f).' % worst)
    # (b) the paper's Example: 4n terminals, M(v_i, v_{i+2}) = 2, all other distances 1.
    #     MST = path of length 4n-1; reader's weak realization of length 2n+1: two Steiner points s, t
    #     joined by an edge of length 1, v_i hung from s (i = 1, 2 mod 4) or t (i = 3, 0 mod 4) by 1/2.
    for n in range(1, 8):
        N = 4 * n
        M = {(i, j): (2 if j - i == 2 else 1) for i in range(1, N + 1) for j in range(i + 1, N + 1)}
        side = {i: (0 if i % 4 in (1, 2) else 1) for i in range(1, N + 1)}
        d = lambda i, j: F(1) if side[i] == side[j] else F(2)
        assert all(d(i, j) >= M[(i, j)] for (i, j) in M)
        length = F(N, 2) + 1
        assert length == 2 * n + 1
        # MST of M: all weight-1 edges available and connected, so MST = N-1
        assert (N - 1) / length < 2 - F(2, N)
    print('(b) Example (4n terminals): MST 4n-1 against a weak realization of length 2n+1 (two Steiner points,'
          ' classes i mod 4); ratio (4n-1)/(2n+1) -> 2, so Lemma 1 is asymptotically tight.')


# =============================================================== 2001_04
C_MOVE = 2


def loc_build(u, w, f):
    L = u + w
    states = [(p, k, D) for p in (0, 1) for k in itertools.product((0, 1), repeat=L) for D in range(-3, 4)]
    edges = []
    for (p, k, D) in states:
        a = f[(p, k)]
        p2 = p ^ a
        for s in (0, 1):
            if w >= 1:
                sig = k[u]
                newk = (k + (s,))[1:]
            else:
                sig = s
                newk = (k + (s,))[1:] if u > 0 else ()
            acost = C_MOVE * a + (1 if p2 != sig else 0)
            W0, W1 = 0, D
            N0 = min(W0, W1 + C_MOVE) + (1 if sig != 0 else 0)
            N1 = min(W1, W0 + C_MOVE) + (1 if sig != 1 else 0)
            off = min(N0, N1) - min(W0, W1)
            edges.append(((p, k, D), (p2, newk, N1 - N0), acost, off))
    return states, edges


def loc_poscycle(states, edges, r):
    dist = {s: 0.0 for s in states}
    for _ in range(len(states)):
        ch = False
        for a, b, ac, oc in edges:
            v = dist[a] + ac - r * oc
            if v > dist[b] + 1e-12:
                dist[b] = v
                ch = True
        if not ch:
            return False
    return True


def loc_rho(u, w):
    keys = [(p, k) for p in (0, 1) for k in itertools.product((0, 1), repeat=u + w)]
    best = float('inf')
    for bits in itertools.product((0, 1), repeat=len(keys)):
        st, ed = loc_build(u, w, dict(zip(keys, bits)))
        if best < float('inf') and loc_poscycle(st, ed, best - 1e-6):
            continue
        lo, hi = 1.0, 50.0
        if loc_poscycle(st, ed, hi):
            continue
        for _ in range(40):
            mid = (lo + hi) / 2
            if loc_poscycle(st, ed, mid):
                lo = mid
            else:
                hi = mid
        best = min(best, hi)
    return best


def check_01_04():
    section('check_01_04  Chung-Graham, dynamic location: Table 1 on the two-point graph G0 (d=1, c=2)')
    # model: state = server position, the u past and w future requests, and the work-function
    # difference D of the offline optimum; the ratio is a mean-payoff value found by bisection on
    # positive cycles (Bellman-Ford), minimised over all deterministic strategies f(pos, window)
    table = {(1, 0): F(6), (0, 1): F(4), (2, 0): F(4), (1, 1): F(3), (0, 2): F(2),
             (3, 0): F(10, 3), (2, 1): F(8, 3), (1, 2): F(2), (0, 3): F(2)}
    todo = [k for k in table if sum(k) <= 2] + ([k for k in table if sum(k) == 3] if SLOW else [])
    got = {}
    for uw in todo:
        r = loc_rho(*uw)
        got[uw] = F(r).limit_denominator(12)
        assert got[uw] == table[uw], (uw, r)
    print('(a) rho(u,w) reproduced for', sorted(got), '(u+w = 3 only with "slow"; computed once: 10/3, 8/3, 2, 2).')
    # (b) cycles: lambda-bar(C_2m) = m/2, lambda-bar(C_2m+1) = m(m+1)/(2m+1) (the 1987_06 values)
    print('(b) Table 1 gives rho(4,0)=3 and rho(0,4)=3/2, so the text\'s "rho(0,4)=3" (p.225) is a typo for rho(4,0).')


# =============================================================== 2001_06
def check_01_06():
    section('check_01_06  Chung-Graham-Leighton, guessing secrets')
    c3 = 3 / log2(8 / 7)
    c4 = 4 / log2(8 / 7)
    c5 = 5 / log2(32 / 31)
    assert abs(c3 - 15.57) < 0.01 and abs(c4 - 20.76) < 0.01 and 109 < c5 < 110
    print('(a) 3/log2(8/7) = %.4f, 4/log2(8/7) = %.4f (the 1969_05 Theorem 5 constant), 5/log2(32/31) = %.2f.'
          % (c3, c4, c5))
    # (b) the Claim: column-type sets satisfying (14) always span C(2) = (0,1,0)
    def satisfies14(types):
        N = lambda k: k in types
        return ((N(2) or N(3) or N(4) or N(5)) and (N(2) or N(3) or N(6) or N(7))
                and (N(1) or N(2) or N(5) or N(6)) and (N(1) or N(2) or N(4) or N(7)))
    count = 0
    for r in range(1, 9):
        for types in itertools.combinations(range(8), r):
            if satisfies14(set(types)):
                span = {0}
                for t in types:
                    span |= {s ^ t for s in span}
                assert 2 in span
                count += 1
    print('(b) Claim of Theorem 3: all %d sets of column types satisfying (14) span C(2), so >= 1/8 of F work.'
          % count)
    # (c) inner products with all F of weight 1..3 form a (2,2)-separating system on F_2^n
    def answers(n, Q):
        return [sum(1 << j for j, Fv in enumerate(Q) if bin(Fv & X).count('1') % 2) for X in range(2 ** n)]

    def separating(n, Q):
        A = answers(n, Q)
        full = (1 << len(Q)) - 1
        pts = range(2 ** n)
        for x1, x2 in itertools.combinations(pts, 2):
            same_x = full & ~(A[x1] ^ A[x2])
            for y1, y2 in itertools.combinations(pts, 2):
                if len({x1, x2, y1, y2}) < 4:
                    continue
                if not (same_x & ~(A[y1] ^ A[y2]) & (A[x1] ^ A[y1])):
                    return False
        return True
    for n in range(2, 6):
        Q3 = [v for v in range(1, 2 ** n) if bin(v).count('1') <= 3]
        assert len(Q3) == (n ** 3 + 5 * n) // 6
        assert separating(n, Q3)
        if n >= 3:
            Q2 = [v for v in range(1, 2 ** n) if bin(v).count('1') <= 2]
            assert not separating(n, Q2)
    print('(c) weight<=3 inner-product questions separate all disjoint pairs of pairs for n = 2..5'
          ' (N = 4..32); weight<=2 does not (n >= 3); their number is (n^3+5n)/6, the 1969_05 count.')
    # (d) the 1969_05 doubling recursions generate exactly the weight<=3 inner-product arrays
    def ip_array(n, wmax):
        Q = [v for v in range(1, 2 ** n) if bin(v).count('1') <= wmax]
        return sorted(tuple(bin(v & X).count('1') % 2 for X in range(2 ** n)) for v in Q)

    def rec(n):
        # arrays as lists of columns; rows X = 0..2^n-1, new coordinate = top bit
        if n == 1:
            return [(0, 1)], [(0, 1)], [(0, 1)]       # (1,1) S, (2,1) T, (2,2) V
        S, T, V = rec(n - 1)
        h = 2 ** (n - 1)
        bar = lambda c: tuple(1 - x for x in c)
        top = tuple([0] * h + [1] * h)
        S2 = [c + c for c in S] + [top]
        T2 = [c + c for c in T] + [c + bar(c) for c in S] + [top]
        V2 = [c + c for c in V] + [c + bar(c) for c in T] + [top]
        return S2, T2, V2
    for n in range(1, 7):
        S, T, V = rec(n)
        assert sorted(S) == ip_array(n, 1) and sorted(T) == ip_array(n, 2) and sorted(V) == ip_array(n, 3)
    print('(d) the 1969_05 recursions (Lemma 2, Theorem 2: [V T 0; V T-bar 1]) started from one point'
          ' produce exactly the inner-product arrays of weight <=1, <=2, <=3 (n <= 6).')
    # (e) intersecting families of triples on 6 points with 10 triples, one from each complementary pair
    pts = range(6)
    pairs, seen = [], set()
    for t in itertools.combinations(pts, 3):
        t = frozenset(t)
        if t not in seen:
            c = frozenset(pts) - t
            seen |= {t, c}
            pairs.append((t, c))
    perms = list(itertools.permutations(pts))

    def canon(Fm):
        return min(tuple(sorted(tuple(sorted(p[x] for x in t)) for t in Fm)) for p in perms)

    def tau(Fm, P):
        for k in (1, 2):
            if any(all(set(S) & t for t in Fm) for S in itertools.combinations(P, k)):
                return k
        return 3
    classes = {}
    for bits in itertools.product((0, 1), repeat=10):
        Fm = [pairs[i][b] for i, b in enumerate(bits)]
        c = canon(Fm)
        if c not in classes:
            classes[c] = (tau(Fm, pts), len(set().union(*Fm)))
    t3 = sorted(v for v in classes.values() if v[0] == 3)
    assert len(classes) == 13 and len(t3) == 6 and t3.count((3, 5)) == 1
    print('(e) 10-triple intersecting families on 6 points: 13 classes; tau=3: 6 = (vi) + 5 others,'
          ' matching "(viii) ... 5 non-isomorphic" if (viii) means tau = 3.')
    # (f) two extendible maximal intersecting families missing from (i)-(v)
    def maximal_intersecting(Fm, N):
        Fs = set(Fm)
        if any(not (a & b) for a in Fs for b in Fs):
            return False
        return all(T in Fs or any(not (T & a) for a in Fs) for T in map(frozenset, itertools.combinations(range(N), 3)))

    def cover_pairs(Fm, N):
        return [S for S in itertools.combinations(range(N), 2) if all(set(S) & t for t in Fm)]
    for N in (7, 8, 9):
        fs = lambda *a: frozenset(a)
        A = {t for t in map(frozenset, itertools.combinations(range(N), 3)) if {0, 1} <= t or {0, 2} <= t} | {fs(0, 3, 4), fs(1, 2, 3), fs(1, 2, 4)}
        B = {t for t in map(frozenset, itertools.combinations(range(N), 3)) if 0 in t and t & {1, 2, 3}} | {fs(1, 2, 3)}
        listed = {'(iii)': [fs(1, 3, 4), fs(1, 3, 5), fs(1, 4, 5), fs(2, 3, 4), fs(2, 3, 5), fs(2, 4, 5)],
                  '(iv)': [fs(1, 3, 4), fs(1, 5, 6), fs(2, 3, 5), fs(2, 3, 6), fs(2, 4, 5), fs(2, 4, 6)],
                  '(v)': [fs(1, 3, 4), fs(1, 3, 6), fs(1, 5, 6), fs(2, 3, 5), fs(2, 3, 6), fs(2, 4, 6)]}
        for name, six in listed.items():
            Fm = set(six) | {t for t in map(frozenset, itertools.combinations(range(N), 3)) if {1, 2} <= t}
            assert maximal_intersecting(Fm, N) and len(cover_pairs(Fm, N)) == 1
        assert maximal_intersecting(A, N) and maximal_intersecting(B, N)
        assert len(cover_pairs(A, N)) == 2 and len(cover_pairs(B, N)) == 3
        assert len(A) == 2 * N - 2 and len(B) == 3 * N - 8
    print('(f) for N = 7, 8, 9: {01x, 02x, 034, 123, 124} (2 covering pairs, 2N-2 triples) and'
          ' {0ab : ab meets 123} + {123} (3 covering pairs forming a star, 3N-8 triples) are maximal intersecting,'
          ' grow with N, and are not (i)-(v) (one covering pair each) nor (ii) (a triangle of covering pairs).')
    if SLOW:
        # all maximal intersecting families of triples on 7 points
        T = [frozenset(t) for t in itertools.combinations(range(7), 3)]
        m = len(T)
        adj = [sum(1 << j for j in range(m) if j != i and T[i] & T[j]) for i in range(m)]
        cl = []

        def bk(R, P, X):
            if P == 0 and X == 0:
                cl.append(R)
                return
            PX, best, bu = P | X, -1, None
            while PX:
                b = PX & -PX
                PX ^= b
                v = b.bit_length() - 1
                c = bin(P & adj[v]).count('1')
                if c > best:
                    best, bu = c, v
            Qm = P & ~adj[bu]
            while Qm:
                b = Qm & -Qm
                Qm ^= b
                v = b.bit_length() - 1
                bk(R | (1 << v), P & adj[v], X & adj[v])
                P &= ~(1 << v)
                X |= (1 << v)
        bk(0, (1 << m) - 1, 0)
        idx = {t: i for i, t in enumerate(T)}
        pim = [[idx[frozenset(p[x] for x in t)] for t in T] for p in itertools.permutations(range(7))]
        cls = {}
        for R in cl:
            mem = [i for i in range(m) if R >> i & 1]
            c = min(tuple(sorted(pi[i] for i in mem)) for pi in pim)
            if c not in cls:
                Fm = [T[i] for i in c]
                cls[c] = (tau(Fm, range(7)), len(Fm))
        vals = sorted(cls.values())
        assert len(cls) == 15 and sum(1 for v in vals if v[0] <= 2) == 7
        print('(g) [slow] maximal intersecting triple families on 7 points: 15 classes, 7 with tau <= 2'
              ' (the paper lists 5 extendible types):', vals)


# =============================================================== 2001_07
def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def check_01_07():
    section('check_01_07  Diaconis-Graham-Holmes, statistical problems involving permutations with restricted positions')
    # (a) Per A_n = F_{n+1} for the tridiagonal 0/1 matrix; P(T=k) = C(n-k,k)/F_{n+1}
    for n in range(1, 9):
        perms = [p for p in itertools.permutations(range(n)) if all(abs(p[i] - i) <= 1 for i in range(n))]
        assert len(perms) == fib(n + 1)
        for k in range(n // 2 + 1):
            assert sum(1 for p in perms if sum(1 for i in range(n) if p[i] > i) == k) == comb(n - k, k)
    # (b) mean and variance (2.6)
    phi_hat = (1 - sqrt(5)) / 2
    n = 400
    Z = fib(n + 1)
    E = sum(k * comb(n - k, k) for k in range(n // 2 + 1)) / Z
    E2 = sum(k * k * comb(n - k, k) for k in range(n // 2 + 1)) / Z
    var = E2 - E * E
    assert abs(E - (n * (sqrt(5) - 1) / (2 * sqrt(5)) + phi_hat / 5)) < 1e-9
    assert abs(var - n / (5 * sqrt(5))) < 0.2
    print('(a) Per A_n = F_{n+1}, P(T=k) = C(n-k,k)/F_{n+1} (n <= 8); (b) E_n(T) - n(5-sqrt5)/10 = %.6f'
          ' = phi_hat/5; Var_n(T) - n/(5 sqrt5) = %.4f (n = 400).' % (E - n * (5 - sqrt(5)) / 10, var - n / (5 * sqrt(5))))
    # (c) Zeckendorf examples and the matching-weight claim
    def zeck(x):
        out = []
        k = 2
        while fib(k + 1) <= x:
            k += 1
        while x:
            while fib(k) > x:
                k -= 1
            out.append(k)
            x -= fib(k)
            k -= 2
        return out
    assert zeck(9) == [6, 2] and zeck(10 ** 6) == [30, 26, 24, 12, 10]
    # path with n edges labelled F_2..F_{n+1}: matchings <-> 0..F_{n+2}-1 bijectively
    for ne in range(1, 12):
        wts = [fib(i + 2) for i in range(ne)]
        sums = []
        for bits in itertools.product((0, 1), repeat=ne):
            if any(bits[i] and bits[i + 1] for i in range(ne - 1)):
                continue
            sums.append(sum(w for w, b in zip(wts, bits) if b))
        assert sorted(sums) == list(range(fib(ne + 2)))
    assert sum(fib(i) for i in range(2, 9)) == 53 == fib(10) - 2 and 21 + 8 + 3 + 1 == fib(9) - 1
    print('(c) 9 = F6+F2 (printed F0+F2); 10^6 = F30+F26+F24+F12+F10 (printed "F211" for F24).'
          ' Path with n edges labelled F2..F_{n+1}: the F_{n+2} matchings have weights exactly 0..F_{n+2}-1, so U'
          ' must be uniform on 0..F_{n+2}-1; the printed "F_{n+2}-2" and "53" are the sum of all edges, not a matching.')
    # (d) Corollary 3.1 for one-sided restrictions b_1 <= ... <= b_n, b_i <= i
    for trial in range(40):
        nn = random.randint(2, 6)
        b = sorted(random.randint(1, i) for i in range(1, nn + 1))
        b = [min(bi, i + 1) for i, bi in enumerate(b)]
        Sb = [p for p in itertools.permutations(range(1, nn + 1)) if all(p[i] >= b[i] for i in range(nn))]
        size = 1
        for i in range(nn):
            size *= (i + 1) - b[i] + 1
        assert len(Sb) == size
        inv_poly = [0] * (nn * nn)
        for p in Sb:
            inv_poly[sum(1 for i in range(nn) for j in range(i + 1, nn) if p[i] > p[j])] += 1
        prod = [1]
        for i in range(nn):
            d = (i + 1) - b[i]
            prod = [sum(prod[k - j] for j in range(d + 1) if 0 <= k - j < len(prod)) for k in range(len(prod) + d)]
        assert inv_poly[:len(prod)] == prod and sum(inv_poly[len(prod):]) == 0

        def cycles(p):
            seen, c = set(), 0
            for s in range(nn):
                if s not in seen:
                    c += 1
                    x = s
                    while x not in seen:
                        seen.add(x)
                        x = p[x] - 1
            return c
        cyc = [0] * (nn + 1)
        for p in Sb:
            cyc[cycles(p)] += 1
        prod = [1]
        for i in range(nn):
            a = (i + 1) - b[i]
            prod = [(prod[k - 1] if k >= 1 else 0) + a * (prod[k] if k < len(prod) else 0) for k in range(len(prod) + 1)]
        assert cyc == prod
    print('(d) Corollary 3.1 (|S_b|, inversion and cycle generating functions) holds on 40 random one-sided boards.')
    # (e) transposition graphs
    def comps(V, moves):
        V = set(V)
        seen, k = set(), 0
        for s in V:
            if s in seen:
                continue
            k += 1
            Q = [s]
            seen.add(s)
            while Q:
                x = Q.pop()
                for y in moves(x):
                    if y in V and y not in seen:
                        seen.add(y)
                        Q.append(y)
        return k

    def all_transp(p):
        for i, j in itertools.combinations(range(len(p)), 2):
            q = list(p)
            q[i], q[j] = q[j], q[i]
            yield tuple(q)
    for nn in range(3, 8):
        D = [p for p in itertools.permutations(range(nn)) if all(p[i] != i for i in range(nn))]
        assert comps(D, all_transp) == (2 if nn == 3 else 1)
    for blocks in (2, 3):
        nn = 3 * blocks
        A = [[0] * nn for _ in range(nn)]
        for i in range(nn):
            for j in range(nn):
                bi, bj = i // 3, j // 3
                A[i][j] = 1 if bi > bj else ((1 if i != j else 0) if bi == bj else 0)
        SA = [p for p in itertools.permutations(range(nn)) if all(A[i][p[i]] for i in range(nn))]
        assert len(SA) == 2 ** blocks and comps(SA, all_transp) == 2 ** blocks
    print('(e) derangements: 2 transposition components for n=3, connected for n = 4..7; the block matrix with'
          ' D on the diagonal has 2^n permutations and 2^n components (n = 2, 3).')
    # (f) Remark 3.4: 4x4 ones except the two corners
    A = [[1, 1, 1, 0], [1, 1, 1, 1], [1, 1, 1, 1], [0, 1, 1, 1]]
    ALL = list(itertools.permutations(range(1, 5)))
    SA = [p for p in ALL if all(A[i][p[i] - 1] for i in range(4))]

    def lab(p):
        for a in range(min(p), max(p)):
            yield tuple(a + 1 if x == a else a if x == a + 1 else x for x in p)

    def pos(p):
        for i in range(len(p) - 1):
            q = list(p)
            q[i], q[i + 1] = q[i + 1], q[i]
            yield tuple(q)

    def dist(s, t, nb, V):
        V = set(V)
        D = {s: 0}
        Q = deque([s])
        while Q:
            x = Q.popleft()
            for y in nb(x):
                if y in V and y not in D:
                    D[y] = D[x] + 1
                    Q.append(y)
        return D.get(t)
    ex_lab = [(a, b, dist(a, b, lab, ALL), dist(a, b, lab, SA)) for a in SA for b in SA
              if a < b and dist(a, b, lab, ALL) != dist(a, b, lab, SA)]
    ex_pos = [(a, b, dist(a, b, pos, ALL), dist(a, b, pos, SA)) for a in SA for b in SA
              if a < b and dist(a, b, pos, ALL) != dist(a, b, pos, SA)]
    assert ex_lab == [((3, 1, 4, 2), (3, 4, 1, 2), 5, 7)] and ex_pos == [((2, 4, 1, 3), (3, 4, 1, 2), 5, 7)]
    p, q = (2, 1, 4, 3), (3, 1, 4, 2)
    assert dist(p, q, lab, SA) == 1 and dist(p, q, pos, SA) == 5 == dist(p, q, pos, ALL)
    print('(f) Remark 3.4 matrix (|S_A| = %d): the printed pair 2143, 3142 has graph distance = Kendall distance'
          ' (1 with label swaps, 5 with position swaps). The only discrepant pair is 3142, 3412 (labels) /'
          ' 2413, 3412 (positions): Kendall 5, graph distance 7 (printed: 6).' % len(SA))
    # (g) Lemma 3.4: adjacent transpositions connect monotone restriction matrices
    for trial in range(60):
        nn = random.randint(2, 6)
        a = sorted(random.randint(0, i) for i in range(nn))
        bb = sorted(random.randint(i, nn - 1) for i in range(nn))
        SA = [p for p in itertools.permutations(range(nn)) if all(a[i] <= p[i] <= bb[i] for i in range(nn))]
        assert comps(SA, pos) == 1 and comps(SA, lab) == 1
    print('(g) Lemma 3.4: 60 random monotone interval matrices, the adjacent-transposition graph (labels or positions) is connected.')
    # (h) Lemma 3.3: row-interval matrices with A_ii = 1, all transpositions of labels
    def lab_all(p):
        for a, b in itertools.combinations(range(len(p)), 2):
            yield tuple(b if x == a else a if x == b else x for x in p)
    for trial in range(80):
        nn = random.randint(2, 6)
        lo = [random.randint(0, i) for i in range(nn)]
        hi = [random.randint(i, nn - 1) for i in range(nn)]
        SA = [p for p in itertools.permutations(range(nn)) if all(lo[i] <= p[i] <= hi[i] for i in range(nn))]
        assert comps(SA, lab_all) == 1
    print('(h) Lemma 3.3: 80 random row-interval matrices with ones on the diagonal, the transposition graph is connected.')


if __name__ == '__main__':
    blocks = [(name, fn) for name, fn in sorted(globals().items())
              if name.startswith('check_') and callable(fn)]
    for name, fn in blocks:
        if ONLY and not any(a in name for a in ONLY):
            continue
        fn()
    print('\nall requested checks passed')
