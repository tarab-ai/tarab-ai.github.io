#!/usr/bin/env python3
"""Reader computations for batch 18 (1985_01 ... 1985_08, with 1984_01).

Run:  python3 batch-18-checks.py            (about 20 seconds)
      python3 batch-18-checks.py slow       (adds the larger enumerations, about a minute)
      python3 batch-18-checks.py 85_04      (only the checks whose name contains the argument)

Plain Python 3, standard library only.  Every block prints what it checked;
an AssertionError means a statement recorded in the notes is wrong.
The notes cite the blocks as `check_85_01`, ..., `check_85_08`.
"""
import sys
import random
import heapq
from fractions import Fraction as F
from math import comb, factorial, sqrt, log, exp, gcd, isqrt, ceil, floor
from functools import lru_cache
from itertools import combinations, permutations, product, combinations_with_replacement

SLOW = 'slow' in sys.argv[1:]
ONLY = [a for a in sys.argv[1:] if a != 'slow']
random.seed(1985)
sys.setrecursionlimit(100000)


def section(name):
    print('\n' + '=' * 78)
    print(name)
    print('=' * 78)


def popcount(x):
    return bin(x).count('1')


# ---------------------------------------------------------------------------
# 1985_01  Graham-Sloane, On the covering radius of codes
# ---------------------------------------------------------------------------
# A binary linear code is a list of generators, each an int whose bit j is
# coordinate j (coordinate 0 = the leftmost printed coordinate).

def word(s):
    s = s.replace(' ', '')
    return sum(1 << j for j, ch in enumerate(s) if ch == '1')


def rref(rows, n):
    rows = [r for r in rows]
    piv = []
    r = 0
    for col in range(n):
        bit = 1 << col
        p = next((i for i in range(r, len(rows)) if rows[i] & bit), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i] & bit:
                rows[i] ^= rows[r]
        piv.append(col)
        r += 1
    return rows[:r], piv


def parity_checks(gens, n):
    R, piv = rref(gens, n)
    H = []
    for f in range(n):
        if f in piv:
            continue
        h = 1 << f
        for r, p in zip(R, piv):
            if r >> f & 1:
                h |= 1 << p
        H.append(h)
    return H


def col_syndromes(H, n):
    return [sum(((h >> j) & 1) << a for a, h in enumerate(H)) for j in range(n)]


def coset_weights(cols, m):
    """w[s] = least number of the given columns (vectors of F_2^m) adding to s"""
    INF = 10 ** 6
    w = [INF] * (1 << m)
    w[0] = 0
    frontier = [0]
    d = 0
    while frontier:
        d += 1
        nxt = []
        for s in frontier:
            for c in cols:
                t = s ^ c
                if w[t] == INF:
                    w[t] = d
                    nxt.append(t)
        frontier = nxt
    return w


def covering_radius(gens, n):
    H = parity_checks(gens, n)
    w = coset_weights(col_syndromes(H, n), len(H))
    return max(w)


def subcode_profile(gens, n, u):
    """C0 = {c in C : u.c = 0} (index 2 when u is not in the dual).
    Returns (covering radius of C0, max_x d(x,C0)+d(x,C1)) or None if u.c = 0 on C."""
    if all(popcount(g & u) % 2 == 0 for g in gens):
        return None
    H = parity_checks(gens, n)
    m = len(H)
    cols = [c | (((u >> j) & 1) << m) for j, c in enumerate(col_syndromes(H, n))]
    w = coset_weights(cols, m + 1)
    top = 1 << m
    return max(w), max(w[s] + w[s | top] for s in range(top))


def norms(gens, n):
    """list of N^(i) over the coordinates (None where the code is identically 0)"""
    out = []
    for i in range(n):
        pr = subcode_profile(gens, n, 1 << i)
        out.append(None if pr is None else pr[1])
    return out


def min_weight(gens):
    best = None
    for mask in range(1, 1 << len(gens)):
        c = 0
        for i, g in enumerate(gens):
            if mask >> i & 1:
                c ^= g
        w = popcount(c)
        if best is None or w < best:
            best = w
    return best


def all_subspaces(n):
    """every subspace of F_2^n as (k, reduced basis)"""
    for k in range(0, n + 1):
        for piv in combinations(range(n), k):
            free = [[c for c in range(p + 1, n) if c not in piv] for p in piv]
            for bits in product(*[range(1 << len(f)) for f in free]):
                basis = []
                for p, f, b in zip(piv, free, bits):
                    r = 1 << p
                    for t, c in enumerate(f):
                        if b >> t & 1:
                            r |= 1 << c
                    basis.append(r)
                yield k, basis


def ads(B, n1, C, n2):
    """amalgamated direct sum: last coordinate of B glued to the first of C"""
    # codewords (u|x|v) with (u|x) in B, (x|v) in C
    wordsB = set()
    for mask in range(1 << len(B)):
        c = 0
        for i, g in enumerate(B):
            if mask >> i & 1:
                c ^= g
        wordsB.add(c)
    wordsC = set()
    for mask in range(1 << len(C)):
        c = 0
        for i, g in enumerate(C):
            if mask >> i & 1:
                c ^= g
        wordsC.add(c)
    out = []
    for b in wordsB:
        for c in wordsC:
            if (b >> (n1 - 1)) & 1 == c & 1:
                out.append(b | ((c >> 1) << n1))
    n = n1 + n2 - 1
    basis, _ = rref(out, n)
    return basis, n


HAMMING = [word('1101000'), word('0110100'), word('0011010'), word('0001101')]


def affine_planes():
    planes = []
    for phi in range(1, 8):
        for c in (0, 1):
            planes.append(tuple(x for x in range(8) if popcount(x & phi) % 2 == c))
    return planes


def eds_true_radius(m):
    """covering radius of the extended direct sum E(L,B), L = {0^7,1^7}, B = Hamming [7,4],
    m blocks, via the 'deficiency' model on B/<1> = F_2^3:
    a block in B costs 3 at one point; a block in B+e_j costs 2 at a point p and
    1 at the other three points of an affine plane through p.
    radius = 3m - min max deficiency."""
    planes = affine_planes()
    flagsB = []
    for P in planes:
        for p in P:
            v = [0] * 8
            for x in P:
                v[x] = 1
            v[p] = 2
            flagsB.append(tuple(v))
    assert len(flagsB) == 56
    M = (3 * m + 7) // 8
    while True:
        bmax = min(m, (8 * M - 3 * m) // 2)
        for b in range(0, bmax + 1):
            assert b <= 3, 'search would be too large'
            for combo in combinations_with_replacement(range(56), b):
                D = [0] * 8
                for idx in combo:
                    v = flagsB[idx]
                    for x in range(8):
                        D[x] += v[x]
                if max(D) > M:
                    continue
                if sum((M - d) // 3 for d in D) >= m - b:
                    return 3 * m - M, b
        M += 1


def eds_code(m):
    gens = []
    for i in range(m):
        gens.append(((1 << 7) - 1) << (7 * i))
    for h in HAMMING:
        gens.append(sum(h << (7 * i) for i in range(m)))
    basis, _ = rref(gens, 7 * m)
    return basis


def switching_game(l, m):
    """g(l,m): l rows of length m; max over arrays of the least number of lights
    after any row and column switches."""
    reps = [x for x in range(1 << m) if x < (((1 << m) - 1) ^ x)] if m > 0 else [0]
    if m == 1:
        return 0
    f = [min(popcount(y), m - popcount(y)) for y in range(1 << m)]
    cs = reps                                # column switch patterns modulo complement
    cost = {x: tuple(f[x ^ c] for c in cs) for x in reps}
    half = m // 2
    best = 0
    order = reps

    def dfs(start, left, tot):
        nonlocal best
        if left == 0:
            v = min(tot)
            if v > best:
                best = v
            return
        if min(tot) + half * left <= best:
            return
        for idx in range(start, len(order)):
            c = cost[order[idx]]
            dfs(idx, left - 1, tuple(a + b for a, b in zip(tot, c)))

    # first row may be taken to be 0 (translate all rows and the column pattern)
    dfs(0, l - 1, cost[0])
    return best


def search_12_6_radius_2():
    """Is there a 6 x 12 parity check matrix whose columns S satisfy
    S u (S+S) = F_2^6 minus 0 ?  (covering radius 2 for a [12,6] code)"""
    base = [1 << i for i in range(6)]
    cov0 = 0
    for v in base:
        cov0 |= 1 << v
    for a, b in combinations(base, 2):
        cov0 |= 1 << (a ^ b)
    nodes = 0

    def add(S, cov, v):
        c2 = cov | (1 << v)
        for t in S:
            c2 |= 1 << (v ^ t)
        return c2

    def dfs(S, cov, left):
        nonlocal nodes
        nodes += 1
        unc = 63 - popcount(cov)
        if unc == 0:
            return True
        s = len(S)
        if unc > left * (s + 1) + left * (left - 1) // 2:
            return False
        u = 1
        while cov >> u & 1:
            u += 1
        inS = set(S)
        # u itself, or u + (an old column)
        for v in [u] + [u ^ t for t in S]:
            if v in inS:
                continue
            if dfs(S + [v], add(S, cov, v), left - 1):
                return True
        # two new columns adding to u
        if left >= 2:
            for v in range(1, 64):
                w = u ^ v
                if v < w and v not in inS and w not in inS:
                    S2 = S + [v]
                    c2 = add(S, cov, v)
                    c3 = add(S2, c2, w)
                    if dfs(S2 + [w], c3, left - 2):
                        return True
        return False

    return dfs(base, cov0, 6), nodes


def check_85_01():
    section('1985_01  covering radius: norm, normal codes, ADS, t[n,k], extended direct sums')

    # --- examples (a), (b), (c) of Section II
    Ca = [word('111')]
    assert covering_radius(Ca, 3) == 1 and norms(Ca, 3) == [3, 3, 3]
    Cb = [word('11000'), word('00111')]
    assert covering_radius(Cb, 5) == 2 and norms(Cb, 5) == [4, 4, 5, 5, 5]
    C4 = [word('10000 11110'), word('01000 10001'), word('00100 01001'),
          word('00010 00101'), word('00001 00011')]
    R4 = covering_radius(C4, 10)
    N4 = norms(C4, 10)
    assert R4 == 2 and N4[0] == 6 and N4[1:] == [5] * 9, (R4, N4)
    print('examples: {000,111}: R=1, N^(i)=3;  (b): R=2, N^(i)=(4,4,5,5,5);')
    print('          code (4) [10,5]: R=2, N^(i) =', N4, '(first coordinate: 6 > 2R+1)')
    # the vector x = 0...01 quoted for coordinate 1 of (4): f0 = 1, f1 = 5
    words4 = []
    for mask in range(32):
        c = 0
        for i in range(5):
            if mask >> i & 1:
                c ^= C4[i]
        words4.append(c)
    x = 1 << 9
    f0 = min(popcount(x ^ c) for c in words4 if not c & 1)
    f1 = min(popcount(x ^ c) for c in words4 if c & 1)
    assert (f0, f1) == (1, 5)

    # --- the [12,5] amalgamation at an unacceptable coordinate: R = 4, norm 9
    C12 = [word('11 1 0000 11110'), word('00 0 1000 10001'), word('00 0 0100 01001'),
           word('00 0 0010 00101'), word('00 0 0001 00011')]
    R12 = covering_radius(C12, 12)
    N12 = norms(C12, 12)
    assert R12 == 4 and set(N12) == {8}, (R12, N12)       # the paper prints "norm 9"
    built, nn = ads([word('111')], 3, C4, 10)
    assert nn == 12 and sorted(rref(built, 12)[0]) == sorted(rref(C12, 12)[0])
    print('[12,5] code = {000,111} glued to (4) at its first coordinate: R = 4 (> 1+2),',
          'N^(i) = 8 at every coordinate (> 3+5-1; the paper prints "norm 9")')

    # --- seeds (46), (47)
    C46 = [word('11 111 000 000 000'), word('11 000 111 000 000'), word('11 000 000 111 000'),
           word('11 000 000 000 111'), word('10 100 100 100 100'), word('01 010 010 010 010')]
    R46 = covering_radius(C46, 14)
    N46 = norms(C46, 14)
    assert R46 == 3 and min_weight(C46) == 5 and max(N46) <= 7, (R46, N46)
    allones = (1 << 14) - 1
    assert len(rref(C46 + [allones], 14)[0]) == 7          # all-ones vector not in the code
    C47 = [word('1 111111 000000 000000'), word('1 000000 111111 000000'),
           word('1 000000 000000 111111'), word('1 110000 110000 110000'),
           word('1 001100 001100 001100'), word('0 101010 101010 101010')]
    R47 = covering_radius(C47, 19)
    N47 = norms(C47, 19)
    assert R47 == 5 and min_weight(C47) == 7 and max(N47) <= 11, (R47, N47)
    print('(46): [14,6] R=3, d=5, N^(i) =', sorted(set(N46)), '; (47): [19,6] R=5, d=7, N^(i) =',
          sorted(set(N47)))

    # --- ADS of two Hamming codes: [13,7]2 (34); then with a third: [19,10]3 (35)
    H13, n13 = ads(HAMMING, 7, HAMMING, 7)
    assert n13 == 13 and len(H13) == 7 and covering_radius(H13, 13) == 2
    assert min_weight(H13) == 3
    H19, n19 = ads(H13, 13, HAMMING, 7)
    assert n19 == 19 and len(H19) == 10 and covering_radius(H19, 19) == 3
    print('ADS: [7,4]1 + [7,4]1 = [13,7]2 (d=3);  [13,7]2 + [7,4]1 = [19,10]3')

    # --- Theorem 11: two-dimensional codes
    cnt = 0
    for a in range(0, 6):
        for b in range(0, 6):
            for c in range(0, 6):
                if (a > 0) + (b > 0) + (c > 0) < 2 or a + b + c > 11:
                    continue
                n = a + b + c
                g1 = sum(1 << j for j in range(a)) | sum(1 << j for j in range(a + b, n))
                g2 = sum(1 << j for j in range(a, a + b)) | sum(1 << j for j in range(a + b, n))
                R = covering_radius([g1, g2], n)
                want = a // 2 + b // 2 + c // 2 + (1 if a % 2 and b % 2 and c % 2 else 0)
                assert R == want, (a, b, c, R, want)
                N = [x for x in norms([g1, g2], n) if x is not None]
                assert max(N) <= 2 * R + 1
                cnt += 1
    print('Theorem 11: R = [a/2]+[b/2]+[c/2] (+1 if all odd) and N^(i) <= 2R+1 at every',
          'coordinate, for', cnt, 'two-dimensional codes')

    # --- all codes of length <= 6 (7 in slow mode): normal at every coordinate; t[n,k]
    top = 7 if SLOW else 6
    for n in range(1, top + 1):
        t = {}
        ncodes = 0
        for k, basis in all_subspaces(n):
            if k == 0:
                continue
            ncodes += 1
            R = covering_radius(basis, n)
            t[k] = min(t.get(k, 99), R)
            for N in norms(basis, n):
                assert N is None or N <= 2 * R + 1, (n, basis)
        for k in t:
            if k == 1:
                want = n // 2
            elif k == 2:
                want = (n - 1) // 2
            elif k == 3:
                want = (n - 2) // 2
            elif k == 4:
                want = 1 if n == 5 else (n - 4) // 2
            elif k == 5:
                want = 1 if n == 6 else (n - 5) // 2
            else:
                want = None
            if want is not None:
                assert t[k] == want, (n, k, t[k], want)
        print('n = %d: %5d codes, N^(i) <= 2R+1 at every nonzero coordinate; t[n,k] =' % (n, ncodes),
              [t[k] for k in sorted(t)])

    # --- reader: an index-2 subcode has covering radius <= 2R+1, and N^(i) <= 3R+1
    worst_ratio = 0
    tested = 0
    for n in range(2, 7):
        for k, basis in all_subspaces(n):
            if k == 0:
                continue
            R = covering_radius(basis, n)
            H = parity_checks(basis, n)
            dual = set()
            for mask in range(1 << len(H)):
                c = 0
                for i, h in enumerate(H):
                    if mask >> i & 1:
                        c ^= h
                dual.add(c)
            seen = set()
            for u in range(1, 1 << n):
                if u in dual:
                    continue
                key = min(u ^ d for d in dual)
                if key in seen:
                    continue
                seen.add(key)
                R0, S = subcode_profile(basis, n, u)
                assert R0 <= 2 * R + 1 and S <= 3 * R + 1, (n, basis, u, R, R0, S)
                tested += 1
    for trial in range(300):
        n = random.randint(7, 11)
        k = random.randint(1, n - 1)
        gens = [random.randrange(1, 1 << n) for _ in range(k)]
        basis, _ = rref(gens, n)
        R = covering_radius(basis, n)
        for _ in range(4):
            u = random.randrange(1, 1 << n)
            pr = subcode_profile(basis, n, u)
            if pr is None:
                continue
            assert pr[0] <= 2 * R + 1 and pr[1] <= 3 * R + 1
            tested += 1
    # tight: the repetition code of length 2R+1 and its subcode {0}
    for R in range(1, 5):
        n = 2 * R + 1
        rep = [(1 << n) - 1]
        assert covering_radius(rep, n) == R
        assert subcode_profile(rep, n, 1)[0] == 2 * R + 1
    print('index-2 subcodes: covering radius <= 2R+1 and d(x,C0)+d(x,C1) <= 3R+1 in', tested,
          'cases (all codes of length <= 6, all subcodes; random to length 11);')
    print('   2R+1 is attained by {0} inside the repetition code of length 2R+1')

    # --- first-order Reed-Muller codes of length 8 and 16
    for mm in (3, 4):
        n = 1 << mm
        gens = [(1 << n) - 1] + [sum(1 << j for j in range(n) if j >> b & 1) for b in range(mm)]
        R = covering_radius(gens, n)
        N = norms(gens, n)
        print('RM(1,%d): R = %d, N^(i) = %s  (n - sqrt n = %.2f)' % (mm, R, sorted(set(N)), n - sqrt(n)))
        assert max(N) <= n - sqrt(n) + 1e-9 or mm % 2
        if mm == 4:
            assert R == 6 and set(N) == {12}
        else:
            assert R == 2 and max(N) <= 5

    # --- t[12,6] >= 3
    found, nodes = search_12_6_radius_2()
    assert not found
    print('no [12,6] code of covering radius 2 (search over column sets, %d nodes):' % nodes,
          't[12,6] >= 3, hence t[11,5] >= 3 by t[n+1,k+1] <= t[n,k]')
    assert sum(comb(12, i) for i in range(3)) >= 64      # the sphere bound alone allows R = 2

    # --- extended direct sum, example (a): L = {0^7, 1^7}, B = Hamming
    def distL(y):
        return min(popcount(y), 7 - popcount(y))
    wordsB = []
    for mask in range(16):
        c = 0
        for i in range(4):
            if mask >> i & 1:
                c ^= HAMMING[i]
        wordsB.append(c)
    psi0 = F(sum(distL(b) for b in wordsB), 16)
    psi1 = F(sum(distL(b ^ 1) for b in wordsB), 16)
    assert (psi0, psi1) == (F(21, 8), F(19, 8))
    printed_bound = [2, 5, 7, 10, 13, 15, 18, 21, 23]
    printed_true = [1, 4, 6, 9, None, None, None, None, None]
    printed_record = [1, 4, 6, 9, 12, 15, 18, 20, 23]
    model = []
    for m in range(1, 25):
        R, b = eds_true_radius(m)
        model.append(R)
        q, r = divmod(m, 8)
        assert R == 21 * q + [0, 1, 4, 6, 9, 12, 15, 18][r], (m, R)
        assert R <= (21 * m) // 8
    for m in range(1, 10):
        assert printed_bound[m - 1] == (21 * m) // 8
        if printed_true[m - 1] is not None:
            assert model[m - 1] == printed_true[m - 1]
    top = 4 if SLOW else 3
    for m in range(1, top + 1):
        assert covering_radius(eds_code(m), 7 * m) == model[m - 1]
    print('Psi(L,B) = 21/8 at u in B, 19/8 otherwise; table (79), m = 1..9:')
    print('   bound [21m/8]      ', printed_bound)
    print('   true R (reader)    ', model[:9], ' (brute force agrees for m <= %d)' % top)
    print('   printed record     ', printed_record)
    print('   closed form: R(8q+r) = 21q + (0,1,4,6,9,12,15,18)[r], checked for m <= 24')
    assert model[4] == 12 and model[8] == 22

    # --- example (b): the Berlekamp-Gale switching game with 7 rows
    psi = F(sum(comb(7, w) * min(w, 7 - w) for w in range(8)), 128)
    assert psi == F(77, 32) == F(1, 2) * (7 - F(7, 64) * comb(6, 3))
    printed81 = [2, 4, 7, 9, 12, 14, 16, 19, 21]
    assert printed81 == [(77 * m) // 32 for m in range(1, 10)]
    top = 6 if SLOW else 5
    g = [switching_game(7, m) for m in range(1, top + 1)]
    print('g(7,m), m = 1..%d:' % top, g, ' (printed "true R": 1, 3, 5, 8, ?; bound', printed81[:top], ')')
    assert g[:4] == [0, 3, 5, 8]
    for m in range(1, top + 1):
        assert g[m - 1] <= (77 * m) // 32
    sq = [switching_game(k, k) for k in range(1, 7)]
    print('g(k,k), k = 1..6:', sq)
    assert sq == [0, 1, 2, 4, 7, 11]


# ---------------------------------------------------------------------------
# 1985_03  Chung-Graham-Winkler, addressing directed graphs
# ---------------------------------------------------------------------------

def addr_matrix(A):
    """A: list of strings over 0,1,*; returns the matrix it addresses:
    m_ij = #{k : a_ik = 0 and a_jk = 1}"""
    n = len(A)
    return [[sum(1 for x, y in zip(A[i], A[j]) if x == '0' and y == '1') for j in range(n)]
            for i in range(n)]


def digraph_distances(n, arcs):
    INF = 10 ** 9
    out = [[] for _ in range(n)]
    for a, b in arcs:
        out[a].append(b)
    D = []
    for s in range(n):
        d = [INF] * n
        d[s] = 0
        q = [s]
        for x in q:
            for y in out[x]:
                if d[y] == INF:
                    d[y] = d[x] + 1
                    q.append(y)
        D.append(d)
    return D


def theorem1_addressing(M):
    n = len(M)
    cols = []
    for i in range(n):
        Mi = max(M[i])
        for s in range(1, Mi + 1):
            cols.append(['0' if j == i else ('1' if s <= M[i][j] else '*') for j in range(n)])
    return [''.join(c[j] for c in cols) for j in range(n)]


def rank_Q(M):
    M = [[F(x) for x in row] for row in M]
    r = 0
    rows, cols = len(M), len(M[0])
    for c in range(cols):
        p = next((i for i in range(r, rows) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r


def min_addressing_length(M):
    """least number of columns of a {0,1,*}-addressing of M: least number of
    'directed bicliques' Z x O (Z, O disjoint) whose sum is M.  Exact, by
    memoised search over residual matrices (small n only)."""
    n = len(M)
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    others = {}
    for (i, j) in pairs:
        others[(i, j)] = [v for v in range(n) if v not in (i, j)]

    @lru_cache(None)
    def f(res):
        # res: tuple of residuals indexed like pairs
        first = None
        for idx, r in enumerate(res):
            if r:
                first = idx
                break
        if first is None:
            return 0
        i, j = pairs[first]
        R = dict(zip(pairs, res))
        best = 10 ** 9
        oth = others[(i, j)]
        for assign in product((0, 1, 2), repeat=len(oth)):      # 0 none, 1 zero-side, 2 one-side
            Z = [i] + [v for v, a in zip(oth, assign) if a == 1]
            O = [j] + [v for v, a in zip(oth, assign) if a == 2]
            if any(R[(z, o)] == 0 for z in Z for o in O):
                continue
            R2 = dict(R)
            for z in Z:
                for o in O:
                    R2[(z, o)] -= 1
            v = 1 + f(tuple(R2[p] for p in pairs))
            if v < best:
                best = v
        return best

    return f(tuple(M[i][j] for (i, j) in pairs))


def max_antichain_words(t):
    """largest family of words over {0,1,*} of length t with all pairwise
    directed distances positive (simple branch and bound clique search)."""
    words = list(product('01*', repeat=t))

    def pos(a, b):
        return any(x == '0' and y == '1' for x, y in zip(a, b))
    adj = {}
    for a in words:
        adj[a] = set(b for b in words if b != a and pos(a, b) and pos(b, a))
    best = 0

    def expand(R, P):
        nonlocal best
        if R > best:
            best = R
        if R + len(P) <= best:
            return
        P = list(P)
        while P:
            if R + len(P) <= best:
                return
            v = P.pop()
            expand(R + 1, [u for u in P if u in adj[v]])

    expand(0, sorted(words, key=lambda w: len(adj[w])))
    return best


def check_85_03():
    section('1985_03  addressing digraphs: Theorems 1, 4, 5, 6, 8; Roth; exact small cases')

    # --- Roth's example for K_5^*
    roth = ['*0011', '0*101', '01*10', '101*0', '1100*']
    M = addr_matrix(roth)
    assert M == [[0 if i == j else 1 for j in range(5)] for i in range(5)]
    zeros = sorted(tuple(k for k in range(5) if w[k] == '0') for w in roth)
    ones = sorted(tuple(k for k in range(5) if w[k] == '1') for w in roth)
    # the zero-sets are the 5 edges of a pentagon, the one-sets the 5 edges of the complementary pentagon
    assert len(set(zeros)) == 5 and len(set(ones)) == 5 and not set(zeros) & set(ones)
    deg = [sum(1 for e in zeros if v in e) for v in range(5)]
    assert deg == [2] * 5
    # connected 2-regular graph on 5 vertices = C_5
    comp = {0}
    grow = True
    while grow:
        grow = False
        for a, b in zeros:
            if (a in comp) != (b in comp):
                comp |= {a, b}
                grow = True
    assert len(comp) == 5
    B = [[1 if roth[i][k] == '0' else 0 for k in range(5)] for i in range(5)]
    C = [[1 if roth[j][k] == '1' else 0 for j in range(5)] for k in range(5)]
    BC = [[sum(B[i][k] * C[k][j] for k in range(5)) for j in range(5)] for i in range(5)]
    assert BC == M
    print("Roth's 5 x 5 example addresses K_5^*; zero-sets = the 5 edges of a pentagon,",
          'one-sets = the 5 edges of the complementary pentagon:  B C = J - I')
    print('   (rows of B = maximum cliques of C_5, columns of C = maximum stable sets: the (2,2)-system of 1979_11)')

    # --- Theorem 1 and Theorem 4 on random strongly connected digraphs
    done = 0
    while done < 40:
        n = random.randint(3, 7)
        arcs = [(i, (i + 1) % n) for i in range(n)]
        arcs += [(a, b) for a in range(n) for b in range(n) if a != b and random.random() < 0.2]
        D = digraph_distances(n, arcs)
        A = theorem1_addressing(D)
        assert addr_matrix(A) == D and len(A[0]) == sum(max(r) for r in D) <= n * (n - 1)
        done += 1
    for n in range(2, 9):
        D = digraph_distances(n, [(i, (i + 1) % n) for i in range(n)])
        assert len(theorem1_addressing(D)[0]) == n * (n - 1)
    print('Theorem 1: block addressing of length sum_i M_i reproduces D on 40 random digraphs;',
          'the directed cycle gives n(n-1)')

    # --- Theorem 5: H_t (Johnson graph, both directions) has a star-free addressing of length t
    for t in range(2, 8):
        k = t // 2
        V = list(combinations(range(t), k))
        A = [''.join('0' if x in u else '1' for x in range(t)) for u in V]
        idx = {u: i for i, u in enumerate(V)}
        arcs = [(idx[u], idx[v]) for u in V for v in V if len(set(u) & set(v)) == k - 1]
        D = digraph_distances(len(V), arcs)
        assert addr_matrix(A) == D
    top = 5 if SLOW else 4
    sizes = [max_antichain_words(t) for t in range(1, top + 1)]
    assert sizes == [comb(t, t // 2) for t in range(1, top + 1)]
    print('Theorem 5: H_t addressed in length t (t <= 7); largest addressable vertex set for t = 1..%d:' % top,
          sizes, '= C(t,[t/2])')

    # --- Theorem 4 corollary and exact minima for small cases
    for n in (2, 3, 4):
        K = [[0 if i == j else 1 for j in range(n)] for i in range(n)]
        assert rank_Q(K) == n and min_addressing_length(K) == n
    exact = {}
    for n in (2, 3, 4):
        D = digraph_distances(n, [(i, (i + 1) % n) for i in range(n)])
        exact[n] = min_addressing_length(D)
    print('exact least addressing length: K_n^* needs n (n <= 4); directed cycles C_2, C_3, C_4:',
          [exact[n] for n in (2, 3, 4)], ' (Theorem 1 gives', [n * (n - 1) for n in (2, 3, 4)], ')')
    assert exact[2] == 2 and exact[3] == 6
    # the octahedron K_{2,2,2} = H_4 as a symmetric digraph: length 4 (undirected squashed-cube addressing needs more symbols per the eigenvalue bound)
    # rank can be 3 with positive off-diagonal entries
    for n in (4, 7, 10):
        Msq = [[(i - j) ** 2 for j in range(n)] for i in range(n)]
        assert rank_Q(Msq) == 3
    print('rank of ((i-j)^2) is 3 for every n >= 3: the factorisation bound says nothing in general')

    # --- Theorem 6: the counting bound and its printed closed form
    for m in range(1, 40):
        s = sum(j - i - 1 for i in range(1, m + 1) for j in range(i + 1, m + 1))
        assert s == sum(i * (m - 1 - i) for i in range(1, m)) == m * (m - 1) * (m - 2) // 6
        printed = F(-1, 6) * m ** 3 + m ** 2 - F(5, 6) * m - 1
        correct = -F(m * (m - 1) * (m - 2), 6)
        if m >= 3:
            assert printed != correct and printed > correct     # e.g. m = 3: printed +1, true -1
    # with min(j-i, n-(j-i)) - 1 for the intersections, the bound for small n:
    def cyc_bound(n):
        best = 0
        for m in range(1, n + 1):
            tot = m * (n - 1) - sum(min(j - i, n - (j - i)) - 1 for i in range(m) for j in range(i + 1, m))
            best = max(best, tot)
        return best
    lin = {n: max(m * (n - 1) - m * (m - 1) * (m - 2) // 6 for m in range(1, n + 1)) for n in range(2, 13)}
    print('Theorem 6: sum_{i<j<=m}(j-i-1) = C(m,3), so t >= m(n-1) - C(m,3); the printed',
          '"-(1/6)m^3 + m^2 - (5/6)m - 1" is not this polynomial')
    print('   bound for n = 2..12:', [lin[n] for n in range(2, 13)],
          '; with cyclic distances:', [cyc_bound(n) for n in range(2, 13)])
    assert cyc_bound(3) == 6 == exact[3]
    assert cyc_bound(4) <= exact[4] <= 12
    for n in (10 ** 4, 10 ** 6):
        m = int(round(sqrt(2 * n)))
        val = m * (n - 1) - m * (m - 1) * (m - 2) / 6
        assert abs(val / n ** 1.5 - sqrt(8 / 9)) < 0.02

    # --- Theorem 8: the digraph of Fig. 2
    def fig2(r, s, repair):
        names = [('u', i) for i in range(1, r + 1)] + [('v', i) for i in range(1, r + 1)] + \
                [('w', i) for i in range(1, s + 1)]
        ix = {x: i for i, x in enumerate(names)}
        arcs = [(('w', s), ('v', 1)), (('v', 1), ('u', 1)), (('v', r), ('u', r)), (('u', r), ('w', 1))]
        arcs += [(('w', i), ('w', i + 1)) for i in range(1, s)]
        arcs += [(('u', i), ('v', j)) for i in range(1, r + 1) for j in range(i + 1, r + 1)]
        if repair:
            arcs += [(('v', j), ('u', j)) for j in range(2, r)]
        D = digraph_distances(len(names), [(ix[a], ix[b]) for a, b in arcs])
        return ix, D
    for r, s in ((4, 3), (5, 7), (6, 4)):
        for repair in (False, True):
            ix, D = fig2(r, s, repair)
            for i in range(1, r + 1):
                for j in range(i + 1, r + 1):
                    assert D[ix[('u', i)]][ix[('v', j)]] == 1
                want = s + 3 if i in (1, r) else s + 5
                assert D[ix[('u', i)]][ix[('v', i)]] == want
            strongly = all(x < 10 ** 9 for row in D for x in row)
            assert strongly == repair
    for n in (50, 100, 1000):
        r, s = n // 5, 3 * n // 5
        assert F(r * (s + 5)) - 4 - F(r * (r - 1), 2) == F(n * n, 10) + F(11 * n, 10) - 4
    print('Theorem 8: with the arcs as listed, d(u_i,v_j)=1 (i<j), d(u_i,v_i)=s+5 (s+3 at the ends),',
          'but v_2..v_{r-1} have no out-arcs;')
    print('   adding the arcs (v_j,u_j) for all j makes G strongly connected with the same distances;',
          'r(s+5)-4-r(r-1)/2 = n^2/10+11n/10-4 at r=n/5, s=3n/5')


# ---------------------------------------------------------------------------
# 1985_04  Diaconis-Graham, the Radon transform on Z_2^k
# ---------------------------------------------------------------------------

def kraw(k, r, v):
    """Krawtchouk polynomial p_r^k(v) = sum_j (-1)^j C(v,j) C(k-v,r-j)"""
    return sum((-1) ** j * comb(v, j) * comb(k - v, r - j) for j in range(0, r + 1) if j <= v and r - j <= k - v)


def rank_frac(M):
    return rank_Q(M)


def rank_mod_p(M, p=1000003):
    M = [[x % p for x in row] for row in M]
    r = 0
    rows, cols = len(M), len(M[0])
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i][c]), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], p - 2, p)
        Mr = [x * inv % p for x in M[r]]
        M[r] = Mr
        for i in range(rows):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(a - f * b) % p for a, b in zip(M[i], Mr)]
        r += 1
    return r


def partitions(n, cap=None):
    if cap is None:
        cap = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, cap), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest


def content_sum(lam):
    return sum(comb(l, 2) - i * l for i, l in enumerate(lam))


def hook_dim(lam):
    n = sum(lam)
    conj = [sum(1 for l in lam if l > j) for j in range(lam[0])] if lam else []
    prod = 1
    for i, l in enumerate(lam):
        for j in range(l):
            prod *= (l - j - 1) + (conj[j] - i - 1) + 1
    return factorial(n) // prod


def content_sets(nmax):
    """bitset DP: for each n <= nmax the set of content sums of partitions of n"""
    OFF = comb(nmax, 2)

    @lru_cache(None)
    def g(j, rem, cap):
        if rem == 0:
            return 1 << OFF
        acc = 0
        for p in range(1, min(rem, cap) + 1):
            sub = g(j + 1, rem - p, p)
            c = comb(p, 2) - j * p
            acc |= (sub << c) if c >= 0 else (sub >> (-c))
        return acc

    out = {}
    for n in range(0, nmax + 1):
        bits = g(0, n, n)
        out[n] = bits
    return out, OFF


def check_85_04():
    section('1985_04  Radon transform on Z_2^k: Fourier criterion, Krawtchouk zeros, inversion, S_n')

    # --- Lemma 1: kernel dimension = number of zeros of the Fourier transform of the indicator
    for k in (3, 4):
        n = 1 << k
        for trial in range(25):
            size = random.randint(1, n)
            S = random.sample(range(n), size)
            T = [[1 if (x ^ y) in S else 0 for x in range(n)] for y in range(n)]
            zeros = sum(1 for x in range(n) if sum((-1) ** popcount(x & y) for y in S) == 0)
            assert n - rank_frac(T) == zeros
            if size % 2:
                assert zeros == 0
    print('Lemma 1: dim ker = #zeros of chi_S-hat (25 random S each, k = 3, 4); |S| odd => one-to-one')

    # --- Example 2.3: shells and balls
    for k in range(1, 61):
        for r in range(0, k + 1):
            for v in range(0, k + 1):
                x = (1 << v) - 1
                if k <= 9:
                    direct = sum((-1) ** popcount(x & y) for y in range(1 << k) if popcount(y) == r)
                    assert direct == kraw(k, r, v)
        z1 = any(kraw(k, 1, v) == 0 for v in range(k + 1))
        z2 = any(kraw(k, 2, v) == 0 for v in range(k + 1)) if k >= 2 else None
        z3 = any(kraw(k, 3, v) == 0 for v in range(k + 1)) if k >= 3 else None
        assert z1 == (k % 2 == 0)
        if k >= 2:
            assert z2 == (isqrt(k) ** 2 == k)
        if k >= 3:
            assert z3 == (k % 2 == 0 or isqrt(3 * k - 2) ** 2 == 3 * k - 2)
        for r in range(0, min(k, 6) + 1):
            for v in range(1, k + 1):
                assert sum(kraw(k, i, v) for i in range(r + 1)) == kraw(k - 1, r, v - 1)
    print('shells: S_1 one-to-one iff k odd; S_2 iff k is not a square; S_3 iff k odd and 3k-2 not a square;')
    print('balls:  sum_{i<=r} p_i^k(v) = p_r^{k-1}(v-1)  (k <= 60)')

    # --- r = 4
    bad4 = []
    for k in range(4, 20001):
        disc = 6 * k * k - 18 * k + 16
        s = isqrt(disc)
        if s * s != disc:
            continue
        for z2 in (3 * k - 4 + s, 3 * k - 4 - s):
            if z2 < 0:
                continue
            z = isqrt(z2)
            if z * z == z2 and (k - z) % 2 == 0 and z <= k:
                v = (k - z) // 2
                assert kraw(k, 4, v) == 0
                bad4.append((k, v))
    ks = sorted(set(k for k, v in bad4))
    print('S_4 not one-to-one for k in', ks, '(4 <= k <= 20000); zeros (k, v):', bad4)
    assert ks == [8, 17, 66, 1521, 15043]
    # brute check of the same for small k
    for k in range(4, 300):
        assert any(kraw(k, 4, v) == 0 for v in range(k + 1)) == (k in ks)
    table1 = [(0, 3, 2), (0, -3, 0), (1, 3, 3), (1, -3, 1), (2, 9, 8), (2, -9, 2), (3, 21, 17),
              (3, -21, 3), (6, 87, 66), (6, -87, 8), (91, 20283, 15043), (91, -20283, 1521)]
    for x, y, n in table1:
        assert 6 * x * x * (x * x - 1) + 9 == y * y and 3 * (n - x * x - 1) == y
    top = 10 ** 7 if SLOW else 10 ** 6
    pts = []
    for x in range(0, top + 1):
        v = 6 * x * x * (x * x - 1) + 9
        s = isqrt(v)
        if s * s == v:
            pts.append(x)
    assert pts == [0, 1, 2, 3, 6, 91]
    print('integer points of 6x^2(x^2-1)+9 = y^2 with 0 <= x <= %d: x in' % top, pts, '(Table 1 complete in this range)')
    # classical invariants of the quartic 6x^4 - 6x^2 + 9 = a0 x^4 + 6 a2 x^2 + a4
    a0, a2, a4 = 6, -1, 9
    g2 = a0 * a4 + 3 * a2 * a2
    g3 = a0 * a2 * a4 - a2 ** 3
    assert (g2, g3) == (57, -53)          # u^2 = 4v^3 - g2 v - g3 = 4v^3 - 57v + 53
    assert 4 - 57 + 53 == 0               # v = 1 is a root: a rational point of order 2

    # --- perfect codes give kernels of the ball transform (Lloyd)
    for k, r in ((7, 1), (15, 1), (23, 3), (5, 2), (7, 3), (9, 4)):
        zeros = [v for v in range(1, k + 1) if kraw(k - 1, r, v - 1) == 0]
        assert len(zeros) == r, (k, r, zeros)
        print('   ball of radius %d in Z_2^%d: Lloyd polynomial p_%d^%d(v-1) has the %d zeros %s'
              % (r, k, r, k - 1, r, zeros))
    # direct: f = 1_C - 1_{C+e} for the Hamming code is killed by the radius-1 ball transform
    Cw = []
    for mask in range(16):
        c = 0
        for i in range(4):
            if mask >> i & 1:
                c ^= HAMMING[i]
        Cw.append(c)
    f = [0] * 128
    for c in Cw:
        f[c] += 1
        f[c ^ 1] -= 1
    for y in range(128):
        assert f[y] + sum(f[y ^ (1 << j)] for j in range(7)) == 0
    print('   e.g. f = 1_C - 1_{C+e}, C the [7,4] Hamming code, has zero nearest-neighbour (ball) transform')

    # --- Lemma 2 / Theorem 1: how often is a random even set not a set of uniqueness
    for k in (4, 5, 6):
        n = 1 << k
        row = []
        for size in (2, 4, 6, 8, 12, 16):
            if size > n:
                continue
            bad = 0
            trials = 300
            for _ in range(trials):
                S = random.sample(range(n), size)
                # Lemma 2: zero at x iff the word (x.s)_{s in S} has weight |S|/2
                z = any(sum(popcount(x & s) & 1 for s in S) * 2 == size for x in range(n))
                z2 = any(sum((-1) ** popcount(x & s) for s in S) == 0 for x in range(n))
                assert z == z2
                bad += z
            row.append((size, round(bad / trials, 2)))
        print('   k = %d: fraction of random S with a zero, by |S|:' % k, row)

    # --- inversion formulas, Theorems 3 and 4
    def beta(m, j):
        num = (-1) ** j
        for i in range(1, j + 1):
            num *= 2 * i
        den = 1
        for i in range(1, j + 1):
            den *= 2 * m - 2 * i + 1
        return F(num, den)
    for m in (1, 2, 3):
        k = 2 * m + 1                         # Theorem 3: shell of radius 1, k odd
        n = 1 << k
        f = [random.randint(-9, 9) for _ in range(n)]
        fb = [sum(f[x ^ (1 << j)] for j in range(k)) for x in range(n)]
        for y in range(n):
            val = F(1, 2 * m + 1) * sum(beta(m, (popcount(x ^ y) - 1) // 2) * fb[x]
                                        for x in range(n) if popcount(x ^ y) % 2)
            assert val == f[y]
        k = 2 * m                             # Theorem 4: ball of radius 1, k even
        n = 1 << k
        f = [random.randint(-9, 9) for _ in range(n)]
        fb = [f[x] + sum(f[x ^ (1 << j)] for j in range(k)) for x in range(n)]
        for y in range(n):
            val = F(1, 2 * m + 1) * sum(beta(m, popcount(x ^ y) // 2) * fb[x] for x in range(n))
            assert val == f[y]
        # identity (3.5)
        k = 2 * m + 1
        for z in range(1 << k):
            lhs = F(1, 1 << k) * sum(F((-1) ** popcount(z & y), k - 2 * popcount(y)) for y in range(1 << k))
            hz = popcount(z)
            rhs = 0 if hz % 2 == 0 else F(1, 2 * m + 1) * beta(m, (hz - 1) // 2)
            assert lhs == rhs
    print('Theorems 3, 4 and identity (3.5): exact for m = 1, 2, 3;  beta_3 =',
          [str(beta(3, j)) for j in range(4)], '(largest weight on the farthest points)')

    # --- the symmetric group with the Cayley metric
    one_to_one = []
    for n in range(1, 41):
        if not any(content_sum(lam) == -1 for lam in partitions(n)):
            one_to_one.append(n)
    print('S_n: no partition of n has content sum -1 exactly for n in', one_to_one, '(n <= 40)')
    assert one_to_one == [1, 3, 4, 5, 6, 8, 10, 12]

    def lam_of(mu):
        return tuple(m + j for j, m in enumerate(mu))
    # the paper's families and sporadic vectors mu_j = lambda_j - j + 1
    for m in range(3, 20):
        mu = [m, 1, 0] + [2 - t for t in range(4, m + 1)]
        lam = tuple(x for x in lam_of(mu) if x > 0)
        assert sum(lam) == 2 * m + 1 and content_sum(lam) == -1
    for m in range(7, 24):
        mu = [m, 4, 3, -1, -2, -3] + [2 - t for t in range(7, m + 1)]
        lam = tuple(x for x in lam_of(mu) if x > 0)
        assert sum(lam) == 2 * m + 10 and content_sum(lam) == -1
    printed = {14: (4, 1, 0, -2), 16: (5, 3, 1, 0, -3), 18: (5, 4, 1, 0, -2),
               20: (7, 3, 1, -1, -2, -3), 22: (6, 3, 2, 1, 0), 2: (1, 0)}
    for n, mu in sorted(printed.items()):
        lam = tuple(x for x in lam_of(mu) if x > 0)
        ok = (sum(lam) == n and content_sum(lam) == -1)
        if n == 14:
            assert not ok and sum(lam) == 9 and content_sum(lam) == -1
            lam2 = lam_of((4, 3, 1, 0))
            assert sum(lam2) == 14 and content_sum(lam2) == -1
        else:
            assert ok, (n, mu, lam)
    w14 = [lam for lam in partitions(14) if content_sum(lam) == -1]
    print('   printed mu-vectors check for n = 2, 16, 18, 20, 22; the printed (4,1,0,-2) is a partition of 9,')
    print('   not of 14; for n = 14 use mu = (4,3,1,0), lambda = (4,4,3,3); all partitions of 14 with content -1:', w14)

    # brute force on the group for n <= 5 (6 in slow mode): kernel of I + A(transpositions)
    top = 6 if SLOW else 5
    for n in range(2, top + 1):
        perms = list(permutations(range(n)))
        index = {p: i for i, p in enumerate(perms)}
        N = len(perms)
        T = [[0] * N for _ in range(N)]
        A = [[0] * N for _ in range(N)]
        for p in perms:
            i = index[p]
            T[i][i] = 1
            for a in range(n):
                for b in range(a + 1, n):
                    q = list(p)
                    q[a], q[b] = q[b], q[a]
                    T[i][index[tuple(q)]] = 1
                    A[i][index[tuple(q)]] = 1
        rk = rank_mod_p(T)
        ker_pred = sum(hook_dim(lam) ** 2 for lam in partitions(n) if content_sum(lam) == -1)
        assert N - rk == ker_pred, (n, N - rk, ker_pred)
        rkA = rank_mod_p(A)
        kerA = sum(hook_dim(lam) ** 2 for lam in partitions(n) if content_sum(lam) == 0)
        assert N - rkA == kerA
        print('   S_%d: ball transform kernel dimension %d, shell (transpositions only) kernel dimension %d'
              % (n, N - rk, N - rkA))

    # weighted transform s f + (sum over transposition neighbours): singular iff some content sum is -s
    nmax = 90 if SLOW else 64
    sets, OFF = content_sets(nmax)
    for n in range(1, 25):
        direct = set(content_sum(lam) for lam in partitions(n))
        assert direct == set(c - OFF for c in range(2 * OFF + 1) if sets[n] >> c & 1)
    last = {}
    for s in range(0, 31):
        good = [n for n in range(1, nmax + 1) if not (sets[n] >> (OFF - s)) & 1]
        last[s] = good
    print('   weighted transform s*f + shell: values of n <= %d for which it is one-to-one:' % nmax)
    for s in range(0, 7):
        print('      s = %d: n in %s' % (s, last[s]))
    print('      largest such n for s = 0..30:', [last[s][-1] for s in range(0, 31)])
    assert last[0] == [2] and last[1] == [1, 3, 4, 5, 6, 8, 10, 12]
    assert max(last[s][-1] for s in range(0, 31)) <= 21      # far below the s^3/2 of the paper


# ---------------------------------------------------------------------------
# 1985_05  Brown-Erdos-Chung-Graham, quantitative forms of Hilbert's cube lemma
# ---------------------------------------------------------------------------

def perfect_difference_set(N, size):
    """a set of `size` residues mod N with all nonzero differences distinct (N = size^2-size+1)"""
    def ext(S, used):
        if len(S) == size:
            return S
        for x in range(S[-1] + 1, N):
            new = set()
            ok = True
            for s in S:
                for d in ((x - s) % N, (s - x) % N):
                    if d in used or d in new:
                        ok = False
                        break
                    new.add(d)
                if not ok:
                    break
            if ok:
                r = ext(S + [x], used | new)
                if r:
                    return r
        return None
    return ext([0, 1], {1, N - 1})


def is_sidon(A):
    A = sorted(A)
    sums = set()
    for i, x in enumerate(A):
        for y in A[i:]:
            if x + y in sums:
                return False
            sums.add(x + y)
    return True


def has_2cube(A):
    A = set(A)
    top = max(A) if A else 0
    for a in A:
        for x in range(1, top):
            if a + x not in A:
                continue
            for y in range(x, top):
                if a + y in A and a + x + y in A:
                    return True
    return False


def max_sidon_partition(r, limit):
    """largest n <= limit such that [n] is a union of r Sidon sets (so h(2,r) = n+1)"""
    best = 0
    classes = [[] for _ in range(r)]
    diffs = [set() for _ in range(r)]

    def place(x):
        nonlocal best
        if x - 1 > best:
            best = x - 1
        if x > limit:
            return
        seen_empty = False
        for c in range(r):
            if not classes[c]:
                if seen_empty:
                    continue
                seen_empty = True
            new = set()
            ok = True
            for y in classes[c]:
                d = x - y
                if d in diffs[c] or d in new:
                    ok = False
                    break
                new.add(d)
            if ok:
                classes[c].append(x)
                diffs[c] |= new
                place(x + 1)
                diffs[c] -= new
                classes[c].pop()
                if best >= limit:
                    return

    place(1)
    return best


def max_deleted_partition(r, strict):
    """largest n such that [n] splits into r classes with no deleted 2-cube
    {a+x, a+y, a+x+y}, a >= 0, 1 <= x <= y (strict False) or x < y (strict True).
    strict: every u<v<w in a class has w > u+v.   not strict: in addition v > 2u for u<v."""
    @lru_cache(None)
    def go(x, state):
        # state: sorted tuple of (second last, last) per class; (0,0) for empty, (0,q) for singletons
        best = x - 1
        tried = set()
        for i, (p, q) in enumerate(state):
            if (p, q) in tried:
                continue
            tried.add((p, q))
            if q and p and p + q >= x:
                continue
            if not strict and q and 2 * q >= x:
                continue
            ns = list(state)
            ns[i] = (q, x)
            v = go(x + 1, tuple(sorted(ns)))
            if v > best:
                best = v
        return best
    return go(1, tuple([(0, 0)] * r))


def check_85_05():
    section('1985_05  Hilbert cubes: Sidon partitions, deleted 2-cubes, the quadratic program')

    # --- 2-cubes are exactly failures of the Sidon property
    for trial in range(300):
        A = random.sample(range(1, 25), random.randint(2, 7))
        assert has_2cube(A) == (not is_sidon(A))

    # --- Singer: [p^2+p] splits into p+1 Sidon sets
    for p in (2, 3, 4, 5, 7, 8):
        N = p * p + p + 1
        D = perfect_difference_set(N, p + 1)
        assert D is not None
        parts = [sorted((d - dj) % N for d in D if d != dj) for dj in D]
        allx = sorted(x for P in parts for x in P)
        assert allx == list(range(1, N))
        assert all(is_sidon(P) for P in parts)
        print('   q = %d: D = %s mod %d; the %d translates D - d_j minus 0 partition [1,%d] into Sidon sets'
              % (p, D, N, p + 1, N - 1))
    print('   hence h(2,q+1) >= q^2+q+1 (also for prime powers q = 4, 8)')

    # --- exact small values of h(2,r)
    top = 4
    exact = {}
    for r in range(1, top + 1):
        exact[r] = max_sidon_partition(r, 60) + 1
    print('exact h(2,r), r = 1..%d:' % top, [exact[r] for r in range(1, top + 1)],
          ' (r^2 =', [r * r for r in range(1, top + 1)], ')')
    assert [exact[r] for r in range(1, 5)] == [3, 8, 15, 25]

    # --- deleted cubes
    hbar = [max_deleted_partition(r, False) + 1 for r in range(1, 9)]
    assert hbar == [2 * r for r in range(1, 9)]
    for r in range(1, 9):
        parts = [[k, k + r] for k in range(1, r)] + [[r]]
        assert sorted(x for P in parts for x in P) == list(range(1, 2 * r))
        assert all(P[1] > 2 * P[0] for P in parts if len(P) == 2)
    top = 6
    hstar = [max_deleted_partition(r, True) + 1 for r in range(1, top + 1)]
    assert hstar == [3, 6, 10, 14, 17, 21]
    print('h-bar(2,r) = 2r for r <= 8 (x <= y allowed);  exact h*(2,r), r = 1..%d:' % top, hstar)
    print('   ratios h*/r:', [round(h / (i + 1), 3) for i, h in enumerate(hstar)],
          '  (11/3 = 3.667, 26/7 = 3.714)')

    # --- the construction A(k), B(k), C(k)
    def good(A):
        A = sorted(A)
        return all(A[i] + A[i + 1] < A[i + 2] for i in range(len(A) - 2))
    for n in (5, 10, 37, 200):
        classes = []
        for k in range(1, n):
            classes.append([2 * n - 2 * k, 2 * n + k, 4 * n - k + 1, 7 * n - k + 1, 11 * n - 2 * k + 3])
            classes.append([2 * n - 2 * k - 1, 7 * n + k, 9 * n - k])
            classes.append([5 * n - k, 6 * n - k, 11 * n - 2 * k + 2])
        assert all(good(c) for c in classes)
        allx = [x for c in classes for x in c]
        assert len(allx) == len(set(allx))
        missing = [x for x in range(1, 11 * n + 1) if x not in set(allx)]
        assert len(missing) <= 13, (n, missing)
        if n == 10:
            print('   A(k),B(k),C(k), 1<=k<n: %d disjoint classes satisfying (9); for n = 10 the uncovered'
                  % len(classes), 'elements of [11n] are', missing)
    print('   so [11n] needs at most 3n + 10 classes:  h*(2,r) >= (11/3 + o(1)) r')

    # --- the quadratic program of the upper bound
    a, b, c = F(1, 39), F(5, 39), F(3, 26)
    assert 4 * a + 3 * b + 2 * c == F(28, 39)                                     # (12) with equality
    assert F(7, 2) * a * a + 5 * a * b + F(5, 2) * b * b == F(6, 39) * a + F(17, 39) * b   # (15) with equality
    assert a + b + c == F(7, 26)
    # (15) is (11)+(13)+(14):  (3a+2b)(11/39) + 2(a+b)^2 + a^2 <= a + b - (a+b)^2/2
    for _ in range(50):
        x, y = F(random.randint(0, 50), 200), F(random.randint(0, 50), 200)
        lhs = (3 * x + 2 * y) * F(11, 39) + 2 * (x + y) ** 2 + x * x - (x + y - (x + y) ** 2 / 2)
        rhs = F(7, 2) * x * x + 5 * x * y + F(5, 2) * y * y - F(6, 39) * x - F(17, 39) * y
        assert lhs == rhs
    # Lagrange condition: gradient of (15) at the optimum is proportional to (1, 1/2)
    ga = 7 * a + 5 * b - F(6, 39)
    gb = 5 * a + 5 * b - F(17, 39)
    assert ga == 2 * gb > 0
    # grid confirmation
    best = None
    steps = 400
    for i in range(0, steps + 1):
        for j in range(0, steps + 1):
            x, y = i / (4 * steps), j / (2 * steps)
            if 3.5 * x * x + 5 * x * y + 2.5 * y * y <= 6 / 39 * x + 17 / 39 * y + 1e-12:
                z = max(0.0, (28 / 39 - 4 * x - 3 * y) / 2)
                v = x + y + z
                if best is None or v < best:
                    best = v
    assert abs(best - 7 / 26) < 2e-3 and best >= 7 / 26 - 1e-9
    print('quadratic program: minimum of a+b+c is 7/26 at (1/39, 5/39, 3/26) (exact Lagrange check + grid %.5f);'
          % best)
    print('   hence a partition of [11n/39, n] needs 7n/26 classes and h*(2,r) <= (26/7 + o(1)) r')
    assert F(11, 3) < F(26, 7)


# ---------------------------------------------------------------------------
# 1985_06  Graham-Winkler, isometric embeddings of graphs (and the 1984 PNAS note)
# ---------------------------------------------------------------------------

def graph_dist(n, edges):
    INF = 10 ** 9
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    D = []
    for s in range(n):
        d = [INF] * n
        d[s] = 0
        q = [s]
        for x in q:
            for y in adj[x]:
                if d[y] == INF:
                    d[y] = d[x] + 1
                    q.append(y)
        D.append(d)
    return D


def theta_classes(n, edges, D):
    """Djokovic-Winkler relation: e=(x,y) theta e'=(u,v) iff d(x,u)+d(y,v) != d(x,v)+d(y,u).
    Returns (list of classes of edge indices, is theta itself transitive)."""
    m = len(edges)
    rel = [[False] * m for _ in range(m)]
    for i, (x, y) in enumerate(edges):
        for j, (u, v) in enumerate(edges):
            rel[i][j] = D[x][u] + D[y][v] != D[x][v] + D[y][u]
    parent = list(range(m))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    for i in range(m):
        for j in range(i + 1, m):
            if rel[i][j]:
                parent[find(i)] = find(j)
    classes = {}
    for i in range(m):
        classes.setdefault(find(i), []).append(i)
    classes = list(classes.values())
    transitive = all(rel[i][j] for c in classes for i in c for j in c)
    return classes, transitive


def canonical_embedding(n, edges, D=None):
    """returns (r, factors, coords): factors[i] = (number of vertices, edge list) of G_i^*,
    coords[v] = tuple of the images alpha_i(v)."""
    if D is None:
        D = graph_dist(n, edges)
    classes, transitive = theta_classes(n, edges, D)
    factors = []
    coords = [[] for _ in range(n)]
    for cl in classes:
        cls = set(cl)
        rest = [e for i, e in enumerate(edges) if i not in cls]
        comp = [-1] * n
        c = 0
        adj = [[] for _ in range(n)]
        for a, b in rest:
            adj[a].append(b)
            adj[b].append(a)
        for s in range(n):
            if comp[s] < 0:
                comp[s] = c
                q = [s]
                for x in q:
                    for y in adj[x]:
                        if comp[y] < 0:
                            comp[y] = c
                            q.append(y)
                c += 1
        fe = sorted(set(tuple(sorted((comp[edges[i][0]], comp[edges[i][1]]))) for i in cl))
        factors.append((c, fe))
        for v in range(n):
            coords[v].append(comp[v])
    return len(classes), factors, [tuple(c) for c in coords], transitive


def embedding_is_isometric(n, D, factors, coords):
    FD = [graph_dist(c, fe) for c, fe in factors]
    for u in range(n):
        for v in range(n):
            if D[u][v] != sum(FD[i][coords[u][i]][coords[v][i]] for i in range(len(factors))):
                return False
    return True


def inertia(M):
    """(n_plus, n_minus, n_zero) of a symmetric rational matrix, exactly"""
    A = [[F(x) for x in row] for row in M]
    n = len(A)
    idx = list(range(n))
    pos = neg = 0
    while idx:
        p = next((i for i in idx if A[i][i] != 0), None)
        if p is not None:
            d = A[p][p]
            if d > 0:
                pos += 1
            else:
                neg += 1
            idx.remove(p)
            for i in idx:
                if A[i][p] != 0:
                    f = A[i][p] / d
                    for j in idx:
                        A[i][j] -= f * A[p][j]
            continue
        pair = next(((i, j) for i in idx for j in idx if i < j and A[i][j] != 0), None)
        if pair is None:
            break
        i0, j0 = pair
        a = A[i0][j0]
        pos += 1
        neg += 1
        idx.remove(i0)
        idx.remove(j0)
        # Schur complement over the block [[0,a],[a,0]]: inverse is [[0,1/a],[1/a,0]]
        col_i = {i: A[i][i0] for i in idx}
        col_j = {i: A[i][j0] for i in idx}
        for i in idx:
            for j in idx:
                A[i][j] -= (col_i[i] * col_j[j] + col_j[i] * col_i[j]) / a
    return pos, neg, n - pos - neg


def det_frac(M):
    A = [[F(x) for x in row] for row in M]
    n = len(A)
    det = F(1)
    for c in range(n):
        p = next((i for i in range(c, n) if A[i][c] != 0), None)
        if p is None:
            return F(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            det = -det
        det *= A[c][c]
        for i in range(c + 1, n):
            if A[i][c] != 0:
                f = A[i][c] / A[c][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[c])]
    return det


def negative_type(D):
    n = len(D)
    if n == 1:
        return True
    G = [[F(D[0][i] + D[0][j] - D[i][j], 2) for j in range(1, n)] for i in range(1, n)]
    return inertia(G)[1] == 0


def hypermetric_violation(D, bound=2):
    n = len(D)
    for x in product(range(-bound, bound + 1), repeat=n):
        if sum(x) != 1:
            continue
        if sum(D[i][j] * x[i] * x[j] for i in range(n) for j in range(i + 1, n)) > 0:
            return x
    return None


def connected_graphs(n, sorted_degrees=True):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        edges = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
        if len(edges) < n - 1:
            continue
        deg = [0] * n
        for a, b in edges:
            deg[a] += 1
            deg[b] += 1
        if 0 in deg:
            continue
        if sorted_degrees and any(deg[i] < deg[i + 1] for i in range(n - 1)):
            continue
        D = graph_dist(n, edges)
        if max(D[0]) >= 10 ** 9:
            continue
        yield edges, D


def is_bipartite(n, D):
    return all((D[0][a] + D[0][b] + D[a][b]) % 2 == 0 for a in range(n) for b in range(n))


def complete_multipartite(parts):
    n = sum(parts)
    cls = []
    for i, p in enumerate(parts):
        cls += [i] * p
    edges = [(a, b) for a in range(n) for b in range(a + 1, n) if cls[a] != cls[b]]
    return n, edges


def check_85_06():
    section('1985_06  theta-classes, canonical embedding, V^2 corrigendum, dim_I = n_-, negative type')

    # --- Theorem 1 and its consequences on all connected graphs with <= 6 vertices
    stats = {}
    theta_ok = 0
    cube_cases = 0
    for n in range(2, 7):
        tot = irr = 0
        for edges, D in connected_graphs(n):
            r, factors, coords, transitive = canonical_embedding(n, edges, D)
            assert embedding_is_isometric(n, D, factors, coords)
            # irredundant: every factor vertex is used (by construction) and has >= 2 vertices
            assert all(c >= 2 for c, fe in factors)
            # each factor is itself irreducible (Theorem 2)
            for c, fe in factors:
                assert canonical_embedding(c, fe)[0] == 1
            tot += 1
            irr += (r == 1)
            # theta transitive  <=>  all factors are complete graphs K_2 or K_3 ?
            small = all(c <= 3 and len(fe) == c * (c - 1) // 2 for c, fe in factors)
            assert transitive == small, (edges, factors)
            theta_ok += 1
            # Theorem 7 for isometric subgraphs of cubes: all factors K_2
            if all(c == 2 for c, fe in factors):
                cube_cases += 1
                assert is_bipartite(n, D)
                pos, neg, zero = inertia(D)
                assert (pos, neg) == (1, r)
                assert (zero == 0) == (len(edges) == n - 1)
            elif is_bipartite(n, D):
                # bipartite but not a partial cube: theta is not transitive
                assert not transitive
        stats[n] = (tot, irr)
    print('all connected graphs with <= 6 vertices (one labelling per sorted degree sequence):')
    print('   (graphs examined, irreducible):', stats)
    print('   canonical embedding is isometric, factors irreducible;  theta transitive <=> every',
          'factor is K_2 or K_3 (%d graphs)' % theta_ok)
    print('   %d isometric subgraphs of cubes: n_+ = 1, n_- = dim_I, and det D != 0 iff tree' % cube_cases)

    # --- larger cube-embeddable examples
    def grid(a, b):
        idx = lambda i, j: i * b + j
        e = [(idx(i, j), idx(i + 1, j)) for i in range(a - 1) for j in range(b)]
        e += [(idx(i, j), idx(i, j + 1)) for i in range(a) for j in range(b - 1)]
        return a * b, e
    def cycle(n):
        return n, [(i, (i + 1) % n) for i in range(n)]
    def cube(d):
        return 1 << d, [(x, x | (1 << b)) for x in range(1 << d) for b in range(d) if not x >> b & 1]
    for name, (n, e), dim in (('3x4 grid', grid(3, 4), 5), ('C_8', cycle(8), 4), ('C_10', cycle(10), 5),
                              ('Q_4', cube(4), 4), ('2x6 grid', grid(2, 6), 6)):
        D = graph_dist(n, e)
        r, factors, coords, tr = canonical_embedding(n, e, D)
        assert r == dim and all(c == 2 for c, fe in factors) and tr
        assert inertia(D)[:2] == (1, dim)
    for n in (5, 7, 9):
        nn, e = cycle(n)
        r, factors, coords, tr = canonical_embedding(nn, e)
        assert r == 1                       # odd cycles are irreducible
    print('   grids, even cycles, Q_4: dim_I = n_- = number of theta classes; odd cycles are irreducible')

    # --- Figure 1: the 9-vertex isometric subgraph of K_2 x K_2 x K_3
    names = ['011', '111', '001', '101', '010', '002', '102', '000', '100']
    E = [(i, j) for i in range(9) for j in range(i + 1, 9)
         if sum(a != b for a, b in zip(names[i], names[j])) == 1]
    D = graph_dist(9, E)
    assert all(D[i][j] == sum(a != b for a, b in zip(names[i], names[j])) for i in range(9) for j in range(9))
    r, factors, coords, tr = canonical_embedding(9, E, D)
    shapes = sorted((c, len(fe)) for c, fe in factors)
    assert r == 3 and shapes == [(2, 1), (2, 1), (3, 3)] and len(E) == 14
    irreducible_additions = []
    for i in range(9):
        for j in range(i + 1, 9):
            if (i, j) not in E:
                if canonical_embedding(9, E + [(i, j)])[0] == 1:
                    irreducible_additions.append((names[i], names[j]))
    print("Figure 1: G' (9 vertices, 14 edges) is isometric in K_2 x K_2 x K_3, dim_I = 3;")
    print('   %d of the %d non-edges give an irreducible graph when added' % (len(irreducible_additions), 36 - 14))
    assert irreducible_additions

    # --- Theorems 4, 5, 6 with the factor V^2 of the corrigendum
    pts = [(0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
    Dm = [[sum(a != b for a, b in zip(p, q)) for q in pts] for p in pts]
    V = abs(det_frac([[a - b for a, b in zip(p, pts[0])] for p in pts[1:]]))
    assert det_frac(Dm) == -48 and V == 2 and -48 == (-1) ** 3 * 3 * 4 * V ** 2
    seen_V = set()
    for trial in range(400):
        n = random.randint(2, 6)
        P = [tuple(random.randint(0, 1) for _ in range(n)) for _ in range(n + 1)]
        V = abs(det_frac([[a - b for a, b in zip(p, P[0])] for p in P[1:]]))
        mu = [F(random.randint(1, 5)) for _ in range(n)]
        Dm = [[sum(a != b for a, b in zip(p, q)) for q in P] for p in P]
        assert det_frac(Dm) == (-1) ** n * n * 2 ** (n - 1) * V ** 2
        Dw = [[sum(m for a, b, m in zip(p, q, mu) if a != b) for q in P] for p in P]
        prod_mu = F(1)
        for m in mu:
            prod_mu *= m
        assert det_frac(Dw) == (-1) ** n * 2 ** (n - 1) * sum(mu) * prod_mu * V ** 2
        seen_V.add(int(V))
    print('Theorems 4-6: det(mu(S_i delta S_j)) = (-1)^n 2^(n-1) (sum mu)(prod mu) V^2 on 400 random',
          '(n+1)-subsets of Q^n, n <= 6; values of V met:', sorted(seen_V))
    print('   counterexample to the printed statement: {000,110,101,011}: V = 2, det = -48, not -12')
    # trees: the cube embedding has V = 1, so this is the Graham-Pollak determinant
    for trial in range(30):
        n = random.randint(2, 8)
        edges = [(random.randrange(i), i) for i in range(1, n)]
        D = graph_dist(n, edges)
        assert det_frac(D) == (-1) ** (n - 1) * (n - 1) * 2 ** (n - 2)
    # Cayley-Menger / circumradius form: det D = -2 R^2 det CM for n+1 points on a sphere
    for trial in range(60):
        n = random.randint(2, 5)
        P = [tuple(random.randint(0, 1) for _ in range(n)) for _ in range(n + 1)]
        Dm = [[sum(a != b for a, b in zip(p, q)) for q in P] for p in P]
        CM = [[0] + [1] * (n + 1)] + [[1] + row for row in Dm]
        assert det_frac(Dm) == -2 * F(n, 4) * det_frac(CM)
    print('   the same numbers from the circumradius identity det D = -2 R^2 det(Cayley-Menger), R^2 = n/4')

    # --- negative type, hypermetric, n_+
    neg4 = 0
    for n in range(2, 5):
        for edges, D in connected_graphs(n, sorted_degrees=False):
            assert negative_type(D)
            neg4 += 1
    bad5 = set()
    for edges, D in connected_graphs(5):
        if not negative_type(D):
            deg = tuple(sorted(sum(1 for e in edges if v in e) for v in range(5)))
            bad5.add((len(edges), deg))
    print('every connected graph on <= 4 vertices is of negative type (%d labelled graphs);' % neg4)
    print('   5-vertex graphs not of negative type (edges, degree sequence):', sorted(bad5))
    n, e = complete_multipartite([2, 3])
    D = graph_dist(n, e)
    assert inertia(D)[0] == 2 and not negative_type(D)
    n, e = complete_multipartite([1, 1, 3])                 # K_5 - K_3
    D = graph_dist(n, e)
    assert negative_type(D) and inertia(D)[0] == 1
    viol = hypermetric_violation(D, 1)
    assert viol is not None
    print('   K_{2,3}: n_+ = 2;  K_5 - K_3: negative type, pentagonal inequality fails at x =', viol)
    n, e = complete_multipartite([1, 1, 5])
    D = graph_dist(n, e)
    assert inertia(D)[0] == 1 and not negative_type(D)
    n4, e4 = complete_multipartite([1, 1, 4])
    assert negative_type(graph_dist(n4, e4))
    # Landau: n_+ of the distance matrix of X x X is 1 iff X is of negative type
    def square(D):
        n = len(D)
        return [[D[a][c] + D[b][d] for c in range(n) for d in range(n)] for a in range(n) for b in range(n)]
    p2 = inertia(square(D))[0]
    assert p2 >= 2
    for parts in ([1, 1, 3], [2, 2], [1, 2, 2]):
        nn, ee = complete_multipartite(parts)
        DD = graph_dist(nn, ee)
        assert negative_type(DD) and inertia(square(DD))[0] == 1
    nn, ee = complete_multipartite([2, 3])
    assert inertia(square(graph_dist(nn, ee)))[0] >= 2
    print('   K_{1,1,5} (7 vertices): n_+ = 1 but not of negative type (K_{1,1,4} still is);',
          'n_+ of its square is', p2)
    print('   Landau: negative type <=> n_+(D of X x X) = 1, checked on K_{1,1,3}, K_{2,2}, K_{1,2,2}, K_{2,3}, K_{1,1,5}')


# ---------------------------------------------------------------------------
# 1985_07  Graham-Hell, history of the minimum spanning tree problem
# ---------------------------------------------------------------------------

def mst_kruskal(n, w):
    """Algorithm 1: repeatedly join the two nearest fragments (shortest edge not closing a cycle)"""
    parent = list(range(n))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    T = set()
    for e in sorted(w, key=w.get):
        a, b = find(e[0]), find(e[1])
        if a != b:
            parent[a] = b
            T.add(e)
    return T


def mst_prim(n, w, start=0):
    """Algorithm 2: grow one fragment by its nearest neighbour (Jarnik 1930, Prim 1957, Dijkstra 1959)"""
    inside = {start}
    T = set()
    while len(inside) < n:
        e = min((e for e in w if (e[0] in inside) != (e[1] in inside)), key=w.get)
        T.add(e)
        inside |= set(e)
    return T


def mst_boruvka(n, w):
    """Algorithm 3: every fragment simultaneously takes its shortest outgoing edge (Boruvka 1926)"""
    comp = list(range(n))
    T = set()
    phases = 0
    searches = 0
    while len(set(comp)) > 1:
        phases += 1
        chosen = set()
        for c in set(comp):
            searches += 1
            e = min((e for e in w if (comp[e[0]] == c) != (comp[e[1]] == c)), key=w.get)
            chosen.add(e)
        for e in chosen:
            a, b = comp[e[0]], comp[e[1]]
            if a != b:
                T.add(e)
                comp = [a if x == b else x for x in comp]
    return T, phases, searches


def connected_edges(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    seen = {0}
    q = [0]
    for x in q:
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                q.append(y)
    return len(seen) == n


def mst_reverse_delete(n, w):
    """Algorithm 4: delete the longest edge whose removal does not disconnect (Kruskal's A', Kotzig)"""
    E = set(w)
    for e in sorted(w, key=w.get, reverse=True):
        if connected_edges(n, E - {e}):
            E.remove(e)
    return E


def mst_cycle_elimination(n, w, order):
    """Algorithm 5: take the edges in any order; when a cycle closes, drop its longest edge
    (Dijkstra 1960, Kalaba 1960, Rosenstiehl 1967)"""
    T = set()
    for e in order:
        # path in T between the ends of e
        adj = {}
        for a, b in T:
            adj.setdefault(a, []).append((b, (a, b)))
            adj.setdefault(b, []).append((a, (a, b)))
        prev = {e[0]: None}
        q = [e[0]]
        for x in q:
            for y, f in adj.get(x, []):
                if y not in prev:
                    prev[y] = (x, f)
                    q.append(y)
        T.add(e)
        if e[1] in prev:
            cyc = [e]
            x = e[1]
            while prev[x] is not None:
                x, f = prev[x]
                cyc.append(f)
            T.remove(max(cyc, key=w.get))
    return T


def check_85_07():
    section('1985_07  minimum spanning trees: the five algorithms of the history agree')
    worst_phase = 0
    for trial in range(120):
        n = random.randint(3, 14)
        edges = [(random.randrange(i), i) for i in range(1, n)]
        edges += [(a, b) for a in range(n) for b in range(a + 1, n) if random.random() < 0.35]
        edges = sorted(set(tuple(sorted(e)) for e in edges))
        ws = random.sample(range(1, 10 * len(edges) + 1), len(edges))        # distinct weights
        w = dict(zip(edges, ws))
        T1 = mst_kruskal(n, w)
        T2 = mst_prim(n, w, random.randrange(n))
        T3, phases, searches = mst_boruvka(n, w)
        T4 = mst_reverse_delete(n, w)
        order = edges[:]
        random.shuffle(order)
        T5 = mst_cycle_elimination(n, w, order)
        assert T1 == T2 == T3 == T4 == T5 and len(T1) == n - 1
        assert phases <= ceil(log(n, 2) + 1e-9) and searches < 2 * n
        worst_phase = max(worst_phase, phases)
    print('120 random connected graphs with distinct weights (3..14 vertices): the nearest-fragments,')
    print('   nearest-neighbour, all-fragments, reverse-delete and cycle-elimination procedures give one tree;')
    print('   Boruvka/Choquet/Sollin: at most ceil(log2 v) rounds (max seen %d), fewer than 2v fragment searches'
          % worst_phase)

    # Boruvka's own (1926) description of the first forest, as summarised by Graham and Hell: follow
    # shortest incident edges from a vertex while they get shorter, then restart from an unused vertex.
    # The resulting edge set is "ab is chosen iff it is the shortest edge at a or at b".
    for trial in range(60):
        n = random.randint(3, 12)
        edges = list(combinations(range(n), 2))
        w = dict(zip(edges, random.sample(range(1, 10 * len(edges) + 1), len(edges))))
        wt = lambda a, b: w[(min(a, b), max(a, b))]
        nearest = {a: min((x for x in range(n) if x != a), key=lambda x: wt(a, x)) for a in range(n)}
        target = set((min(a, b), max(a, b)) for a, b in nearest.items())
        used, chosen = set(), set()
        order = list(range(n))
        random.shuffle(order)
        for start in order:
            if start in used:
                continue
            cur, prev = start, None
            while True:
                used.add(cur)
                x = nearest[cur]
                if prev is not None and wt(cur, x) >= prev:      # the shortest edge at cur is the one we came by
                    break
                chosen.add((min(cur, x), max(cur, x)))
                prev = wt(cur, x)
                if x in used:                                   # ran into an earlier path (or closed a 2-step)
                    break
                cur = x
        assert chosen == target
        # the forest has no cycle and every fragment has at least two vertices
        comp = list(range(n))
        def find(a):
            while comp[a] != a:
                a = comp[a]
            return a
        for a, b in chosen:
            ra, rb = find(a), find(b)
            assert ra != rb
            comp[ra] = rb
        assert len(set(find(a) for a in range(n))) <= n // 2
    print("   Boruvka's 1926 path-following description gives exactly 'join every vertex to its nearest neighbour'",
          "(60 random complete graphs);")
    print('   that forest is acyclic and has at most v/2 fragments')

    # Prim's remark: the minimum tree minimises every increasing symmetric function of the lengths;
    # equivalently its sorted length vector is dominated coordinatewise by that of every spanning tree
    n = 6
    edges = list(combinations(range(n), 2))
    for trial in range(3):
        w = dict(zip(edges, random.sample(range(1, 100), len(edges))))
        best = sorted(w[e] for e in mst_kruskal(n, w))
        count = 0
        for code in product(range(n), repeat=n - 2):                 # Pruefer codes
            deg = [1] * n
            for c in code:
                deg[c] += 1
            tree = []
            code_l = list(code)
            for c in code_l:
                leaf = min(v for v in range(n) if deg[v] == 1)
                tree.append((min(leaf, c), max(leaf, c)))
                deg[leaf] -= 1
                deg[c] -= 1
            last = [v for v in range(n) if deg[v] == 1]
            tree.append((last[0], last[1]))
            vec = sorted(w[e] for e in tree)
            assert all(a <= b for a, b in zip(best, vec))
            count += 1
        assert count == n ** (n - 2)
    print('   on K_6 the sorted lengths of the minimum tree are <= those of each of the 1296 spanning trees',
          '(3 random weightings)')
    # without distinct weights the simultaneous step can close a cycle: the triangle with equal sides
    w = {(0, 1): 1, (1, 2): 1, (0, 2): 1}
    choice = {0: (0, 1), 1: (1, 2), 2: (0, 2)}                        # each vertex picks a shortest edge
    assert len(set(choice.values())) == 3
    print('   equal lengths: in an equilateral triangle each vertex can pick a different shortest edge -',
          'the simultaneous step needs distinct lengths (or a tie-breaking order)')


# ---------------------------------------------------------------------------
# 1985_08  Frankl-Graham, intersection theorems for vector spaces
# ---------------------------------------------------------------------------

def gauss(n, k, q):
    if k < 0 or k > n:
        return 0
    num = den = 1
    for i in range(k):
        num *= q ** (n - i) - 1
        den *= q ** (i + 1) - 1
    return num // den


def subspaces_as_masks(n):
    """all subspaces of F_2^n, as {dimension: [bitmask over the 2^n vectors]}"""
    out = {}
    for k, basis in all_subspaces(n):
        vecs = [0]
        for b in basis:
            vecs += [v ^ b for v in vecs]
        m = 0
        for v in vecs:
            m |= 1 << v
        out.setdefault(k, []).append(m)
    return out


def dim_of_mask(m):
    return popcount(m).bit_length() - 1


def prime_factors(x):
    f = set()
    d = 2
    while d * d <= x:
        while x % d == 0:
            f.add(d)
            x //= d
        d += 1
    if x > 1:
        f.add(x)
    return f


def vp(x, p):
    if x == 0:
        return 10 ** 9
    x = abs(x)
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def check_85_08():
    section('1985_08  vector-space intersection theorems: containment matrices, Bang, small cases')
    q = 2

    # --- Proposition 1.3 in F_2^4 with k = 3
    S4 = subspaces_as_masks(4)
    assert [len(S4[k]) for k in range(5)] == [gauss(4, k, 2) for k in range(5)]
    Fam = S4[3]
    k = 3
    def M(i, fam, S):
        return [[1 if u & f == u else 0 for f in fam] for u in S[i]]
    def Mij(i, j, S):
        return [[1 if u & v == u else 0 for v in S[j]] for u in S[i]]
    def mul(A, B):
        return [[sum(a * b for a, b in zip(row, col)) for col in zip(*B)] for row in A]
    for i in range(0, 4):
        for j in range(i, 4):
            lhs = mul(Mij(i, j, S4), M(j, Fam, S4))
            c = gauss(k - i, j - i, 2)
            assert lhs == [[c * x for x in row] for row in M(i, Fam, S4)]
            Mj = M(j, Fam, S4)
            N = mul([list(r) for r in zip(*Mj)], Mj)
            for r, fr in enumerate(Fam):
                for t, ft in enumerate(Fam):
                    assert N[r][t] == gauss(dim_of_mask(fr & ft), j, 2)
    print('Proposition 1.3 (F_2^4, k = 3): M(i,j) M(j,F) = [k-i, j-i] M(i,F) and',
          'M(j,F)^T M(j,F) = ([dim(F_r meet F_t), j])')

    # --- the polynomial p(x) = prod (q^(x-mu_i) - 1) in the basis [x, i]
    for mus in ((1, 2), (0, 2, 3), (1,), (0, 1, 2, 4)):
        s = len(mus)
        def p(x):
            v = F(1)
            for mu in mus:
                v *= F(q) ** (x - mu) - 1
            return v
        # solve triangular system at x = 0..s
        alpha = []
        for i in range(s + 1):
            val = p(i) - sum(alpha[j] * gauss(i, j, q) for j in range(i))
            alpha.append(val / gauss(i, i, q))
        for x in range(0, 12):
            assert p(x) == sum(alpha[j] * gauss(x, j, q) for j in range(s + 1))
    print('   prod_i (q^(x-mu_i) - 1) = sum_{i<=s} alpha_i [x, i] with rational alpha_i (checked for x <= 11)')

    # --- Theorem 1.1 in F_2^5: all planes (k = 3), intersections of dimension 1 or 2, b = 3, s = 2
    S5 = subspaces_as_masks(5)
    planes, lines = S5[3], S5[2]
    assert all(dim_of_mask(a & b) in (1, 2) for a in planes[:40] for b in planes if a != b)
    Minc = [[1 if u & f == u else 0 for f in planes] for u in lines]
    assert len(planes) == len(lines) == 155 == gauss(5, 2, 2)
    assert rank_mod_p(Minc) == 155
    print('Theorem 1.1, extremal case (Remark 3.2): the 155 x 155 containment matrix of 2-subspaces in the',
          '3-subspaces of F_2^5 is nonsingular; |F| = [5,2] = 155')
    # a non-trivial family: 3-subspaces of F_2^5 pairwise meeting in a line (dimension 1 = mu, b = 2, k odd)
    # Theorem 1.1 with s = 1: at most [5,1] = 31, and M(1,F) has full column rank
    random.shuffle(planes)
    fam = []
    for f in planes:
        if all(dim_of_mask(f & g) == 2 for g in fam):
            fam.append(f)
    # here dim = 2 = mu (mod 2), k = 3: allowed; bound [5,1] = 31
    pts = S5[1]
    Mp = [[1 if u & f == u else 0 for f in fam] for u in pts]
    assert len(fam) <= 31 and rank_mod_p(Mp) == len(fam)
    # Theorem 1.2 for subfamilies: the shadow on 2-subspaces is at least |F| [5,2]/[5,3] = |F|
    for trial in range(30):
        sub = random.sample(planes, random.randint(1, 155))
        shadow = sum(1 for u in lines if any(u & f == u for f in sub))
        assert shadow >= len(sub)
    print('   a greedy family of planes pairwise meeting in lines (b = 2, mu = 0, k = 3): size %d <= [5,1] = 31,'
          % len(fam), 'M(1,F) of full column rank;')
    print('   Theorem 1.2: every family of planes of F_2^5 contains at least as many lines (30 random families)')

    # --- Bang (Zsigmondy): primitive prime divisors of q^b - 1
    exceptions = []
    for qq in range(2, 41):
        for b in range(2, 13):
            prim = [p for p in prime_factors(qq ** b - 1)
                    if all((qq ** l - 1) % p for l in range(1, b))]
            if not prim:
                exceptions.append((qq, b))
    expected = [(2, 6)] + [(qq, 2) for qq in (3, 7, 15, 31)]
    assert sorted(exceptions) == sorted(expected), exceptions
    print('Bang: q^b - 1 (2 <= q <= 40, 2 <= b <= 12) lacks a primitive prime divisor only for (q,b) =',
          sorted(exceptions), '- the exception is on (q,b), the paper prints "(q,k)"')
    # Mersenne case b = 2, s = 1
    for qq in (3, 7, 31, 127):
        pw = (qq + 1).bit_length() - 1
        assert 1 << pw == qq + 1
        for m in range(1, 9):
            v = vp(qq ** m - 1, 2)
            assert (v == 1) if m % 2 else (v >= pw + 1)
    # q = 2, b = 6: which prime powers separate the diagonal from the off-diagonal entries?
    def separable(kres, mus, modulus):
        """modulus divides every off-diagonal entry and not the diagonal one, for all dims"""
        p = min(prime_factors(modulus))
        need = vp(modulus, p)
        for kk in range(kres + 6, kres + 30, 6):
            diag = 1
            for mu in mus:
                diag *= 2 ** (kk - mu) - 1 if kk >= mu else 0
            if vp(diag, p) >= need:
                return False
            for d in range(0, kk):
                if d % 6 not in mus:
                    continue
                off = 1
                for mu in mus:
                    e = abs(d - mu)
                    off *= (2 ** e - 1)
                if vp(off, p) < need:
                    return False
        return True
    summary = {}
    failing = []
    for s in range(1, 6):
        bad = 0
        tot = 0
        for kres in range(6):
            others = [r for r in range(6) if r != kres]
            for mus in combinations(others, s):
                tot += 1
                ok = any(separable(kres, mus, m) for m in (9, 27, 81, 7, 49))
                bad += (not ok)
                if not ok:
                    failing.append((kres, tuple(sorted((m - kres) % 6 for m in mus))))
        summary[s] = (tot, bad)
    print('   q = 2, b = 6: (cases, cases not separated by a power of 3 or 7) for s = 1..5:', summary)
    print('      the unseparated cases all have s = 3 and mu - k = {2,3,4} (mod 6):', failing)
    assert summary[1][1] == 0 and summary[5][1] == 0 and summary[2][1] == 0 and summary[4][1] == 0
    assert summary[3][1] == 6 and all(f[1] == (2, 3, 4) for f in failing)

    # --- the Ramsey graphs of Section 4: k = b^2 - 1, n = b^3
    rows = []
    for b in (2, 3, 4, 5):
        n, kk = b ** 3, b * b - 1
        Nv = gauss(n, kk, 2)
        Kc = gauss(n, b - 1, 2)
        rows.append((b, round(log(Nv, 2), 1), round(log(Kc, 2), 1),
                     round(log(Nv) / log(Kc) ** 1.25, 3)))
    print('Ramsey graphs on the k-subspaces (k = b^2-1) of F_2^(b^3): (b, log2 #vertices, log2 clique bound,',
          'ln N / (ln K)^(5/4)):', rows)
    # independent sets: residues 0..b-2 mod b (k = -1 mod b is excluded); cliques: actual values b-1, 2b-1, ...
    for b in range(2, 8):
        kk = b * b - 1
        clique_dims = [d for d in range(kk) if d % b == b - 1]
        assert len(clique_dims) == b - 1 and kk % b == b - 1
    # Conjecture 5.2 context: dim != l, modulus k - l leaves k-l-1 residues
    for kk in range(3, 12):
        for l in range(0, kk):
            if kk >= 2 * l + 1:
                res = set(d % (kk - l) for d in range(kk) if d != l)
                assert kk % (kk - l) not in res and len(res) == kk - l - 1
    print('   forbidding dim = l (k >= 2l+1): the other dimensions avoid the residue of k mod (k-l),',
          'so Theorem 1.1 gives [n, k-l-1]')

    # the bound stated for k <= 2l+1 is printed with "2k+1-l"; the set analogue (Frankl-Furedi) and
    # Theorem 1.2 with s = k-l-1 give 2k-l-1.  For l = 1 a spread of V into (2k-2)-spaces shows which
    # one can be "best possible up to 1+o(1)": k-spaces inside one member meet in dimension >= 2 > l,
    # k-spaces in different members meet in 0 != l, and the count equals the 2k-l-1 bound exactly.
    from fractions import Fraction as Frac
    for q in (2, 3, 4):
        for kk in (2, 3, 4):
            l, m = 1, 2 * kk - 2
            for n in (m, 2 * m, 3 * m):
                spread = (q ** n - 1) // (q ** m - 1)
                family = spread * gauss(m, kk, q)
                good = Frac(gauss(n, l, q) * gauss(m, kk, q), gauss(m, l, q))
                printed = Frac(gauss(n, l, q) * gauss(2 * kk + 1 - l, kk, q), gauss(2 * kk + 1 - l, l, q))
                assert family == good and printed > good
                # other half of the range check: inside one member two k-spaces meet in dim >= 2k - m = 2
                assert 2 * kk - m == l + 1
    # the best exponent obtainable from Section 4 by varying n: ln N ~ b^2 (n - b^2), ln K ~ b (n - b)
    b = 40
    best = max(log((b * b - 1) * (n - b * b + 1)) / log((b - 1) * (n - b + 1))
               for n in range(b * b + 1, 6 * b * b))
    assert 1.2 < best < 4.0 / 3 + 0.02
    print('   k <= 2l+1: with l = 1 a spread into (2k-2)-spaces attains [n,l][2k-l-1,k]/[2k-l-1,l] exactly,')
    print('   so the printed "2k+1-l" must be 2k-l-1; exponent of ln N against ln K in Section 4 is at most ~4/3 (b = 40: %.3f)' % best)

# ---------------------------------------------------------------------------

if __name__ == '__main__':
    blocks = [(name, fn) for name, fn in sorted(globals().items())
              if name.startswith('check_85_') and callable(fn)]
    for name, fn in blocks:
        if ONLY and not any(a in name for a in ONLY):
            continue
        fn()
    print('\nall requested checks passed')
