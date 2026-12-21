#!/usr/bin/env python3
"""Reader computations for batch 24 (1991_03, 1992_01, 1992_02, 1992_03, 1992_04,
1992_05, 1992_06, 1992_07, 1992_08).

Run:  python3 batch-24-checks.py            (well under a minute)
      python3 batch-24-checks.py 92_05      (only the checks whose name contains the argument)

Plain Python 3, standard library only.  Every block prints what it checked;
an AssertionError means a statement recorded in the notes is wrong.
The notes cite the blocks as `check_91_03`, `check_92_01` (also covers 1992_04),
`check_92_02`, `check_92_03`, `check_92_05`, `check_92_06`, `check_92_07`, `check_92_08`.
"""
import sys
import random
import cmath
from fractions import Fraction as F
from math import comb, factorial, log, sqrt, pi, sin, gcd, floor
from itertools import combinations, product, permutations

ONLY = sys.argv[1:]
random.seed(1992)


def section(name):
    print('\n' + '=' * 78)
    print(name)
    print('=' * 78)


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def rank_gf2(rows):
    """rank over GF(2) of a list of int bitmasks"""
    rows = [r for r in rows if r]
    rank = 0
    pivots = {}
    for r in rows:
        while r:
            h = r.bit_length() - 1
            if h in pivots:
                r ^= pivots[h]
            else:
                pivots[h] = r
                rank += 1
                break
    return rank


def span_gf2(rows):
    """reduced basis dict (pivot -> row) of the GF(2) span"""
    piv = {}
    for r in rows:
        while r:
            h = r.bit_length() - 1
            if h in piv:
                r ^= piv[h]
            else:
                piv[h] = r
                break
    return piv


def in_span(piv, r):
    while r:
        h = r.bit_length() - 1
        if h not in piv:
            return False
        r ^= piv[h]
    return True


def rank_q(M):
    """rank over Q of a list of lists of ints/Fractions"""
    M = [[F(x) for x in row] for row in M]
    rank, cols = 0, len(M[0]) if M else 0
    r0 = 0
    for c in range(cols):
        piv = None
        for i in range(r0, len(M)):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r0], M[piv] = M[piv], M[r0]
        for i in range(len(M)):
            if i != r0 and M[i][c] != 0:
                f = M[i][c] / M[r0][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r0])]
        r0 += 1
        rank += 1
    return rank


# ---------------------------------------------------------------------------
# 1991_03  Chung-Graham, Quasi-random tournaments
# ---------------------------------------------------------------------------

def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]


def trace_power(S, k):
    P = S
    for _ in range(k - 1):
        P = matmul(P, S)
    return sum(P[i][i] for i in range(len(S)))


def check_91_03():
    section('check_91_03  Chung-Graham, Quasi-random tournaments')
    # (a) Paley tournament p = 3 mod 4: s(x,y) = (p-3)/2 for z != x,y   (p.195-196)
    for p in (7, 11, 19, 23, 31, 43):
        chi = lambda u, v: legendre(u - v, p)
        for x in range(p):
            for y in range(x + 1, p):
                s = sum(1 for z in range(p) if z not in (x, y) and chi(x, z) == chi(y, z))
                assert s == (p - 3) // 2
    print('(a) Paley tournaments p = 7,11,19,23,31,43: s(x,y) = (p-3)/2 for every pair (z != x,y).')

    # (b) the 2k-cycle question (p.194): count of (v_0..v_{2k-1}) with prod chi = +1.
    # With S the skew +-1 matrix (zero diagonal), sum over all sequences of prod S = tr S^{2k};
    # sequences with a repeated consecutive node contribute 0, so
    #   #even - #odd = tr S^{2k},  #even + #odd = n (n-1)^{2k-1} ... (sequences with consecutive nodes distinct, cyclically)
    # and the property "#even = (1+o(1)) n^{2k}/2" is  tr S^{2k} = o(n^{2k}).
    # eigenvalues of S are i*mu, so tr S^{2k} = (-1)^k sum mu^{2k}; sum mu^2 = n(n-1).
    def tournament_matrix(n, arc):
        return [[0 if i == j else (1 if arc(i, j) else -1) for j in range(n)] for i in range(n)]

    def closed_walk_count_check(S, k):
        n = len(S)
        # brute force for tiny n
        tot = 0
        for seq in product(range(n), repeat=2 * k):
            pr = 1
            for i in range(2 * k):
                pr *= S[seq[i]][seq[(i + 1) % (2 * k)]]
            tot += pr
        return tot

    S = tournament_matrix(5, lambda i, j: (j - i) % 5 in (1, 2))
    for k in (2, 3):
        assert closed_walk_count_check(S, k) == trace_power(S, 2 * k)
    print('(b) sum over closed 2k-sequences of prod chi = tr S^(2k) (brute force, n = 5, k = 2, 3).')

    # T*: three random blocks X->Y->Z->X ; Paley; transitive.
    def tstar(n):
        m = n // 3
        rnd = {}
        def arc(i, j):
            bi, bj = i // m, j // m
            if bi == bj:
                key = (min(i, j), max(i, j))
                if key not in rnd:
                    rnd[key] = random.random() < 0.5
                return rnd[key] == (i < j)
            return (bj - bi) % 3 == 1
        return tournament_matrix(3 * m, arc)
    rows = []
    for name, S in (('T*  n=60', tstar(60)),
                    ('Paley p=59', tournament_matrix(59, lambda i, j: legendre(j - i, 59) == 1)),
                    ('transitive n=60', tournament_matrix(60, lambda i, j: i < j))):
        n = len(S)
        vals = []
        for k in (2, 3, 4):
            vals.append(trace_power(S, 2 * k) / n ** (2 * k))
        rows.append((name, vals))
        print('    %-16s tr S^4/n^4 = %+.4f   tr S^6/n^6 = %+.4f   tr S^8/n^8 = %+.4f' % ((name,) + tuple(vals)))
    # T* kernel eigenvalues +-i/sqrt3: tr S^{2k}/n^{2k} -> 2 (-1/3)^k
    tv = rows[0][1]
    assert abs(tv[0] - 2 / 9) < 0.03 and abs(tv[1] + 2 / 27) < 0.015 and abs(tv[2] - 2 / 81) < 0.006
    assert all(abs(v) < 0.02 for v in rows[1][1])
    print('    T*: tr S^(2k)/n^(2k) -> 2(-1/3)^k (sign alternates with k: the 6-cycle count is TOO SMALL).')
    print('    Paley: all o(1).  Transitive: the 2k-cycle counts are wrong for every k as well.')
    print('    => for every k >= 2: (#even 2k-cycles = (1+o(1)) n^(2k)/2) <=> max|mu| = o(n) <=> P_2 (E4C);')
    print('       since sum mu^(2k) <= (max mu)^(2k-2) n^2 and (max mu)^4 <= sum mu^4.  [reader sketch]')

    # (c) batch 23's identity n^4 dev T = tr(I+S)^4 = (1/3)n(n-1)(n-2)(n-3)+2n(n-1)(n-2)-5n(n-1)+n-32(Nso+Nsi),
    #     re-derived independently: count 4-subsets by type and compare with the trace; then max over n <= 6.
    def nsosi(S):
        n = len(S)
        c = 0
        for Q in combinations(range(n), 4):
            srt = sorted(sum(1 for j in Q if j != i and S[i][j] == 1) for i in Q)
            if srt in ([0, 2, 2, 2], [1, 1, 1, 3]):     # 3-cycle + sink / 3-cycle + source
                c += 1
        return c
    def devn4(S):
        n = len(S)
        M = [[(1 if i == j else S[i][j]) for j in range(n)] for i in range(n)]
        return trace_power(M, 4)
    for n in range(2, 7):
        pairs = list(combinations(range(n), 2))
        best = None
        for mask in range(1 << len(pairs)):
            S = [[0] * n for _ in range(n)]
            for b, (i, j) in enumerate(pairs):
                v = 1 if mask >> b & 1 else -1
                S[i][j], S[j][i] = v, -v
            lhs = devn4(S)
            rhs = F(n * (n - 1) * (n - 2) * (n - 3), 3) + 2 * n * (n - 1) * (n - 2) - 5 * n * (n - 1) + n - 32 * nsosi(S)
            assert lhs == rhs, (n, lhs, rhs)
            best = lhs if best is None else max(best, lhs)
        assert F(best, n ** 4) == F(1, 3) - F(22, 3 * n * n) + F(8, n ** 3)
    print('(c) batch 23\'s identity for n^4 dev T = tr(I+S)^4 holds for ALL tournaments on n <= 6 nodes, and')
    print('    max dev T = 1/3 - 22/(3n^2) + 8/n^3 for n = 2..6; so rho = 1/3 (not attained).  1991_03 itself')
    print('    defines no deviation and states nothing about rho; its P_2 (even 4-cycles) is the same tr S^4.')


# ---------------------------------------------------------------------------
# 1992_01 / 1992_04  Diaconis-Graham, affine walk; binomial coefficient codes
# ---------------------------------------------------------------------------

def binom_code(d):
    """rows W_i(j) = C(j,i) mod 2, 0<=i<d, 0<=j<2^r, 2^{r-1} < d <= 2^r; returns (r, rows as bitmasks)"""
    r = 0
    while (1 << r) < d:
        r += 1
    L = 1 << r
    rows = []
    for i in range(d):
        m = 0
        for j in range(L):
            if (j & i) == i:          # Lucas: C(j,i) odd iff binary digits of i are covered by j
                m |= 1 << j
        rows.append(m)
    return r, L, rows


def weight_enum(rows, L):
    """weight distribution of the GF(2) span of rows (list indexed by weight)"""
    piv = span_gf2(rows)
    basis = list(piv.values())
    N = [0] * (L + 1)
    k = len(basis)
    # Gray-code enumeration
    w = 0
    N[0] += 1
    for g in range(1, 1 << k):
        bit = (g & -g).bit_length() - 1
        w ^= basis[bit]
        N[bin(w).count('1')] += 1
    return N, basis


def poly_mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i + j] += x * y
    return c


def poly_strip(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def check_92_01():
    section('check_92_01  Diaconis-Graham, affine walk on the hypercube; binomial coefficient codes (1992_04)')
    # (a) order of A (ones on diagonal and subdiagonal) is 2^r for 2^{r-1} < d <= 2^r (Lemma 2.1)
    def mat_mult_gf2(A, B):
        d = len(A)
        return [[sum(A[i][k] & B[k][j] for k in range(d)) & 1 for j in range(d)] for i in range(d)]
    for d in range(2, 18):
        A = [[1 if (i == j or i == j + 1) else 0 for j in range(d)] for i in range(d)]
        I = [[int(i == j) for j in range(d)] for i in range(d)]
        P, k = A, 1
        while P != I:
            P, k = mat_mult_gf2(P, A), k + 1
        r = (d - 1).bit_length()
        assert k == 1 << r, (d, k)
    print('(a) order of A_d is 2^r for 2^(r-1) < d <= 2^r, d = 2..17 (Lemma 2.1).')

    # (b) weight enumerators D_d for d <= 32 and Theorem A.2 / Theorem 1 of 1992_04
    D = {}
    N2 = {}
    DMAX = 18
    for d in range(1, DMAX + 1):
        r, L, rows = binom_code(d)
        Nw, basis = weight_enum(rows, L)
        assert len(basis) == d                       # rows independent
        D[d] = poly_strip(Nw)
        N2[d] = Nw[2] if len(Nw) > 2 else 0
    assert D[1] == [1, 1]
    for m in range(1, DMAX // 2 + 1):
        assert D[2 * m] == poly_strip(poly_mul(D[m], D[m])), m              # (2)
    for m in range(1, (DMAX - 1) // 2 + 1):
        if m & (m - 1) == 0:
            continue
        lhs = [a - b for a, b in zip(D[2 * m + 1] + [0] * 99, D[2 * m] + [0] * 99)]
        dm = [a - b for a, b in zip(D[m + 1] + [0] * 99, D[m] + [0] * 99)]
        dm = poly_strip(dm)
        # (D_{m+1}(t) - D_m(t))^2 means the polynomial in t^2? check both readings
        sq_poly = poly_strip(poly_mul(dm, dm))
        assert poly_strip(lhs) == sq_poly, m                                 # (3), m != 2^s
    for s in range(0, 5):
        # (4): D_{2^s+1}(t) = (1+t^2)^{2^s} + (2t)^{2^s}
        P = [1]
        for _ in range(1 << s):
            P = poly_mul(P, [1, 0, 1])
        P = P + [0] * 40
        P[1 << s] += 2 ** (1 << s)
        assert D[(1 << s) + 1] == poly_strip(P), s
    assert D[3] == [1, 0, 6, 0, 1]
    print('(b) Theorem A.2 (= 1992_04 Theorem 1) recurrences (1)-(4) hold for all d <= 18; D_3 = 1+6t^2+t^4.')
    print('    reading of (3): D_{2m+1}(t) - D_{2m}(t) = (D_{m+1}(t) - D_m(t))^2 as a product of polynomials in t.')

    # (c) N_2 = C(2^s,2) 2^{r-s} for 2^{r-1} < d < 2^r with s leading ones (Theorem A.5 / 1992_04 Thm 2)
    for d in range(3, DMAX + 1):
        if d & (d - 1) == 0:
            continue
        r = (d - 1).bit_length()
        s = 0
        while s < r and (d >> (r - 1 - s)) & 1:
            s += 1
        assert N2[d] == comb(1 << s, 2) * (1 << (r - s)), (d, N2[d])
    print('(c) number of weight-2 words N_2 = C(2^s,2) 2^(r-s) for every non-power-of-2 d <= 18.')

    # (d) Reader: the code is a "decreasing monomial" code: C_d = span of the monomials x^S
    #     (S as a binary number < d) evaluated on F_2^r; all words even for d < 2^r;
    #     dual: C_d^perp = C_{2^r - d} (from the 1981_02 orthogonality of g_a, g_b).
    for d in range(2, 33):
        r, L, rows = binom_code(d)
        if d < L:
            assert all(bin(w).count('1') % 2 == 0 for w in rows)
        # dual: all pairs W_a (a<d), W_b (b < L-d) orthogonal, and dims add to L
        dd = L - d
        _, _, rows2 = binom_code(dd) if dd >= 1 else (0, 0, [])
        if dd >= 1:
            r2 = (dd - 1).bit_length()
            # rows2 have length 2^{r2} <= L; extend periodically (C(j,b) mod 2 has period 2^{r2})
            ext = []
            for w in rows2:
                m = 0
                for j in range(L):
                    if (w >> (j % (1 << r2))) & 1:
                        m |= 1 << j
                ext.append(m)
            for a in rows:
                for b in ext:
                    assert bin(a & b).count('1') % 2 == 0
        assert len(rows) + (L - d) == L
    print('(d) [reader] every word of C_d has even weight when d < 2^r (so N_1 = N_3 = 0: the "weight 3"')
    print('    question of 1992_04 is empty), and C_d^perp = C_(2^r - d)  (d <= 32).')
    # MacWilliams check: D_{L-d}(t) = 2^{-d} (1+t)^L D_d((1-t)/(1+t))
    for d in range(2, DMAX + 1):
        r = (d - 1).bit_length()
        L = 1 << r
        if L - d < 1 or (L - d) not in D:
            continue
        Nd = D[d] + [0] * (L + 1 - len(D[d]))
        # sum_w N_w (1-t)^w (1+t)^{L-w}
        tot = [0] * (L + 1)
        for w, c in enumerate(Nd):
            if c:
                P = [1]
                for _ in range(w):
                    P = poly_mul(P, [1, -1])
                for _ in range(L - w):
                    P = poly_mul(P, [1, 1])
                for i, x in enumerate(P):
                    tot[i] += c * x
        assert all(x % (1 << d) == 0 for x in tot)
        dual = poly_strip([x >> d if x >= 0 else -((-x) >> d) for x in tot])
        # D_{L-d} computed with the same length L (periodic extension) : weights double if L-d <= L/2
        r2 = (L - d - 1).bit_length() if L - d > 1 else 0
        rep = L >> r2
        Dd2 = D[L - d]
        # periodic extension by factor rep multiplies every weight by rep
        ext = [0] * (L + 1)
        for w, c in enumerate(Dd2):
            ext[w * rep] += c
        assert dual == poly_strip(ext), d
    print('    MacWilliams identity confirms D_(2^r-d) from D_d for all d <= 18 (weights scaled by repetition).')

    # (e) Lemma 2.5 upper bound vs exact variation distance, d = 5, theta = 0.1, n = m 2^r
    d, theta = 5, 0.1
    r, L, rows = binom_code(d)
    dim = 1 << d
    # state as int, bit i = coordinate i ; A x: y_0 = x_0, y_i = x_{i-1} + x_i
    def Amap(x):
        y = x & 1
        for i in range(1, d):
            y |= ((((x >> i) ^ (x >> (i - 1))) & 1) << i)
        return y
    Q = [0.0] * dim
    Q[0] = 1.0
    out = []
    for n in range(1, 8 * L + 1):
        Q2 = [0.0] * dim
        for x in range(dim):
            if Q[x]:
                y = Amap(x)
                Q2[y] += (1 - theta) * Q[x]
                Q2[y ^ 1] += theta * Q[x]
        Q = Q2
        if n % L == 0:
            m = n // L
            tv = 0.5 * sum(abs(q - 1 / dim) for q in Q)
            t = (1 - 2 * theta) ** (2 * m)
            Dt = sum(c * t ** w for w, c in enumerate(D[d]))
            bound = 0.5 * sqrt(Dt - 1)
            assert tv <= bound + 1e-12
            out.append((n, tv, bound))
    print('(e) d = 5, theta = 0.1: exact ||Q_n - U|| against the code bound (1/2) sqrt(D_d((1-2 theta)^(2m)) - 1):')
    for n, tv, b in out[:6]:
        print('    n = %3d   exact %.4f   bound %.4f' % (n, tv, b))

    # (f) Remark 5.2: "a <= log 3/log 2 = 0.6309" -- log3/log2 = 1.585, 0.6309 = log 2/log 3
    assert abs(log(2) / log(3) - 0.6309) < 1e-4 and abs(log(3) / log(2) - 1.585) < 1e-3
    print('(f) log 3/log 2 = %.4f; 0.6309 = log 2/log 3 = %.4f (Remark 5.2 prints the ratio inverted).'
          % (log(3) / log(2), log(2) / log(3)))
    # (g) alpha(d) range: (1+s/r) 2^r/d lies in (1, 2]; printed range 1/(4|log|) .. 1/(2|log|)
    lo, hi = 9, 0
    for d in range(3, 4096):
        if d & (d - 1) == 0:
            continue
        r = (d - 1).bit_length()
        s = 0
        while s < r and (d >> (r - 1 - s)) & 1:
            s += 1
        v = (1 + s / r) * (1 << r) / d
        lo, hi = min(lo, v), max(hi, v)
    print('(g) (1+s/r) 2^r/d over non-powers of 2 below 4096 ranges in [%.3f, %.3f]; so alpha(d)|log(1-2theta)|'
          % (lo, hi))
    print('    lies in [%.3f/4, %.3f/4] -- the printed range [1/4, 1/2] is right asymptotically.' % (lo, hi))
    assert 1 < lo and hi <= 4.0


# ---------------------------------------------------------------------------
# 1992_02  Erdos-Graham-Ruzsa-Taylor, distinct slopes / sonar sequences
# ---------------------------------------------------------------------------

def perfect_difference_set(q):
    """search a perfect difference set mod q^2+q+1 containing 0 and 1"""
    m = q * q + q + 1
    k = q + 1
    best = None

    def rec(S, diffs):
        nonlocal best
        if best:
            return
        if len(S) == k:
            best = list(S)
            return
        for x in range(S[-1] + 1, m):
            new = set()
            ok = True
            for y in S:
                for dd in ((x - y) % m, (y - x) % m):
                    if dd in diffs or dd in new:
                        ok = False
                        break
                    new.add(dd)
                if not ok:
                    break
            if ok:
                rec(S + [x], diffs | new)
    rec([0, 1], {1, m - 1})
    return best, m


def slope_key(p1, p2):
    dx, dy = p2[0] - p1[0], p2[1] - p1[1]
    if dx < 0 or (dx == 0 and dy < 0):
        dx, dy = -dx, -dy
    g = gcd(abs(dx), abs(dy))
    return (dx // g, dy // g)


def check_92_02():
    section('check_92_02  Erdos-Graham-Ruzsa-Taylor, arrays of dots with distinct slopes or lengths')
    # (a) Theorem 2 construction for small q
    for q in (2, 3, 4, 5, 7):
        A, m = perfect_difference_set(q)
        assert A is not None
        # pick n with m <= n, p largest prime < n; just take n = m + 5
        n = m + 5
        p = max(x for x in range(2, n) if all(x % y for y in range(2, int(x ** 0.5) + 1)))
        best = []
        for dshift in range(m):
            B = sorted(((a + dshift) % m) for a in A)
            B = [b for b in B if b < p / 2]
            if len(B) > len(best):
                best = B
        S = [(b, (b * b) % p) for b in best]
        keys = [slope_key(S[i], S[j]) for i in range(len(S)) for j in range(i + 1, len(S))]
        assert len(keys) == len(set(keys))
        assert len(best) >= p * (q + 1) / (2 * m) - 1e-9
    print('(a) Theorem 2: Singer set mod q^2+q+1 (q = 2,3,4,5,7) shifted into [0,p/2), points (b, b^2 mod p)')
    print('    have pairwise distinct slopes; size >= p(q+1)/(2m) as claimed.')

    # (b) exact maxima for distinct slopes in the n x n grid, small n
    def max_distinct_slopes(n):
        pts = [(x, y) for x in range(n) for y in range(n)]
        best = 0

        def rec(start, chosen, used):
            nonlocal best
            if len(chosen) > best:
                best = len(chosen)
            if len(chosen) + (len(pts) - start) <= best:
                return
            for i in range(start, len(pts)):
                p = pts[i]
                if not chosen and p[0] > 0:          # wlog (translate) the first point is in column 0
                    break
                ks = [slope_key(c, p) for c in chosen]
                if len(set(ks)) < len(ks) or any(k in used for k in ks):
                    continue
                rec(i + 1, chosen + [p], used | set(ks))
        rec(0, [], set())
        return best
    vals = {n: max_distinct_slopes(n) for n in range(2, 8)}
    print('(b) largest D for n x n grids with all slopes distinct:', vals)
    assert [vals[n] for n in range(2, 8)] == [3, 4, 5, 6, 7, 7]
    print('    (n = 8 gives 8 by the same search, about a minute; not run here.)')

    # (c) Open Problem: n x n array with n dots, all difference vectors distinct (+-), n <= 9
    def exists_n_dots(n):
        # search permutation-free: allow any placement, one dot per column wlog? no -- general search
        pts = [(x, y) for x in range(n) for y in range(n)]

        def vec(a, b):
            dx, dy = b[0] - a[0], b[1] - a[1]
            if dx < 0 or (dx == 0 and dy < 0):
                dx, dy = -dx, -dy
            return (dx, dy)

        def rec(start, chosen, used):
            if len(chosen) == n:
                return chosen
            for i in range(start, len(pts)):
                if len(chosen) == 0 and i >= n:      # wlog first dot in column 0
                    break
                p = pts[i]
                vs = [vec(c, p) for c in chosen]
                if len(set(vs)) < len(vs) or any(v in used for v in vs):
                    continue
                res = rec(i + 1, chosen + [p], used | set(vs))
                if res:
                    return res
            return None
        return rec(0, [], set())
    for n in range(2, 10):
        assert exists_n_dots(n) is not None
    print('(c) the Open Problem has a positive answer for n = 2..9 (explicit arrays found by search);')
    print('    [external - verify] Costas arrays (a stronger object) are known for every n <= 31.')

    # (d) sonar sequences a_i = b i^2 mod p
    for p in (7, 11, 13):
        for b in (1, 2):
            a = [(b * i * i) % p for i in range(1, p + 1)]
            vs = set()
            for i in range(p):
                for j in range(i + 1, p):
                    v = (j - i, a[j] - a[i])
                    assert v not in vs
                    vs.add(v)
    print('(d) a_i = b i^2 mod p gives p x p sonar sequences (p = 7, 11, 13; b = 1, 2).')

    # (e) Theorem 4 statements: abstract/intro 4 n^{2/3}, theorem 5 n^{2/3}
    for n in (10 ** 3, 10 ** 6, 10 ** 9):
        lhs = 4 * n ** (2 / 3) + 4 * n ** (1 / 3) + 1
        assert lhs < 5 * n ** (2 / 3)
    print('(e) 4n^(2/3)+4n^(1/3)+1 < 5n^(2/3) for n >= 1000: the proof gives the abstract\'s 4n^(2/3)+O(n^(1/3)),')
    print('    the Theorem states the weaker 5n^(2/3).')


# ---------------------------------------------------------------------------
# 1992_03  Chung-Graham, quasi-random subsets of Z_n
# ---------------------------------------------------------------------------

def check_92_03():
    section('check_92_03  Chung-Graham, Quasi-random subsets of Z_n')
    # (a) Thue-Morse set S_t (odd binary digit sum) in Z_{2^t}: exponential sums
    print('(a) S_t = {z < 2^t : wt(z) odd}.  max_j |sum_{z in S_t} e(jz/2^t)| against (sqrt3)^t and (2+sqrt2)^(t/2):')
    for t in range(4, 19, 2):
        n = 1 << t
        best = 0.0
        bestj = None
        for j in range(1, n, 2):
            # product formula (6.7): |prod_{k=2}^t (1 - w_k^j)| = prod |2 sin(pi j / 2^k)|
            v = 1.0
            for k in range(2, t + 1):
                v *= abs(2 * sin(pi * j / (1 << k)))
            if v > best:
                best, bestj = v, j
        if t <= 10:
            # direct check of the product formula at the maximiser
            s = sum(cmath.exp(2j * pi * bestj * z / n) for z in range(n) if bin(z).count('1') % 2)
            assert abs(abs(s) - best) < 1e-6 * max(1, best)
        print('    t = %2d  max = %10.1f   / 3^(t/2) = %.3f   / (2+sqrt2)^(t/2) = %.4f   argmax j/2^t = %.4f'
              % (t, best, best / 3 ** (t / 2), best / (2 + sqrt(2)) ** (t / 2), bestj / n))
    print('    => the growth rate is sqrt3 per digit (exponent log_4 3 = 0.792), attained near j/2^t = 1/3;')
    print('       the paper proves c (sqrt(2+sqrt2))^t (exponent 0.886).  The extremal digit pattern 0101..')
    print('       is the alternating one, as in the 1987_05 cosine-product bound.')

    # (b) Fibonacci/Beatty example: S*_k = {floor(i phi) : 0 <= i < F_2k} in Z_{F_{2k+1}}
    phi = (1 + sqrt(5)) / 2
    Fib = [0, 1]
    while len(Fib) < 40:
        Fib.append(Fib[-1] + Fib[-2])
    for k in (6, 8, 10, 12):
        m = Fib[2 * k + 1]
        S = [floor(i * phi) for i in range(Fib[2 * k])]
        assert all(0 <= x < m for x in S) and len(set(S)) == len(S)
        j = Fib[2 * k]
        val = abs(sum(cmath.exp(2j * pi * j * x / m) for x in S)) / m
        print('    k = %2d   |sum_{S*} e(F_2k x / F_2k+1)| / F_2k+1 = %.6f' % (k, val))
    lim = sin(pi / phi) / pi
    assert abs(val - lim) < 1e-3
    print('(b) limit sin(pi/phi)/pi = %.6f  (printed 0.296675...).' % lim)

    # (c) S+ = {0,2,..,2n-2, 2n+1, 2n+3, .., 4n-1} in Z_{4n}: u.d. mod small m, but P(2) fails
    n = 600
    N = 4 * n
    Sp = set(range(0, 2 * n, 2)) | set(range(2 * n + 1, 4 * n, 2))
    for m in (2, 3, 4, 5, 6):
        cnt = [0] * m
        for x in Sp:
            cnt[x % m] += 1
        assert max(cnt) - min(cnt) <= 2
    # pattern {0, u} with u odd small: count of x with x, x+u in S
    u = 11
    c = sum(1 for x in range(N) if x in Sp and (x + u) % N in Sp)
    print('(c) S+ (n = %d): residues mod 2..6 balanced; 2-pattern {0,%d} occurs %d times vs s^2/N = %d.'
          % (n, u, c, len(Sp) ** 2 // N))
    assert c < 0.1 * len(Sp) ** 2 / N

    # (d) Erdos's "good" integers: Omega(m) >= loglog n -- parity bias
    def omega_big(nmax):
        Om = [0] * (nmax + 1)
        rem = list(range(nmax + 1))
        for p in range(2, nmax + 1):
            if rem[p] == p and Om[p] == 0 and all(p % q for q in range(2, int(p ** 0.5) + 1)):
                pk = p
                while pk <= nmax:
                    for x in range(pk, nmax + 1, pk):
                        Om[x] += 1
                    pk *= p
        return Om
    nmax = 200000
    Om = omega_big(nmax)
    L = log(log(nmax))
    good = [m for m in range(1, nmax) if Om[m] >= L]
    ev = sum(1 for m in good if m % 2 == 0)
    od = len(good) - ev
    bias = (ev - od) / nmax
    print('(d) n = %d, loglog n = %.3f: %d good integers (density %.3f); Fourier coefficient at j = n/2:'
          % (nmax, L, len(good), len(good) / nmax))
    print('    (#even - #odd)/n = %.3f  -- not small at accessible n; heuristically it decays only like'
          % bias)
    print('    (loglog n)^(-1/2) (Erdos-Kac local term), so Erdos\'s sets are quasi-random at best very slowly.')
    assert bias > 0.1


# ---------------------------------------------------------------------------
# 1992_05  Chung-Graham, maximum cuts and quasirandom graphs
# ---------------------------------------------------------------------------

def check_92_05():
    section('check_92_05  Chung-Graham, Maximum cuts and quasirandom graphs')
    for t in range(4, 10):
        edges = list(combinations(range(t), 2))
        for r in range(2, t - 1):
            sets = list(combinations(range(t), r))
            M = [[1 if len(set(e) & set(I)) == 1 else 0 for e in edges] for I in sets]
            rk = rank_q(M)
            expect = comb(t, 2) if 2 * r != t else comb(t - 1, 2)
            assert rk == expect, (r, t, rk)
            if 2 * r < t and r >= 2:
                def mstar(e, I):
                    k = len(set(e) & set(I))
                    if k == 0:
                        return -(r - 1) * (r * (t - 2 * r) + 2 * (r - 1))
                    if k == 1:
                        return (r - 1) * (t - r - 1) * (t - 2 * r)
                    return -(t - r - 1) * ((t - r) * (t - 2 * r) - 2 * (t - r - 1))
                Ms = [[mstar(e, I) for I in sets] for e in edges]
                prod_ = [[sum(Ms[a][k] * M[k][b] for k in range(len(sets))) for b in range(len(edges))]
                         for a in range(len(edges))]
                scal = 2 * (t - 2 * r) * factorial(t - 2) // (factorial(r - 2) * factorial(t - r - 2))
                assert all(prod_[a][b] == (scal if a == b else 0) for a in range(len(edges)) for b in range(len(edges)))
                ones = [sum(row) for row in Ms]
                c1 = F(2 * (t - 2 * r) * factorial(t - 2), r * (t - r) * factorial(r - 2) * factorial(t - r - 2))
                assert all(F(x) == c1 for x in ones)
                # (2.6): p = M* c / (m^2 scal) with c = (1/2) beta (1-beta) n^2 1, n = t m:
                # p(e) = (1/2) r (t-r) / t^2 * t^2 * c1/scal = 1/2
                assert F(1, 2) * r * (t - r) * c1 / scal == F(1, 2)
    print('(a) rank M_{r,t} = C(t,2) for 2 <= r <= t-2, r != t/2, and C(t-1,2) for r = t/2 (t = 4..9).')
    print('(b) M* M = 2(t-2r)(t-2)!/((r-2)!(t-r-2)!) Id and M* 1 = 2(t-2r)(t-2)!/(r(t-r)(r-2)!(t-r-2)!) 1')
    print('    for all 2 <= r < t/2, t <= 9; hence the cluster densities are p(e) = 1/2 + O(eps):')
    print('    (2.6) "|p(e) - (1/2) beta(1-beta) n^2| < eps n^2" should read |p(e) - 1/2| < eps\'.')
    # (c) eigen-structure: on vertex-weight vectors p(ij) = f(i)+f(j), sum f = 0, M acts by (t-2r)
    t, r = 7, 3
    edges = list(combinations(range(t), 2))
    f = [random.randint(-5, 5) for _ in range(t - 1)]
    f.append(-sum(f))
    p = [f[i] + f[j] for i, j in edges]
    for I in combinations(range(t), r):
        cut = sum(pe for (i, j), pe in zip(edges, p) if (i in I) != (j in I))
        assert cut == (t - 2 * r) * sum(f[i] for i in I)
    print('(c) [reader] on p(ij) = f(i)+f(j) with sum f = 0 the cut of an r-set I equals (t-2r) sum_I f:')
    print('    the whole obstruction at alpha = 1/2 is this one factor (t-2r).')


# ---------------------------------------------------------------------------
# 1992_06  Chung-Diaconis-Graham, universal cycles
# ---------------------------------------------------------------------------

def order_type(block):
    s = sorted(block)
    return tuple(s.index(x) for x in block)


def partition_type(block):
    seen = {}
    out = []
    for x in block:
        if x not in seen:
            seen[x] = len(seen)
        out.append(seen[x])
    return tuple(out)


def check_92_06():
    section('check_92_06  Chung-Diaconis-Graham, Universal cycles for combinatorial structures')

    def is_perm_ucycle(seq, n):
        L = len(seq)
        types = set()
        for i in range(L):
            blk = [seq[(i + j) % L] for j in range(n)]
            if len(set(blk)) < n:
                return False
            types.add(order_type(blk))
        return len(types) == factorial(n) == L

    assert is_perm_ucycle([1, 4, 5, 2, 4, 3], 3)
    assert is_perm_ucycle([1, 4, 2, 3, 4, 2], 3)
    s4 = [int(c) for c in '123412534153214532413254']
    assert is_perm_ucycle(s4, 4) and len(set(s4)) == 5
    print('(a) U-cycles for S_3: 145243 (5 symbols) and 142342 (4 symbols); for S_4: 123412534153214532413254 (5 symbols).')

    # N(3) = 4: no U-cycle for S_3 on 3 symbols
    assert not any(is_perm_ucycle(list(s), 3) for s in product(range(3), repeat=6))
    # N(4) = 5: no U-cycle for S_4 on 4 symbols? search with pruning
    def exists_perm_ucycle(n, N):
        L = factorial(n)

        def rec(seq, used):
            if len(seq) >= n:
                blk = seq[-n:]
                if len(set(blk)) < n:
                    return False
                ot = order_type(blk)
                if ot in used:
                    return False
                used = used | {ot}
            if len(seq) == L:
                # wrap-around blocks
                u = set(used)
                for i in range(L - n + 1, L):
                    blk = [seq[(i + j) % L] for j in range(n)]
                    if len(set(blk)) < n:
                        return False
                    ot = order_type(blk)
                    if ot in u:
                        return False
                    u.add(ot)
                return True
            for x in range(N):
                if rec(seq + [x], used):
                    return True
            return False
        return rec([0], frozenset())
    assert not exists_perm_ucycle(4, 4)
    print('    no U-cycle for S_3 on 3 symbols, none for S_4 on 4 symbols: N(3) = 4, N(4) = 5 confirmed;')
    print('    consistent with the conjecture N(n) = n+1.')

    # (b) partitions: U_4 = abcbccccddcdeec ; P_3 has none ; the 52-card cycle for P_5
    def is_part_ucycle(seq, n, count):
        L = len(seq)
        types = set(partition_type([seq[(i + j) % L] for j in range(n)]) for i in range(L))
        return len(types) == L == count
    u4 = 'abcbccccddcdeec'
    assert is_part_ucycle(u4, 4, 15)
    assert not any(is_part_ucycle(s, 3, 5) for s in product(range(5), repeat=5))
    cards = 'DDDDDCHHHCCDDCCCHCHCSHHSDSSDSSHSDDCHSSCHSHDHSCHSJCDC'
    from collections import Counter
    cnt = Counter(cards)
    assert len(cards) == 52 and is_part_ucycle(cards, 5, 52)
    assert cnt['J'] == 1 and max(cnt[c] for c in 'DCHS') <= 13
    print('(b) partitions: abcbccccddcdeec is a U-cycle for P_4; no U-cycle for P_3 on any alphabet;')
    print('    the card cycle (length 52, counts %s) is a U-cycle for the 52 partitions of [5].' % dict(cnt))

    # (c) 3-sets of [8]: the printed 56-cycle; k-set cycle for n = 4; search n = 7, k = 3
    c8 = [int(ch) for ch in '02456145712361246703671345034601250135672560234723570147']
    blocks = [frozenset(c8[(i + j) % 56] for j in range(3)) for i in range(56)]
    assert all(len(b) == 3 for b in blocks) and len(set(blocks)) == 56
    print('(c) the printed 56-term cycle is a U-cycle for the 3-subsets of {0..7}.')

    def kset_ucycle(n, k, limit=2_000_000):
        L = comb(n, k)
        steps = 0

        def rec(seq, used):
            nonlocal steps
            steps += 1
            if steps > limit:
                return None
            if len(seq) == L:
                u = set(used)
                for i in range(L - k + 1, L):
                    b = frozenset(seq[(i + j) % L] for j in range(k))
                    if len(b) < k or b in u:
                        return False
                    u.add(b)
                return list(seq)
            for x in range(n):
                if x in seq[-(k - 1):]:
                    continue
                b = frozenset(seq[-(k - 1):] + [x]) if len(seq) >= k - 1 else None
                if b is not None and b in used:
                    continue
                res = rec(seq + [x], used | {b} if b is not None else used)
                if res:
                    return res
            return False
        return rec(list(range(k - 1)), frozenset())
    res7 = kset_ucycle(7, 3)
    assert res7, 'no U-cycle found for 3-subsets of [7] within the search limit'
    blocks = [frozenset(res7[(i + j) % 35] for j in range(3)) for i in range(35)]
    assert len(set(blocks)) == 35 and all(len(b) == 3 for b in blocks)
    print('    [reader] a U-cycle for the 3-subsets of [7] exists (n = 7 is below Jackson\'s n >= 8):')
    print('    ' + ''.join(map(str, res7)))
    assert kset_ucycle(4, 3)
    # (d) de Bruijn count: order n has 2^(2^(n-1)-n) cycles
    def count_debruijn(n):
        L = 1 << n
        cnt = 0

        def rec(seq, seen):
            nonlocal cnt
            if len(seq) == L:
                ok = True
                s2 = set(seen)
                for i in range(L - n + 1, L):
                    w = tuple(seq[(i + j) % L] for j in range(n))
                    if w in s2:
                        ok = False
                        break
                    s2.add(w)
                if ok:
                    cnt += 1
                return
            for b in (0, 1):
                w = tuple(seq[-(n - 1):] + [b])
                if w not in seen:
                    rec(seq + [b], seen | {w})
        start = [0] * n
        rec(start, frozenset({tuple(start)}))
        return cnt
    for n in (2, 3, 4):
        assert count_debruijn(n) == 2 ** (2 ** (n - 1) - n)
    print('(d) binary de Bruijn cycles of order n = 2,3,4 number 1, 2, 16 = 2^(2^(n-1)-n).')


# ---------------------------------------------------------------------------
# 1992_07  Chung-Graham, cohomological aspects of hypergraphs
# ---------------------------------------------------------------------------

def check_92_07():
    section('check_92_07  Chung-Graham, Cohomological aspects of hypergraphs')

    def delta_rows(n, k, a):
        """matrix of delta^(a): C_k -> C_{k+a} as list of bitmasks (one per basis k-set, bits over (k+a)-sets)"""
        small = list(combinations(range(n), k)) if k >= 0 else []
        big = list(combinations(range(n), k + a))
        bidx = {b: i for i, b in enumerate(big)}
        rows = []
        for X in small:
            m = 0
            rest = [v for v in range(n) if v not in X]
            for Y in combinations(rest, a):
                Z = tuple(sorted(X + Y))
                m |= 1 << bidx[Z]
            rows.append(m)
        return rows, small, big

    def image_basis(n, k_from, a):
        rows, small, big = delta_rows(n, k_from, a)
        return rows, big

    def kernel_dim(n, k, a):
        rows, small, big = delta_rows(n, k, a)
        return len(small) - rank_gf2(rows)

    # (a) Theorem 1: ker delta^(a) = im delta^(a) on C_k, a = 2^t, n >= (k+1) a
    tested = 0
    for a in (1, 2, 4):
        for k in range(0, 5):
            for n in range(max((k + 1) * a, k + a), 11):
                if comb(n, k) > 260:
                    continue
                if k - a < 0:
                    im = 1 if k == 0 and a == 1 else 0     # 0-graphs: delta of G^0 is complete; handled below
                    im = rank_gf2(delta_rows(n, k - a, a)[0]) if k - a >= 0 else (1 if (k == a) else 0)
                else:
                    im = rank_gf2(delta_rows(n, k - a, a)[0])
                kd = kernel_dim(n, k, a)
                if k - a < 0:
                    continue
                assert kd == im, (a, k, n, kd, im)
                tested += 1
    print('(a) Theorem 1 (ker delta^(2^t) = im delta^(2^t) on k-graphs, n >= (k+1)2^t): %d cases with a = 1, 2, 4.'
          % tested)

    # (b) the example family: V = {x1,x2} u Z/2^{t+1}, edges x_j u {i+1..i+2^t}; k = 2^t + 1, a = 2^t
    for t in (1, 2):
        a = 1 << t
        mod = 1 << (t + 1)
        n = mod + 2
        k = a + 1
        V = list(range(n))               # 0,1 = x1,x2 ; 2.. = Z/mod
        E = set()
        for j in (0, 1):
            for i in range(mod):
                E.add(tuple(sorted([j] + [2 + ((i + s) % mod) for s in range(1, a + 1)])))
        assert len(E) == 1 << (t + 2)
        big = list(combinations(V, k + a))
        dG = [Z for Z in big if sum(1 for e in E if set(e) <= set(Z)) % 2]
        assert not dG
        rows, small, bigk = delta_rows(n, 1, a)
        idx = {b: i for i, b in enumerate(bigk)}
        g = 0
        for e in E:
            g |= 1 << idx[e]
        piv = span_gf2(rows)
        inim = in_span(piv, g)
        # also: edge counts of delta^(a) of 1-graphs of each size f
        counts = sorted(set(sum(1 for X in combinations(V, k) if len(set(X) & set(range(f))) % 2)
                            for f in range(n + 1)))
        print('(b) example t = %d (n = %d, k = %d, a = %d): delta^(a) G = 0: yes; G in im delta^(a): %s;'
              % (t, n, k, a, inim))
        print('    edge counts of delta^(a) of 1-graphs: %s  (G has %d edges)' % (counts, len(E)))
        assert not inim
    print('    => the example is correct for t = 1, 2; but for t = 1 the stated reason ("no such')
    print('       graph has exactly 2^(t+2) edges") is false: a 4-point 1-graph gives 8 edges.')

    # (c) Theorem 5 dimension formula vs direct computation
    def d_formula(p, q, k, n):
        Bp = {i for i in range(8) if p >> i & 1}
        Bq = {i for i in range(8) if q >> i & 1}
        tot = 0
        for i in range(0, k + 1):
            Bi = {j for j in range(8) if i >> j & 1}
            if not Bp <= Bi and Bq & Bi:
                tot += (comb(n, k - i) if k - i >= 0 else 0) - (comb(n, k - i - 1) if k - i - 1 >= 0 else 0)
        return tot

    def d_direct(p, q, k, n):
        kd = kernel_dim(n, k, q)
        if k - p >= 0:
            im = rank_gf2(delta_rows(n, k - p, p)[0])
        else:
            im = 0
        return kd - im
    cases, below = [], []
    for (p, q, k, n) in ((3, 1, 3, 7), (3, 1, 4, 12), (2, 3, 2, 9), (3, 2, 3, 9), (5, 1, 3, 8), (3, 1, 2, 7),
                         (6, 2, 3, 10), (3, 2, 4, 13), (2, 2, 4, 13), (3, 3, 3, 13)):
        assert p & q and n >= (k + q + 1) ** 2 / 4
        df, dd = d_formula(p, q, k, n), d_direct(p, q, k, n)
        cases.append((p, q, k, n, df, dd))
        assert df == dd, (p, q, k, n, df, dd)
    for (p, q, k, n) in ((2, 3, 2, 6), (3, 2, 3, 7), (2, 2, 4, 9), (6, 2, 3, 7), (3, 2, 4, 9)):
        df, dd = d_formula(p, q, k, n), d_direct(p, q, k, n)
        below.append((p, q, k, n, df, dd))
        assert df != dd
    print('(c) Theorem 5: dim H^{p,q}_k from (5.72) equals ker/im computed directly in %d cases with' % len(cases))
    print('    n >= (k+q+1)^2/4:')
    for c in cases:
        print('    p=%d q=%d k=%d n=%2d   d = %d' % (c[0], c[1], c[2], c[3], c[4]))
    print('    below the size hypothesis the formula fails, e.g. ' +
          '; '.join('(p,q,k,n)=(%d,%d,%d,%d): formula %d, true %d' % c for c in below[:3]))

    # (e) [reader] sharp threshold for Theorem 1: for a = 2^t >= 2, ker = im on C_k  iff  n >= 2k + a
    thr = []
    for a in (2, 4):
        for k in range(1, 6):
            for n in range(k + a + 1, 2 * k + a + 3):
                if comb(n, k) > 3000 or comb(n, k + a) > 3000:
                    continue
                kd = kernel_dim(n, k, a)
                im = rank_gf2(delta_rows(n, k - a, a)[0]) if k - a >= 0 else 0
                if n >= 2 * k + a:
                    assert kd == im, (a, k, n, kd, im)
                elif n == 2 * k + a - 1:
                    assert kd != im, (a, k, n, kd, im)
                thr.append((a, k, n, kd == im))
    fails = {}
    for a, k, n, ok in thr:
        if not ok:
            fails.setdefault((a, k), []).append(n)
    print('(e) [reader] for a = 2 and 4, k <= 5: ker delta^(a) = im delta^(a) on C_k for every n >= 2k + a,')
    print('    and fails at n = 2k + a - 1; failures (a,k): n-list = %s.' % fails)
    print('    Theorem 1 assumes n >= (k+1)a: sharp for a = 2, generous for a >= 4.')
    print('    (scratch runs also: a = 4, k = 6: fails at n = 15, holds at n = 16; a = 2, k = 7: 15 fails, 16, 17 hold.)')

    # (d) Wilson's rank formula (5.64) mod 2
    for n in range(4, 10):
        for s in range(0, 4):
            for r in range(s, n - s + 1):
                if comb(n, r) > 130:
                    continue
                rows, small, big = delta_rows(n, s, r - s)
                rk = rank_gf2(rows)
                w = sum(comb(n, i) - (comb(n, i - 1) if i >= 1 else 0)
                        for i in range(0, s + 1) if comb(r - i, s - i) % 2)
                assert rk == w, (n, r, s, rk, w)
    print('(d) Wilson\'s mod-2 rank formula (5.64) for the inclusion matrices W_{r,s}, n <= 9.')


# ---------------------------------------------------------------------------
# 1992_08  Graham, Roots of Ramsey theory
# ---------------------------------------------------------------------------

def check_92_08():
    section('check_92_08  Graham, Roots of Ramsey theory')
    # (a) pentagon colouring of K_5 has no monochromatic triangle
    red = {frozenset(e) for e in ((1, 2), (2, 3), (3, 4), (4, 5), (5, 1))}
    for T in combinations(range(1, 6), 3):
        cols = [frozenset(e) in red for e in combinations(T, 2)]
        assert not (all(cols) or not any(cols))
    print('(a) the pentagon/pentagram colouring of K_5 has no monochromatic triangle: R(2,3;2) > 5.')
    # (b) Paley 17: no K_4 in either colour
    p = 17
    sq = {(x * x) % p for x in range(1, p)}
    for Q in combinations(range(p), 4):
        cols = [((b - a) % p in sq) for a, b in combinations(Q, 2)]
        assert not (all(cols) or not any(cols))
    print('(b) quadratic-residue colouring of K_17: no monochromatic K_4, R(2,4;2) > 17.')
    # (c) cubic character on GF(16): no monochromatic triangle
    # GF(16) = GF(2)[x]/(x^4+x+1)
    def gmul(a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a <<= 1
            if a & 16:
                a ^= 0b10011
        return r
    g = 2
    logt = {}
    x = 1
    for i in range(15):
        logt[x] = i
        x = gmul(x, g)
    assert len(logt) == 15
    for T in combinations(range(16), 3):
        cols = [logt[a ^ b] % 3 for a, b in combinations(T, 2)]
        assert len(set(cols)) > 1
    print('(c) cubic-character colouring of K_16 over GF(16): no monochromatic triangle, R(2,3;3) > 16.')
    # (d) Conjecture 3.1: W(k) <= tower of k 2s; tower(1..4) = 2, 4, 16, 65536
    tw = {1: 2, 2: 4, 3: 16, 4: 65536}
    W = {2: 3, 3: 9, 4: 35}
    assert all(W[k] <= tw[k] for k in W) and 178 < 2 ** 64
    print('(d) towers of k 2s are 2, 4, 16, 65536, 2^65536; the known W(2..5) = 3, 9, 35, 178 lie below.')


if __name__ == '__main__':
    blocks = [(name, fn) for name, fn in sorted(globals().items())
              if name.startswith('check_9') and callable(fn)]
    for name, fn in blocks:
        if ONLY and not any(a in name for a in ONLY):
            continue
        fn()
    print('\nall requested checks passed')
