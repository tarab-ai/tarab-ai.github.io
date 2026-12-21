#!/usr/bin/env python3
"""V-06 independent checks (standard library only).

Claims (FINDINGS.md rows): #136/#177 Aldous cube walk; #139 Lorentzian reverse Cauchy-Schwarz vs card-guessing
persistence; #140 excursion algorithm vs the 1989 window-k conjecture; #141 Table 1 rho(u,w) of 2001_04;
#145/#157 Apollonian root quadruples by height; #158 rational equivalence of Descartes/Wilker/Lorentz forms;
#146 (no computation: external fact); #147/#148 {x,2x,3x}: f(k), g(k), sigma(1,2,3).

Default run < 2 minutes.  `--slow` adds the longer runs (several minutes).
Heavy one-off runs were done in C in the scratchpad; their outputs are quoted as constants and labelled.
"""
import sys, math, itertools, random
from fractions import Fraction as Fr
from math import comb, log, factorial
from decimal import Decimal as Dm, getcontext

SLOW = '--slow' in sys.argv


def section(t):
    print('\n== ' + t, flush=True)


# =====================================================================================================
# A. #136 / #177  Aldous cube walk (1997_06 Chung-Graham, Stratified random walks on the n-cube, §5)
# =====================================================================================================
def aldous_full_counts(n):
    """Integer matrix n(n-1)*Q of the walk x_i <- x_i + x_j (random ordered pair i != j) on Q_n minus 0."""
    states = [s for s in range(1, 2 ** n)]
    idx = {s: t for t, s in enumerate(states)}
    M = [[0] * len(states) for _ in states]
    for s in states:
        for i in range(n):
            for j in range(n):
                if i != j:
                    t = s ^ (((s >> j) & 1) << i)
                    M[idx[t]][idx[s]] += 1
    return states, M


def pwalk_check(n):
    """The pair walk is the p-walk of §2 with p_k = k/(n-1): edge weight-k -> weight-k+1 has prob p_k/n."""
    states, M = aldous_full_counts(n)
    idx = {s: t for t, s in enumerate(states)}
    nn = n * (n - 1)
    for s in states:
        k = bin(s).count('1')
        for i in range(n):
            t = s ^ (1 << i)
            if t == 0:
                continue
            up = not (s >> i) & 1
            want = Fr(k, n - 1) / n if up else Fr(k - 1, n - 1) / n
            assert Fr(M[idx[t]][idx[s]], nn) == want
        assert Fr(M[idx[s]][idx[s]], nn) == 1 - Fr(k, n)          # q(k,k) = 1 - k/n  (eq. 12)


def block_int(n, j):
    """Block P_j of eq.(12), scaled by n(n-1): diag a_k, squared off-diagonals c_k (integers)."""
    ks = list(range(max(j, 1), n - j + 1))
    a = [(n - 1) * (n - k) for k in ks]
    c = [k * k * (k - j + 1) * (n - k - j) for k in ks[:-1]]
    return a, c


def tridiag_trace_powers(a, c, mmax):
    """tr(T^m), m=1..mmax, for the symmetric tridiagonal with squared off-diagonals c (exact, via the
    similar matrix with upper entries c and lower entries 1)."""
    L = len(a)
    T = [[0] * L for _ in range(L)]
    for i in range(L):
        T[i][i] = a[i]
    for i in range(L - 1):
        T[i][i + 1] = c[i]
        T[i + 1][i] = 1
    out, P = [], [row[:] for row in T]
    for m in range(1, mmax + 1):
        out.append(sum(P[i][i] for i in range(L)))
        P = [[sum(P[i][k] * T[k][jj] for k in range(L) if P[i][k] and T[k][jj]) for jj in range(L)] for i in range(L)]
    return out


def full_trace_powers(M, mmax):
    L = len(M)
    out, P = [], [row[:] for row in M]
    cols = [[M[k][j] for k in range(L)] for j in range(L)]
    for m in range(1, mmax + 1):
        out.append(sum(P[i][i] for i in range(L)))
        P = [[sum(x * y for x, y in zip(P[i], cols[j]) if x and y) for j in range(L)] for i in range(L)]
    return out


def sturm_count_above(a, c, x):
    """number of eigenvalues > x of symmetric tridiagonal (diag a, squared off-diag c); exact if Fractions."""
    cnt_below = 0
    d = None
    for i in range(len(a)):
        d = a[i] - x if i == 0 else a[i] - x - c[i - 1] / d
        if d == 0:
            d = Fr(1, 10 ** 30) if isinstance(x, Fr) else 1e-300
        if d < 0:
            cnt_below += 1
    return len(a) - cnt_below


def block_float(n, j):
    ks = list(range(max(j, 1), n - j + 1))
    a = [1 - k / n for k in ks]
    c = [(k * k * (k - j + 1) * (n - k - j)) / (n * (n - 1)) ** 2 for k in ks[:-1]]
    return a, c


def kth_largest(a, c, kth, lo=-1.0, hi=1.0, it=200):
    for _ in range(it):
        mid = (lo + hi) / 2
        if sturm_count_above(a, c, mid) >= kth:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def aldous_tv_times(n, m, thresholds=(0.5,)):
    """Exact total variation from a vertex of weight m (lump by weights inside/outside its support;
    the law at every time is uniform on orbits of the stabiliser, so this TV equals TV on the cube)."""
    N = 2 ** n - 1
    nn = n * (n - 1)
    states = [(al, be) for al in range(m + 1) for be in range(n - m + 1) if al + be > 0]
    idx = {s: t for t, s in enumerate(states)}
    pi = [comb(m, al) * comb(n - m, be) / N for (al, be) in states]
    trans = []
    for (al, be) in states:
        k = al + be
        out = []
        if m - al:
            out.append((idx[(al + 1, be)], (m - al) * k / nn))
        if n - m - be:
            out.append((idx[(al, be + 1)], (n - m - be) * k / nn))
        if al and k > 1:
            out.append((idx[(al - 1, be)], al * (k - 1) / nn))
        if be and k > 1:
            out.append((idx[(al, be - 1)], be * (k - 1) / nn))
        out.append((idx[(al, be)], 1 - sum(p for _, p in out)))
        trans.append(out)
    mu = [0.0] * len(states)
    mu[idx[(m, 0)]] = 1.0
    res, s = {}, 0
    while len(res) < len(thresholds):
        nu = [0.0] * len(states)
        for u, row in enumerate(trans):
            x = mu[u]
            if x:
                for v, p in row:
                    nu[v] += x * p
        mu = nu
        s += 1
        tv = 0.5 * sum(abs(x - y) for x, y in zip(mu, pi))
        for th in thresholds:
            if th not in res and tv < th:
                res[th] = s
    return res


def lrb_obstruction():
    """#177: the Aldous moves x_i <- x_i + x_j are bijections (a group walk; an idempotent bijection is the
    identity, so no LRB).  The non-invertible 'copy' variant x_i := x_j is not even a band:
    (c23 o c12)^2 != c23 o c12 on {0,1}^3."""
    def copy(i, j):
        return lambda x: tuple(x[j] if t == i else x[t] for t in range(len(x)))
    c12, c23 = copy(0, 1), copy(1, 2)
    f = lambda x: c23(c12(x))
    cube = list(itertools.product((0, 1), repeat=3))
    assert any(f(f(x)) != f(x) for x in cube)
    for i in range(3):
        for j in range(3):
            if i != j:
                g = lambda x, i=i, j=j: tuple((x[t] ^ x[j]) if t == i else x[t] for t in range(3))
                assert sorted(g(x) for x in cube) == cube        # bijection
                assert any(g(g(x)) != g(x) for x in cube)         # not idempotent


def check_aldous():
    section('A. #136/#177 Aldous cube walk (1997_06 §5): which walk, block spectrum, gap location, n*gap, cutoff')
    for n in (3, 4, 5, 6):
        pwalk_check(n)
    print('(a) the pair walk x_i <- x_i + x_j on Q_n minus 0 is exactly the p-walk with p_k = k/(n-1), q(k,k)=1-k/n (n=3..6).')
    for n in ((3, 4, 5, 6) if SLOW else (3, 4, 5)):
        states, M = aldous_full_counts(n)
        N = len(states)
        full = full_trace_powers(M, N)
        blk = [0] * N
        for j in range(0, n // 2 + 1):
            a, c = block_int(n, j)
            if not a:
                continue
            mult = comb(n, j) - (comb(n, j - 1) if j else 0)
            for t, v in enumerate(tridiag_trace_powers(a, c, N)):
                blk[t] += mult * v
        assert full == blk, n
        assert sum((comb(n, j) - (comb(n, j - 1) if j else 0)) * len(block_int(n, j)[0]) for j in range(n // 2 + 1)) == N
    print('(b) tr(Q^m) of the full %s-state matrix = sum_j (C(n,j)-C(n,j-1)) tr(P_j^m) for all m <= 2^n-1 (exact):'
          ' the block spectrum with multiplicities IS the spectrum (n=3..%d).' % ('2^n-1', 6 if SLOW else 5))
    # (c) where the spectral gap sits, exactly
    where = {}
    for n in range(3, 13):
        a0, c0 = block_int(n, 0)
        a1, c1 = block_int(n, 1)
        S = n * (n - 1)
        a0f, c0f = [Fr(x, S) for x in a0], [Fr(x, S * S) for x in c0]
        a1f, c1f = [Fr(x, S) for x in a1], [Fr(x, S * S) for x in c1]
        l2 = kth_largest([float(x) for x in a0f], [float(x) for x in c0f], 2)
        m1 = kth_largest([float(x) for x in a1f], [float(x) for x in c1f], 1)
        sep = Fr((l2 + m1) / 2).limit_denominator(10 ** 12)
        if m1 > l2:
            assert sturm_count_above(a1f, c1f, sep) >= 1 and sturm_count_above(a0f, c0f, sep) == 1
            where[n] = 'P1'
        else:
            assert sturm_count_above(a0f, c0f, sep) >= 2 and sturm_count_above(a1f, c1f, sep) == 0
            where[n] = 'P0'
        # the literal p.207 claim compares the other blocks with the BOUND 1-1/(3n) of (13): true for every n
        for j in range(1, n // 2 + 1):
            aj, cj = block_int(n, j)
            assert sturm_count_above([Fr(x, S) for x in aj], [Fr(x, S * S) for x in cj], 1 - Fr(1, 3 * n)) == 0
        for j in range(2, n // 2 + 1):  # other blocks below the larger of the two
            aj, cj = block_int(n, j)
            assert sturm_count_above([Fr(x, S) for x in aj], [Fr(x, S * S) for x in cj], Fr(max(l2, m1) - 1e-9)) == 0
    assert all(where[n] == 'P1' for n in range(3, 8)) and all(where[n] == 'P0' for n in range(8, 13))
    print('(c) second eigenvalue of the walk lies in P_1 for n=3..7 and in P_0 for n=8..12 (exact Sturm counts at'
          ' rational separators).  But every P_j, j>=1, lies below the bound 1-1/(3n) of (13) for all n=3..12 (exact), so'
          ' p.207 "all other eigenvalues ... significantly smaller than this" is true if "this" = the bound (13); it fails'
          ' only if read as "smaller than the second eigenvalue of P_0".')
    # (d) n*gap
    ng = {}
    for n in (10, 20, 40, 80, 160, 320, 640) + ((1280,) if SLOW else ()):
        a0, c0 = block_float(n, 0)
        a1, c1 = block_float(n, 1)
        lam = max(kth_largest(a0, c0, 2, 0.0, 1.0, 80), kth_largest(a1, c1, 1, 0.0, 1.0, 80))
        ng[n] = n * (1 - lam)
        # exact Rayleigh bound with f = weight: gap <= E[k]/(2n Var k) under uniform on Q_n minus 0
        N = 2 ** n - 1
        Ek = Fr(n * 2 ** (n - 1), N)
        Ek2 = Fr(n * (n + 1) * 2 ** (n - 2), N)
        bound = Ek / (2 * n * (Ek2 - Ek * Ek))
        assert 1 - lam <= float(bound) * (1 + 1e-9)
        assert n * bound <= 1 + Fr(4 * n, 2 ** n)
    vals = [ng[n] for n in sorted(ng)]
    assert all(x < y for x, y in zip(vals, vals[1:])) and 0.99 < vals[-1] < 1
    print('(d) n*gap =', {n: round(v, 5) for n, v in ng.items()},
          '; exact Rayleigh bound (test function = weight) gives n*gap <= 1 + 4n/2^n for every n. So relaxation ~ n,'
          ' versus the proved lambda_1 >= (n+1)/(3n(n-1)) (relaxation <= 3n).')
    # (d2) relative pointwise distance (p.219 asks for the coefficient of n^2): holding probability at a weight-1
    #      vertex is q(1,1)=1-1/n, so D(s) >= (2^n-1)(1-1/n)^s - 1, which is > 1 at s = (log 2 - 0.05) n^2: coefficient >= log 2 - o(1).
    for n in (100, 200, 400):
        s_ = int((log(2) - 0.05) * n * n)
        assert (2 ** n - 1) * Fr(n - 1, n) ** s_ - 1 > 1
    print('(d2) relative pointwise: D(s) >= (2^n-1)(1-1/n)^s - 1 > 1 at s=(log 2 - 0.05) n^2 (n=100..400), so the n^2 coefficient'
          ' is >= log 2; with lambda_1 ~ 1/n the standard bound D(s) <= e^{-s lambda_1}/pi_min gives ~ n^2 log 2 (paper: 3 n^2 log 2).')
    # (e) cutoff location for the paper's D_TV = sup over starting vertices
    rows = {}
    for n in ((50, 100, 200, 400) if SLOW else (50, 100)):
        L = n * log(n)
        t1 = aldous_tv_times(n, 1)[0.5] / L
        tm = aldous_tv_times(n, n // 2)[0.5] / L if n <= 200 else None
        rows[n] = (round(t1, 3), round(tm, 3) if tm else None)
        assert t1 > 1.2
        if tm:
            assert tm < 0.5
    print('(e) exact TV=1/2 time / (n log n): from a weight-1 vertex vs from a weight-n/2 vertex:', rows)
    lrb_obstruction()
    print('(f) #177: Aldous moves are bijections (group walk, never an LRB walk); the copy variant x_i:=x_j is not a band'
          ' ((c23 c12)^2 != c23 c12); the LRB walk on the cube is coordinate refresh, whose edge rates exceed the Aldous'
          ' rates k/(n(n-1)) by a factor (n-1)/(2k) at low weight, so comparison loses a factor ~n.')
    print('    scratch runs (same code): weight-1 start n=200,400,800,1600 -> 1.345,1.372,1.391,1.405 (rising to 3/2);'
          ' window 0.75->0.10 shrinks 0.71,0.62,0.55,0.49 n log n.  The "1/2 n log n" cutoff holds only from the bulk;'
          ' the worst start (weight 1) needs ~ (3/2) n log n: n log n to escape low weight plus 1/2 n log n to equilibrate.')


# =====================================================================================================
# B. #139  card guessing with right/wrong feedback vs Lorentzian reverse Cauchy-Schwarz
# =====================================================================================================
def card_model(deck):
    from functools import lru_cache
    t = len(deck)

    @lru_cache(maxsize=None)
    def N(c, p):
        free = sum(c) - sum(p)
        if free < 0 or min(c) < 0:
            return 0

        def rec(j, c):
            if j == t:
                r = factorial(free)
                for x in c:
                    r //= factorial(x)
                return r
            tot = 0
            others = [i for i in range(t) if i != j]

            def comp(ii, left, c, mult):
                nonlocal tot
                if ii == len(others):
                    if left == 0:
                        tot += mult * rec(j + 1, c)
                    return
                i = others[ii]
                for x in range(0, min(left, c[i]) + 1):
                    comp(ii + 1, left - x, c[:i] + (c[i] - x,) + c[i + 1:], mult * comb(left, x))
            comp(0, p[j], c, 1)
            return tot
        return rec(0, c)

    @lru_cache(maxsize=None)
    def probs(c, p):
        tot = N(c, p)
        return tuple(Fr(N(c[:i] + (c[i] - 1,) + c[i + 1:], p), tot) if c[i] else Fr(0) for i in range(t))

    @lru_cache(maxsize=None)
    def V(c, p):
        if sum(c) == sum(p):
            return Fr(0)
        return max(val(c, p, i) for i in range(t))

    def val(c, p, i):
        P = probs(c, p)[i]
        r = Fr(0)
        if P:
            r += P * (1 + V(c[:i] + (c[i] - 1,) + c[i + 1:], p))
        if P != 1:
            r += (1 - P) * V(c, p[:i] + (p[i] + 1,) + p[i + 1:])
        return r
    return N, probs, V, val


def card_study(deck):
    t = len(deck)
    N, probs, V, val = card_model(deck)
    seen, stack = set(), [(tuple(deck), (0,) * t)]
    st = dict(states=0, persistence_fail=0, prob_overtake=0, optimal_not_most_likely=0)
    while stack:
        c, p = stack.pop()
        if (c, p) in seen:
            continue
        seen.add((c, p))
        free = sum(c) - sum(p)
        if free == 0:
            continue
        st['states'] += 1
        P = probs(c, p)
        for i in range(t):
            if P[i] > 0:
                stack.append((c[:i] + (c[i] - 1,) + c[i + 1:], p))
            if P[i] < 1:
                stack.append((c, p[:i] + (p[i] + 1,) + p[i + 1:]))
        if free < 2:
            continue
        vals = [val(c, p, i) for i in range(t)]
        best = max(vals)
        for k in range(t):
            if P[k] == 1:
                continue
            c2, p2 = c, p[:k] + (p[k] + 1,) + p[k + 1:]
            if vals[k] == best:
                v2 = [val(c2, p2, i) for i in range(t)]
                if v2[k] != max(v2):
                    st['persistence_fail'] += 1
                if P[k] != max(P):
                    st['optimal_not_most_likely'] += 1
            if P[k] == max(P):
                P2 = probs(c2, p2)
                if max(P2) > P2[k]:
                    st['prob_overtake'] += 1
    return st


def check_cards():
    section('B. #139 card-guessing persistence vs 2001_07 Prop 4.1 (Lorentzian reverse Cauchy-Schwarz)')
    # (a) the overtaking step in probability form, as a statement about the bilinear form
    #   <x,y> = Per(V_1..V_{n-2}, x, y) with x = column of the wrongly guessed position, y = next position.
    #   u = 1_K + 1_J + r. Before: P_K >= P_J, P_K >= P_r. After a wrong K-guess: column -> u - 1_K.
    #   A=<1K,1K>, B=<1J,1J>, R=<r,r>, C=<1K,1J>, X=<1K,r>, Y=<1J,r>.
    #   hyp: A+X >= B+Y and A+C >= Y+R;  wanted: C+X >= B+Y (J does not overtake) and C+X >= Y+R.
    v = [Fr(27, 10), Fr(26, 10), Fr(27, 10)]
    w = [Fr(-3, 10), Fr(5, 10), Fr(-14, 10)]
    z = [Fr(1, 10), Fr(-8, 10), Fr(9, 10)]
    G = [[v[i] * v[j] - w[i] * w[j] - z[i] * z[j] for j in range(3)] for i in range(3)]
    A, B, R, C, X, Y = G[0][0], G[1][1], G[2][2], G[0][1], G[0][2], G[1][2]
    found = None
    if not (min(min(r) for r in G) >= 0 and A + X >= B + Y and A + C >= Y + R and C + X < B + Y):
        # deterministic rational search (fallback)
        rnd = random.Random(7)
        for _ in range(400000):
            v = [Fr(rnd.randint(0, 30), 10) for _ in range(3)]
            w = [Fr(rnd.randint(-15, 15), 10) for _ in range(3)]
            z = [Fr(rnd.randint(-15, 15), 10) for _ in range(3)]
            G = [[v[i] * v[j] - w[i] * w[j] - z[i] * z[j] for j in range(3)] for i in range(3)]
            A, B, R, C, X, Y = G[0][0], G[1][1], G[2][2], G[0][1], G[0][2], G[1][2]
            if min(min(r) for r in G) >= 0 and A + X >= B + Y and A + C >= Y + R and C + X < B + Y:
                found = (v, w, z)
                break
        assert found, 'no abstract counterexample found'
    # G = vv^T - ww^T - zz^T has at most one positive eigenvalue (Weyl), nonnegative entries: every mixed
    # reverse Cauchy-Schwarz instance holds, yet the overtaking inequality fails.
    for i in range(3):
        for j in range(3):
            assert G[i][j] ** 2 >= G[i][i] * G[j][j]
    print('(a) abstract obstruction: a nonnegative 3x3 Gram matrix with <=1 positive eigenvalue (all mixed RCS'
          ' instances hold) satisfies both "K most likely" hypotheses but J overtakes after the wrong K-guess:')
    print('    A,B,R,C,X,Y =', [str(x) for x in (A, B, R, C, X, Y)], '; v,w,z =', [[str(x) for x in t] for t in (v, w, z)])
    decks = [(2, 2, 2), (1, 2, 3), (1, 1, 1, 1), (2, 2, 2, 2)] + ([(3, 3, 3), (2, 3, 4), (1, 1, 2, 3)] if SLOW else [])
    for d in decks:
        st = card_study(d)
        assert st['persistence_fail'] == 0 and st['prob_overtake'] == 0
        print('(b) deck', d, st)
    print('    In real decks neither persistence nor the probability form of "no other type overtakes" ever fails, but'
          ' the optimal guess is often NOT the most likely type, so persistence is a statement about the DP value,'
          ' not about one permanent inequality.')


# =====================================================================================================
# C. #140  2001_04 Theorem 5 excursion algorithm vs 1989_03 Conjecture 10.2
# =====================================================================================================
def excursion_off(dist, pts, start, seq):
    """offline optimum, excursion model with gamma=1, one server = 1989 DLP cost sum d(s_{i-1},s_i)+d(s_i,r_i)."""
    INF = float('inf')
    cur = {x: (0 if x == start else INF) for x in pts}
    for r in seq:
        cur = {y: min(cur[x] + dist[x][y] for x in pts) + dist[y][r] for y in pts}
    return min(cur.values())


def block_cost(dist, pts, startpos, seq, pin_end):
    """optimal excursion cost of serving seq from startpos; if pin_end, the server must end AT seq[-1]."""
    INF = float('inf')
    cur = {x: (0 if x == startpos else INF) for x in pts}
    for t, r in enumerate(seq):
        last = (t == len(seq) - 1)
        cur = {y: (min(cur[x] + dist[x][y] for x in pts) + dist[y][r]) if (not (pin_end and last) or y == r) else INF
               for y in pts}
    return min(cur.values())


def alg_C(dist, pts, start, seq, w):
    """Chung-Graham Theorem 5: look at sigma_a..sigma_{a+w-1}; cut at the shortest hop d(s_i,s_{i+1}) with
    i in [floor(w/2), w-1] (1-based in the window); serve sigma_a..sigma_s optimally ending AT sigma_s, then hop to
    sigma_{s+1}.  The first block starts from the true initial position (the paper takes s_0 = sigma_1)."""
    cost, a, n, pos = 0, 0, len(seq), start
    h = w // 2
    while a < n:
        if a + w > n:  # the end of the sequence is visible: serve the rest optimally
            return cost + block_cost(dist, pts, pos, seq[a:], False)
        s = min(range(a + h - 1, a + w - 1), key=lambda i: (dist[seq[i]][seq[i + 1]], i))
        cost += block_cost(dist, pts, pos, seq[a:s + 1], True) + dist[seq[s]][seq[s + 1]]
        pos = seq[s + 1]
        a = s + 1
    return cost


def check_window():
    section('C. #140 2001_04 Thm 5 (excursion algorithm, look-ahead w) vs 1989_03 Conjecture 10.2 (window k)')
    rnd = random.Random(11)
    spaces = []
    for name, m in (('K3', 3), ('C6', 6), ('P5', 5)):
        pts = list(range(m))
        if name == 'K3':
            d = [[0 if i == j else 1 for j in pts] for i in pts]
        elif name == 'C6':
            d = [[min(abs(i - j), m - abs(i - j)) for j in pts] for i in pts]
        else:
            d = [[abs(i - j) for j in pts] for i in pts]
        spaces.append((name, pts, d))
    worst = {}
    trials = 120 if not SLOW else 600
    for name, pts, d in spaces:
        for w in range(2, 9):
            bound = 1 + Fr(2, w // 2)
            for _ in range(trials):
                L = rnd.randint(5, 40)
                seq = [rnd.choice(pts) for _ in range(L)] if rnd.random() < 0.5 else \
                    [pts[(i // rnd.randint(1, 3)) % 2] for i in range(L)]
                off = excursion_off(d, pts, 0, seq)
                A = alg_C(d, pts, 0, seq, w)
                if off == 0:
                    assert A == 0
                    continue
                assert Fr(A) <= bound * off, (name, w, seq, A, off)
                worst[(name, w)] = max(worst.get((name, w), 0), A / off)
    print('(a) Theorem 5 bound A <= (1 + 2/floor(w/2)) OFF holds on K3, C6, P5 for w=2..8 (random + alternating'
          ' sequences); worst ratios seen:', {k: round(v, 3) for k, v in sorted(worst.items()) if k[1] in (2, 4, 6, 8)})
    print('(b) the 1989 cost sum d(s_{i-1},s_i)+d(s_i,r_i) IS the excursion cost with gamma=1, k=1 (same DP above);'
          ' 1989 "window k" (s_i depends on r_j, j<i+k) = 2001 look-ahead w=k.  1+2/floor(w/2) = 1+4/w for even w,'
          ' 1+4/(w-1) for odd w; below the trivial factor 2 only from w=6.')


# =====================================================================================================
# D. #141  2001_04 Table 1, rho(u,w) on G0 (two points, d=1, move cost 2), one server
# =====================================================================================================
def rho_step(u, w, p, k, D, a, s):
    """strict model of §2: with w>=1 the only move is to the current request; with w=0 the move decision is
    taken before the request is seen (as in the proof of Theorem 2). OFF work-function difference D=W1-W0,
    capped at +-2 (a work-function value more than 2 above the other is never used)."""
    L = u + w
    sig = (k >> (L - 1 - u)) & 1 if w >= 1 else s
    if w >= 1:
        if p == sig:
            a = 0
        p2 = sig if a else p
    else:
        p2 = p ^ a
    ac = 2 * a + (p2 != sig)
    W0, W1 = 0, D
    if sig == 0:
        N0 = min(W0, W1 + 2)
        N1 = min(W1 + 1, N0 + 2)
    else:
        N1 = min(W1, W0 + 2)
        N0 = min(W0 + 1, N1 + 2)
    oc = min(N0, N1) - min(W0, W1)
    nk = ((k << 1) | s) & ((1 << L) - 1) if L else 0
    return p2, nk, N1 - N0, ac, oc


def rho_feasible(u, w, P, Q):
    """Is there a deterministic strategy f(p, window) such that no cycle reachable from the start
    (p=0, D=0, any initial window) has ratio > P/Q?  DFS over decisions; prune when a cycle reachable
    through decided states only has positive weight Q*ac - P*oc (it survives every completion)."""
    L = u + w
    K = 1 << L
    keys = [(p, k) for p in (0, 1) for k in range(K)
            if w == 0 or p != ((k >> (L - 1 - u)) & 1)]
    strat = {}

    def decided(p, k):
        if w >= 1 and p == ((k >> (L - 1 - u)) & 1):
            return 0
        return strat.get((p, k))

    def bad():
        reach, stack = set(), [(0, k, 0) for k in range(K)]
        reach.update(stack)
        edges = []
        while stack:
            p, k, D = stack.pop()
            a = decided(p, k)
            if a is None:
                continue
            for s in (0, 1):
                p2, nk, nD, ac, oc = rho_step(u, w, p, k, D, a, s)
                v = (p2, nk, nD)
                edges.append(((p, k, D), v, Q * ac - P * oc))
                if v not in reach:
                    reach.add(v)
                    stack.append(v)
        dist = {x: 0 for x in reach}
        for _ in range(len(reach) + 1):
            ch = False
            for x, y, wt in edges:
                if dist[x] + wt > dist[y]:
                    dist[y] = dist[x] + wt
                    ch = True
            if not ch:
                return False
        return True

    def dfs(i):
        if bad():
            return False
        if i == len(keys):
            return True
        for a in (0, 1):
            strat[keys[i]] = a
            if dfs(i + 1):
                return True
        del strat[keys[i]]
        return False
    return dfs(0)


def rho_exact(u, w, guess):
    r = Fr(guess)
    eps = Fr(1, 10 ** 6)
    return rho_feasible(u, w, r.numerator, r.denominator) and not rho_feasible(u, w, (r - eps).numerator, (r - eps).denominator)


def check_rho():
    section('D. #141 2001_04 Table 1 rho(u,w): exact min over window strategies of the max cycle ratio')
    table = {(1, 0): Fr(6), (0, 1): Fr(4), (2, 0): Fr(4), (1, 1): Fr(3), (0, 2): Fr(2),
             (3, 0): Fr(10, 3), (2, 1): Fr(8, 3), (1, 2): Fr(2), (0, 3): Fr(2), (4, 0): Fr(3), (0, 4): Fr(3, 2)}
    todo = [k for k in table if sum(k) <= 2] + ([k for k in table if sum(k) == 3] if SLOW else [])
    for uw in todo:
        assert rho_exact(*uw, table[uw]), uw
    print('(a) printed Table 1 values reproduced exactly (reachable-cycle model, own implementation) for', sorted(todo))
    if SLOW:
        assert rho_exact(0, 4, Fr(5, 3))
        assert not rho_feasible(0, 4, 3, 2)
        print('(b) rho(0,4) = 5/3 (not the printed 3/2): no (0,4)-window strategy keeps every reachable cycle <= 3/2.')
    print('    C runs (scratch v06_rho.c, v06_rho_enum.c; strict model): rho(3,1)=8/3, rho(2,2)=2, rho(1,3)=2,'
          ' rho(0,4)=5/3 [exhaustive over all 2^16 strategies, reachable part: 8 strategies attain 5/3, none < 5/3],'
          ' rho(4,0)=3 [B&B, all-states graph], rho(0,5)=3/2 [B&B, all-states].')


# =====================================================================================================
# E. #145/#157  Apollonian root quadruples by Euclidean height
# =====================================================================================================
def root_count_direct(T):
    """primitive root quadruples (a<0<=b<=c<=d, a+b+c>=d) with a^2+b^2+c^2+d^2 <= T^2, by (n,b,c) search."""
    T2 = T * T
    cnt = cntall = 0
    n = 1
    while 4 * n * n <= T2:
        b = n
        while n * n + b * b <= T2:
            c = b
            while n * n + b * b + 2 * c * c <= T2:
                q = b * c - n * (b + c)
                if q >= 0:
                    r = math.isqrt(q)
                    if r * r == q:
                        d = -n + b + c - 2 * r
                        if d >= c and n * n + b * b + c * c + d * d <= T2:
                            cntall += 1
                            if math.gcd(math.gcd(n, b), math.gcd(c, d)) == 1:
                                cnt += 1
                c += 1
            b += 1
        n += 1
    return cnt, cntall


def root_count_param(T):
    """same count via 2003_02 Thm 4.1 (signs as on the page image): a=x=-n, b=d1-x, c=d2-x, d=d1+d2-x-2m, n^2+m^2=d1 d2,
    0<=2m<=d1<=d2 and gcd(n,d1,d2)=1."""
    T2 = T * T
    cnt = 0
    for n in range(1, T + 1):
        for m in range(0, T // 2 + 1):
            N = n * n + m * m
            d1 = max(2 * m, 1)
            while d1 * d1 <= N:
                if N % d1 == 0:
                    d2 = N // d1
                    a, b, c, d = -n, d1 + n, d2 + n, d1 + d2 + n - 2 * m
                    if a * a + b * b + c * c + d * d <= T2 and math.gcd(math.gcd(n, d1), d2) == 1:
                        cnt += 1
                d1 += 1
    return cnt


def root_region_area(N):
    """area of {omega in S^2 : v = e0 + omega is a root direction}, e0=(1,1,1,1)/2, basis J0/2 (2003_02 (3.14))."""
    A = {'a': (1, 1, 1, 1), 'b': (1, 1, -1, -1), 'c': (1, -1, 1, -1), 'd': (1, -1, -1, 1)}

    def comb_(**co):
        v = [0, 0, 0, 0]
        for kk, c in co.items():
            for t in range(4):
                v[t] += c * A[kk][t]
        return v
    cons = [comb_(a=-1), comb_(b=1), comb_(c=1, b=-1), comb_(d=1, c=-1), comb_(a=1, b=1, c=1, d=-1)]
    twopi = 2 * math.pi

    def arclen(z):
        rho = math.sqrt(max(0.0, 1 - z * z))
        arcs = [(0.0, twopi)]
        for (al, b1, b2, b3) in cons:
            Aa, Bb, C = b1 * rho, b2 * rho, -(al + b3 * z)
            R = math.hypot(Aa, Bb)
            if C <= -R:
                continue
            if C >= R:
                return 0.0
            psi, dl = math.atan2(Bb, Aa), math.acos(C / R)
            lo = (psi - dl) % twopi
            hi = lo + 2 * dl
            allowed = [(lo, min(hi, twopi))] + ([(0.0, hi - twopi)] if hi > twopi else [])
            arcs = [(max(x, uu), min(y, vv)) for (x, y) in arcs for (uu, vv) in allowed if min(y, vv) > max(x, uu)]
            if not arcs:
                return 0.0
        return sum(y - x for x, y in arcs)
    h = 2.0 / N
    return sum(arclen(-1 + (i + 0.5) * h) for i in range(N)) * h


def check_apollonian():
    section('E. #145/#157 Apollonian root quadruples of Euclidean height <= T (2003_02 §8 question (3))')
    Ts = (100, 200, 400) if not SLOW else (100, 200, 400, 800)
    got = {}
    for T in Ts:
        p, al = root_count_direct(T)
        got[T] = (p, al)
        if T <= 400:
            assert root_count_param(T) == p
    assert got[100][0] == 64 and got[200][0] == 240 and got[400][0] == 894
    print('(a) primitive counts (two independent enumerations agree):', {T: got[T][0] for T in Ts},
          '; all (incl. non-primitive, a<0):', {T: got[T][1] for T in Ts})
    print('    C run (scratch v06_apol.c, direct (n,b,c) search): T=800,1600,3200,6400,12800 ->'
          ' 3476, 13735, 54423, 217016, 866123 primitive (N/T^2 = .0054312 .0053652 .0053147 .0052982 .0052864);'
          ' all: 6129, 23537, 91769, 361957, 1435900 (N/T^2 -> .0087640 at 12800).')
    area = root_region_area(40000 if not SLOW else 320000)
    G = 0.915965594177219015054603514932  # Catalan = L(2, chi_-4)
    c = 3 / (2 * G) * area / (8 * math.pi)
    assert abs(area - 0.0810010) < 2e-6 and abs(c - 0.0052779) < 1e-7
    print('(b) area of the root region on S^2 = %.7f (exact arc lengths per latitude, midpoint in z);'
          ' c = 3/(2L(2,chi_-4)) * area/(8 pi) = %.7f ; all root quadruples: zeta(2) c = %.7f'
          % (area, c, c * math.pi ** 2 / 6))
    print('    excess of N/T^2 over c at T=800..12800: 1.53e-4, 8.7e-5, 3.7e-5, 2.0e-5, 0.85e-5 (about halving).')


# =====================================================================================================
# F. #158  rational equivalence of Q_D, Q_W, Q_L (2006_02 Part III §3.1, §8)
# =====================================================================================================
def sq_class(x):
    """square class of a nonzero rational: (sign, frozenset of primes with odd exponent)."""
    x = Fr(x)
    t = abs(x.numerator * x.denominator)
    S, q = set(), 2
    while q * q <= t:
        e = 0
        while t % q == 0:
            t //= q
            e += 1
        if e % 2:
            S.add(q)
        q += 1
    if t > 1:
        S.add(t)
    return (1 if x > 0 else -1, frozenset(S))


def cls_mul(c1, c2):
    return (c1[0] * c2[0], c1[1] ^ c2[1])


def hilbert(c1, c2, p):
    """Hilbert symbol (a,b)_p from square classes; p prime or 0 (= the real place)."""
    if p == 0:
        return -1 if (c1[0] < 0 and c2[0] < 0) else 1
    mod = 8 if p == 2 else p

    def split(c):
        al = 1 if p in c[1] else 0
        u = c[0] % mod
        for q in c[1]:
            if q != p:
                u = u * q % mod
        return al, u
    al, u = split(c1)
    be, v = split(c2)
    if p != 2:
        leg = lambda x: -1 if pow(x, (p - 1) // 2, p) == p - 1 else 1
        sgn = -1 if (al * be * ((p - 1) // 2)) % 2 else 1
        return sgn * (leg(u) if be else 1) * (leg(v) if al else 1)
    eps = lambda x: ((x - 1) // 2) % 2
    om = lambda x: ((x * x - 1) // 8) % 2
    return -1 if (eps(u) * eps(v) + al * om(v) + be * om(u)) % 2 else 1


def diag_form(M):
    """rational diagonalisation (symmetric Gaussian elimination with pivot repair)."""
    n = len(M)
    M = [[Fr(x) for x in row] for row in M]
    d = []
    for i in range(n):
        if M[i][i] == 0:
            for j in range(i + 1, n):
                if M[j][j] != 0:
                    M[i], M[j] = M[j], M[i]
                    for row in M:
                        row[i], row[j] = row[j], row[i]
                    break
            else:
                for j in range(i + 1, n):
                    if M[i][j] != 0:
                        for k in range(n):
                            M[i][k] += M[j][k]
                        for k in range(n):
                            M[k][i] += M[k][j]
                        break
        piv = M[i][i]
        assert piv != 0
        d.append(piv)
        for j in range(i + 1, n):
            f = M[j][i] / piv
            if f:
                for k in range(i, n):
                    M[j][k] -= f * M[i][k]
                for k in range(i, n):
                    M[k][j] -= f * M[k][i]
    return d


def hasse_data(d):
    cl = [sq_class(x) for x in d]
    det = (1, frozenset())
    for c in cl:
        det = cls_mul(det, c)
    primes = {2}
    for c in cl:
        primes |= c[1]
    return cl, det, primes


def hasse_invariant(cl, p):
    """c_p = prod_{i<j} (a_i,a_j)_p = prod_j (a_1...a_{j-1}, a_j)_p."""
    h, prod = 1, (1, frozenset())
    for c in cl:
        h *= hilbert(prod, c, p)
        prod = cls_mul(prod, c)
    return h


def equivalent(d1, d2):
    """Hasse-Minkowski: same dimension, signature, determinant square class, Hasse invariants at all p."""
    if len(d1) != len(d2) or sum(1 for x in d1 if x < 0) != sum(1 for x in d2 if x < 0):
        return False
    c1, det1, P1 = hasse_data(d1)
    c2, det2, P2 = hasse_data(d2)
    if det1 != det2:
        return False
    return all(hasse_invariant(c1, p) == hasse_invariant(c2, p) for p in P1 | P2)


def check_forms():
    section('F. #158 rational equivalence of Descartes, Wilker and Lorentz forms in dimension n')
    # explicit 2x2 blocks
    def congr(Pm, Dg):
        return [[sum(Pm[k][i] * Dg[k][l] * Pm[l][j] for k in range(2) for l in range(2)) for j in range(2)] for i in range(2)]
    assert congr([[1, 1], [1, -1]], [[1, 0], [0, 1]]) == [[2, 0], [0, 2]]
    assert congr([[Fr(3, 2), Fr(1, 2)], [Fr(1, 2), Fr(3, 2)]], [[-1, 0], [0, 1]]) == [[-2, 0], [0, 2]]
    # explicit P with P^T Q_L P = Q_W for even n (built from the blocks and the paper's own W0)
    for n in (2, 4, 6, 8, 10):
        m = n + 2
        QL = [[(-1 if i == j == 0 else (1 if i == j else 0)) for j in range(m)] for i in range(m)]
        QW = [[0] * m for _ in range(m)]
        QW[0][1] = QW[1][0] = -4
        for i in range(2, m):
            QW[i][i] = 2
        # Q_W = W0^T-congruent to diag(-2, 2, 2,...): W0 maps; build B with B^T diag(-1,1,..) B = diag(-2,2,..)
        B = [[Fr(0)] * m for _ in range(m)]
        B[0][0], B[0][1], B[1][0], B[1][1] = Fr(3, 2), Fr(1, 2), Fr(1, 2), Fr(3, 2)
        for t in range(2, m, 2):
            B[t][t], B[t][t + 1], B[t + 1][t], B[t + 1][t + 1] = 1, 1, 1, -1
        # (x0,x1) -> (u,v) with -8 x0 x1 = -2u^2 + 2v^2 : u = x0 + x1, v = x0 - x1 ... check numerically below
        C = [[Fr(0)] * m for _ in range(m)]
        C[0][0], C[0][1], C[1][0], C[1][1] = 1, 1, -1, 1   # u = x0 + x1, v = -x0 + x1  -> -2u^2+2v^2 = -8 x0 x1
        for i in range(2, m):
            C[i][i] = 1
        Pm = [[sum(B[i][k] * C[k][j] for k in range(m)) for j in range(m)] for i in range(m)]
        lhs = [[sum(Pm[k][i] * QL[k][l] * Pm[l][j] for k in range(m) for l in range(m)) for j in range(m)] for i in range(m)]
        assert lhs == QW, n
    print('(a) <2,2> ~ <1,1> via [[1,1],[1,-1]]; <-2,2> ~ <-1,1> via [[3/2,1/2],[1/2,3/2]]; an explicit rational P'
          ' with P^T Q_L P = Q_W verified for n = 2,4,6,8,10.')
    nmax = 150 if SLOW else 40
    for n in range(2, nmax + 1):
        m = n + 2
        QD = [[Fr(int(i == j)) - Fr(1, n) for j in range(m)] for i in range(m)]
        QW = [[Fr(0)] * m for _ in range(m)]
        QW[0][1] = QW[1][0] = Fr(-4)
        for i in range(2, m):
            QW[i][i] = Fr(2)
        # Helmert basis (1,-1,0..), (1,1,-2,0..), ... and the all-ones vector: Q_D-orthogonal, so
        # Q_D ~ diag(k(k+1), k=1..n+1; Q_D(1) = -2(n+2)/n)   (independent of the paper's Lemma 6.6)
        dD = [Fr(k * (k + 1)) for k in range(1, m)] + [Fr(-2 * m, n)]
        if n <= 30:
            dG = diag_form(QD)
            assert equivalent(dD, dG) and len(dG) == m
        dW = diag_form(QW)
        dL = [Fr(-1)] + [Fr(1)] * (m - 1)
        k2 = any(n == 2 * k * k for k in range(1, 20))
        odd2 = any(n == (2 * k - 1) ** 2 for k in range(1, 20))
        assert equivalent(dW, dL) == (n % 2 == 0), n
        assert equivalent(dD, dL) == k2, n
        assert equivalent(dD, dW) == (k2 or odd2), n
    print('(b) Hasse-Minkowski (Q_D via a Helmert basis, cross-checked by elimination for n<=30; Hilbert symbols at 2, odd primes, infinity) for'
          ' n=2..%d: Q_W~Q_L iff n even; Q_D~Q_L iff n=2k^2; Q_D~Q_W iff n=2k^2 or (2k-1)^2 (the paper\'s Thm 6.3).' % nmax)


# =====================================================================================================
# G. #147/#148  {x,2x,3x}: f(k), g(k), sigma(1,2,3) (2002_04 §4)
# =====================================================================================================
def smooth_list(count):
    lim = 1
    while True:
        D = sorted(2 ** i * 3 ** j for i in range(int(log(lim, 2)) + 2) for j in range(int(log(lim, 3)) + 2)
                   if 2 ** i * 3 ** j <= lim)
        if len(D) >= count + 2:
            return D
        lim *= 4


def exponents(x):
    i = j = 0
    while x % 2 == 0:
        x //= 2
        i += 1
    while x % 3 == 0:
        x //= 3
        j += 1
    return i, j


def f_dp(k, D):
    """exact f(k) by column DP with a certificate (an explicit hitting set)."""
    pts = set(exponents(D[t]) for t in range(k))
    ncol = max(i for i, _ in pts) + 1
    h = [sum(1 for (i, j) in pts if i == c) for c in range(ncol)]
    # states: subset S of column c (bitmask over j < h[c]); dp[S] = (cost, back-pointer)
    dp = [{S: (bin(S).count('1'), None) for S in range(1 << h[0])}]
    for c in range(ncol - 1):
        hi, hn = h[c], h[c + 1]
        byR = {}
        for S, (cost, _) in dp[c].items():
            R = 0
            for j in range(hn):
                if j + 1 < hi and not (S >> j) & 1 and not (S >> (j + 1)) & 1:
                    R |= 1 << j
            if R not in byR or cost < byR[R][0]:
                byR[R] = (cost, S)
        sos = [None] * (1 << hn)          # subset-minimum transform: sos[T] = min over R subset of T
        for R, v in byR.items():
            sos[R] = v
        for bit in range(hn):
            for T in range(1 << hn):
                if (T >> bit) & 1:
                    u_ = sos[T ^ (1 << bit)]
                    if u_ is not None and (sos[T] is None or u_[0] < sos[T][0]):
                        sos[T] = u_
        dp.append({T: (sos[T][0] + bin(T).count('1'), sos[T][1]) for T in range(1 << hn)})
    S = min(dp[-1], key=lambda s: dp[-1][s][0])
    val = dp[-1][S][0]
    chosen, c = [], ncol - 1
    while c >= 0:
        chosen += [(c, j) for j in range(h[c]) if (S >> j) & 1]
        S = dp[c][S][1]
        c -= 1
    hs = set(chosen)
    assert len(hs) == val
    for (i, j) in pts:  # certificate: every L inside Delta(k) is hit
        if (i + 1, j) in pts and (i, j + 1) in pts:
            assert {(i, j), (i + 1, j), (i, j + 1)} & hs
    return val


def f_bruteforce(k, D):
    pts = [exponents(D[t]) for t in range(k)]
    P = set(pts)
    Ls = [((i, j), (i + 1, j), (i, j + 1)) for (i, j) in pts if (i + 1, j) in P and (i, j + 1) in P]
    best = [len(pts)]

    def rec(idx, chosen):
        if len(chosen) >= best[0]:
            return
        while idx < len(Ls) and set(Ls[idx]) & chosen:
            idx += 1
        if idx == len(Ls):
            best[0] = len(chosen)
            return
        for q in Ls[idx]:
            rec(idx + 1, chosen | {q})
    rec(0, frozenset())
    return best[0]


def g_values(k, D):
    S = set(exponents(D[t]) for t in range(k))
    allc, inL = [0, 0, 0], [0, 0, 0]
    for (i, j) in S:
        r = (i - j) % 3
        allc[r] += 1
        if ((i + 1, j) in S and (i, j + 1) in S) or ((i - 1, j) in S and (i - 1, j + 1) in S) or \
                ((i, j - 1) in S and (i + 1, j - 1) in S):
            inL[r] += 1
    return min(allc), min(inL)


def check_x2x3x():
    section('G. #147/#148 {x,2x,3x}: exact f(k), the f=g guess, and sigma(1,2,3) (2002_04 Thms 2-3)')
    KF = 200 if SLOW else 80
    KMAX = 4000
    D = smooth_list(KMAX + 2)
    f = {k: f_dp(k, D) for k in range(1, KF + 1)}
    for k in range(1, 31):
        assert f_bruteforce(k, D) == f[k], k
    table2 = [0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 6, 7, 7, 7, 8, 8]
    diff = [k for k in range(1, 26) if f[k] != table2[k - 1]]
    assert diff == [24] and f[24] == 7
    print('(a) exact f(k) for k<=%d (column DP with explicit hitting-set certificates; brute force agrees for k<=30).'
          ' Table 2 agrees except f(24)=7 (printed 8).' % KF)
    gall, gstrict = {}, {}
    for k in range(1, KF + 1):
        gall[k], gstrict[k] = g_values(k, D)
    bad = [k for k in range(1, KF + 1) if f[k] < gstrict[k]]
    assert bad[0] == 45 and f[45] == 14 and gstrict[45] == 15 and gall[45] == 15
    assert all(f[k] <= gstrict[k] for k in range(1, KF + 1))
    print('(b) f(k) < g(k) first at k=45 (f=14, g=15 under any reading: min_j |G_j| = 15 and also 15 after dropping'
          ' points in no L); all k<=%d with f<g: %s' % (KF, bad))
    # sigma bounds; U(k) = min_j |G_j cap Delta(k)| >= f(k) for all k, and <= k/3
    getcontext().prec = 40
    U, cnt = {}, [0, 0, 0]
    for t in range(KMAX):
        i, j = exponents(D[t])
        cnt[(i - j) % 3] += 1
        U[t + 1] = min(cnt)
    dd = lambda k: Dm(1) / Dm(D[k - 1]) - Dm(1) / Dm(D[k])
    up = sum(Dm(f[k]) * dd(k) for k in range(1, KF + 1)) + sum(Dm(U[k]) * dd(k) for k in range(KF + 1, KMAX + 1))
    m = KMAX + 1
    up += (Dm(m) / Dm(D[m - 1]) + Dm(3) - sum(Dm(1) / Dm(D[t]) for t in range(m))) / 3   # tail with f(k) <= k/3
    up /= 3
    low = (sum(Dm(f[k]) * dd(k) for k in range(1, KF)) + Dm(f[KF]) / Dm(D[KF - 1])) / 3
    assert up < Dm('0.1990389')
    L50 = (sum(Dm(f[k]) * dd(k) for k in range(1, 50)) + Dm(f[50]) / Dm(D[49])) / 3
    gsum = sum(Dm(gstrict[k] if k <= KF else U[k]) * dd(k) for k in range(1, KMAX + 1)) / 3
    print('(c) rigorous: %s <= sigma(1,2,3) <= %s  (< printed lower bound 0.1990389, so Theorem 3 is false).'
          % (str(low)[:12], str(up)[:12]))
    print('    the paper\'s own inequality (5) with M=50 and the true f gives only %s; summing g (k<=KF) and min_j|G_j| (k>KF) instead of f gives'
          ' %s, not the printed 0.199680516.' % (str(L50)[:12], str(gsum)[:10]))
    print('    C run (scratch v06_fk.c, same DP, k<=330): sigma in [0.199034243431, 0.199034245049].')


def main():
    check_aldous()
    check_cards()
    check_window()
    check_rho()
    check_apollonian()
    check_forms()
    check_x2x3x()
    print('\nV-06 checks: ALL PASSED%s' % (' (slow mode)' if SLOW else ''))


if __name__ == '__main__':
    main()
