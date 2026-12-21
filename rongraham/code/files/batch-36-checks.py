#!/usr/bin/env python3
"""Reader computations for batch 36 (2012-14): mis_17_bases, pre_hat_game, 2013_01_descent, 2013_03_Egyptian,
2013_06_bisectors, 2013_07_irregularities, 2013_08_folding, 2013_09_petals, mis_18_digits, 2014_01_unrolling.

Plain python3, standard library only.  Run all blocks:   python3 batch-36-checks.py
Run one block:  python3 batch-36-checks.py 13_01   (block names: bases hat 13_01 13_03 13_06 13_07 13_08 13_09 digits 14_01)
Ends with the line  ALL BATCH-36 CHECKS PASSED  (exit code 0).
"""
import sys, math, itertools, random, time, cmath
from fractions import Fraction as F
from functools import lru_cache

BLOCKS = {}
def block(name):
    def deco(f):
        BLOCKS[name] = f
        return f
    return deco

def say(*a):
    print("  ", *a)

# ---------------------------------------------------------------------------------------------------------- mis_17
def digits(n, b):
    if n == 0: return [0]
    out = []
    while n: out.append(n % b); n //= b
    return out[::-1]

def split_sums(ds, b):
    """all values obtained by inserting plus signs into the digit string ds (base b)"""
    res = set()
    L = len(ds)
    def rec(i, acc):
        if i == L:
            res.add(acc); return
        v = 0
        for j in range(i, L):
            v = v * b + ds[j]
            rec(j + 1, acc + v)
    rec(0, 0)
    return res

def one_step(n, b):           # n can be brought to a single digit in one step (or is one)
    return n < b or sum(digits(n, b)) < b

def two_step(n, b):
    if one_step(n, b): return True
    ds = digits(n, b); L = len(ds)
    found = False
    def rec(i, acc):
        nonlocal found
        if found: return
        if i == L:
            if one_step(acc, b): found = True
            return
        v = 0
        for j in range(i, L):
            v = v * b + ds[j]
            rec(j + 1, acc + v)
            if found: return
    rec(0, 0)
    return found

def steps(n, b, cap=4):
    if n < b: return 0
    if one_step(n, b): return 1
    if two_step(n, b): return 2
    # three steps: is there a one-step image that is two-step?
    ds = digits(n, b)
    for v in sorted(split_sums(ds, b)):
        if v != n and two_step(v, b): return 3
    return 4

@block("bases")
def check_bases():
    print("== mis_17_bases  Butler-Graham-Stong, collapsing numbers")
    # Theorem 5 (base 2): n goes to 2^k (k least with 2^k >= m = popcount) in one step, except n = 31
    bad = []
    for n in range(1, 1 << 14):
        m = bin(n).count("1")
        t = 1
        while t < m: t *= 2
        if t not in split_sums(digits(n, 2), 2): bad.append(n)
    say("base 2, n < 2^14: numbers NOT taken to the next power of 2 in one step:", bad)
    assert bad == [31]
    assert all(two_step(n, 2) for n in range(1, 1 << 14))
    # Theorem 2 (base 3): exactly eleven numbers need three steps.  Exhaustive for n < 3^12 = 531441 (covers all 11).
    t0 = time.time()
    exc = [n for n in range(1, 3 ** 12) if not two_step(n, 3)]
    printed = [1781, 3239, 3887, 11177, 14821, 33047, 41065, 43981, 98657, 131461, 393901]
    say("base 3, n < 3^12: numbers needing more than two steps:", exc, "(%.0fs)" % (time.time() - t0))
    assert exc == printed
    assert all(steps(n, 3) == 3 for n in printed)
    say("printed base-3 expansions:", all("".join(map(str, digits(n, 3))) == s for n, s in zip(printed,
        ["2102222", "11102222", "12022222", "120022222", "202022221", "1200022222", "2002022221", "2020022221",
         "12000022222", "20200022221", "202000022221"])))
    # Gardner's birthdate 10211914 in base 10: unique two-step collapse
    vs = sorted(v for v in split_sums(digits(10211914, 10), 10) if one_step(v, 10))
    say("10211914: intermediate values v (n -> v -> one digit):", vs)
    assert len(vs) == 1
    # 387420487 = 2...21 (base 3): two-step collapses go only through 3^17
    n = 387420487
    assert digits(n, 3) == [2] * 17 + [1] and sum(digits(n, 3)) == 35
    vs = sorted(v for v in split_sums(digits(n, 3), 3) if one_step(v, 3))
    say("387420487: two-step intermediates:", vs, "= 3^17?", vs == [3 ** 17])
    assert vs == [3 ** 17]
    # Lemma 1 / Observation 7 (b >= 4): 3b^2-b-1 = 2(b-2)(b-1)_b and 20..0(b-2)(b-1)_b need three steps.
    # The paper's Observation 7 says "takes two steps" -- it is three.
    for b in (4, 5, 6, 7, 10):
        assert all(steps(n, b) <= 2 for n in range(1, 3 * b * b - b - 1))
        assert steps(3 * b * b - b - 1, b) == 3
        for z in range(0, 4):
            n = 2 * b ** (z + 2) + (b - 2) * b + (b - 1)      # 2 0^z (b-2)(b-1) in base b
            assert steps(n, b) == 3, (b, z)
    say("b = 4,5,6,7,10: all n < 3b^2-b-1 take <= 2 steps; 3b^2-b-1 and 2 0^z (b-2)(b-1) (z<=3) take exactly 3")
    # Theorem 3 spot check: base 4, all n < 4^7 take at most 3 steps
    assert all(steps(n, 4) <= 3 for n in range(1, 4 ** 6))
    say("base 4: every n < 4^6 collapses in <= 3 steps")
    # the counting inequalities in the proofs
    assert min(k for k in range(1, 30) if all(j * (j + 1) < 2 ** (j - 1) for j in range(k, 40))) == 7
    assert 2 * 6 * 7 <= (3 ** 5 + 3) / 2 and not 2 * 5 * 6 <= (3 ** 4 + 3) / 2
    assert 2 * 6 * 7 + 4 <= 3 ** 5 / 2 and 2 * 7 * 8 <= (3 ** 5 + 1) / 2 and not 2 * 6 * 7 <= (3 ** 4 + 1) / 2
    assert F(2, 3) ** 2 < F(1, 2) and F(3, 4) ** 4 < F(1, 3)
    say("proof inequalities (k(k+1)<2^(k-1) from k=7; base-3 thresholds k=6,6,7; (2/3)^2<1/2, (3/4)^4<1/3): ok")

# ---------------------------------------------------------------------------------------------------------- hat game
class P:  # polynomials in p with Fraction coefficients (dict degree->coef)
    def __init__(s, c=None): s.c = {k: v for k, v in (c or {}).items() if v}
    @staticmethod
    def x(): return P({1: F(1)})
    @staticmethod
    def const(a): return P({0: F(a)})
    def __add__(s, o):
        o = o if isinstance(o, P) else P.const(o); r = dict(s.c)
        for k, v in o.c.items(): r[k] = r.get(k, 0) + v
        return P(r)
    __radd__ = __add__
    def __neg__(s): return P({k: -v for k, v in s.c.items()})
    def __sub__(s, o): return s + (-(o if isinstance(o, P) else P.const(o)))
    def __rsub__(s, o): return P.const(o) - s
    def __mul__(s, o):
        o = o if isinstance(o, P) else P.const(o); r = {}
        for a, u in s.c.items():
            for b, v in o.c.items(): r[a + b] = r.get(a + b, 0) + u * v
        return P(r)
    __rmul__ = __mul__
    def __pow__(s, e):
        r = P.const(1)
        for _ in range(e): r = r * s
        return r
    def __call__(s, t): return sum(v * t ** k for k, v in s.c.items())
    def __eq__(s, o): return (s - o).c == {}

def strat_table(choices):
    """3-hat strategy from a table indexed by white-set bitmask (bit i = hat i+1 white); returns 0-based hat"""
    return lambda mask: choices[mask] - 1

TABLE1 = {0: 1, 1: 1, 2: 3, 3: 1, 4: 2, 5: 2, 6: 3, 7: 1}   # Table 1 (any -> 1 for the monochromatic cases)
TABLE3 = {0: 1, 1: 2, 2: 1, 3: 1, 4: 3, 5: 2, 6: 3, 7: 1}   # Table 3

def recursive_strategy(table, shift, N, dual=False):
    """S1-type (shift 2: next window starts at the 3rd hat) or S2-type (shift 3) strategy on N visible hats.
    Input: partner's hats as a tuple of 0/1 (1 = white).  Output: index of own hat (may be >= N = 'beyond')."""
    def f(h):
        s = 0
        while s + 3 <= N:
            w = h[s:s + 3]
            if dual: w = tuple(1 - x for x in w)
            if sum(w) in (0, 3):
                s += shift; continue
            mask = w[0] | w[1] << 1 | w[2] << 2
            return s + table[mask] - 1
        return N  # beyond the visible window: an independent hat
    return f

def win_prob(f1, f2, N, p):
    """exact P(both point at white) when each player sees the partner's first N hats (pointing at hat >= N is a
    fresh independent hat).  O(2^N N) via the factorisation over (i, j) = (hat chosen by 1, hat chosen by 2)."""
    # A[i][j] = sum over h1 with f2(h1)=j and h1[i]=1 of P(h1);  B[i][j] = sum over h2 with f1(h2)=i and h2[j]=1
    q = 1 - p
    A = {}; B = {}
    for bits in range(1 << N):
        h = tuple((bits >> t) & 1 for t in range(N))
        w = sum(h); pr = p ** w * q ** (N - w)
        j = f2(h)
        for i in range(N + 1):
            hi = h[i] if i < N else None
            A[(i, j)] = A.get((i, j), 0) + pr * (p if hi is None else hi)
        i = f1(h)
        for j in range(N + 1):
            hj = h[j] if j < N else None
            B[(i, j)] = B.get((i, j), 0) + pr * (p if hj is None else hj)
    # if both point beyond, the two fresh hats are independent: A includes factor p, B includes p -> correct.
    # but the same 'beyond' index for player 1 and player 2 refer to different heads, so the product is right.
    return sum(A[k] * B.get(k, 0) for k in A)

@block("hat")
def check_hat():
    print("== pre_hat_game  Buhler-Freiling-Graham-Kariv-van Alten-Yeroshkin, cooperative hat game")
    p = P.x(); q = 1 - p
    VS0 = 3 * p ** 2 * q ** 4 + 6 * p ** 3 * q ** 3 + 8 * p ** 4 * q ** 2 + 4 * p ** 5 * q + p ** 6
    assert VS0 == 3 * p ** 2 - 6 * p ** 3 + 8 * p ** 4 - 6 * p ** 5 + 2 * p ** 6 and VS0(F(1, 2)) == F(22, 64)
    say("3-hat polynomial V_S0(p) identity and V_S0(1/2) = 22/64: ok")
    # exhaustive 3-hat game at p = 1/2 via best responses
    masks = range(8)
    def bit(m, i): return (m >> i) & 1
    best = 0; count = 0; besties = []
    for f1 in itertools.product(range(3), repeat=8):     # f1[w2] = hat chosen by player 1 when seeing w2
        tot = 0; mult = 1
        for w1 in masks:                                  # what player 2 sees
            scores = [sum(bit(w1, f1[w2]) * bit(w2, j) for w2 in masks) for j in range(3)]
            mx = max(scores); tot += mx; mult *= scores.count(mx)
        if tot > best: best, count = tot, mult
        elif tot == best: count += mult
    say("3 hats, p = 1/2: optimum %d/64, optimal (f1,f2) pairs = %d  (paper: 22/64, 972)" % (best, count))
    assert best == 22 and count == 972
    # the symmetric Table-1 strategy (with 'any' := hat 1) at general p
    T1 = strat_table(TABLE1)
    def V3(t1, t2, pv):
        tot = 0
        for w1 in masks:
            for w2 in masks:
                pr = pv ** (bin(w1).count("1") + bin(w2).count("1")) * (1 - pv) ** (6 - bin(w1).count("1") - bin(w2).count("1"))
                tot += pr * bit(w1, t1(w2)) * bit(w2, t2(w1))
        return tot
    for pv in (F(1, 3), F(1, 2), F(3, 4)):
        assert V3(T1, T1, pv) == VS0(pv)
    say("Table 1 strategy reproduces V_S0(p) at p = 1/3, 1/2, 3/4")
    # the four infinite strategies, formulas vs exact truncated computation (N = 16 hats visible)
    def VS1(t): return t * (1 + t + t ** 2 + 3 * t ** 3 - 3 * t ** 4 + t ** 5) / (2 + t + t ** 2 + t ** 3 - t ** 4)
    def VS2(t): return t * (1 - t + t ** 2 + t ** 3) / (2 - 3 * t + 3 * t ** 2)
    def VS3(t): return t * (1 + 5 * t - 10 * t ** 2 + 10 * t ** 3 - 5 * t ** 4 + t ** 5) / ((2 - 2 * t + t ** 2) * (1 + t) * (2 - t))
    def VS4(t): return t * (1 + 7 * t - 21 * t ** 2 + 35 * t ** 3 - 20 * t ** 4 - 14 * t ** 5 + 40 * t ** 6 - 48 * t ** 7 + 40 * t ** 8
                            - 22 * t ** 9 + 7 * t ** 10 - t ** 11) / ((1 - t + t ** 2) * (1 + t - t ** 2) * (2 - 2 * t + t ** 2) * (1 + t ** 2) * (1 + t) * (2 - t))
    for t in (F(1, 2),):
        assert VS1(t) == VS2(t) == VS3(t) == VS4(t) == F(7, 20)
    say("V_S1 = V_S2 = V_S3 = V_S4 = 7/20 at p = 1/2")
    N = 15
    for pv in (0.5, 1 / 3, 0.7):
        S1 = recursive_strategy(TABLE1, 2, N); S2 = recursive_strategy(TABLE1, 3, N)
        S3 = recursive_strategy(TABLE1, 2, N, dual=True); S4 = recursive_strategy(TABLE3, 2, N)
        got = [win_prob(S, S, N, pv) for S in (S1, S2, S3, S4)]
        want = [VS1(pv), VS2(pv), VS3(pv), VS4(pv)]
        say("p = %.3f exact(N=%d): %s  formulas: %s" % (pv, N, " ".join("%.6f" % g for g in got), " ".join("%.6f" % w for w in want)))
        for g, w in zip(got, want): assert abs(g - w) < 2e-3, (pv, g, w)
    # Lemma 2.2: V_{S^d}(p) = 2p - 1 + V_S(1-p): S3 = dual of S1
    for t in (F(1, 5), F(2, 7), F(3, 5)):
        assert VS3(t) == 2 * t - 1 + VS1(1 - t)
    say("Lemma 2.2: V_S3(p) = 2p-1+V_S1(1-p) identically (checked at 3 rationals)")
    # Theorem A: S1 best below 1/2, S3 best above (among S1..S4); S4 never above S2
    for i in range(1, 100):
        t = F(i, 100)
        vals = [VS1(t), VS2(t), VS3(t), VS4(t)]
        if t < F(1, 2): assert VS1(t) == max(vals)
        if t > F(1, 2): assert VS3(t) == max(vals)
    s4_above_s2 = [i for i in range(1, 100) if VS4(F(i, 100)) > VS2(F(i, 100))]
    say("Theorem A ordering on p = 0.01..0.99: ok; grid points where V_S4 > V_S2:", s4_above_s2[:5], "... (%d)" % len(s4_above_s2))
    # Theorem C (i),(ii) and the numbers in (iii)
    def UB(a, b):
        t = F(a, b); c = math.comb(b, a)
        return t - (1 - t) ** c * t if t <= F(1, 2) else t - t ** c * (1 - t)
    say("Theorem C(i/ii): V(1/2) <= %s, V(1/3) <= %.5f, V(2/3) <= %.5f; (iii) 81/224 = %.7f" % (UB(1, 2), UB(1, 3), UB(2, 3), 81 / 224))
    assert UB(1, 2) == F(3, 8) and abs(81 / 224 - 0.3616071) < 1e-7
    # Remark 5.2: limits from Theorem C at p = 1/b and (b-1)/b, and derivatives of V_S1 at 0, V_S3 at 1
    b = 10 ** 6
    up0 = 1 - (1 - 1 / b) ** b
    lo1 = 1 + (1 - 1 / b) ** b
    h = 1e-6
    d0 = VS1(h) / h; d1 = (1 - VS3(1 - h)) / h
    say("Remark 5.2: V'(0) in [%.4f, %.4f] (1/2, 1-1/e); V'(1) in [%.4f, %.4f] (1+1/e, 3/2)" % (d0, up0, lo1, d1))
    assert abs(d0 - 0.5) < 1e-4 and abs(up0 - (1 - 1 / math.e)) < 1e-5 and abs(lo1 - (1 + 1 / math.e)) < 1e-5 and abs(d1 - 1.5) < 1e-4

# ---------------------------------------------------------------------------------------------------------- 2013_01
# bivariate polynomials in (q, y) as dicts {(a,b): coef}; power series in z as lists of those
def padd(a, b):
    r = dict(a)
    for k, v in b.items(): r[k] = r.get(k, 0) + v
    return {k: v for k, v in r.items() if v}
def pmul(a, b):
    r = {}
    for (i, j), u in a.items():
        for (k, l), v in b.items(): r[(i + k, j + l)] = r.get((i + k, j + l), 0) + u * v
    return {k: v for k, v in r.items() if v}
def pscale(a, c): return {k: v * c for k, v in a.items() if v * c}
ONE = {(0, 0): 1}
def qint(n): return {(i, 0): 1 for i in range(n)}
def qfact(n):
    r = ONE
    for i in range(1, n + 1): r = pmul(r, qint(i))
    return r
def qbinom(n, k):
    # Gaussian binomial via recursion [n,k] = [n-1,k-1] + q^k [n-1,k]
    @lru_cache(None)
    def gb(n, k):
        if k < 0 or k > n: return ()
        if k == 0 or k == n: return ((0, 1),)
        a = dict(gb(n - 1, k - 1)); b = dict(gb(n - 1, k))
        r = dict(a)
        for e, v in b.items(): r[e + k] = r.get(e + k, 0) + v
        return tuple(sorted(r.items()))
    return {(e, 0): v for e, v in gb(n, k)}

def des(pi): return sum(1 for i in range(len(pi) - 1) if pi[i] > pi[i + 1])
def inv(pi): return sum(1 for i in range(len(pi)) for j in range(i + 1, len(pi)) if pi[i] > pi[j])
def maxdrop(pi): return max([i + 1 - v for i, v in enumerate(pi)] + [0])   # values 1..n

def perms(n): return itertools.permutations(range(1, n + 1))

@block("13_01")
def check_13_01():
    print("== 2013_01_descent  Chung-Graham, inversion-descent polynomials with bounded maxdrop")
    NMAX = 7
    data = {n: [(inv(p), des(p), maxdrop(p), p) for p in perms(n)] for n in range(NMAX + 1)}
    def A_n(n):
        r = {}
        for a, d, m, _ in data[n]: r[(a, d)] = r.get((a, d), 0) + 1
        return r
    def B_nk(n, k):
        r = {}
        for a, d, m, _ in data[n]:
            if m <= k: r[(a, d)] = r.get((a, d), 0) + 1
        return r
    ym1 = {(0, 1): 1, (0, 0): -1}
    for k in (1, 2, 3):
        G = [ONE] + [None] * (k + 1)
        for j in range(1, k + 2):
            t = pmul(qbinom(k + 1, j), {(j * (j - 1) // 2, 0): -1})
            for _ in range(j - 1): t = pmul(t, ym1)
            G[j] = t
        A = [A_n(n) for n in range(NMAX + 1)]
        AG = [{} for _ in range(NMAX + 1)]
        for i in range(NMAX + 1):
            for j in range(len(G)):
                if i + j <= NMAX: AG[i + j] = padd(AG[i + j], pmul(A[i], G[j]))
        Fk = AG[:k + 1] + [{}] * (NMAX - k)
        # B = F / G  (G[0] = 1)
        Bs = []
        for n in range(NMAX + 1):
            t = dict(Fk[n])
            for j in range(1, min(n, k + 1) + 1): t = padd(t, pscale(pmul(G[j], Bs[n - j]), -1))
            Bs.append(t)
        for n in range(NMAX + 1):
            assert Bs[n] == B_nk(n, k), (k, n)
    say("Theorem 2.1 (B_k = F_k/G_k for inv, des, maxdrop <= k): verified for k = 1,2,3, n <= %d" % NMAX)
    # k = 1 example and Corollary 2.2 consequences
    for n in range(1, NMAX + 1):
        cnt = {}
        for a, d, m, _ in data[n]:
            if m <= 1: cnt[a] = cnt.get(a, 0) + 1
        assert all(cnt.get(j, 0) == math.comb(n - 1, j) for j in range(n))
        cd = {}
        for a, d, m, _ in data[n]:
            if m <= 1: cd[d] = cd.get(d, 0) + 1
        assert all(cd.get(i, 0) == math.comb(n, 2 * i) for i in range(n))
    say("maxdrop <= 1: #(j inversions) = C(n-1,j) and #(i descents) = C(n,2i), n <= %d" % NMAX)
    # restricted Eulerian numbers <m,i>^j = #{pi in S_m: des = i, pi(m) = j}
    def R(m, i, j): return sum(1 for p in perms(m) if des(p) == i and p[-1] == j)
    def Rk(m, i, j, k): return sum(1 for p in perms(m) if des(p) == i and p[-1] == j and maxdrop(p) <= k)
    # Theorem 4.2: Q_k(u) = sum <k+1,i>^{j+1} u^{(k+1)i+j};  Q_k = u^k P_k; P_k from (13) of 2010_06 / Thm 3.1 here
    def eulerian(n):
        if n == 0: return [1]
        c = [0] * n
        for p in perms(n): c[des(p)] += 1
        return c
    def upoly_mul(a, b):
        r = {}
        for i, u in a.items():
            for j, v in b.items(): r[i + j] = r.get(i + j, 0) + u * v
        return {k: v for k, v in r.items() if v}
    def Qk(k, stretch=False, with_binom=True):
        K = k + 2 if stretch else k + 1
        tot = {}
        for j in range(k + 1):
            E = {K * i: c for i, c in enumerate(eulerian(k - j))}
            t = {0: 1}
            for _ in range(j): t = upoly_mul(t, {K: 1, 0: -1})
            s = {}
            for ss in range(j, k + 1):
                e = (k + 1 - ss) if stretch else (k - ss)
                s[e] = s.get(e, 0) + (math.comb(ss, j) if with_binom else 1)
            term = upoly_mul(upoly_mul(E, t), s)
            for e, v in term.items(): tot[e] = tot.get(e, 0) + v
        return {e: v for e, v in tot.items() if v}
    TABLE1 = {2: [1, 1, 2, 1, 1], 3: [1, 1, 2, 4, 4, 4, 4, 2, 1, 1], 4: [1, 1, 2, 4, 8, 11, 11, 14, 16, 14, 11, 11, 8, 4, 2, 1, 1]}
    for k in range(0, 5):
        Q = Qk(k)
        C = {(k + 1) * i + j: R(k + 1, i, j + 1) for i in range(k + 1) for j in range(k + 1)}
        C = {e: v for e, v in C.items() if v}
        assert Q == C, k
        if k in TABLE1:
            assert [Q.get(e, 0) for e in range(k, k + k * k + 1)] == TABLE1[k]
    say("Theorem 4.2 (all coefficients of Q_k are restricted Eulerian numbers) and Table 1: verified k <= 4")
    # erratum: the stretched polynomial needs C(s,j)
    for k in range(1, 5):
        want = {(k + 2) * i + j + 1: R(k + 1, i, j + 1) for i in range(k + 1) for j in range(k + 1)}
        want = {e: v for e, v in want.items() if v}
        assert Qk(k, stretch=True, with_binom=True) == want
        if k >= 2: assert Qk(k, stretch=True, with_binom=False) != want
    say("published erratum confirmed: the stretched Qbar_k needs the factor C(s,j) (without it: wrong for k = 2,3,4; k=1 unaffected)")
    # Theorem 4.3 (corrected form): Q_k(u)(1+...+u^k)^{n-k} = sum <n+1,i>^{n+1-k+j}_{[k]} u^{(k+1)i+j}
    for k in (1, 2, 3):
        for n in range(k, 6):
            lhs = Qk(k)
            for _ in range(n - k): lhs = upoly_mul(lhs, {e: 1 for e in range(k + 1)})
            rhs = {(k + 1) * i + j: Rk(n + 1, i, n + 1 - k + j, k) for i in range(n + 1) for j in range(k + 1)}
            rhs = {e: v for e, v in rhs.items() if v}
            assert lhs == rhs, (k, n)
            if n > k + 1:   # the printed form, without the exponent n-k, is wrong
                lhs1 = upoly_mul(Qk(k), {e: 1 for e in range(k + 1)})
                assert lhs1 != rhs
    say("Theorem 4.3 holds with (1+...+u^k)^(n-k) and lower index i (printed: exponent missing, index 'k'); k<=3, n<=5")
    # Section 5: symmetry and Table 5
    for k in range(0, 5):
        for i in range(k + 1):
            for j in range(k + 1):
                assert R(k + 1, i, j + 1) == R(k + 1, k - i, k - j + 1)
    left = [p for p in perms(5) if des(p) == 1 and p[-1] == 4 and maxdrop(p) <= 2]
    right = [p for p in perms(5) if des(p) == 2 and p[-1] == 5 and maxdrop(p) <= 2]
    T5L = ["12354", "12534", "13524", "15234", "25134", "35124", "51234"]
    T5R = ["32145", "42135", "21435", "31425", "14325", "43125", "41325"]
    assert sorted("".join(map(str, p)) for p in left) == sorted(T5L) and sorted("".join(map(str, p)) for p in right) == sorted(T5R)
    say("Section 5: C_k(i,j) = C_k(k-i,k-j) for k <= 4; Table 5 lists exactly the 7 + 7 permutations")
    # compare with 2012_03's restricted Eulerian numbers b(n,k,i) = #{pi in S_n: pi(k) = n, des = i}
    same = []; differ = []
    for n in range(3, 7):
        for k in range(1, n + 1):
            bvec = [sum(1 for p in perms(n) if p[k - 1] == n and des(p) == i) for i in range(n)]
            rvec = [R(n, i, k) for i in range(n)]
            (same if bvec == rvec else differ).append((n, k))
    assert all(k in (1, n) or n == 3 for n, k in same) and (4, 2) in differ
    say("2012_03's b(n,k,i) (pi(k)=n) and 2013_01's <n,i>^k (pi(n)=k) agree only for k = 1, n (and n = 3): different numbers")
    say("  e.g. n = 4, k = 2: b = %s, <4,i>^2 = %s" % ([sum(1 for p in perms(4) if p[1] == 4 and des(p) == i) for i in range(4)], [R(4, i, 2) for i in range(4)]))

# ---------------------------------------------------------------------------------------------------------- 2013_03
@block("13_03")
def check_13_03():
    print("== 2013_03_Egyptian  Graham, Paul Erdos and Egyptian fractions")
    assert F(2, 35) == F(1, 30) + F(1, 42) and F(2, 63) == F(1, 56) + F(1, 72)
    assert F(10, 73) == F(1, 11) + F(1, 22) + F(1, 1606)
    assert F(67, 2012) == F(1, 31) + F(1, 960) + F(1, 2138469) + F(1, 10670447077440)
    assert sum(F(1, x) for x in [6, 7, 8, 9, 10, 14, 15, 18, 20, 24, 28, 30]) == 1
    say("p.1 examples 2/35, 2/63, 10/73, 67/2012 and the 12-term representation of 1: ok")
    assert F(1, 1) * F(1, 2) + F(1, 1) * F(1, 3) + F(1, 2) * F(1, 3) == 1
    sq = [2, 3, 4, 5, 6, 15, 16, 36, 60, 180]
    s = sum(F(1, x * x) for x in sq)
    sq2 = [2, 3, 4, 5, 6, 15, 18, 36, 60, 180]
    say("p.7 squares as printed: sum = %s (not 1/2); with 18 for 16: %s" % (s, sum(F(1, x * x) for x in sq2)))
    assert s != F(1, 2) and sum(F(1, x * x) for x in sq2) == F(1, 2)
    J = [6, 21, 34, 46, 58, 77, 87, 114, 155, 215, 287, 391, 10, 22, 35, 51, 62, 82, 91, 119, 187, 221, 299, 689,
         14, 26, 38, 55, 65, 85, 93, 123, 203, 247, 319, 731, 15, 33, 39, 57, 69, 86, 95, 133, 209, 265, 323, 901]
    def nprimes(x):
        c = 0; d = 2
        while d * d <= x:
            while x % d == 0: x //= d; c += 1
            d += 1
        return c + (x > 1)
    bad = [x for x in J if nprimes(x) != 2 or any(x % (p * p) == 0 for p in range(2, 40))]
    sJ = sum(F(1, x) for x in J)
    J2 = [115 if x == 114 else x for x in J]
    say("Johnson table: entries not a product of two distinct primes:", bad, "; sum as printed =", sJ, "; with 115 for 114:", sum(F(1, x) for x in J2))
    assert bad == [114] and sum(F(1, x) for x in J2) == 1
    # Guo's counterexample: printed 'a1=2, a2=3, a4=4, a5..=11'; the sum n - 5/132 needs a2 = a3 = 3
    for n in range(2, 7):
        seq = [2, 3, 3, 4] + [11] * (11 * n - 16)
        assert len(seq) == 11 * n - 12 and sum(F(1, a) for a in seq) == n - F(5, 132)
        seq_pr = [2, 3, 4] + [11] * (11 * n - 15)
        assert sum(F(1, a) for a in seq_pr) == n - F(37, 132)
    # n = 2: cannot split into two parts with sums <= 1
    seq = [2, 3, 3, 4] + [11] * 6
    ok = any(sum(F(1, a) for a, b in zip(seq, mask) if b) <= 1 and sum(F(1, a) for a, b in zip(seq, mask) if not b) <= 1
             for mask in itertools.product((0, 1), repeat=len(seq)))
    say("Guo: {2,3,3,4,11^(11n-16)} sums to n-5/132 (n=2..6), and for n=2 admits no split into two parts <= 1:", not ok)
    assert not ok
    for n in range(2, 6):
        assert F(1, 2) + 2 * F(1, 3) + (5 * n - 6) * F(1, 5) == n - F(1, 30)
    say("example 2,3,3,5^(5n-6) sums to n - 1/30: ok")
    # Curtiss / Sylvester constant c0
    u = 1; vals = []
    for n in range(1, 9):
        vals.append(u ** (1 / 2 ** n) if n < 8 else math.exp(math.log(u) / 2 ** n)); u = u * (u + 1)
    say("u_n^(1/2^n) for u_1=1, u_{n+1}=u_n(u_n+1):", ["%.7f" % v for v in vals[-3:]], "(paper 1.264085)")
    assert abs(vals[-1] - 1.264085) < 1e-6
    # R_1(11/24) = 1/3, R_2(11/24) = 1/4 + 1/5
    t = F(11, 24)
    best = max((F(1, a) + F(1, b), a, b) for a in range(2, 60) for b in range(a + 1, 400) if F(1, a) + F(1, b) < t)
    assert best[1:] == (4, 5)
    say("R_2(11/24) = 1/4 + 1/5 (best strict under-approximation by two distinct unit fractions): ok")

# ---------------------------------------------------------------------------------------------------------- 2013_06
def mat(rows): return [[F(x) for x in r] for r in rows]
H = F(1, 2)
M = [mat([[H, 0, 0], [H, H, 0], [0, H, 1]]), mat([[H, H, 0], [0, H, 0], [H, 0, 1]]), mat([[1, 0, H], [0, H, 0], [0, H, H]]),
     mat([[1, H, 0], [0, H, H], [0, 0, H]]), mat([[H, 0, H], [H, 1, 0], [0, 0, H]]), mat([[H, 0, 0], [0, 1, H], [H, 0, H]])]
def mv(A, v): return [sum(A[i][j] * v[j] for j in range(3)) for i in range(3)]
def mm(A, B): return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]

@block("13_06")
def check_13_06():
    print("== 2013_06_bisectors  Butler-Graham, incenter subdivision is dense")
    # each M_i is column-stochastic -> maps the simplex x+y+z = pi into itself
    for A in M: assert all(sum(A[i][j] for i in range(3)) == 1 for j in range(3))
    # Observation 1: preimage formula
    for _ in range(200):
        a, b = sorted([random.random(), random.random()])
        t = sorted([a, b - a, 1 - b])
        al, be, ga = [F(x).limit_denominator(10 ** 6) for x in t]
        pre = [2 * al, 2 * be - 2 * al, al - be + ga]
        assert mv(M[0], pre) == [al, be, ga] and min(pre) >= 0
    say("Observation 1: M1^{-1}(a,b,c) = (2a, 2b-2a, a-b+c) is a preimage in P when a <= b <= c")
    # Observation 2: (3/4)|d|^2 - |M1 d|^2 = (2/3)(d_beta)^2 in the coordinates of the paper; we check the
    # contraction constant directly: max over directions d (sum 0) of |M_i d|/|d| = sqrt(3)/2
    for A in M:
        worst = 0
        for th in range(0, 3600):
            x = math.cos(th * math.pi / 1800); y = math.sin(th * math.pi / 1800)
            d = [x / math.sqrt(2) + y / math.sqrt(6), -x / math.sqrt(2) + y / math.sqrt(6), -2 * y / math.sqrt(6)]
            e = [sum(float(A[i][j]) * d[j] for j in range(3)) for i in range(3)]
            worst = max(worst, math.sqrt(sum(c * c for c in e)))
        assert abs(worst - math.sqrt(3) / 2) < 1e-6
    say("each M_i contracts the plane x+y+z=0 by exactly sqrt(3)/2 (Euclidean)")
    # M1 M2 M3 P: vertices (pi/4,pi/4,pi/2), (pi/8,pi/4,5pi/8), (pi/8,pi/8,3pi/4) (as sets of angles)
    A = mm(mm(M[0], M[1]), M[2])
    verts = [sorted(mv(A, v)) for v in ([1, 0, 0], [0, 1, 0], [0, 0, 1])]
    want = [sorted([F(1, 4), F(1, 4), F(1, 2)]), sorted([F(1, 8), F(1, 4), F(5, 8)]), sorted([F(1, 8), F(1, 8), F(3, 4)])]
    assert sorted(verts) == sorted(want)
    say("M1 M2 M3 P has vertices {1/4,1/4,1/2}, {1/8,1/4,5/8}, {1/8,1/8,3/4} (times pi): ok -> 1/6^3 of daughters have min angle >= pi/8")
    # self-similar triangles: daughters M_i t similar to t (equal as angle multisets).  Fixed ordered t: solve
    # M_i t = P t for each permutation matrix P (eigenvector of P^-1 M_i for eigenvalue 1, positive, sum 1)
    found = {}
    for i, A in enumerate(M):
        for perm in itertools.permutations(range(3)):
            Bm = [[A[r][c] - (1 if perm[r] == c else 0) for c in range(3)] for r in range(3)]
            # null vector of Bm (rank 2 expected): cross product of two independent rows
            for r1, r2 in ((0, 1), (0, 2), (1, 2)):
                u, v = Bm[r1], Bm[r2]
                w = [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]
                if any(w): break
            sw = sum(w)
            if sw == 0: continue
            t = [x / sw for x in w]
            if all(x > 0 for x in t) and all(sum(Bm[r][c] * t[c] for c in range(3)) == 0 for r in range(3)):
                found.setdefault(tuple(sorted(t)), set())
    for key in list(found):
        for order in set(itertools.permutations(key)):
            n_sim = sum(1 for A in M if sorted(mv(A, list(order))) == sorted(order))
            found[key].add(n_sim)
    say("triangles (angles/pi) with daughters similar to themselves -> number of such daughters:", {tuple(map(str, k)): sorted(v) for k, v in found.items()})
    assert set(found) == {(F(1, 5), F(2, 5), F(2, 5)), (F(2, 9), F(1, 3), F(4, 9))}
    assert found[(F(1, 5), F(2, 5), F(2, 5))] == {2} and found[(F(2, 9), F(1, 3), F(4, 9))] == {1}
    assert F(1, 5) + F(1, 5) + F(2, 5) != 1
    say("so the printed [pi/5, pi/5, 2pi/5] (angle sum 4pi/5) should be [pi/5, 2pi/5, 2pi/5] -- the same slip as 2010_12 p.7")

# ---------------------------------------------------------------------------------------------------------- 2013_07
@block("13_07")
def check_13_07():
    print("== 2013_07_irregularities  Graham, s(d) = O(d^3)")
    W = [(F(4, 7), F(7, 12)), (F(2, 7), F(5, 17)), (F(16, 17), F(1)), (F(1, 14), F(1, 13)), (F(8, 11), F(11, 15)),
         (F(5, 11), F(6, 13)), (F(1, 7), F(2, 13)), (F(14, 17), F(5, 6)), (F(3, 8), F(5, 13)), (F(11, 17), F(2, 3)),
         (F(3, 14), F(3, 13)), (F(15, 17), F(11, 12)), (F(1, 12), F(9, 17)), (F(0), F(1, 17)), (F(13, 17), F(4, 5)),
         (F(5, 16), F(6, 17)), (F(10, 17), F(11, 17))]
    def valid(xs, d=0):
        s = len(xs) - d
        return all(len({int(x * r) for x in xs[:r + d]}) == r for r in range(1, s + 1))
    # as printed, x13 in [1/12, 9/17); every choice fails at n = 13 unless x13 is in [6/13, 7/13), and at n = 14
    # unless x13 >= 1/2.  With [1/2, 9/17) every choice works.
    random.seed(1)
    pick = lambda Ws: [lo + (hi - lo) * F(random.randint(0, 9999), 10000) for lo, hi in Ws]
    fails = sum(1 for _ in range(2000) if not valid(pick(W)))
    W2 = list(W); W2[12] = (F(1, 2), F(9, 17))
    fails2 = sum(1 for _ in range(2000) if not valid(pick(W2)))
    say("Warmus's 17 intervals as printed (x13 in [1/12, 9/17)): random choices failing: %d/2000" % fails)
    say("with x13 in [1/2, 9/17): failures %d/2000; left endpoints valid: %s" % (fails2, valid([lo for lo, hi in W2])))
    assert fails > 1000 and fails2 == 0 and valid([lo for lo, hi in W2])
    # the parameters of the proof sketch
    for d in range(1, 50):
        t0 = 5000 * d ** 3; t1 = 3 * t0
        assert t1 + 1000 * d ** 2 <= 16000 * d ** 3
    say("t1 + 1000 d^2 <= 3*5000 d^3 + 1000 d^2 <= 16000 d^3: ok")
    # 1970 bound 4^((d+2)^2) vs the new 16000 d^3 crossing
    cross = next(d for d in range(1, 100) if 16000 * d ** 3 < 4 ** ((d + 2) ** 2))
    say("16000 d^3 < 4^((d+2)^2) already from d =", cross)

# ---------------------------------------------------------------------------------------------------------- 2013_08
def line_intersections(points, n, tol=9):
    dirs = [(math.cos(i * math.pi / n), math.sin(i * math.pi / n)) for i in range(n)]
    lines = {}
    for (x, y) in points:
        for i, (c, s) in enumerate(dirs):
            off = round(x * s - y * c, tol)     # line: s*X - c*Y = off
            lines[(i, off)] = (s, -c, x * s - y * c)
    L = list(lines.values()); keys = list(lines.keys())
    pts = set()
    out = []
    for a in range(len(L)):
        for b in range(a + 1, len(L)):
            if keys[a][0] == keys[b][0]: continue
            a1, b1, c1 = L[a]; a2, b2, c2 = L[b]
            det = a1 * b2 - a2 * b1
            X = (c1 * b2 - c2 * b1) / det; Y = (a1 * c2 - a2 * c1) / det
            k = (round(X, tol - 2) + 0.0, round(Y, tol - 2) + 0.0)
            if k not in pts:
                pts.add(k); out.append((X, Y))
    return out

@block("13_08")
def check_13_08():
    print("== 2013_08_folding  Butler-Demaine-Graham-Tachi, constructing points by folding and intersecting")
    for n in (3, 4, 5, 7, 9):
        t = math.tan(math.pi / n)
        A, B = (0, 0), (1, 0)
        def meet(P1, th1, P2, th2):
            (x1, y1), (x2, y2) = P1, P2
            c1, s1, c2, s2 = math.cos(th1), math.sin(th1), math.cos(th2), math.sin(th2)
            det = s1 * (-c2) - s2 * (-c1)
            r1 = x1 * s1 - y1 * c1; r2 = x2 * s2 - y2 * c2
            return ((r1 * (-c2) - r2 * (-c1)) / det, (s1 * r2 - s2 * r1) / det)
        C = meet(A, math.pi / n, B, (n - 1) * math.pi / n)
        D = meet(C, 0, B, math.pi / n)
        E = meet(D, (n - 1) * math.pi / n, A, 0)
        assert abs(C[0] - .5) < 1e-12 and abs(C[1] - t / 2) < 1e-12 and abs(D[0] - 1.5) < 1e-12 and abs(E[0] - 2) < 1e-12
    say("Lemma 2 construction of (2,0) via C = (1/2, tan(pi/n)/2), D = (3/2, .): ok for n = 3,4,5,7,9")
    # generation counts table (p.11)
    table = {3: [2, 4, 8, 20, 60, 204], 4: [2, 8, 39, 277], 5: [2, 14, 176], 6: [2, 22, 529], 8: [2, 44, 3239], 10: [2, 74, 18195]}
    for n, row in table.items():
        pts = [(0.0, 0.0), (1.0, 0.0)]
        got = [2]
        for k in range(1, len(row)):
            pts = line_intersections(pts, n)
            got.append(len(pts))
        say("n = %2d: generations %s  (paper %s)" % (n, got, row))
        assert got == row
    # the double-exponential bound.  From a(k+1) <= (n a(k))^2 / 2 the printed n^(2^(k+1)-2)/2^(2^k-1) is the exact
    # solution of the recursion with a(0) = 1; with a(0) = 2 (as stated) the iteration gives 2 n^(2^(k+1)-2).
    printed = lambda n, k: F(n ** (2 ** (k + 1) - 2), 2 ** (2 ** k - 1))
    derived = lambda n, k: 2 * n ** (2 ** (k + 1) - 2)
    for n in (3, 5, 8):
        a = F(2)
        for k in range(4):
            assert a == 2 ** (2 ** k) * printed(n, k) and a == derived(n, k)   # equality case of the recursion
            a = (n * a) ** 2 / 2
        assert printed(n, 0) == 1
    viol = [(n, k) for n, row in table.items() for k, a in enumerate(row) if a > printed(n, k)]
    assert all(a <= derived(n, k) for n, row in table.items() for k, a in enumerate(row))
    say("printed bound a_n(k) <= n^(2^(k+1)-2)/2^(2^k-1) (the recursion solved from a(0)=1) violated at", viol)
    say("  from a_n(0)=2 the recursion gives a_n(k) <= 2 n^(2^(k+1)-2), which all data satisfy")
    # consistency with origami rings (2012_04): n = 5 generator (1/2, tan(36)/2) = (phi-1) e^{i pi/5} in Z[zeta_5]
    phi = (1 + 5 ** .5) / 2
    z = complex(.5, .5 * math.sqrt(5 - 2 * 5 ** .5))
    assert abs(z - (phi - 1) * cmath.exp(1j * math.pi / 5)) < 1e-12
    say("n = 5 generator (1/2, sqrt(5-2sqrt5)/2) = (phi-1) e^{i pi/5}, a unit multiple of a root of unity: consistent with Z[zeta_5]")

# ---------------------------------------------------------------------------------------------------------- 2013_09
def flower_check(a, c, th):
    """b0 = -1 (unit circle as outer circle), petals a, b, c, d inside; return (b, d, lhs31, lhs32)"""
    Q = 2 * (a - 1) * (c - 1) * (1 + math.cos(th))
    den = (a - 1) * (c - 1) * (1 - math.cos(th))
    b = 1 + 2 * (a + c - 2 + math.sqrt(Q)) / den
    d = 1 + 2 * (a + c - 2 - math.sqrt(Q)) / den
    return b, d

def centre_on_unit(g, ang): r = 1 - 1 / g; return (r * math.cos(ang), r * math.sin(ang))

@block("13_09")
def check_13_09():
    print("== 2013_09_petals  Butler-Graham-Guettler-Mallows, four-petal interstice relation")
    random.seed(7)
    cnt = {1: 0, 2: 0}
    for _ in range(3000):
        a = 1 + 10 * random.random() + 1e-3; c = 1 + 10 * random.random() + 1e-3
        if c > a: a, c = c, a
        th = random.uniform(0.3, 2 * math.pi - 0.3)
        b, d = flower_check(a, c, th)
        if b <= 1 or d <= 1: continue
        # geometric verification: find centres of b and d tangent to unit circle (inside), a (at angle 0), c (at angle th)
        ca = centre_on_unit(a, 0); cc = centre_on_unit(c, th)
        okt = 0
        for g in (b, d):
            # centre on circle of radius 1-1/g, tangent externally to a and c
            R = 1 - 1 / g
            best = min(((abs(math.dist(centre_on_unit(g, t / 2000 * 2 * math.pi), ca) - (1 / a + 1 / g))
                         + abs(math.dist(centre_on_unit(g, t / 2000 * 2 * math.pi), cc) - (1 / c + 1 / g))), t) for t in range(2000))
            okt += best[0] < 5e-3 * (1 + 1 / g)
        if okt < 2: continue
        s = lambda x, y: math.sqrt(max(0.0, -x - y + x * y))   # <-1, x, y> = -x - y + xy
        e1 = s(a, b) - s(b, c) + s(c, d) - s(d, a)
        e2 = s(a, b) - s(b, c) - s(c, d) - s(d, a)
        if abs(e1) < 1e-8: cnt[1] += 1
        elif abs(e2) < 1e-8: cnt[2] += 1
        else: raise AssertionError((a, b, c, d))
    say("random four-petal flowers in the unit circle (b0 = -1): (3.1) held %d times, (3.2) %d times, never neither" % (cnt[1], cnt[2]))
    assert cnt[1] > 50 and cnt[2] > 50
    # interstice circle has bend sqrt<a,b,c> (Lemma 2.6) for positive bends: incircle of the centre triangle
    for _ in range(200):
        a, b, c = [random.uniform(.2, 5) for _ in range(3)]
        A, B, C = 1 / b + 1 / c, 1 / a + 1 / c, 1 / a + 1 / b
        s = (A + B + C) / 2
        r = math.sqrt((s - A) * (s - B) * (s - C) / s)
        assert abs(1 / r - math.sqrt(a * b + b * c + c * a)) < 1e-9
    say("Lemma 2.6 (orthogonal circle has bend sqrt<a,b,c>) for random positive triples: ok")
    # Figure 10 (read from the figure): centre 396, petals 84, 693, 777, 196, 525, 441 in cyclic order
    c0, cyc = 396, [84, 693, 777, 196, 525, 441]
    ang = 0
    for i in range(6):
        u, v = 1 / c0 + 1 / cyc[i], 1 / c0 + 1 / cyc[(i + 1) % 6]; w = 1 / cyc[i] + 1 / cyc[(i + 1) % 6]
        ang += math.acos((u * u + v * v - w * w) / (2 * u * v))
    roots = [math.sqrt(c0 * cyc[i] + c0 * cyc[(i + 1) % 6] + cyc[i] * cyc[(i + 1) % 6]) for i in range(6)]
    gap = min(abs(2 * sum(r for i, r in enumerate(roots) if m >> i & 1) - sum(roots)) for m in range(1, 63))
    say("Figure 10: the six petals close up around 396 (angle sum / 2pi = %.12f); best two-group split of the" % (ang / (2 * math.pi)))
    say("  six sqrt<b0,bi,bi+1> misses equality by %.3f (no split works); the <> are not squares (not an integral packing)" % gap)
    assert abs(ang / (2 * math.pi) - 1) < 1e-12 and gap > 1
    # the count table: G + quasi-G + anti-G = Eulerian in every row
    T = {10: (2, 2, 0, 0), 11: (2, 1, 1, 0), 12: (8, 4, 3, 1), 13: (8, 0, 8, 0), 14: (32, 14, 13, 5), 15: (57, 0, 47, 10),
         16: (185, 41, 89, 55), 17: (466, 6, 270, 190), 18: (1543, 168, 581, 794)}
    assert all(e == g + qg + ag for e, g, qg, ag in T.values())
    say("count table: rows add up (Eulerian = G + quasi-G + anti-G) for n = 10..18")
    # Descartes consequence b12 + b34 = b23 + b41 when (1.1) holds: algebraic, no check needed

# ---------------------------------------------------------------------------------------------------------- mis_18
@block("digits")
def check_digits():
    print("== mis_18_digits  'Tom Odda', sets of reals with few m-tuple sums")
    def middle_sum(n, m, k):
        c = [1]
        for _ in range(m):
            nc = [0] * (len(c) + n - 1)
            for i, v in enumerate(c):
                for j in range(n): nc[i + j] += v
            c = nc
        return sum(sorted(c, reverse=True)[:k]), c
    def N_of(X, m, k):
        cnt = {}
        for t in itertools.product(X, repeat=m): cnt[sum(t)] = cnt.get(sum(t), 0) + 1
        return sum(sorted(cnt.values(), reverse=True)[:k])
    viol = []; nonAP = []
    for n in (3, 4, 5):
        for m in (2, 3):
            ranks = m * (n - 1) + 1
            for k in range(1, ranks):
                bound, _ = middle_sum(n, m, k)
                for X in itertools.combinations(range(0, 9), n):
                    if X[0] != 0: continue
                    v = N_of(X, m, k)
                    if v > bound: viol.append((n, m, k, X))
                    diffs = {X[i + 1] - X[i] for i in range(n - 1)}
                    if v == bound and len(diffs) > 1: nonAP.append((n, m, k, X))
    say("upper bound (sum of k middle coefficients of (1+..+x^(n-1))^m) never exceeded (n<=5, m<=3, X in [0,8]):", not viol)
    assert not viol
    ex = sorted({(n, m, k) for n, m, k, X in nonAP})
    say("non-AP sets attaining the bound occur for (n,m,k) =", ex, "e.g.", [X for n, m, k, X in nonAP if (n, m, k) == (4, 2, 1)][:3])
    assert (4, 2, 1) in ex and all(m == 2 and k == 1 for n, m, k in ex)
    # the printed generating function ((1-x^(n+1))/(1-x))^m is off by one: for [n] = {0..n-1} it is (1-x^n)/(1-x)
    b_true, _ = middle_sum(3, 2, 1); b_printed, _ = middle_sum(4, 2, 1)
    say("n=3, m=2, k=1: true maximum %d = middle coeff of (1+x+x^2)^2; printed formula gives %d" % (b_true, b_printed))
    assert b_true == 3 and b_printed == 4 and max(N_of(X, 2, 1) for X in itertools.combinations(range(12), 3)) == 3
    # Stanley's theorem (Erdos-Moser) small check: n = 4, 5
    for n in (4, 5):
        nu, pi_ = (n - 1) // 2, n // 2
        poly = {0: 2}
        for i in list(range(1, nu + 1)) + list(range(1, pi_ + 1)):
            new = {}
            for e, v in poly.items():
                new[e] = new.get(e, 0) + v; new[e + i] = new.get(e + i, 0) + v
            poly = new
        A = list(range(-nu, pi_ + 1))
        sums = {}
        for r in range(n + 1):
            for S in itertools.combinations(A, r): sums[sum(S)] = sums.get(sum(S), 0) + 1
        assert max(sums.values()) == max(poly.values())
    say("Stanley/Erdos-Moser middle coefficient for A = {-nu..pi}, n = 4, 5: ok")

# ---------------------------------------------------------------------------------------------------------- 2014_01
def count_mono_aps(col, k):
    n = len(col); c = 0
    for d in range(1, (n - 1) // (k - 1) + 1):
        for a in range(0, n - (k - 1) * d):
            x = col[a]
            if all(col[a + t * d] == x for t in range(1, k)): c += 1
    return c

def leading_coeff(make, k, ns):
    """fit c n^2 + b n + a through (n, count) for n in ns (same residue class) and return c"""
    pts = [(n, count_mono_aps(make(n), k)) for n in ns]
    (x0, y0), (x1, y1), (x2, y2) = pts[:3]
    # Lagrange leading coefficient
    c = F(y0, (x0 - x1) * (x0 - x2)) + F(y1, (x1 - x0) * (x1 - x2)) + F(y2, (x2 - x0) * (x2 - x1))
    return c, pts

@block("14_01")
def check_14_01():
    print("== 2014_01_unrolling  Butler-Graham-Lu, unrolling residues to avoid progressions")
    s28 = "rrrBBrrrBBBBBBrrrrrrBBBrrBBB"
    assert len(s28) == 28
    tot = sum(1 for d in range(1, 14) for a in range(0, 28 - 2 * d))
    assert tot == 182 and count_mono_aps(s28, 3) == 28 and F(182, 4) == F(91, 2)
    assert s28[::-1] == s28.translate(str.maketrans("rB", "Br"))
    say("n = 28: 182 3-APs, the printed colouring has 28 monochromatic ones; reversal = colour swap")
    assert count_mono_aps("BBrrBBrr", 3) == 0 and all(count_mono_aps(c, 3) > 0 for c in itertools.product("rB", repeat=9))
    say("BBrrBBrr is 3-AP free and every 2-colouring of [9] has a monochromatic 3-AP (W(3;2) = 9)")
    # Observation 1
    for k in (3, 4, 5):
        for n in range(k, 40):
            l, a = divmod(n, k - 1)
            assert sum(1 for d in range(1, n) for s in range(n - (k - 1) * d)) == F((n - a) * (n - k + 1 + a), 2 * (k - 1))
    say("Observation 1 count (n-a)(n-k+1+a)/(2(k-1)): ok")
    # blow-up of the 28-colouring: 3/56 n^2 ; Theorem 3 (548 blocks): 117/2192 n^2
    blow = lambda base: (lambda n: "".join(ch * (n // len(base)) for ch in base))
    c28, pts = leading_coeff(blow(s28), 3, [28 * 8, 28 * 12, 28 * 16, 28 * 20])
    say("28-colouring blown up: leading coefficient", c28, "(paper 3/56)")
    assert c28 == F(3, 56)
    blocks = [28, 6, 28, 37, 59, 116, 116, 59, 37, 28, 6, 28]
    base548 = "".join(("r" if i % 2 == 0 else "B") * b for i, b in enumerate(blocks))
    assert len(base548) == 548
    c548, _ = leading_coeff(blow(base548), 3, [548 * 2, 548 * 4, 548 * 6])
    say("548-block colouring blown up: leading coefficient", c548, "(paper 117/2192 = %.6f)" % (117 / 2192))
    assert c548 == F(117, 2192)
    # unrolling the 28-colouring: n^2/16 (= random), not n^2/4 as printed
    unroll = lambda base: (lambda n: (base * (n // len(base) + 1))[:n])
    cu, _ = leading_coeff(unroll(s28), 3, [28 * 10, 28 * 14, 28 * 18])
    say("28-colouring unrolled: leading coefficient", cu, "= 1/16 (a quarter of all n^2/4 3-APs, i.e. random); the paper prints n^2/4")
    assert cu == F(1, 16)
    # Z_11 quadratic-residue colouring: no nontrivial monochromatic 4-AP whatever colour 0 gets
    QR = {x * x % 11 for x in range(1, 11)}
    for c0 in "rB":
        col = [c0] + ["r" if x in QR else "B" for x in range(1, 11)]
        for a in range(11):
            for d in range(1, 11):
                assert len({col[(a + t * d) % 11] for t in range(4)}) > 1
    say("Z_11 QR colouring: only trivial monochromatic 4-APs, 0 either colour")
    # base-11 'first nonzero digit' colouring: 1/72 n^2 monochromatic 4-APs (random 1/48)
    def col11(l):
        while l % 11 == 0: l //= 11
        return "r" if l % 11 in QR else "B"
    n = 1331 * 2
    cnt = count_mono_aps([col11(l) for l in range(1, n + 1)], 4)
    say("base-11 colouring of [1, %d]: %d monochromatic 4-APs, ratio to n^2 = %.5f (1/72 = %.5f)" % (n, cnt, cnt / n ** 2, 1 / 72))
    assert abs(cnt / n ** 2 - 1 / 72) < 0.0015
    # Table 1 (prime entries): coset colouring by r-th power residues, 0 arbitrary, longest run < k
    def ok_prime(p, r, k):
        if (p - 1) % r: return False
        # primitive root
        fac = []; m = p - 1; d = 2
        while d * d <= m:
            if m % d == 0:
                fac.append(d)
                while m % d == 0: m //= d
            d += 1
        if m > 1: fac.append(m)
        g = next(g for g in range(2, p) if all(pow(g, (p - 1) // f, p) != 1 for f in fac))
        cls = [None] * p
        x = 1
        for e in range(p - 1):
            cls[x] = e % r; x = x * g % p
        # longest cyclic run of consecutive residues in one class, 0 acting as a wildcard
        best = 0
        for c in range(r):
            run = 0; mx = 0
            seq = [cls[x] == c or x == 0 for x in range(p)]
            if all(seq): return False
            # cyclic: rotate so that seq[0] is False
            st = seq.index(False)
            for t in range(1, p + 1):
                if seq[(st + t) % p]: run += 1; mx = max(mx, run)
                else: run = 0
            best = max(best, mx)
        return best < k
    entries = {(4, 2): 11, (5, 2): 37, (6, 2): 139, (7, 2): 617, (8, 2): 1069, (9, 2): 3389, (10, 2): 11497, (11, 2): 17863,
               (12, 2): 58013, (13, 2): 136859, (4, 3): 97, (5, 3): 241, (6, 3): 1777, (7, 3): 7309, (8, 3): 34057,
               (3, 4): 37, (4, 4): 349, (5, 4): 2609, (4, 5): 751, (5, 5): 6011, (6, 5): 49391, (3, 6): 103, (4, 6): 3259,
               (5, 6): 14173, (4, 7): 1933, (5, 7): 30493, (6, 7): 317969}
    t0 = time.time()
    for (k, r), p in entries.items():
        assert ok_prime(p, r, k), (k, r, p)
        assert not ok_prime(p, r, k - 1) if k > 3 else True
    say("Table 1: %d prime entries verified (r | p-1, longest monochromatic run < k, = k-1)  (%.0fs)" % (len(entries), time.time() - t0))
    # are they the largest primes with the property? search r = 2 up to 6000
    def primes(N):
        s = bytearray([1]) * (N + 1); s[0] = s[1] = 0
        for i in range(2, int(N ** .5) + 1):
            if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
        return [i for i in range(N + 1) if s[i]]
    # r = 2 is provably finite: by Weil, sum_x chi(prod_{i in S}(x+i)) <= (|S|-1) sqrt p, so the number N of x with
    # x, x+1, ..., x+k-1 all quadratic residues satisfies 2^k N >= p - (k 2^(k-1) - 2^k + 1) sqrt p - k 2^(k-1).
    # Beyond the root P_k of that bound every prime has a run of k residues; below it we search exhaustively.
    def qr_ok(p, k):
        qr = bytearray(p)
        for x in range(1, (p + 1) // 2): qr[x * x % p] = 1
        best = 0
        for want in (1, 0):
            seq = [x == 0 or qr[x] == want for x in range(p)]
            st = seq.index(False); run = 0
            for t in range(1, p + 1):
                if seq[(st + t) % p]:
                    run += 1
                    if run > best: best = run
                else: run = 0
        return best < k
    proven = {}
    for k in (4, 5, 6):
        c = k * 2 ** (k - 1) - 2 ** k + 1
        Pk = next(P for P in range(3, 10 ** 6) if all(x - c * x ** .5 - k * 2 ** (k - 1) > 0 for x in (P, P + 1)))
        PR = primes(Pk + 1)
        works = [q for q in PR if q > 2 and qr_ok(q, k)]
        proven[k] = (Pk, max(works))
        assert max(works) == entries[(k, 2)]
    say("r = 2: QR colourings of Z_p have only trivial monochromatic k-APs for no prime beyond the table entry:",
        {k: "largest %d (all p <= %d searched; Weil covers p > %d)" % (v[1], v[0], v[0]) for k, v in proven.items()})
    # Theorem 6 on a small case: Z_11 x Z_11 -> 4 colours of Z_121 with no nontrivial monochromatic 4-AP
    QRc = lambda x: 0 if x in QR else 1
    for c0a in (0, 1):
        for c0b in (0, 1):
            def colz(z):
                x, y = divmod(z, 11)
                return ((c0a if x == 0 else QRc(x)), (c0b if y == 0 else QRc(y)))
            col = [colz(z) for z in range(121)]
            for a in range(121):
                for d in range(1, 121):
                    assert len({col[(a + t * d) % 121] for t in range(4)}) > 1
    say("Theorem 6 instance: product colouring of Z_121 (4 colours) has only trivial monochromatic 4-APs")
    # Z_12 three-colourings with only trivial monochromatic 3-APs.  In Z_12 the difference d = 6 gives a, a+6, a, which
    # unrolls to genuine 3-APs of [n] (difference 6 mod 12), so col(a) != col(a+6) is also required.
    good = []
    for col in itertools.product(range(3), repeat=12):
        if col[0] != 0: continue
        if all(len({col[a], col[(a + d) % 12], col[(a + 2 * d) % 12]}) > 1 for a in range(12) for d in range(1, 12)):
            good.append(col)
    # classes under x -> ux + v (u in {1,5,7,11}) and colour permutations
    def canon(c):
        best = None
        for u in (1, 5, 7, 11):
            for v in range(12):
                cc = [c[(u * x + v) % 12] for x in range(12)]
                relabel = {}; out = []
                for x in cc:
                    if x not in relabel: relabel[x] = len(relabel)
                    out.append(relabel[x])
                t = tuple(out)
                if best is None or t < best: best = t
        return best
    classes = {canon(c) for c in good}
    say("3-colourings of Z_12 (colour of x=0 normalised) with no monochromatic a,a+d,a+2d (d=1..11): %d, in %d affine/colour classes" % (len(good), len(classes)))
    assert good and len(classes) >= 1
    c12 = list(good[0]); cnt = count_mono_aps([c12[x % 12] for x in range(1, 12 * 40 + 1)], 3)
    say("  unrolled (n = 480): %d monochromatic 3-APs, n^2/48 = %.0f" % (cnt, 480 ** 2 / 48))
    assert abs(cnt / 480 ** 2 - 1 / 48) < 2e-3
    # the *-**-* pattern {a, a+2d, a+3d, a+5d} in Z_13
    found = 0
    for col in itertools.product((0, 1), repeat=12):
        okc = True
        for c0 in (0, 1):
            cc = (c0,) + col
            if any(len({cc[a], cc[(a + 2 * d) % 13], cc[(a + 3 * d) % 13], cc[(a + 5 * d) % 13]}) == 1 for a in range(13) for d in range(1, 13)):
                okc = False; break
        found += okc
    say("2-colourings of Z_13 (0 arbitrary) with no nontrivial monochromatic {a,a+2d,a+3d,a+5d}:", found)
    assert found > 0
    assert F(1, 2 * 14 * 5) == F(1, 140) and F(1, 140) / F(1, 10) == F(1, 14)
    say("1/140 n^2 = (1/14) of the n^2/10 patterns = 7.14%%; 1675/32768 = %.5f, 117/2192 = %.5f" % (1675 / 32768, 117 / 2192))

# ---------------------------------------------------------------------------------------------------------- main
if __name__ == "__main__":
    want = sys.argv[1:] or list(BLOCKS)
    t = time.time()
    for name in want:
        BLOCKS[name]()
    print("ALL BATCH-36 CHECKS PASSED (%s; %.0fs)" % (", ".join(want), time.time() - t))
