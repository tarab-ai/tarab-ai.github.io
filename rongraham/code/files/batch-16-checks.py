#!/usr/bin/env python3
"""Reader computations for batch 16 (1981_16, 1982_01 ... 1982_10, TM_deadlock).

Run:  python3 batch-16-checks.py            (well under a minute)
      python3 batch-16-checks.py slow       (adds the 25-card ESP deck, about 4 minutes, ~1 GB)
      python3 batch-16-checks.py 82_04      (only the checks whose name contains the argument)

Plain Python 3, standard library only.  Every block prints what it checked;
an AssertionError means a statement recorded in the notes is wrong.
The notes cite the blocks as `check_81_16`, `check_82_01`, ...
"""
import sys
import random
from fractions import Fraction as F
from math import comb, factorial, sqrt, pi, log, exp, gcd
from functools import lru_cache
from itertools import combinations, permutations, product

SLOW = 'slow' in sys.argv[1:]
ONLY = [a for a in sys.argv[1:] if a != 'slow']
random.seed(1982)
sys.setrecursionlimit(100000)


def section(name):
    print('\n' + '=' * 78)
    print(name)
    print('=' * 78)


# ---------------------------------------------------------------------------
# 1981_16  Diaconis-Graham, sequential experiments with feedback
# ---------------------------------------------------------------------------

@lru_cache(None)
def h_rec(c):
    """complete feedback, optimal: recursion (2.5)"""
    n = sum(c)
    if n == 0:
        return F(0)
    s = F(max(c), n)
    for i, ci in enumerate(c):
        if ci:
            d = list(c); d[i] -= 1
            s += F(ci, n) * h_rec(tuple(sorted(d)))
    return s


@lru_cache(None)
def d_rec(c):
    """complete feedback, worst case: the same recursion with min"""
    n = sum(c)
    if n == 0:
        return F(0)
    s = F(min(c), n)
    for i, ci in enumerate(c):
        if ci:
            d = list(c); d[i] -= 1
            s += F(ci, n) * d_rec(tuple(sorted(d)))
    return s


def h_closed(c):
    """Theorem 2, formula (2.6)"""
    n = sum(c); s = F(max(c))
    for i in product(*[range(ci + 1) for ci in c]):
        t = sum(i)
        if t == 0:
            continue
        m = max(i)
        if i.count(m) == 1:
            continue                      # max*(i) = 0 when the maximum is unique
        w = F(1)
        for ci, ii in zip(c, i):
            w *= comb(ci, ii)
        s += w / comb(n, t) * F(m, t)
    return s


def d_closed(c):
    """Theorem 4, with min*(i) = min(i) (mul(i) - 1)"""
    n = sum(c); s = F(min(c))
    for i in product(*[range(ci + 1) for ci in c]):
        t = sum(i)
        if t == 0:
            continue
        m = min(i)
        ms = m * (i.count(m) - 1)
        if ms == 0:
            continue
        w = F(1)
        for ci, ii in zip(c, i):
            w *= comb(ci, ii)
        s -= w / comb(n, t) * F(ms, t)
    return s


FACT = [factorial(i) for i in range(80)]


@lru_cache(None)
def N_cp(c, p):
    """N(c;p) of (3.5): arrangements of sum(c) distinguishable cards (c_k of type k)
    in which p_k given positions hold no card of type k (disjoint position sets)."""
    n = sum(c)
    poly = [1]
    for ck, pk in zip(c, p):
        f = [comb(pk, i) * comb(ck, i) * FACT[i] for i in range(min(ck, pk) + 1)]
        new = [0] * (len(poly) + len(f) - 1)
        for a, x in enumerate(poly):
            for b, y in enumerate(f):
                new[a + b] += x * y
        poly = new
    return sum((-1) ** j * FACT[n - j] * e for j, e in enumerate(poly) if j <= n)


def canon(c, p):
    z = sorted(zip(c, p))
    return tuple(x for x, _ in z), tuple(y for _, y in z)


def yes_no_solve(c0, mode='max'):
    """Yes/no feedback: recurrence (3.10).  Returns (value, memo) with memo[(c,p)] = E(c;p) N(c;p).
    mode: 'max' optimal, 'min' worst, 'greedy_best'/'greedy_worst' = always guess a most
    probable type, ties broken for/against the guesser."""
    memo = {}
    pick = max if mode in ('max', 'greedy_best') else min

    def EN(c, p):
        key = canon(c, p)
        if key in memo:
            return memo[key]
        c, p = key
        n = sum(c)
        if sum(p) >= n:
            memo[key] = 0
            return 0
        Ncp = N_cp(c, p)
        opts = []
        seen = set()
        for k in range(len(c)):
            if (c[k], p[k]) in seen:
                continue
            seen.add((c[k], p[k]))
            pk = list(p); pk[k] += 1; pk = tuple(pk)
            if c[k] == 0:                        # a type known to be exhausted: certain "no"
                opts.append((EN(c, pk), 0))
                continue
            ck = list(c); ck[k] -= 1; ck = tuple(ck)
            n_no = N_cp(c, pk); n_yes = c[k] * N_cp(ck, p)
            assert n_no + n_yes == Ncp           # (3.8) in its correct form
            val = 0
            if n_no:
                val += EN(c, pk)
            if n_yes:
                val += c[k] * EN(ck, p) + n_yes
            opts.append((val, n_yes))
        if mode in ('max', 'min'):
            best = pick(o[0] for o in opts)
        else:
            top = max(o[1] for o in opts)
            best = pick(o[0] for o in opts if o[1] == top)
        memo[key] = best
        return best

    z = tuple([0] * len(c0))
    v = EN(tuple(c0), z)
    return F(v, N_cp(tuple(sorted(c0)), z)), memo


def yes_no_options(c, p, memo):
    """[(E*N value of guessing k, number of arrangements answering yes)] for k = 0..r-1"""
    out = []
    for k in range(len(c)):
        pk = list(p); pk[k] += 1; pk = tuple(pk)
        if c[k] == 0:
            out.append((memo[canon(c, pk)], 0))
            continue
        ck = list(c); ck[k] -= 1; ck = tuple(ck)
        n_no = N_cp(*canon(c, pk)); n_yes = c[k] * N_cp(*canon(ck, p))
        val = 0
        if n_no:
            val += memo[canon(c, pk)]
        if n_yes:
            val += c[k] * memo[canon(ck, p)] + n_yes
        out.append((val, n_yes))
    return out


def brute_yes_no(c0, chooser):
    """Play a strategy against every arrangement of the multiset; chooser(c, p) -> type.
    Returns the exact expected number of correct guesses (independent check of the recurrence)."""
    deck = [k for k, ck in enumerate(c0) for _ in range(ck)]
    total = 0; count = 0
    for arr in set(permutations(deck)):
        c = list(c0); p = [0] * len(c0); hits = 0
        for card in arr:
            g = chooser(tuple(c), tuple(p))
            if g == card:
                hits += 1; c[g] -= 1
            else:
                p[g] += 1
        total += hits; count += 1
    return F(total, count)


def check_81_16():
    section('1981_16  sequential experiments with feedback (Diaconis-Graham)')
    # --- complete feedback: Theorems 1, 2, 4 and the quoted numbers
    for c in [(4, 4), (3, 3, 3), (2, 3), (1, 2, 3), (2, 2, 2, 2), (10, 10), (5, 5, 5, 5, 5)]:
        assert h_rec(tuple(sorted(c))) == h_closed(c)
        assert d_rec(tuple(sorted(c))) == d_closed(c)
    assert h_rec((4, 4)) == F(373, 70)
    print('Theorem 2 (2.6) and Theorem 4 agree with the recursions on 7 decks; lady tasting tea 373/70 =',
          float(F(373, 70)))
    print('h(3,3,3) = %.5f (printed 4.78690+), h(5^5) = %.5f (printed 8.64675+)'
          % (h_rec((3, 3, 3)), h_rec((5,) * 5)))
    print('d(3,3,3) = %.5f (printed 1.48690+), d(5^5) = %.5f (printed 2.29606+)'
          % (d_rec((3, 3, 3)), d_rec((5,) * 5)))
    assert abs(h_rec((3, 3, 3)) - 4.78690) < 1e-5 and abs(h_rec((5,) * 5) - 8.64675) < 1e-5
    assert abs(d_rec((3, 3, 3)) - 1.48690) < 1e-5 and abs(d_rec((5,) * 5) - 2.29606) < 1e-5
    for k in range(1, 12):                       # (2.3) exact form
        assert h_rec((k, k)) == k + F(1, 2) * (F(4 ** k, comb(2 * k, k)) - 1)
    e10 = h_rec((10, 10))
    print('10 red + 10 black: exact optimal expectation %s = %.4f; the paper prints 12.30, which is the'
          ' asymptotic k + sqrt(pi k)/2 - 1/2 = %.4f' % (e10, e10, 10 + sqrt(pi * 10) / 2 - 0.5))
    assert abs(e10 - 12.3377) < 1e-4
    # r = 2: min(c) - d = h - max(c)
    for a in range(1, 7):
        for b in range(a, 7):
            assert a - d_rec((a, b)) == h_rec((a, b)) - b
    # (2.7): distribution of the number T of returns to the line (c1 >= c2)
    for c1, c2 in [(3, 3), (4, 2), (5, 3), (6, 1), (4, 4)]:
        cnt = {}
        for ones in combinations(range(c1 + c2), c1):
            a, b = c1, c2; t = 0
            s = set(ones)
            for i in range(c1 + c2):
                if a == b:
                    t += 1                       # remaining counts equal: a tie
                if i in s:
                    a -= 1
                else:
                    b -= 1
            cnt[t] = cnt.get(t, 0) + 1
        for t in range(c2 + 1):
            formula = F(2 ** t * (c1 - c2 + t), c1 + c2 - t) * comb(c1 + c2 - t, c2 - t) / comb(c1 + c2, c1)
            assert F(cnt.get(t, 0), comb(c1 + c2, c1)) == formula, (c1, c2, t)
    print('(2.7) P(T = t) = 2^t (c1-c2+t)/(c1+c2-t) C(c1+c2-t, c2-t)/C(c1+c2, c1): exact on 5 decks')
    # Theorem 3 numerics
    M = {2: 0.5642, 3: 0.8463, 4: 1.0294, 5: 1.1630}
    print('Theorem 3 at k = r = 5: 5 + (pi/2) M_5 sqrt 5 = %.2f (paper: about 9.08; exact 8.65)'
          % (5 + pi / 2 * M[5] * sqrt(5)))
    assert abs(pi / 2 * M[2] - sqrt(pi) / 2) < 1e-4       # agrees with (2.3)
    # M_r = E max of r standard normals, by numerical integration of r x phi(x) Phi(x)^(r-1)
    def M_r(r, h=1e-3):
        from math import erf
        s = 0.0; x = -9.0
        while x < 9.0:
            s += r * x * exp(-x * x / 2) / sqrt(2 * pi) * (0.5 * (1 + erf(x / sqrt(2)))) ** (r - 1) * h
            x += h
        return s
    Mnum = {r: M_r(r) for r in (2, 3, 4, 5)}
    print('M_r numerically: %.4f %.4f %.4f %.4f (printed .564 .863 1.029 1.163; M_3 = 3/(2 sqrt pi) = %.4f)'
          % (Mnum[2], Mnum[3], Mnum[4], Mnum[5], 3 / (2 * sqrt(pi))))
    assert abs(Mnum[3] - 3 / (2 * sqrt(pi))) < 1e-4 and abs(Mnum[3] - 0.863) > 0.01
    assert abs(Mnum[2] - 0.564) < 1e-3 and abs(Mnum[4] - 1.029) < 1e-3 and abs(Mnum[5] - 1.163) < 1e-3
    # --- Table 1
    cards = "B R R B B B R B R R B R R R B B R B R B".split()
    guess = "B B B B R B R B R R R R B R B B B B R B".split()
    rem = {'R': 10, 'B': 10}; ps = []; hits = 0; ties = 0; agree = 0
    for cd, g in zip(cards, guess):
        ps.append(F(rem[g], rem['R'] + rem['B']))
        if rem['R'] == rem['B']:
            ties += 1
        else:
            agree += (g == ('R' if rem['R'] > rem['B'] else 'B'))
        hits += (cd == g); rem[cd] -= 1
    S = hits - sum(ps)
    tail = F(sum(comb(20, k) for k in range(14, 21)), 2 ** 20)
    print('Table 1: %d hits, %d ties, agrees with optimal on %d of %d, sum p_i = %.3f, S = %.2f,'
          ' S/sqrt5 = %.2f, P(Bin(20,1/2) >= 14) = %.3f' % (hits, ties, agree, 20 - ties, sum(ps), S, S / sqrt(5), tail))
    assert (hits, ties, agree) == (14, 7, 9) and abs(float(sum(ps)) - 11.049) < 5e-4 and abs(float(tail) - 0.058) < 5e-4
    # --- yes/no feedback
    for n in range(1, 8):                        # Theorems 5 and 6
        v, _ = yes_no_solve((1,) * n)
        assert v == sum(F(1, FACT[k]) for k in range(1, n + 1))
        w, _ = yes_no_solve((1,) * n, 'min')
        der = sum((-1) ** j * FACT[n] // FACT[j] for j in range(n + 1))
        assert w == 1 - F(der, FACT[n])
    print('Theorems 5, 6: deck 1..n, optimal = sum 1/k!, worst = 1 - D_n/n!  (n <= 7, exact)')
    # (3.8) and (3.9) as printed
    c, p = (2, 3, 1), (1, 0, 2)
    assert N_cp(c, (2, 0, 2)) == N_cp(c, p) - 2 * N_cp((1, 3, 1), p)          # correct recursion: c - delta_k
    assert N_cp(c, (2, 0, 2)) != N_cp(c, p) - 2 * N_cp((3, 3, 1), p)          # printed: c + delta_k
    def printed_39(c, p):
        s = 0
        for i in product(*[range(min(ck, pk) + 1) for ck, pk in zip(c, p)]):
            t = FACT[sum(c) - sum(i)]
            for ck, pk, ik in zip(c, p, i):
                t = t * comb(pk, ik) // FACT[ck - ik]
            s += (-1) ** sum(i) * t
        return s
    assert printed_39(c, p) * FACT[2] * FACT[3] * FACT[1] == N_cp(c, p)
    print('(3.8) needs c - delta_k (printed c + delta_k); (3.9) as printed (with the missing factorial'
          ' restored) is N / prod c_k!, i.e. counts arrangements of indistinguishable cards')
    vals = {}
    for c0 in [(3, 3, 3), (4, 4, 4, 4)]:
        vals[c0] = yes_no_solve(c0)
    print('E(3,3,3;0) = %s = %.4f (printed 4.26);  E(4,4,4,4;0) = %s = %.4f (printed 5.47)'
          % (vals[(3, 3, 3)][0], vals[(3, 3, 3)][0], vals[(4, 4, 4, 4)][0], vals[(4, 4, 4, 4)][0]))
    assert vals[(3, 3, 3)][0] == F(2383, 560) and vals[(4, 4, 4, 4)][0] == F(410548, 75075)
    memo = vals[(3, 3, 3)][1]
    o = yes_no_options((2, 3, 1), (0, 0, 3), memo); n0 = N_cp(*canon((2, 3, 1), (0, 0, 3)))
    probs = [F(x[1], n0) for x in o]; values = [F(x[0], n0) for x in o]
    print('state (231;003): P(yes) for types 1,2,3 =', [str(x) for x in probs], ' values', [str(x) for x in values])
    assert probs == [F(4, 15), F(2, 5), F(1, 3)] and values == [F(37, 30), F(3, 2), F(8, 5)]
    # independent brute-force check of the recurrence on (2,2,2): play the DP strategy against all 90 decks
    v222, memo222 = yes_no_solve((2, 2, 2))
    def dp_chooser(c, p):
        o = yes_no_options(c, p, memo222)
        return max(range(len(c)), key=lambda k: o[k][0])
    assert brute_yes_no((2, 2, 2), dp_chooser) == v222 == F(271, 90)
    print('brute force over all 90 arrangements of (2,2,2) reproduces the optimal value 271/90')
    # greedy versus optimal, in particular the decks (2,2,...,2) asked about on p.12
    print('deck            optimal      greedy(best ties)  greedy(worst ties)   worst strategy')
    for c0 in [(2, 2), (2, 2, 2), (2, 2, 2, 2), (2,) * 5, (2,) * 6, (3, 3, 3), (4, 4, 4, 4)]:
        v, _ = yes_no_solve(c0); g, _ = yes_no_solve(c0, 'greedy_best'); gw, _ = yes_no_solve(c0, 'greedy_worst')
        w, _ = yes_no_solve(c0, 'min')
        print('%-15s %-12.6f %-18.6f %-20.6f %.6f' % (c0, v, g, gw, w))
        if c0 == (2, 2, 2):
            assert g == v and gw < v
        if c0 == (2, 2, 2, 2):
            assert v == F(1279, 420) and g == F(91, 30) and g < v
        if c0 == (2,) * 5:
            assert g < v
    print('=> greedy is NOT optimal for (2,2,2,2) (1279/420 against 91/30), nor for (2^5), (2^6):'
          ' answers the question on p.12')
    # persistence conjecture, in the form of p.14: if k is an optimal guess and is answered "no", k is optimal again
    tested = 0
    for c0 in [(2, 2), (3, 3), (1, 2), (2, 3), (1, 1, 1), (2, 2, 2), (3, 3, 3), (1, 2, 3), (2, 2, 3), (1, 1, 1, 1),
               (2, 2, 2, 2), (1, 2, 2, 3), (2,) * 5, (4, 4, 4), (3, 3, 3, 3), (4, 4, 4, 4), (1, 3, 5), (2, 4, 4)]:
        v, memo = yes_no_solve(c0)
        for (c, p) in list(memo.keys()):
            n = sum(c)
            if sum(p) >= n or N_cp(c, p) == 0:
                continue
            o = yes_no_options(c, p, memo)
            best = max(x[0] for x in o)
            for k, (val, ny) in enumerate(o):
                if val != best:
                    continue
                pk = list(p); pk[k] += 1; pk = tuple(pk)
                if sum(pk) >= n or N_cp(*canon(c, pk)) == 0:
                    continue
                o2 = yes_no_options(c, pk, memo)
                assert o2[k][0] == max(x[0] for x in o2), (c0, c, p, k)
                tested += 1
    print('persistence (strong form: every optimal guess answered "no" is optimal again): no violation in'
          ' %d (state, optimal guess) pairs of 18 decks up to (4,4,4,4)' % tested)
    # Example (4.8) Case 2: always guess card 1.  Var(S) = 1 - H_n/n exactly (printed: 2 log n + ...)
    for n in [5, 50, 400]:
        H = [F(0)]
        for k in range(1, n + 1):
            H.append(H[-1] + F(1, k))
        vals = [1 - (H[n] - H[u]) for u in range(n)]
        mean = sum(vals) / n; var = sum(x * x for x in vals) / n - mean * mean
        assert mean == 0 and var == 1 - H[n] / n
    print('Example 4.8, Case 2: E S = 0 and Var S = 1 - H_n/n exactly (-> 1), not "2 log n" as printed')
    # Example (4.8) Case 3: P(G = i) = 1/i! - 1/(i+1)! sums to 1; the printed 1/i! - 1/(i-1)! is negative
    assert abs(sum(1 / FACT[i] - 1 / FACT[i + 1] for i in range(1, 30)) - 1) < 1e-12
    if SLOW:
        v, _ = yes_no_solve((5,) * 5); g, _ = yes_no_solve((5,) * 5, 'greedy_best')
        gw, _ = yes_no_solve((5,) * 5, 'greedy_worst')
        print('ESP deck (5,5,5,5,5): optimal %s = %.5f (printed 6.63); greedy between %.5f and %.5f'
              % (v, v, gw, g))
        assert v == F(295154241547937, 44525767366080)
    else:
        print('ESP deck (5^5): optimal 295154241547937/44525767366080 = 6.62884, greedy 6.5360..6.5593'
              ' (recomputed only in slow mode)')


# ---------------------------------------------------------------------------
# 1982_01 / 1982_10  Foulds-Graham, Steiner problem in phylogeny
# ---------------------------------------------------------------------------

def fg_instance(m, sets):
    """The point set X(F) in the cube of dimension 4m(n+3m+1); returns (N, {point: tree index}, [s_j])."""
    n = len(sets); B = 4 * m; Nn = B * (n + 3 * m + 1)

    def pt(xb, yb):
        v = [0] * Nn
        for i, ones in xb.items():
            for t in range(ones):
                v[i * B + (B - 1 - t)] = 1
        for j, ones in yb.items():
            for t in range(ones):
                v[(3 * m + 1 + j) * B + (B - 1 - t)] = 1
        return tuple(v)
    X = {}
    for j, Fj in enumerate(sets):
        for i in sorted(Fj) + [0]:
            for k in range(8 * m):
                p = pt({i: B}, {j: k}) if k <= 4 * m else pt({i: 8 * m - k}, {j: B})
                X.setdefault(p, i)
    return Nn, X, [pt({}, {j: B}) for j in range(n)]


def hamming(a, b):
    return sum(x != y for x, y in zip(a, b))


def mst_length(P):
    P = list(P); n = len(P)
    d = [10 ** 9] * n; d[0] = 0; used = [False] * n; tot = 0
    for _ in range(n):
        u = min((i for i in range(n) if not used[i]), key=lambda i: d[i])
        used[u] = True; tot += d[u]
        for v in range(n):
            if not used[v]:
                w = hamming(P[u], P[v])
                if w < d[v]:
                    d[v] = w
    return tot


def check_82_01():
    section('1982_01 / 1982_10  Steiner problem in phylogeny (Foulds-Graham)')
    m = 2; sets = [{1, 2, 3}, {4, 5, 6}, {1, 4, 5}, {2, 3, 6}, {1, 2, 6}]; n = len(sets)
    Nn, X, S = fg_instance(m, sets)
    assert Nn == 4 * m * (n + 3 * m + 1)
    npts = len(X)
    print('m = 2, n = 5: N = %d; |X| = %d = 4n(8m-1) + 3m + 1 = %d; printed "8m(3m+1)n" = %d'
          % (Nn, npts, 4 * n * (8 * m - 1) + 3 * m + 1, 8 * m * (3 * m + 1) * n))
    assert npts == 4 * n * (8 * m - 1) + 3 * m + 1 != 8 * m * (3 * m + 1) * n
    P = list(X)
    e1 = sum(1 for a, b in combinations(P, 2) if hamming(a, b) == 1)
    mind = min(hamming(a, b) for a, b in combinations(P, 2) if X[a] != X[b])
    assert e1 == 4 * n * (8 * m - 1) and mind == 2
    L0 = 4 * n * (8 * m - 1) + 4 * m
    assert mst_length(P) == 4 * n * (8 * m - 1) + 2 * 3 * m
    assert mst_length(P + [S[0], S[1]]) == L0                 # sets 0,1 are an exact cover
    assert mst_length(P + [S[0], S[2]]) > L0                  # sets 0,2 are not
    print('length-1 edges: %d = 4n(8m-1), a forest of 3m+1 trees at mutual distance 2;'
          ' MST = %d = L0 + 2m; with the m Steiner points of an exact cover: %d = L0'
          % (e1, mst_length(P), L0))
    # key fact (4), in the form used: the leaves of a component touching five trees are non-constant
    # on more than 4m coordinates (random sample of 5-tuples of points from five different trees)
    bytree = {}
    for pnt, i in X.items():
        bytree.setdefault(i, []).append(pnt)
    worst = 10 ** 9
    for _ in range(3000):
        trees = random.sample(sorted(bytree), 5)
        pts = [random.choice(bytree[i]) for i in trees]
        nonconst = sum(1 for col in zip(*pts) if len(set(col)) > 1)
        worst = min(worst, nonconst)
    assert worst > 4 * m
    print('5 points from 5 different trees differ on at least %d > 4m = %d coordinates (3000 samples)'
          % (worst, 4 * m))
    yrs = factorial(21) / 1e9 / 3.15576e7
    print('1982_10 p.136: 21! paths at 1e-9 s each = %.0f years (printed "over 16,000 years")' % yrs)
    assert 1600 < yrs < 1650


# ---------------------------------------------------------------------------
# 1982_02  Babai-Chung-Erdos-Graham-Spencer, graphs containing all sparse graphs
# ---------------------------------------------------------------------------

def lgamma_(x):
    from math import lgamma
    return lgamma(x)


def log_binom(a, b):
    if b < 0 or b > a:
        return float('-inf')
    return lgamma_(a + 1) - lgamma_(b + 1) - lgamma_(a - b + 1)


def check_82_02():
    section('1982_02  graphs which contain all sparse graphs')
    # Section 2: C(t, n) >= C(C(v,2), n)/v!  with v = n/log n.  Least t allowed by the count, and the best v.
    print('   n        t_min(v=n/log n)   t_min * log^2 n / n^2    best v / (n/log n)   t_min(best v) log^2 n/n^2')
    for n in [10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6]:
        def tmin(v):
            rhs = log_binom(v * (v - 1) // 2, n) - lgamma_(v + 1)
            lo, hi = n, 4 * n * n
            while lo < hi:
                mid = (lo + hi) // 2
                if log_binom(mid, n) >= rhs:
                    hi = mid
                else:
                    lo = mid + 1
            return lo
        v0 = int(n / log(n))
        best = max(range(max(2, v0 // 4), 8 * v0, max(1, v0 // 50)), key=tmin)
        t0, tb = tmin(v0), tmin(best)
        print('%8d %14d %18.4f %22.2f %24.4f' % (n, t0, t0 * log(n) ** 2 / n ** 2, best / v0, tb * log(n) ** 2 / n ** 2))
        assert 0.05 < t0 * log(n) ** 2 / n ** 2 < 1 and tb < 3 * t0
    print('=> the count gives t >= c n^2/log^2 n and no choice of the number of vertices does better'
          ' than a constant factor (optimum near v = 2n/log n)')
    # Section 4 constants
    c1 = 2 * sqrt(2) / (1 - sqrt(2 / 3)); r = sqrt(2) / (sqrt(2) - 1)
    K = c1 * r
    print('c1 = %.4f; vertex bound K = c1 sqrt2/(sqrt2-1) = %.3f; printed edge constant "c1^2 sqrt2/(sqrt2-1) ='
          ' 19.7607": c1^2 sqrt2/(sqrt2-1) = %.1f; the induction needs c >= c1^2 (sqrt2/(sqrt2-1))^2 = %.1f'
          % (c1, K, c1 * c1 * r, c1 * c1 * r * r))
    assert abs(c1 * c1 * r - 19.7607) > 100
    # the two recurrences, run numerically (real n, G(n) = X + 2 copies of G(n/2))
    def VE(n):
        if n <= 1:
            return 1.0, 0.0
        v, e = VE(n / 2)
        x = c1 * sqrt(n)
        V = 2 * v + x
        return V, 2 * e + x * V
    for n in [2.0 ** 10, 2.0 ** 20, 2.0 ** 30]:
        V, E = VE(n)
        assert V <= K * n and E <= c1 * c1 * r * r * n ** 1.5
        print('n = 2^%d: |V|/n = %.2f (<= %.2f), |E|/n^1.5 = %.1f (<= %.1f)' % (round(log(n, 2)), V / n, K, E / n ** 1.5, c1 * c1 * r * r))
    # Claim 4 bookkeeping: a graph with n edges has at most 2n/d vertices of degree > d
    # edges of F(n): |A|(|A|+|B|) + 4 (2n)^2 p  with |A| = 2np, |B| = 2n, p = loglog n/log n
    for n in [10 ** 6, 10 ** 12]:
        p_ = log(log(n)) / log(n)
        edges = 2 * n * p_ * (2 * n * p_ + 2 * n) + 4 * (2 * n) ** 2 * p_
        print('n = %.0e: edges of F(n) / (n^2 loglog n/log n) = %.1f (printed bound: 10)' % (n, edges / (n * n * p_)))


# ---------------------------------------------------------------------------
# 1982_03 / 1982_09  FKG inequality, linear extensions, order-preserving maps
# ---------------------------------------------------------------------------

def poset_canon(n, down):
    """down[x] = bitmask of the elements strictly below x (transitively closed)."""
    from collections import defaultdict
    up = [0] * n
    for x in range(n):
        for y in range(n):
            if down[x] >> y & 1:
                up[y] |= 1 << x
    pc = lambda m: bin(m).count('1')
    key = [(pc(down[x]), pc(up[x]),
            tuple(sorted(pc(down[y]) for y in range(n) if down[x] >> y & 1)),
            tuple(sorted(pc(up[y]) for y in range(n) if up[x] >> y & 1))) for x in range(n)]
    classes = defaultdict(list)
    for x in range(n):
        classes[key[x]].append(x)
    groups = [classes[k] for k in sorted(classes)]
    best = None
    for perms in product(*[permutations(g) for g in groups]):
        order = [x for g in perms for x in g]
        newlab = {x: i for i, x in enumerate(order)}
        rel = []
        for x in order:
            m = 0
            for y in range(n):
                if down[x] >> y & 1:
                    m |= 1 << newlab[y]
            rel.append(m)
        t = tuple(rel)
        if best is None or t < best:
            best = t
    return best


def poset_ideals(n, down):
    return [I for I in range(1 << n) if all(not (down[x] & ~I) for x in range(n) if I >> x & 1)]


@lru_cache(None)
def unlabelled_posets(n):
    """one representative (tuple of down-set masks, naturally labelled) of every poset on n points"""
    if n == 0:
        return frozenset({()})
    res = set()
    for P in unlabelled_posets(n - 1):
        for I in poset_ideals(n - 1, list(P)):
            res.add(poset_canon(n, list(P) + [I]))
    return frozenset(res)


def poset_relations(P):
    n = len(P)
    return [(y, x) for x in range(n) for y in range(n) if P[x] >> y & 1]     # (y, x): y < x


@lru_cache(None)
def labelled_posets(n):
    out = set()
    for P in unlabelled_posets(n):
        rel = poset_relations(P)
        for perm in permutations(range(n)):
            out.add(frozenset((perm[a], perm[b]) for a, b in rel))
    return frozenset(out)


def fibre_size_function(n, down, strict=True):
    """Stanley's f_X: for every composition (a_1..a_k) of n, the number of order-preserving maps onto [k]
    with |fibre i| = a_i  (strict: x<y => p(x)<p(y); weak: p(x)<=p(y))."""
    from collections import defaultdict
    full = (1 << n) - 1
    ids = poset_ideals(n, down)
    memo = {}

    def rec(I):
        if I == full:
            return {(): 1}
        if I in memo:
            return memo[I]
        res = defaultdict(int)
        for J in ids:
            if J != I and J & I == I:
                S = J ^ I
                if strict and any(down[x] & S for x in range(n) if S >> x & 1):
                    continue                       # a layer must be an antichain
                for comp, c in rec(J).items():
                    res[(bin(S).count('1'),) + comp] += c
        memo[I] = dict(res)
        return memo[I]
    return tuple(sorted(rec(0).items()))


def winkler_criterion(Q, Q1, n):
    def closure(rel):
        rel = set(rel); ch = True
        while ch:
            ch = False
            for (a, b) in list(rel):
                for (c, d) in list(rel):
                    if b == c and (a, d) not in rel:
                        rel.add((a, d)); ch = True
        return rel
    cQ, cQ1 = closure(Q), closure(Q1)
    U = closure(cQ | cQ1)
    if any((b, a) in U for a, b in U):
        return False
    minimal = lambda R: {(a, b) for (a, b) in R if not any((a, z) in R and (z, b) in R for z in range(n))}
    dU, dQ, dQ1 = minimal(U), minimal(cQ), minimal(cQ1)
    return all(u == x or v == y for (u, v) in dU - dQ for (x, y) in dU - dQ1)


def negatively_correlating_order(Q, Q1, n):
    """a partial order P on n labelled points with Pr(Q and Q'|P) < Pr(Q|P) Pr(Q'|P), or None"""
    perms = list(permutations(range(n)))
    for P in labelled_posets(n):
        ext = [p for p in perms if all(p[a] < p[b] for a, b in P)]
        q = [all(p[a] < p[b] for a, b in Q) for p in ext]
        q1 = [all(p[a] < p[b] for a, b in Q1) for p in ext]
        both = sum(1 for a, b in zip(q, q1) if a and b)
        if both * len(ext) < sum(q) * sum(q1):
            return sorted(P), both, sum(q), sum(q1), len(ext)
    return None


def monotone_events(atom_events, full, cap=3000):
    """all intersections of the atom events, and (up to cap) their unions"""
    conj = {full}
    for e in atom_events:
        conj |= {c & e for c in conj}
    conj.discard(full)
    ev = set(conj); frontier = list(conj)
    while frontier and len(ev) < cap:
        new = []
        for x in frontier:
            for y in conj:
                z = x | y
                if z not in ev:
                    ev.add(z); new.append(z)
            if len(ev) >= cap:
                break
        frontier = new
    return list(ev)


def first_negative_pair(events, R):
    cnt = [bin(e).count('1') for e in events]
    for p_ in range(len(events)):
        for q_ in range(p_, len(events)):
            both = bin(events[p_] & events[q_]).count('1')
            if both * R < cnt[p_] * cnt[q_]:
                return both, cnt[p_], cnt[q_]
    return None


def before_counts(n, down):
    """B[x][y] = number of linear extensions with x before y; also returns the number of linear extensions"""
    full = (1 << n) - 1
    f = [0] * (1 << n); f[0] = 1
    for I in range(1 << n):
        if f[I]:
            for x in range(n):
                if not I >> x & 1 and down[x] & ~I == 0:
                    f[I | 1 << x] += f[I]
    g = [0] * (1 << n); g[full] = 1
    for I in range(full - 1, -1, -1):
        if f[I]:
            g[I] = sum(g[I | 1 << x] for x in range(n) if not I >> x & 1 and down[x] & ~I == 0)
    B = [[0] * n for _ in range(n)]
    for I in range(1 << n):
        if f[I]:
            for x in range(n):
                if not I >> x & 1 and down[x] & ~I == 0:
                    w = f[I] * g[I | 1 << x]
                    for y in range(n):
                        if y != x and not I >> y & 1:
                            B[x][y] += w
    return B, f[full]


def domination_cycle(n, B):
    """x dominates y if x comes later than y in more linear extensions than not; is there a directed cycle?"""
    adj = [[y for y in range(n) if y != x and B[y][x] > B[x][y]] for x in range(n)]
    color = [0] * n

    def dfs(u):
        color[u] = 1
        for v in adj[u]:
            if color[v] == 1 or (color[v] == 0 and dfs(v)):
                return True
        color[u] = 2
        return False
    return any(color[u] == 0 and dfs(u) for u in range(n))


NINE_POINT_CYCLE_POSETS = {      # down-set masks: the five 9-point posets whose domination graph has a cycle
    (0, 0, 2, 1, 2, 18, 18, 82, 123): 711,
    (0, 0, 0, 4, 4, 12, 6, 86, 215): 711,
    (0, 0, 0, 4, 5, 12, 46, 46, 175): 394,
    (0, 0, 0, 4, 5, 14, 14, 78, 207): 394,
    (0, 0, 0, 1, 2, 4, 11, 22, 37): 1431,
}


def check_82_03():
    section('1982_03 / 1982_09  FKG, linear extensions, order-preserving maps')
    pc = lambda m: bin(m).count('1')
    # --- the two examples of 1982_03 (the second is also the example of 1982_09)
    def lin_ext(elems, rel):
        out = []
        for perm in permutations(range(len(elems))):
            pos = dict(zip(elems, perm))
            if all(pos[x] < pos[y] for x, y in rel):
                out.append(pos)
        return out
    L = lin_ext(['a1', 'a2', 'b1', 'b2'], [])
    C = lambda p: p['a2'] < p['b2']; C1 = lambda p: p['a1'] < p['b1']; C2 = lambda p: p['a2'] < p['b1']
    v1 = F(sum(C(p) and C1(p) and C2(p) for p in L), sum(C(p) and C2(p) for p in L))
    v2 = F(sum(C1(p) and C2(p) for p in L), sum(C2(p) for p in L))
    assert (v1, v2) == (F(5, 8), F(2, 3)) and sum(C2(p) for p in L) == 12
    E2 = ['a1', 'a2', 'b1', 'b2', 'b3']
    rel2 = [('a1', 'a2'), ('b1', 'b3'), ('b2', 'b3'), ('b1', 'a2'), ('a1', 'b2')]
    L = lin_ext(E2, rel2)
    P = lambda p: p['a1'] < p['b1']; P1 = lambda p: p['a2'] < p['b3']
    w1 = F(sum(P(p) and P1(p) for p in L), sum(P1(p) for p in L)); w2 = F(sum(P(p) for p in L), len(L))
    assert (w1, w2, len(L)) == (F(3, 5), F(5, 8), 8)
    print('Example 1: Pr(C\'|C,C") = 5/8 < 2/3 = Pr(C\'|C");  Example 2: 3/5 < 5/8 (8 linear extensions)')
    # --- small lattice inequalities on 2^[N]
    for N in (3,):
        for fam in range(1, 1 << (1 << N)):                # every nonempty family of subsets of [3]
            A = [x for x in range(1 << N) if fam >> x & 1]
            assert len(A) <= len({x & ~y for x in A for y in A})          # Marica-Schonheim
    for _ in range(1500):
        N = 4
        X = random.sample(range(16), random.randint(1, 16)); Y = random.sample(range(16), random.randint(1, 16))
        assert len(X) * len(Y) <= len({x | y for x in X for y in Y}) * len({x & y for x in X for y in Y})   # Daykin
        assert len(X) <= len({x & ~y for x in X for y in X})
        U = {x for x in range(16) if any(x & g == g for g in X)}           # upper ideal generated by X
        U2 = {x for x in range(16) if any(x & g == g for g in Y)}
        Lo = {x for x in range(16) if any(x | g == g for g in Y)}          # lower ideal generated by Y
        assert len(U) * len(U2) <= len(U & U2) * 16                        # Seymour / Harris
        assert len(U) * len(Lo) >= len(U & Lo) * 16                        # Kleitman
    for _ in range(4000):                                  # Ahlswede-Daykin, case N = 1: (7) => (7')
        a0, a1, b0, b1, g0, g1, d0, d1 = [random.random() * 2 for _ in range(8)]
        if a0 * b0 <= g0 * d0 and a1 * b0 <= g1 * d0 and a0 * b1 <= g1 * d0 and a1 * b1 <= g1 * d1:
            assert (a0 + a1) * (b0 + b1) <= (g0 + g1) * (d0 + d1) + 1e-12
    for _ in range(300):                                   # FKG on 2^[4], mu = exp(supermodular)
        wts = [[random.random() if i < j else 0 for j in range(4)] for i in range(4)]
        lin = [random.uniform(-1, 1) for _ in range(4)]
        mu = [exp(sum(lin[i] for i in range(4) if x >> i & 1)
                  + sum(wts[i][j] for i in range(4) for j in range(i + 1, 4) if x >> i & 1 and x >> j & 1)) for x in range(16)]
        up = lambda: [random.random() for _ in range(4)]
        fa, ga = up(), up()
        f = [max([fa[i] for i in range(4) if x >> i & 1] + [0]) for x in range(16)]      # increasing
        g = [sum(ga[i] for i in range(4) if x >> i & 1) for x in range(16)]              # increasing
        lhs = sum(f[x] * g[x] * mu[x] for x in range(16)) * sum(mu)
        rhs = sum(f[x] * mu[x] for x in range(16)) * sum(g[x] * mu[x] for x in range(16))
        assert lhs >= rhs - 1e-9
    print('Marica-Schonheim (all 255 families on [3]); Daykin, Seymour, Kleitman (1500 random on [4]);'
          ' Ahlswede-Daykin N=1; FKG with random log-supermodular weights: ok')
    # (18) of 1982_09 as printed is Chebyshev with weights: true for ANY positive a_k
    for _ in range(2000):
        n = random.randint(2, 7)
        a = [random.random() + 0.01 for _ in range(n)]
        b = sorted(random.random() for _ in range(n)); c = sorted(random.random() for _ in range(n))
        assert sum(x * y * z for x, y, z in zip(a, b, c)) * sum(a) >= sum(x * y for x, y in zip(a, b)) * sum(x * z for x, z in zip(a, c)) - 1e-12
    print('1982_09 (18) holds for arbitrary positive a_k (2000 random): the hypothesis "log convex" is not used')
    # Graham's gcd conjecture, tiny cases
    for mask in range(1, 1 << 16):
        A = [i + 1 for i in range(16) if mask >> i & 1]
        if len(A) > 1:
            assert max(a // gcd(a, b) for a in A for b in A) >= len(A)
    print('max a_i/gcd(a_i,a_j) >= n for every set of n integers in [1,16]')
    # Marica-Schonheim = at least n distinct quotients a_i/gcd(a_i,a_j) for squarefree a_i; false in general
    sqf = [m for m in range(1, 23) if all(m % (q * q) for q in (2, 3))]
    for mask in range(1, 1 << len(sqf)):
        A = [sqf[i] for i in range(len(sqf)) if mask >> i & 1]
        assert len({a // gcd(a, b) for a in A for b in A}) >= len(A)
    from functools import reduce
    for n_, M in [(3, 30), (4, 30), (5, 24)]:                # equality cases of the gcd conjecture (1980_11 p.78)
        eq = [A for A in combinations(range(1, M + 1), n_) if reduce(gcd, A) == 1
              and max(a // gcd(a, b) for a in A for b in A) == n_]
        Lc = reduce(lambda a, b: a * b // gcd(a, b), range(1, n_ + 1))
        expect = {tuple(range(1, n_ + 1)), tuple(sorted(Lc // k for k in range(1, n_ + 1)))} | ({(2, 3, 4, 6)} if n_ == 4 else set())
        assert set(eq) == {A for A in expect if max(A) <= M}, (n_, eq)
    A = [2, 3, 4, 6, 9, 12, 18]
    qs = sorted({a // gcd(a, b) for a in A for b in A})
    assert qs == [1, 2, 3, 4, 6, 9] and len(qs) < len(A)
    print('distinct quotients: >= n for all sets of squarefree integers <= 22; but {2,3,4,6,9,12,18} has only'
          ' the 6 quotients', qs, '- the set-difference argument does not extend to non-squarefree integers')
    # --- Is the range condition (18)/(19) needed?  Three counterexamples without it.
    #     (a) X = {a1,a2,b1,b2} with the single relation a1 < b1, maps into [3]
    maps = [m for m in product(range(3), repeat=4) if m[0] < m[2]]            # (a1,a2,b1,b2)
    atoms = [sum(1 << k for k, m in enumerate(maps) if m[i] < m[j]) for i in (0, 1) for j in (2, 3)]
    r = first_negative_pair(monotone_events(atoms, (1 << len(maps)) - 1), len(maps))
    e1 = sum(1 for m in maps if m[0] < m[3]); e2 = sum(1 for m in maps if m[1] < m[2])
    e12 = sum(1 for m in maps if m[0] < m[3] and m[1] < m[2])
    print('(a) a1<b1 only, into [3]: %d maps; Q={a1<b2}: %d, Q\'={a2<b1}: %d, both: %d; %d*%d < %d*%d'
          % (len(maps), e1, e2, e12, e12, len(maps), e1, e2))
    assert r is not None and len(maps) == 27 and e12 * len(maps) < e1 * e2
    #     (b) two chains a1<a2, b1<b2 with b1 < a2, maps into [3]  (the two-chain setting of 1982_09)
    maps = [(xs, ys) for xs in combinations(range(3), 2) for ys in combinations(range(3), 2) if ys[0] < xs[1]]
    q = [m for m in maps if m[0][0] < m[1][0]]; q1 = [m for m in maps if m[0][1] < m[1][1]]
    print('(b) chains a1<a2, b1<b2, b1<a2, into [3]: %d maps; Q={a1<b1}: %d, Q\'={a2<b2}: %d, both: %d'
          % (len(maps), len(q), len(q1), len(set(q) & set(q1))))
    assert (len(maps), len(q), len(q1), len(set(q) & set(q1))) == (8, 1, 1, 0)
    ra2 = {m[0][1] for m in maps}; rb1 = {m[1][0] for m in maps}
    assert ra2 & rb1                                                      # the range condition fails
    #     (c) Example 2 of the paper, order-preserving maps into [N]
    for N in range(3, 9):
        R = pp = p_ = p1_ = 0
        for vals in product(range(N), repeat=5):
            m = dict(zip(E2, vals))
            if all(m[x] < m[y] for x, y in rel2):
                R += 1; a = P(m); b = P1(m); p_ += a; p1_ += b; pp += (a and b)
        assert pp * R < p_ * p1_
    print('(c) Example 2 of 1982_03 read as order-preserving maps into [N]: (19) fails for every N = 3..8')
    #     two chains, all sets of <= 3 cross relations, N <= 5: violations occur only when the range condition fails
    tot = bad_with = bad_without = 0
    for (m, n) in [(2, 2), (2, 3)]:
        allc = [(t, i, j) for t in (0, 1) for i in range(m) for j in range(n)]
        for N in range(3, 6):
            for r_ in range(1, 4):
                for cross in combinations(allc, r_):
                    maps = [(xs, ys) for xs in combinations(range(N), m) for ys in combinations(range(N), n)
                            if all((xs[i] < ys[j]) if t == 0 else (ys[j] < xs[i]) for (t, i, j) in cross)]
                    if len(maps) < 2:
                        continue
                    ra = [{x[0][i] for x in maps} for i in range(m)]; rb = [{x[1][j] for x in maps} for j in range(n)]
                    rc = all(not (ra[i] & rb[j]) for (t, i, j) in cross)
                    atoms = [sum(1 << k for k, (xs, ys) in enumerate(maps) if xs[i] < ys[j]) for i in range(m) for j in range(n)]
                    v = first_negative_pair(monotone_events(atoms, (1 << len(maps)) - 1), len(maps))
                    tot += 1
                    if v and rc:
                        bad_with += 1
                    if v and not rc:
                        bad_without += 1
    print('two chains with cross relations into [N], N<=5: %d cases; negative correlation in %d cases, all'
          ' violating the range condition; %d with it (the theorem)' % (tot, bad_without, bad_with))
    assert bad_with == 0 and bad_without > 0
    # --- 1982_03 Remark 1: Theorem 2 for LINEAR EXTENSIONS under the range condition: no counterexample to 6 points
    total = 0
    for n in range(3, 7):
        perms = list(permutations(range(n)))
        for Pd in unlabelled_posets(n):
            rel = poset_relations(Pd)
            ext = [p for p in perms if all(p[a] < p[b] for a, b in rel)]
            rng = [{p[x] for p in ext} for x in range(n)]
            full = (1 << len(ext)) - 1
            for A in range(1, (1 << n) - 1):
                cross = [(a, b) for a, b in rel if (A >> a & 1) != (A >> b & 1)]
                if not cross or any(rng[a] & rng[b] for a, b in cross):
                    continue
                atoms = [sum(1 << k for k, p in enumerate(ext) if p[a] < p[b])
                         for a in range(n) if A >> a & 1 for b in range(n) if not A >> b & 1]
                evs = monotone_events(atoms, full, cap=(3000 if n < 6 else 300))
                assert first_negative_pair(evs, len(ext)) is None, (Pd, A)
                total += 1
    print('linear extensions with cross relations satisfying the range condition: positive correlation in all'
          ' %d (poset, A|B split) cases on <= 6 points' % total)
    # --- Stanley's problem (1982_03 Remark 4): posets with the same fibre-size function f_X
    counts = []
    for n in range(1, 8):
        groups = {}
        for Pd in unlabelled_posets(n):
            groups.setdefault(fibre_size_function(n, list(Pd)), []).append(Pd)
        coll = [g for g in groups.values() if len(g) > 1]
        counts.append(len(unlabelled_posets(n)))
        if n < 7:
            assert not coll
        else:
            assert len(coll) == 1 and sorted(coll[0]) == [(0, 0, 1, 2, 2, 7, 27), (0, 0, 1, 2, 2, 11, 23)]
            for Pd in coll[0]:
                assert fibre_size_function(7, list(Pd), strict=False) == fibre_size_function(7, list(coll[0][0]), strict=False)
                ext = dict(fibre_size_function(7, list(Pd)))[(1,) * 7]
                assert ext == 66
    assert counts == [1, 2, 5, 16, 63, 318, 2045]
    print('posets on n points: %s; f_X determines X for n <= 6; for n = 7 exactly one pair of different posets'
          ' has the same f_X (down-sets (0,0,1,2,2,7,27) and (0,0,1,2,2,11,23); 66 linear extensions each)' % counts)
    # --- Fishburn's domination ("linear extension majority") cycles: 1982_03 Remark 3
    for n in range(2, 8 if not SLOW else 9):
        for Pd in unlabelled_posets(n):
            B, e = before_counts(n, list(Pd))
            assert not domination_cycle(n, B), Pd
    for Pd, e_ in NINE_POINT_CYCLE_POSETS.items():
        B, e = before_counts(9, list(Pd))
        assert e == e_ and domination_cycle(9, B)
    B, e = before_counts(9, [0, 0, 0, 1, 2, 4, 11, 22, 37])     # chains 0<3<6, 1<4<7, 2<5<8 and 1<6, 2<7, 0<8
    assert e == 1431 and all(F(B[y][x], e) == F(80, 159) for x, y in [(0, 2), (2, 1), (1, 0), (3, 5), (5, 4), (4, 3), (6, 8), (8, 7), (7, 6)])
    B, e = before_counts(9, [0, 0, 0, 4, 5, 12, 46, 46, 175])
    assert sorted([F(B[1][0], e), F(B[3][1], e), F(B[0][3], e)]) == [F(99, 197), F(199, 394), F(100, 197)]
    msg = 'no domination cycle in any poset on <= %d points' % (7 if not SLOW else 8)
    if SLOW:
        found = set(); tested = 0
        for Pd in unlabelled_posets(8):
            for I in poset_ideals(8, list(Pd)):
                d = list(Pd) + [I]; tested += 1
                B, e = before_counts(9, d)
                if domination_cycle(9, B):
                    found.add(poset_canon(9, d))
        assert found == set(NINE_POINT_CYCLE_POSETS), found
        msg += '; among all 9-point posets (%d one-point extensions of the 16999 8-point posets) exactly 5 have one' % tested
    print(msg + '; the symmetric 9-point poset 0<3<6, 1<4<7, 2<5<8, 1<6, 2<7, 0<8 has 1431 linear extensions and'
          ' three 3-cycles with every probability 80/159')
    # --- log-concavity of N_i = #{maps with p(x) = i}: linear extensions (Stanley) and order-preserving maps
    cases = 0
    for n in range(1, 7):
        perms = list(permutations(range(n)))
        for Pd in unlabelled_posets(n):
            rel = poset_relations(Pd)
            ext = [p for p in perms if all(p[a] < p[b] for a, b in rel)]
            for x in range(n):
                N_ = [sum(1 for p in ext if p[x] == i) for i in range(n)]
                assert all(N_[i] ** 2 >= N_[i - 1] * N_[i + 1] for i in range(1, n - 1))
                cases += 1
    cases2 = 0
    for n in range(1, 6):
        for Pd in unlabelled_posets(n):
            rel = poset_relations(Pd)
            for Nn in range(2, 7 if n < 5 else 6):
                for strict in (True, False):
                    cnt = [[0] * Nn for _ in range(n)]
                    for vals in product(range(Nn), repeat=n):
                        if all((vals[a] < vals[b]) if strict else (vals[a] <= vals[b]) for a, b in rel):
                            for x in range(n):
                                cnt[x][vals[x]] += 1
                    for x in range(n):
                        assert all(cnt[x][i] ** 2 >= cnt[x][i - 1] * cnt[x][i + 1] for i in range(1, Nn - 1)), (Pd, Nn, strict, x)
                        cases2 += 1
    print('log-concavity of N_i: linear extensions, all posets <= 6 points (%d sequences); order-preserving maps'
          ' (strict and weak) into [N], posets <= 5 points, N <= 6 (%d sequences): no failure' % (cases, cases2))
    # --- XYZ and Winkler's examples (1982_09)
    examples = [('{x<y<z},{x<z}', [(0, 1), (1, 2)], [(0, 2)], 3, True),
                ('{x<y,x<z},{x<u,x<v}', [(0, 1), (0, 2)], [(0, 3), (0, 4)], 5, True),
                ('{u<v,x<y,x<z},{x<v}', [(3, 4), (0, 1), (0, 2)], [(0, 4)], 5, True),
                ('{u<v,x<y},{x<v,u<y}', [(2, 3), (0, 1)], [(0, 3), (2, 1)], 4, True),
                ('{x<y},{x<u<v}', [(0, 1)], [(0, 2), (2, 3)], 4, False),
                ('{x<y<z,u<w},{x<z,u<v<w}', [(0, 1), (1, 2), (3, 5)], [(0, 2), (3, 4), (4, 5)], 6, False),
                ('{x<u,y<v},{x<v,y<v}', [(0, 2), (1, 3)], [(0, 3), (1, 3)], 4, False),
                ('{x1<x2<x4},{x1<x3<x4}', [(0, 1), (1, 3)], [(0, 2), (2, 3)], 4, False),
                ('XYZ {x<y},{x<z}', [(0, 1)], [(0, 2)], 3, True)]
    for name, Q, Q1, k, claimed in examples:
        crit = winkler_criterion(Q, Q1, k)
        found = None
        for n in (k, k + 1):
            if n <= 5 and found is None:
                found = negatively_correlating_order(Q, Q1, n)
        tested = k <= 5
        print('  %-28s paper: %-5s criterion: %-5s brute force (P on <= %d points): %s'
              % (name, claimed, crit, min(5, k + 1), ('negative: ' + str(found)) if found else ('none' if tested else 'not run')))
        if name == '{x<u,y<v},{x<v,y<v}':
            assert claimed is False and crit is True and found is None      # the misprinted example
        else:
            assert crit == claimed
            if tested and k + 1 <= 5:
                assert (found is None) == claimed
    assert negatively_correlating_order([(0, 1)], [(0, 2)], 5) is None       # XYZ on all 4231 orders on 5 points
    print('XYZ holds for all 4231 partial orders on 5 labelled points; the pair {x<u,y<v},{x<v,y<v} listed as'
          ' "not universally correlated" satisfies the criterion and has no negative P on <= 5 points')


# ---------------------------------------------------------------------------
# 1982_04  Tiling rectangles with rectangles (simple tilings)
# ---------------------------------------------------------------------------

def floorplan_children(rooms):
    """Every tiling of the unit square by n+1 rectangles in general position (no four meeting at a point) arises
    exactly once from one with n by inserting a room in the top-right corner: push down the tops of the j rightmost
    rooms on the top wall, or push left the right sides of the j topmost rooms on the right wall."""
    out = []
    ys = sorted({r[1] for r in rooms} | {r[3] for r in rooms}); xs = sorted({r[0] for r in rooms} | {r[2] for r in rooms})
    ynew = (F(1) + ys[-2]) / 2; xnew = (F(1) + xs[-2]) / 2
    top = sorted([i for i, r in enumerate(rooms) if r[3] == 1], key=lambda i: -rooms[i][0])
    for j in range(1, len(top) + 1):
        new = [list(r) for r in rooms]
        for i in top[:j]:
            new[i][3] = ynew
        new.append([rooms[top[j - 1]][0], ynew, F(1), F(1)])
        out.append(new)
    right = sorted([i for i, r in enumerate(rooms) if r[2] == 1], key=lambda i: -rooms[i][1])
    for j in range(1, len(right) + 1):
        new = [list(r) for r in rooms]
        for i in right[:j]:
            new[i][2] = xnew
        new.append([xnew, rooms[right[j - 1]][1], F(1), F(1)])
        out.append(new)
    return out


def tiling_is_simple(tiles, X, Y):
    """no rectangle other than the whole one is the union of two or more tiles (tiles = (x1, y1, x2, y2))"""
    for a in tiles:
        x1, y1 = a[0], a[1]
        for b in tiles:
            x2, y2 = b[2], b[3]
            if x2 <= x1 or y2 <= y1 or a is b:
                continue
            if x1 == 0 and y1 == 0 and x2 == X and y2 == Y:
                continue
            ok = True
            for r in tiles:
                if r[0] >= x1 and r[2] <= x2 and r[1] >= y1 and r[3] <= y2:
                    continue
                if not (r[2] <= x1 or r[0] >= x2 or r[3] <= y1 or r[1] >= y2):
                    ok = False
                    break
            if ok:
                return False
    return True


def floorplan_is_simple(rooms):
    xs = sorted({r[0] for r in rooms} | {r[2] for r in rooms}); ys = sorted({r[1] for r in rooms} | {r[3] for r in rooms})
    xi = {v: i for i, v in enumerate(xs)}; yi = {v: i for i, v in enumerate(ys)}
    return tiling_is_simple([(xi[r[0]], yi[r[1]], xi[r[2]], yi[r[3]]) for r in rooms], len(xs) - 1, len(ys) - 1)


def floorplan_permutation(rooms):
    """rooms ordered by (left-of or below) and by (left-of or above); the permutation between the two orders"""
    from functools import cmp_to_key
    n = len(rooms)
    left = [[rooms[a][2] == rooms[b][0] for b in range(n)] for a in range(n)]
    below = [[rooms[a][3] == rooms[b][1] for b in range(n)] for a in range(n)]
    for M in (left, below):
        for k in range(n):
            for a in range(n):
                if M[a][k]:
                    for b in range(n):
                        if M[k][b]:
                            M[a][b] = True
    for a in range(n):
        for b in range(a + 1, n):
            assert left[a][b] + left[b][a] + below[a][b] + below[b][a] == 1
    o1 = sorted(range(n), key=cmp_to_key(lambda a, b: -1 if (left[a][b] or below[a][b]) else 1))
    o2 = sorted(range(n), key=cmp_to_key(lambda a, b: -1 if (left[a][b] or below[b][a]) else 1))
    lab = {r: i + 1 for i, r in enumerate(o1)}
    return tuple(lab[r] for r in o2)


def floorplan_symmetries(rooms):
    out = []
    cur = [tuple(r) for r in rooms]
    for _ in range(4):
        cur = [(1 - r[3], r[0], 1 - r[1], r[2]) for r in cur]
        out.append(cur)
        out.append([(1 - r[2], r[1], 1 - r[0], r[3]) for r in cur])
    return out


def baxter_permutations(n):
    """insert the new largest element just before a left-to-right maximum or just after a right-to-left maximum"""
    level = [(1,)]
    for m in range(2, n + 1):
        nxt = []
        for q in level:
            pos = set(); mx = 0
            for i, v in enumerate(q):
                if v > mx:
                    mx = v; pos.add(i)
            mx = 0
            for i in range(len(q) - 1, -1, -1):
                if q[i] > mx:
                    mx = q[i]; pos.add(i + 1)
            for i in pos:
                nxt.append(q[:i] + (m,) + q[i:])
        level = nxt
    return level


def permutation_is_simple(q):
    n = len(q)
    for i in range(n):
        lo = hi = q[i]
        for j in range(i + 1, n):
            lo = min(lo, q[j]); hi = max(hi, q[j])
            if hi - lo == j - i and j - i + 1 < n:
                return False
    return True


def integer_simple_tilings(m, n, visit):
    """calls visit(tiles, grid) for every simple tiling (>= 3 tiles) of an m x n rectangle by integer-sided rectangles"""
    grid = [[-1] * n for _ in range(m)]
    tiles = []

    def rec(pos):
        while pos < m * n and grid[pos // n][pos % n] != -1:
            pos += 1
        if pos == m * n:
            if len(tiles) > 2 and tiling_is_simple(tiles, m, n):
                visit(tiles, grid)
            return
        r, c = divmod(pos, n)
        maxw = 0
        while c + maxw < n and grid[r][c + maxw] == -1:
            maxw += 1
        for w in range(1, maxw + 1):
            for h in range(1, m - r + 1):
                if c > 0:
                    t = tiles[grid[r][c - 1]]
                    if t[0] == r and t[2] == r + h:
                        continue                  # shares a whole side with its left neighbour
                if r > 0:
                    t = tiles[grid[r - 1][c]]
                    if t[1] == c and t[3] == c + w:
                        continue
                idx = len(tiles); tiles.append((r, c, r + h, c + w))
                for i in range(r, r + h):
                    for j in range(c, c + w):
                        grid[i][j] = idx
                rec(pos + w)
                for i in range(r, r + h):
                    for j in range(c, c + w):
                        grid[i][j] = -1
                tiles.pop()
    rec(0)


def tiling_nu_values(tiles, grid, m, n):
    """the weights nu_U(A) of 1982_04 p.289: returns (sum over the 4 neighbours for each unit square, {tile: nu(A)}, areas).
    The 'next neighbour' of A around U is the neighbour of U that runs past the end of A which is flush with U
    (this is what makes the argument for Fig. 7(c) work: there E is the next neighbour of A for both unit squares)."""
    area = [(t[2] - t[0]) * (t[3] - t[1]) for t in tiles]
    nu = {}; sums = []
    for u, t in enumerate(tiles):
        if area[u] != 1:
            continue
        r, c = t[0], t[1]
        assert 0 < r < m - 1 and 0 < c < n - 1              # a unit square is never on the boundary
        nb = {'below': grid[r + 1][c], 'above': grid[r - 1][c], 'left': grid[r][c - 1], 'right': grid[r][c + 1]}
        tot = 0
        for side, a in nb.items():
            A = tiles[a]
            if side in ('below', 'above'):
                fl = (A[1] == c, A[3] == c + 1); nxt = ('left', 'right')
            else:
                fl = (A[0] == r, A[2] == r + 1); nxt = ('above', 'below')
            assert fl[0] != fl[1]                           # the four neighbours form a pinwheel (Fig. 6)
            b = nb[nxt[0] if fl[0] else nxt[1]]
            assert area[a] >= 2 and area[b] >= 2
            v = F(1, 2) if area[a] == 2 else (F(7, 2) if area[b] == 2 else F(5, 4))
            nu[a] = nu.get(a, 0) + v; tot += v
        sums.append(tot)
    return sums, nu, area


def check_82_04():
    section('1982_04  simple tilings of rectangles by rectangles')
    # Theorem 1: {5,6} + 7m + {2,4,6,8} gives every n >= 7
    reach = {a + 7 * mm + b for a in (5, 6) for mm in range(40) for b in (2, 4, 6, 8)}
    assert all(k in reach for k in range(7, 250)) and min(reach) == 7
    # (2) => (3): n2 + 7 n3 + 7 n4 + 14 sum_{i>4} n_i <= sum (6i - 11) n_i, slack 0, 0, 6, 5, 11, 17, ...
    assert [6 * i - 11 - c for i, c in zip(range(2, 8), [1, 7, 7, 14, 14, 14])] == [0, 0, 6, 5, 11, 17]
    # equality: every unit square has 3 neighbours of area 2 and one of area 3, each domino 2 unit neighbours,
    # each 1x3 two: n1 : n2 : n3 = 2 : 3 : 1 and the average is 11/6
    n1, n2, n3 = 2, 3, 1
    assert 3 * n1 == 2 * n2 and n1 == 2 * n3 and 5 * n1 == n2 + 7 * n3 and F(n1 + 2 * n2 + 3 * n3, n1 + n2 + n3) == F(11, 6)
    assert 3 * F(1, 2) + F(7, 2) == 5
    # all tilings in general position with n rooms <-> Baxter permutations; simple tilings <-> simple permutations
    BAX = [1, 2, 6, 22, 92, 422, 2074, 10754, 58202, 326240, 1882960, 11140560]
    level = [[[F(0), F(0), F(1), F(1)]]]
    simple_counts = {}; classes = {}
    top_n = 8 if not SLOW else 9
    for n in range(2, top_n + 1):
        level = [c for fpl in level for c in floorplan_children(fpl)]
        assert len(level) == BAX[n - 1]
        bp = set(baxter_permutations(n)); seen = set(); cls = set(); ns = 0
        for fpl in level:
            q = floorplan_permutation(fpl)
            assert q in bp and q not in seen
            seen.add(q)
            sflag = floorplan_is_simple(fpl)
            if n > 2:
                assert sflag == permutation_is_simple(q)
                if sflag:
                    ns += 1
                    cls.add(min(floorplan_permutation(g) for g in floorplan_symmetries(fpl)))
        simple_counts[n] = ns; classes[n] = len(cls)
    assert [simple_counts[n] for n in range(3, 9)] == [0, 0, 2, 0, 12, 24]
    assert [classes[n] for n in range(3, 9)] == [0, 0, 1, 0, 2, 4]
    if SLOW:
        assert simple_counts[9] == 116 and classes[9] == 16
    sb = {}
    for n in range(3, 11 if not SLOW else 13):
        bp = baxter_permutations(n)
        assert len(bp) == BAX[n - 1]
        sb[n] = sum(1 for q in bp if permutation_is_simple(q))
    assert [sb[n] for n in range(3, 11)] == [0, 0, 2, 0, 12, 24, 116, 418]
    if SLOW:
        assert (sb[11], sb[12]) == (1722, 7046)
    print('tilings by n rectangles in general position (corner insertion), n = 1..%d: %s = Baxter numbers' % (top_n, BAX[:top_n]))
    print('rooms ordered two ways give a bijection onto Baxter permutations; a tiling is simple iff its permutation is'
          ' a simple permutation (checked for every tiling, n <= %d)' % top_n)
    print('simple tilings with n = 3..10 elements:', [sb[n] for n in range(3, 11)], '(no simple tiling with 6 elements);'
          ' up to the 8 symmetries, n = 5..8:', [classes[n] for n in range(5, 9)])
    # substitution decomposition: F = x + 2 F^2/(1+F) + S(F), F = Baxter generating function, S = simple tilings
    N = 12
    Fc = [0] + BAX[:N]

    def mul(a, b):
        c = [0] * (N + 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if i + j <= N:
                        c[i + j] += x * y
        return c
    F2 = mul(Fc, Fc)
    G = [0] * (N + 1)                                   # G = F^2/(1+F)
    for k in range(N + 1):
        G[k] = F2[k] - sum(G[i] * Fc[k - i] for i in range(k))
    rem = [Fc[k] - (1 if k == 1 else 0) - 2 * G[k] for k in range(N + 1)]
    sc = [0] * (N + 1); pw = [1] + [0] * N
    for k in range(1, N + 1):
        pw = mul(pw, Fc)
        sc[k] = rem[k]
        rem = [rem[i] - sc[k] * pw[i] for i in range(N + 1)]
    assert sc[3:] == [0, 0, 2, 0, 12, 24, 116, 418, 1722, 7046]
    # growth rate of the number of simple tilings = 1/F(1/8); Bruckman's recurrence for B(n), scaled by 8^n
    b1, b2, b3 = 6 / 8.0 ** 3, 2 / 8.0 ** 2, 1 / 8.0
    tau = b1 + b2 + b3
    NN = 20000
    for n in range(4, NN + 1):
        val = (2 * (n + 1) * (9 * n ** 3 + 3 * n * n - 4 * n + 4) * b1 / 8 + (3 * n - 1) * (n - 2) * (15 * n * n - 5 * n - 14) * b2 / 64
               + 8 * (3 * n + 1) * (n - 2) ** 2 * (n - 3) * b3 / 512) / ((n + 1) * (n + 2) * (n + 3) * (3 * n - 2))
        tau += val
        b3, b2, b1 = b2, b1, val
    cB = 32 / (pi * sqrt(3))
    assert abs(b1 * NN ** 4 / cB - 1) < 1e-3
    tau += cB / (3 * NN ** 3)
    assert abs(tau - 0.1811736) < 1e-6 and abs(1 / tau - 5.51957) < 1e-4
    print('F = x + 2F^2/(1+F) + S(F) reproduces the simple-tiling counts from the Baxter numbers (n <= 12);'
          ' F(1/8) = %.7f, so the counts grow like %.4f^n' % (tau, 1 / tau))
    # integer tilings: Theorem 2 and the Lemma
    sizes = [(3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (4, 4), (4, 5), (4, 6), (5, 5), (5, 6)]
    if SLOW:
        sizes += [(4, 7), (5, 7), (6, 6)]
    best = {}; worst = {}; total = [0]
    for (m, n) in sizes:
        def visit(tiles, grid, m=m, n=n):
            total[0] += 1
            k = len(tiles)
            assert k != 6
            best[(m, n)] = max(best.get((m, n), 0), k)
            sums, nu, area = tiling_nu_values(tiles, grid, m, n)
            if (m, n) != (3, 3):
                assert all(x >= 5 for x in sums)                    # inequality (1)
                assert 6 * m * n > 11 * k                           # Theorem 2(a)
            for a, v in nu.items():
                key = min(area[a], 5)
                assert v <= {2: 1, 3: 7, 4: 7, 5: 14}[key]          # the Lemma
                worst[key] = max(worst.get(key, 0), v)
        integer_simple_tilings(m, n, visit)
    assert best[(3, 3)] == 5 and best[(3, 5)] == 8 and best[(3, 7)] == 11 and best[(3, 9)] == 14 and best[(5, 5)] == 13
    assert best[(4, 4)] == 7 and best[(4, 5)] == 9 and best[(4, 6)] == 11 and best[(5, 6)] == 15
    if SLOW:
        assert best[(4, 7)] == 13 and best[(5, 7)] == 18 and best[(6, 6)] == 17
    print('%d simple tilings of integer rectangles up to %dx%d: inequality (1), the Lemma (max nu by area 2,3,4,>4: %s)'
          ' and average area > 11/6 (except 3x3) hold; none has 6 elements' % (total[0], sizes[-1][0], sizes[-1][1],
                                                                              [str(worst[k]) for k in sorted(worst)]))
    print('maximum number of elements M(m,n):', ', '.join('%dx%d: %d' % (m, n, best[(m, n)]) for (m, n) in sizes))


# ---------------------------------------------------------------------------
# 1982_05  U-decompositions of hypergraphs
# ---------------------------------------------------------------------------

def check_82_05():
    section('1982_05  decompositions of hypergraphs into mutually isomorphic parts')
    rnd = random.Random(8205)
    # Lemma 1 (k = 2, r = 3): the mean overlap over all bijections is e1*e2/C(n,3)
    n = 6
    triples = list(combinations(range(n), 3))
    for _ in range(3):
        H1 = rnd.sample(triples, 9); H2 = set(rnd.sample(triples, 9))
        tot = 0
        for perm in permutations(range(n)):
            tot += sum(1 for t in H1 if tuple(sorted(perm[x] for x in t)) in H2)
        assert F(tot, factorial(n)) == F(9 * 9, comb(n, 3))
        best = max(sum(1 for t in H1 if tuple(sorted(perm[x] for x in t)) in H2) for perm in permutations(range(n)))
        assert best >= 81 / 20
    # Lemma 1 for k = 3 on 5 points: mean over pairs of bijections of the triple overlap is e^3/C(n,3)^2
    n = 5
    triples = list(combinations(range(n), 3))
    H = [set(rnd.sample(triples, 6)) for _ in range(3)]
    perms = list(permutations(range(n)))
    img = {q: {tuple(sorted(q[x] for x in t)) for t in H[1]} for q in perms}
    img2 = {q: {tuple(sorted(q[x] for x in t)) for t in H[2]} for q in perms}
    tot = sum(len(H[0] & img[q] & img2[q2]) for q in perms for q2 in perms)
    assert F(tot, len(perms) ** 2) == F(6 ** 3, comb(5, 3) ** 2)
    # the step inside Lemma 3: a graph with m edges and no matching of t edges has a vertex of degree >= m/(2t-2)
    def max_matching(edges):
        best = 0
        def rec(i, used, size):
            nonlocal best
            best = max(best, size)
            for j in range(i, len(edges)):
                a, b = edges[j]
                if not (used >> a & 1) and not (used >> b & 1):
                    rec(j + 1, used | 1 << a | 1 << b, size + 1)
        rec(0, 0, 0)
        return best
    for _ in range(300):
        nv = rnd.randint(4, 8)
        pairs = list(combinations(range(nv), 2))
        E = rnd.sample(pairs, rnd.randint(1, len(pairs)))
        t = max_matching(E) + 1
        deg = [sum(1 for e in E if v in e) for v in range(nv)]
        assert max(deg) * (2 * t - 2) >= len(E)
    # disjoint complete 3-graphs K_m: e = (n/m) C(m,3), largest star floor((m-1)/2) >= sqrt(e/5n): Lemma 3 is sharp to a constant
    for m in range(3, 60):
        assert (m - 1) // 2 >= int(sqrt(comb(m, 3) / (5 * m)))
        assert (m - 1) / 2 <= 3 * sqrt(comb(m, 3) / (5 * m)) + 1
    # the recurrences: a -> a - a^k stays below i^(-1/(k-1)); a -> a - sqrt(a) reaches 0 within 2 sqrt(a0) steps
    for k in (2, 3, 4):
        a = 0.999
        for i in range(1, 3000):
            assert a <= i ** (-1.0 / (k - 1)) + 1e-12
            a = a - a ** k
    for a0 in (10.0, 1e3, 1e6):
        a = a0; steps = 0
        while a > 0.25:
            a -= sqrt(a); steps += 1
        assert steps <= 2 * sqrt(a0)
    # two-phase removal with the balanced threshold: steps ~ n^(4(k-1)/(2k-1)), below the paper's n^(2-1/k)
    def steps(n, k, r=3):
        N = n ** r / factorial(r)
        # per step remove max(e^k / N^(k-1), sqrt(e / (5 n^(r-2)))) edges; continuous approximation
        estar = (N ** (k - 1) / sqrt(5 * n ** (r - 2))) ** (1 / (k - 0.5))
        estar = min(estar, N)
        return N ** (k - 1) * (estar ** (1 - k) - N ** (1 - k)) / (k - 1) + 2 * sqrt(5 * n ** (r - 2) * estar)
    for k in (2, 3, 4, 5):
        slope = (log(steps(1e12, k)) - log(steps(1e9, k))) / log(1e3)
        best = 4 * (k - 1) / (2 * k - 1)
        assert abs(slope - best) < 0.01 and best < 2 - 1 / k + 1e-12 and (k > 2 or abs(best - 4 / 3) < 1e-12)
        assert F(4 * (k - 1), 2 * k - 1) == 2 - F(2, 2 * k - 1)
    for r in range(3, 9):
        for k in range(2, 9):
            assert F((r - 1) * (2 * k - 2), 2 * k - 1) < r - 1 - F(1, k)        # balanced Lemma 1 + Lemma 4
            assert (r - F(r, k) <= r - 1 - F(1, k)) == (r >= k + 1)              # Lemma 1 + single edges
            assert (r - F(r, k) <= F((r - 1) * (2 * k - 2), 2 * k - 1)) == (r >= 2 * k)   # which of the two is better
    print('balanced two-phase removal: U_k(n;3) <= c n^(4(k-1)/(2k-1)) = n^(2-2/(2k-1)):',
          ', '.join('k=%d: %.4f (paper %.4f)' % (k, 4 * (k - 1) / (2 * k - 1), 2 - 1 / k) for k in (2, 3, 4, 5)))
    # exponents: Theorem 4 at r = 3 must agree with Theorem 1; the introduction's (4) does not
    assert F((3 - 1) ** 2, 2 * 3 - 3) == F(4, 3) and F((3 - 1) ** 2, 2 * 3 - 1) == F(4, 5)
    for r in (5, 7, 9, 11):
        lo = F((r - 1) ** 2, 2 * r - 3)
        assert F(r, 2) - lo == F(r - 2, 2 * (2 * r - 3)) and lo < F(r, 2)       # the gap for odd r, -> 1/4
    # Theorem 4's construction: n^((r-1)/(2r-3)) cliques on n^((r-2)/(2r-3)) points have ~ n^((r^2-r-1)/(2r-3)) edges
    for r in (3, 5, 7):
        assert F(r - 1, 2 * r - 3) + r * F(r - 2, 2 * r - 3) == F(r * r - r - 1, 2 * r - 3)
        assert F(r * r - r - 1, 2 * r - 3) - F(r - 2, 2 * r - 3) == F((r - 1) ** 2, 2 * r - 3)
    # Theorem 3: number of r-sets meeting a given one in >= r/2 points is at most C(r,r/2) C(n,r/2)
    for r in (2, 4, 6, 8):
        for n in range(r + 1, 40):
            assert sum(comb(r, j) * comb(n - r, j) for j in range(r // 2 + 1)) <= comb(r, r // 2) * comb(n, r // 2)
    # the first-moment display of Theorem 1: [e n^(2/3) (e/L)^L]^(n^(1/3)) < 1 with L = log n/loglog n
    def log_bracket(x, c=1.0):          # x = loglog n
        ln = exp(x); L = c * ln / x
        return 1 + 2 * ln / 3 + L * (1 - log(L))
    x = 2.0
    while log_bracket(x) >= 0:
        x += 0.01
    assert 9.5 < x < 10.5 and all(log_bracket(y / 10.0, 2.0) < 0 for y in range(10, 120))
    print('Theorem 1 lower bound: the displayed first-moment bound is < 1 only once loglog n > %.2f (n > 10^%d);'
          ' with 2 log n/loglog n in place of log n/loglog n it holds for all n >= 16' % (x, int(exp(x) / log(10))))
    print('Lemma 1 mean identities (k = 2, 3), the matching step of Lemma 3, recurrences and exponent arithmetic: ok')


# ---------------------------------------------------------------------------
# 1982_08  minimum dominating pair number
# ---------------------------------------------------------------------------

def dominating_pair_number(adj, n):
    """adj[v] = bitmask of the closed neighbourhood of v"""
    best = 0
    for u in range(n):
        au = adj[u]
        for v in range(u + 1, n):
            c = bin(au | adj[v]).count('1')
            if c > best:
                best = c
    return best


def closed_adjacency(n, edges):
    adj = [1 << i for i in range(n)]
    for a, b in edges:
        adj[a] |= 1 << b; adj[b] |= 1 << a
    return adj


def graph_F(extra=True, perms=None):
    """the 22-vertex graph of 1982_08 (vertices 1..22 -> 0..21).  The printed description (i)-(iii) gives only 40
    edges; 'extra' adds the 15 edges 3+j ~ 8+j, 13+j, 18+j that make it 5-regular."""
    E = set()
    for a in (1, 2):
        for b in (3, 4, 5, 6, 7):
            E.add((a, b))
    for i in (1, 2, 3):
        A = [3 + 5 * i + j for j in range(5)]
        for j in range(5):
            x, y = A[j], A[(j + 1) % 5]
            E.add((min(x, y), max(x, y)))
    seq = [8, 20, 17, 19, 11, 13, 10, 22, 9, 16, 18, 15, 12, 14, 21]
    for j in range(15):
        x, y = seq[j], seq[(j + 1) % 15]
        E.add((min(x, y), max(x, y)))
    if extra:
        perms = perms or [list(range(5))] * 3
        for i in range(3):
            for j in range(5):
                E.add((3 + j, 8 + 5 * i + perms[i][j]))
    return sorted((a - 1, b - 1) for a, b in E)


def dp_lower_bound(l):
    """least T not excluded by: u of maximum degree D-1, sum over v of |N[v] minus N[u]| counted two ways"""
    n = 2 * l; e2 = l * (l - 1)
    dmin = -(-e2 // n)
    for T in range(1, n + 1):
        for Dl in range(dmin, n):
            t = T - Dl - 1
            if t < 0:
                continue
            if e2 + n - Dl - 1 <= Dl * (Dl + 1 + min(t, Dl - 1)) + (n - Dl - 1) * t:
                return T
    return n


def check_82_08():
    section('1982_08  minimum dominating pair number f(l)')
    # the graph F
    E40 = graph_F(extra=False); E = graph_F()
    assert len(E40) == 40 and len(E) == 55 == comb(11, 2)
    adj = closed_adjacency(22, E)
    assert all(bin(a).count('1') == 6 for a in adj)                       # regular of degree 5
    assert dominating_pair_number(adj, 22) == 11
    assert all((adj[u] & adj[v]) != 0 for u in range(22) for v in range(22))      # diameter 2
    deg40 = sorted(bin(a).count('1') - 1 for a in closed_adjacency(22, E40))
    assert deg40 == [2] * 5 + [4] * 15 + [5] * 2
    # the completion is forced: joining 3+j to one vertex in each of A3, A4, A5, DP = 11 iff the three
    # matchings are 'parallel' (same permutation up to renaming A2)
    good = 0; tried = 0
    ident = list(range(5))
    for p4 in permutations(range(5)):
        for p5 in permutations(range(5)):
            tried += 1
            a2 = closed_adjacency(22, graph_F(perms=[ident, list(p4), list(p5)]))
            if all((a2[u] & a2[v]) != 0 for u in range(22) for v in range(u + 1, 22)):
                good += 1
                assert list(p4) == ident and list(p5) == ident
    assert good == 1 and tried == 14400
    print('F as printed has 40 edges (degrees 2,4,5); adding 3+j ~ 8+j, 13+j, 18+j gives the 5-regular graph of'
          ' diameter 2 with 55 edges and DP = 11; this is the only completion of that shape (1 of 14400)')
    # m-expansion
    for m in (2, 3):
        Em = []
        for x in range(22):
            for i in range(m):
                for j in range(i + 1, m):
                    Em.append((x * m + i, x * m + j))
        for (x, y) in E:
            for i in range(m):
                for j in range(m):
                    Em.append((x * m + i, y * m + j))
        assert len(Em) == 66 * m * m - 11 * m
        assert dominating_pair_number(closed_adjacency(22 * m, Em), 22 * m) == 11 * m
    # identity (3) and the constant .954
    for al in (F(1), F(1, 2), F(3, 4)):
        for m in (4, 8, 16, 40):
            am = al * m
            lhs = 66 * m * m - 11 * m + am * (am - 1) / 2 - (F(m) * (22 + al) / 2) * (F(m) * (22 + al) / 2 - 1) / 2
            assert lhs == F(1, 8) * ((3 * al * al - 44 * al + 44) * m * m - (44 + 2 * al) * m)
    root = (22 - 4 * sqrt(22)) / 3
    assert abs(3 * root ** 2 - 44 * root + 44) < 1e-9 and abs(1 / (1 + root / 22) - 0.95323) < 1e-5
    assert min(m for m in range(1, 100) if 3 * m * m - 46 * m >= 0) == 16      # alpha = 1 needs m >= 16
    # lower bound lemma on random graphs: some v with |N[u] u N[v]| >= D + (2e + n - D^2)/n, u of maximum degree
    rnd = random.Random(8208)
    for _ in range(400):
        n = rnd.randint(4, 14)
        pairs = list(combinations(range(n), 2))
        Eg = rnd.sample(pairs, rnd.randint(0, len(pairs)))
        a = closed_adjacency(n, Eg)
        D = max(bin(x).count('1') for x in a)
        assert dominating_pair_number(a, n) * n >= D * n + 2 * len(Eg) + n - D * D or n == 1
    lb = [dp_lower_bound(l) for l in range(2, 31)]
    assert lb[:8] == [3, 4, 5, 6, 7, 8, 9, 10]            # f(l) = l + 1 for 2 <= l <= 9
    assert dp_lower_bound(10) == 10 and dp_lower_bound(11) == 11           # so f(11) = 11: F is optimal
    for l in range(2, 400):
        assert dp_lower_bound(l) >= F(7 * l * l + 6 * l - 1, 8 * l) - 1e-9 or dp_lower_bound(l) >= l
        assert dp_lower_bound(l) >= F(7, 8) * l
    print('lower bound: f(l) >= 7l/8 + 3/4 - 1/(8l); refined count gives f(l) = l+1 for l <= 9 and f(11) = 11;'
          ' table l = 2..30:', lb)
    # random graphs with 2l vertices and exactly C(l,2) edges
    out = []
    for l in (50, 100, 200) + ((400,) if SLOW else ()):
        n = 2 * l
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        Eg = rnd.sample(pairs, comb(l, 2))
        dpn = dominating_pair_number(closed_adjacency(n, Eg), n)
        out.append((l, dpn, round(dpn / l, 4)))
        assert dpn >= F(7, 8) * l
    print('random graphs (l, DP, DP/l):', out, ' (mean 7l/8, but the maximum over pairs is about 1.4 sqrt(l ln l)'
          ' higher: random graphs beat the trivial l+1 only from l of the order of a thousand)')
    # explicit: quartic residues modulo a prime q = 1 (mod 8)
    out = []
    for q in (41, 73, 97, 137, 193, 241, 257):
        res = {pow(x, 4, q) for x in range(1, q)}
        assert len(res) == (q - 1) // 4 and (q - 1) in res
        if q == 41:                                       # the circulant alone: 41 vertices, 205 edges, DP = 20
            a0 = closed_adjacency(q, [(i, j) for i in range(q) for j in range(i + 1, q) if (j - i) % q in res])
            assert dominating_pair_number(a0, q) == 20
        Eg = [(i, j) for i in range(q) for j in range(i + 1, q) if (j - i) % q in res]
        w = q                                             # one more vertex and (q-1)/8 more edges
        Eg += [(i, w) for i in range((q - 1) // 8)]
        l = (q + 1) // 2
        assert len(Eg) == comb(l, 2)
        dpn = dominating_pair_number(closed_adjacency(q + 1, Eg), q + 1)
        out.append((l, dpn, round(dpn / l, 4)))
    assert [x[1] for x in out] == [21, 37, 47, 65, 91, 111, 119]          # l = 21, 37, 49, 69, 97, 121, 129
    print('quartic-residue graphs plus one vertex (l, DP, DP/l):', out)


# ---------------------------------------------------------------------------
# TM_deadlock  (Chen, Graham, Rem 1982)  deadlock free resource contentions
# ---------------------------------------------------------------------------

def rc_nonempty_subsets(n):
    for mask in range(1, 1 << n):
        yield [i for i in range(n) if mask >> i & 1]

def rc_delta(rho, alpha):
    n = len(alpha)
    return [sum(rp[r] for rp in rho) - alpha[r] for r in range(n)]

def rc_P(rho, T):
    return [p for p, rp in enumerate(rho) if any(rp[r] > 0 for r in T)]

def rc_danger_by_definition(rho, alpha):
    """Definition 2-7 literally: some nonempty T and acquisition functions mu on P(T) x T with (1), (2), (3)"""
    n = len(alpha)
    for T in rc_nonempty_subsets(n):
        PT = rc_P(rho, T)
        # choose for each r in T the vectors (mu_p(r))_p with sum alpha(r), 0 <= mu <= rho
        per_r = []
        for r in T:
            opts = [v for v in product(*[range(rho[p][r] + 1) for p in PT]) if sum(v) == alpha[r]]
            per_r.append(opts)
        for choice in product(*per_r):
            if all(any(choice[j][i] < rho[p][T[j]] for j in range(len(T))) for i, p in enumerate(PT)):
                return True
    return False

def rc_danger_by_theorem(rho, alpha):
    n = len(alpha); d = [max(0, x) for x in rc_delta(rho, alpha)]
    return any(sum(d[r] for r in T) >= len(rc_P(rho, T)) for T in rc_nonempty_subsets(n))

def rc_danger_by_game(rho, alpha):
    """a reachable state with no move and an unfinished process (acquire one unit / finish and release everything)"""
    m = len(rho); n = len(alpha)
    start = tuple(tuple([0] * n) for _ in range(m))            # None = finished
    seen = {start}; stack = [start]
    while stack:
        s = stack.pop()
        free = [alpha[r] - sum(a[r] for a in s if a is not None) for r in range(n)]
        moves = []
        for p in range(m):
            a = s[p]
            if a is None:
                continue
            if all(a[r] == rho[p][r] for r in range(n)):
                moves.append(s[:p] + (None,) + s[p + 1:])
            else:
                for r in range(n):
                    if a[r] < rho[p][r] and free[r] > 0:
                        b = a[:r] + (a[r] + 1,) + a[r + 1:]
                        moves.append(s[:p] + (b,) + s[p + 1:])
        if not moves and any(a is not None for a in s):
            return True
        for t in moves:
            if t not in seen:
                seen.add(t); stack.append(t)
    return False

def rc_max_matching(left_adj, n_right, forbidden=None):
    """left_adj[u] = list of right vertices; returns match_left (list, -1 if unmatched) by augmenting paths"""
    match_r = [-1] * n_right; match_l = [-1] * len(left_adj)
    def aug(u, seen):
        for v in left_adj[u]:
            if v == forbidden or v in seen:
                continue
            seen.add(v)
            if match_r[v] < 0 or aug(match_r[v], seen):
                match_r[v] = u; match_l[u] = v
                return True
        return False
    for u in range(len(left_adj)):
        aug(u, set())
    return match_l, match_r

def rc_units(rho, alpha):
    d = rc_delta(rho, alpha)
    return [r for r in range(len(alpha)) for _ in range(max(0, d[r]))]

def rc_free_by_deletions(rho, alpha):
    """Corollary 4-4: for every process x the discrepancy family has an SDR in M minus x"""
    m = len(rho); U = rc_units(rho, alpha)
    if len(U) >= m:
        return False                                        # (10) fails for T = N
    adj = [[p for p in range(m) if rho[p][r] > 0] for r in U]
    for x in range(m):
        ml, _ = rc_max_matching(adj, m, forbidden=x)
        if any(v < 0 for v in ml):
            return False
    return True

def rc_free_by_one_matching(rho, alpha):
    """one matching of the units, then one alternating search from the unmatched processes"""
    m = len(rho); U = rc_units(rho, alpha)
    if len(U) >= m:
        return False
    adj = [[p for p in range(m) if rho[p][r] > 0] for r in U]
    ml, mr = rc_max_matching(adj, m)
    if any(v < 0 for v in ml):
        return False
    radj = [[u for u in range(len(U)) if p in adj[u]] for p in range(m)]
    reach = [p for p in range(m) if mr[p] < 0]; seen = set(reach)
    while reach:
        q = reach.pop()
        for u in radj[q]:
            x = ml[u]
            if x not in seen:
                seen.add(x); reach.append(x)
    return len(seen) == m

def rc_free_by_forest(rho, alpha):
    """Lovasz: choose for every unit of type r a pair of processes requesting r so that the pairs form a forest"""
    m = len(rho); U = rc_units(rho, alpha)
    pairs = [[(p, q) for p in range(m) for q in range(p + 1, m) if rho[p][r] > 0 and rho[q][r] > 0] for r in U]
    def acyclic(edges):
        par = list(range(m))
        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]; x = par[x]
            return x
        for a, b in edges:
            a, b = find(a), find(b)
            if a == b:
                return False
            par[a] = b
        return True
    def rec(i, chosen):
        if i == len(U):
            return True
        for e in pairs[i]:
            if acyclic(chosen + [e]) and rec(i + 1, chosen + [e]):
                return True
        return False
    return rec(0, [])

def rc_request_graph_is_forest(rho):
    m = len(rho); n = len(rho[0])
    par = list(range(m + n))
    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    for p in range(m):
        for r in range(n):
            if rho[p][r]:
                a, b = find(p), find(m + r)
                if a == b:
                    return False
                par[a] = b
    return True

def rc_components(rho):
    m = len(rho); n = len(rho[0])
    par = list(range(m))
    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    for r in range(n):
        ps = [p for p in range(m) if rho[p][r] > 0]
        for p in ps[1:]:
            par[find(p)] = find(ps[0])
    comp = {}
    for p in range(m):
        if any(rho[p]):
            comp.setdefault(find(p), []).append(p)
    return list(comp.values())


def check_TM_deadlock():
    section('TM_deadlock  resource contention systems: Theorem 3-2, Corollary 4-4, Theorem 5-5')
    rnd = random.Random(1982)
    # 1. all discrepancies positive: Definition 2-7 literally, the state-space game, criterion (6), the m matchings of
    #    Corollary 4-4, one matching plus one alternating search, and a forest of pairs (Lovasz) all agree
    cnt = [0, 0]; n_game = 0; n_forest = 0
    for trial in range(6000 if not SLOW else 30000):
        n = rnd.randint(1, 3); m = rnd.randint(1, 4)
        rho = [[rnd.choice((0, 0, 1, 1, 2)) for _ in range(n)] for _ in range(m)]
        alpha = [rnd.randint(0, 3) for _ in range(n)]
        if any(x <= 0 for x in rc_delta(rho, alpha)):
            continue
        a = rc_danger_by_definition(rho, alpha)
        assert a == rc_danger_by_theorem(rho, alpha) == (not rc_free_by_deletions(rho, alpha)) \
            == (not rc_free_by_one_matching(rho, alpha)), (rho, alpha)
        if trial % 3 == 0:
            n_game += 1
            assert rc_danger_by_game(rho, alpha) == a, (rho, alpha)
        if len(rc_units(rho, alpha)) <= 5:
            n_forest += 1
            assert rc_free_by_forest(rho, alpha) == (not a), (rho, alpha)
        cnt[a] += 1
    assert cnt[0] > 100 and cnt[1] > 100
    print('random systems with every delta(r) > 0: %d deadlock free, %d with danger of deadlock; Definition 2-7 ='
          ' Theorem 3-2 = Corollary 4-4 = one matching + alternating search (all), = state-space game (%d cases),'
          ' = a forest of competing pairs (%d cases)' % (cnt[0], cnt[1], n_game, n_forest))
    # 2. abundant resources: (6) with delta = max(0, .) is right unless some type is requested by nobody
    bad = 0; tot = 0
    for trial in range(3000):
        n = rnd.randint(1, 3); m = rnd.randint(1, 3)
        rho = [[rnd.choice((0, 1, 1, 2)) for _ in range(n)] for _ in range(m)]
        alpha = [rnd.randint(0, 5) for _ in range(n)]
        g = rc_danger_by_game(rho, alpha); b = rc_danger_by_theorem(rho, alpha)
        tot += 1
        if g != b:
            bad += 1
            assert b and not g and any(all(rp[r] == 0 for rp in rho) for r in range(n))
        req = [r for r in range(n) if any(rp[r] for rp in rho)]
        if req:
            assert rc_danger_by_theorem([[rp[r] for r in req] for rp in rho], [alpha[r] for r in req]) == g
    assert bad > 0
    print('with abundant types allowed: (6) agrees with the game once unrequested types are dropped'
          ' (%d of %d disagreements, all from a type nobody requests: 0 >= |P(T)| = 0)' % (bad, tot))
    # 3. one resource type: the pigeonhole criterion  sum(rho_p - 1) < alpha
    for trial in range(500):
        m = rnd.randint(1, 4); rho = [[rnd.randint(1, 3)] for _ in range(m)]; alpha = [rnd.randint(0, 6)]
        assert rc_danger_by_game(rho, alpha) == (sum(r[0] - 1 for r in rho) >= alpha[0])
    # 4. the remark closing the proof of Theorem 3-2: delta(r) - |P(T)| >= 0 is false in general
    n = 5
    rho = [[1 if r in (p, (p + 1) % n) else 0 for r in range(n)] for p in range(n)]      # five philosophers
    d = rc_delta(rho, [1] * n)
    assert d == [1] * n and len(rc_P(rho, range(n))) == n and d[0] - n < 0
    # 5. simple systems: Theorem 5-5 says exactly that the bipartite request graph is a forest
    cnt = [0, 0]
    for trial in range(6000):
        n = rnd.randint(1, 5); m = rnd.randint(1, 5)
        rho = [[rnd.choice((0, 0, 1)) for _ in range(n)] for _ in range(m)]
        req = [r for r in range(n) if sum(rp[r] for rp in rho) >= 2]
        if not req:
            continue
        rho = [[rp[r] for r in req] for rp in rho]; alpha = [1] * len(req)
        d = rc_delta(rho, alpha)
        comps = rc_components(rho); PN = sum(len(c) for c in comps)
        assert PN <= sum(d) + len(comps)                                  # Lemma 5-3 summed over components
        forest = rc_request_graph_is_forest(rho)
        assert (PN == sum(d) + len(comps)) == forest == (not rc_danger_by_theorem(rho, alpha)) \
            == rc_free_by_one_matching(rho, alpha)
        # Theorem 4-5: (10) may be checked inside the components
        ok = True
        for c in comps:
            Rc = [r for r in range(len(req)) if any(rho[p][r] for p in c)]
            ok = ok and not rc_danger_by_theorem([[rho[p][r] for r in Rc] for p in c], [1] * len(Rc))
        assert ok == forest
        if trial % 4 == 0 and len(req) <= 3 and m <= 4:
            assert rc_danger_by_game(rho, alpha) == (not forest)
        cnt[forest] += 1
    assert min(cnt) > 300
    print('simple systems (one unit of each type, 0/1 requests): |P(N)| = sum delta + c  <=>  the bipartite'
          ' process-resource graph has no cycle  (%d forests, %d with a cycle)' % (cnt[1], cnt[0]))
    # 6. the dining philosophers
    for n in range(2, 8):
        for mask in range(1, 1 << n):
            hungry = [p for p in range(n) if mask >> p & 1]
            rho = [[1 if r in (p, (p + 1) % n) else 0 for r in range(n)] for p in hungry]
            req = [r for r in range(n) if sum(rp[r] for rp in rho) >= 2]
            if n == 2 and len(hungry) == 2:
                req = [0, 1]
            if not req:
                continue
            rho2 = [[rp[r] for r in req] for rp in rho]
            danger = rc_danger_by_theorem(rho2, [1] * len(req))
            assert danger == (len(hungry) == n)
            if n <= 4:
                assert rc_danger_by_game(rho, [1] * n) == danger
    print('dining philosophers, n = 2..7: danger of deadlock exactly when all n wish to eat')
    # 7. size of the SDR problem: the number of discrepancy units is not bounded by m + n, but a deadlock free
    #    system has fewer than m of them
    rho = [[50], [50], [50]]; alpha = [20]
    assert len(rc_units(rho, alpha)) == 130 and not rc_free_by_one_matching(rho, alpha)
    assert rc_free_by_one_matching([[50], [50], [50]], [148]) and not rc_free_by_one_matching([[50], [50], [50]], [147])


CHECKS = [check_81_16, check_82_01, check_82_02, check_82_03, check_82_04, check_82_05, check_82_08,
          check_TM_deadlock]

if __name__ == '__main__':
    for fn in CHECKS:
        if ONLY and not any(a in fn.__name__ for a in ONLY):
            continue
        fn()
    print('\nall requested checks passed')
