#!/usr/bin/env python3
"""Reader computations for batch 14:
   1978_07_scheduling, 1980_11_number_theory (Erdos-Graham monograph), 1981_01, 1981_02, 1981_04.

Run:  python3 batch-14-checks.py              (default sizes, a few minutes)
      python3 batch-14-checks.py slow         (the full ranges quoted in the notes; much longer)
      python3 batch-14-checks.py veryslow     (adds the searches that take of the order of an hour)
      python3 batch-14-checks.py 80_11_split  (only the checks whose name contains the argument)

Plain Python 3, standard library only (no numpy).  Each function is named as it is cited in the notes
([reader-computation `check_...`]).  Every line printed is "ok" or "FAIL"; the exit status is 1 if any
statement recorded in the notes fails.  Where the default run uses a smaller range than the note quotes,
the line says so and the full range is run with `slow`.

Layout.  The file was assembled from five parts written by the main reader and four forked readers of
the same batch; each part keeps its own helpers (a helper name used by two parts carries a prefix
_c78_, _c9_, _c10_ in the later part):
   1. 1978_07 and 1980_11 sections 2-6            check_78_07, check_80_11_<topic>
   2. 1980_11 sections 7-8                        check_80_11_<topic>
   3. 1980_11 section 9 and the Added in proof    check_80_11_<topic>   (`slow`, or FULL=1 in the
                                                  environment, switches on the ranges marked "(FULL)")
   4. 1980_11 section 10                          check_80_11_pNN_<topic>, NN = problem number of the
                                                  1963 list (`slow` adds three Mersenne exponents)
   5. 1981_01, 1981_02, 1981_04                   check_1981_01, check_1981_02, check_1981_04  (`heavy` or `veryslow`
                                                  adds the 9 x q and 10 x q rectangles to check_1981_01)
"""
import sys
import os
import re
import math
import time
import bisect
import random
import itertools
from fractions import Fraction as Fr
from functools import reduce
from decimal import Decimal, getcontext
from collections import defaultdict
from itertools import combinations_with_replacement

sys.setrecursionlimit(100000)
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
_ARGS = sys.argv[1:]
VERYSLOW = 'veryslow' in _ARGS
SLOW = VERYSLOW or 'slow' in _ARGS
ONLY = [a for a in _ARGS if a not in ('slow', 'veryslow', 'heavy')]
_RESULTS = []
HERE = os.path.dirname(os.path.abspath(__file__))


def check(name, cond, detail=''):
    _RESULTS.append((name, bool(cond)))
    print(('ok   ' if cond else 'FAIL ') + name + ((' -- ' + str(detail)) if detail != '' else ''))
    sys.stdout.flush()
    return bool(cond)


# ----------------------------------------------------------------------------------------------
# generic helpers (main reader)
# ----------------------------------------------------------------------------------------------
def is_prime(n):
    """Miller-Rabin to the twelve bases 2..37: a proof below 3.3e24, a strong pseudoprime test beyond."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b'\0\0'
    for i in range(2, int(n ** .5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def lcm_range(a, b):
    L = 1
    for k in range(a, b + 1):
        L = L * k // math.gcd(L, k)
    return L


def lcm_list(xs):
    L = 1
    for k in xs:
        L = L * k // math.gcd(L, k)
    return L


def first_fit(ws, W):
    bins = []
    for w in ws:
        for i in range(len(bins)):
            if bins[i] + w <= W:
                bins[i] += w
                break
        else:
            bins.append(w)
    return len(bins)


def ffd(ws, W):
    return first_fit(sorted(ws, reverse=True), W)


def pi_decimals(nd):
    """First nd decimals of pi (Machin's formula with the decimal module)."""
    getcontext().prec = nd + 20

    def arctan_inv(x):
        x = Decimal(x)
        s = Decimal(0)
        term = 1 / x
        x2 = x * x
        n = 1
        sign = 1
        eps = Decimal(10) ** (-(nd + 15))
        while term > eps:
            s += sign * term / n
            term /= x2
            n += 2
            sign = -sign
        return s
    pi = 4 * (4 * arctan_inv(5) - arctan_inv(239))
    return str(pi)[2:2 + nd]


# ----------------------------------------------------------------------------------------------
# 1978_07  The combinatorial mathematics of scheduling (Scientific American)
# ----------------------------------------------------------------------------------------------
def check_78_07():
    def list_schedule(times, m):
        free = [0] * m
        for t in times:
            i = min(range(m), key=lambda j: free[j])
            free[i] += t
        return max(free)
    L = [7, 4, 5, 6, 5, 3, 7, 6, 5, 5, 4, 3, 12]
    check('78_07 list (7,4,5,6,5,3,7,6,5,5,4,3,12) on 6 processors finishes at 22, total 72 = 6*12, decreasing order 14',
          list_schedule(L, 6) == 22 and sum(L) == 72 and list_schedule(sorted(L, reverse=True), 6) == 14)
    Ls = [9, 9, 8, 8, 7, 7, 6, 6, 5, 5, 5]
    check('78_07 decreasing list (9,9,8,8,7,7,6,6,5,5,5) on 5 processors finishes at 19, total 75 = 5*15',
          list_schedule(Ls, 5) == 19 and sum(Ls) == 75)
    years = math.factorial(20) / 1e6 / (365.25 * 86400)
    check('78_07 20! lists at 10^6 per second: %.0f years ("more than 70,000")' % years, 70000 < years < 80000)
    ex = [6] * 7 + [10] * 7 + [16] * 3 + [34] * 10 + [51] * 10
    check('78_07 first-fit example, capacity 101: 17 bins, total 1010 = 10*101', first_fit(ex, 101) == 17 and sum(ex) == 1010)
    printed = [441] + [252] * 7 + [127] * 5 + [106] * 4 + [84] * 2 + [47, 38, 37] + [12] * 3 + [10] * 6 + [9] * 2
    fixed = [442] + [252] * 7 + [127] * 5 + [106] * 4 + [85, 84, 46, 37, 37] + [12] * 3 + [10] * 6 + [9] * 2

    def raising(l):
        base = ffd(l, 524)
        out = []
        for x in sorted(set(l)):
            l2 = list(l)
            l2.remove(x)
            if ffd(l2, 524) > base:
                out.append(x)
        return base, out
    check('78_07 FFD figure as printed (33 weights, capacity 524): total 3668 = 7*524, FFD = 7, and NO single removal raises it',
          len(printed) == 33 and sum(printed) == 3668 == 7 * 524 and raising(printed) == (7, []))
    check('78_07 hand-corrected list (= 1978_15 Fig. 14): total 3668, FFD = 7, removing 46 gives 8, and 46 is the only such weight',
          sum(fixed) == 3668 and raising(fixed) == (7, [46]))
    # the hundred ten-digit weights of [pdf 6]
    path = os.path.join(HERE, '..', '..', 'corpus', 'text', '1978_07_scheduling.txt')
    blocks = [int(pi_decimals(1000)[i:i + 10]) for i in range(0, 950, 10)]
    foreign = [8903894223, 2858849455, 9550031194, 6252505467, 4157424218]
    check('78_07 95 blocks of pi + the five foreign blocks sum to exactly 5*10^11',
          sum(blocks) + sum(foreign) == 5 * 10 ** 11 and blocks[0] == 1415926535)
    if os.path.exists(path):
        txt = open(path).read()
        pg = txt.split('=== page 6 [ocr] ===')[1].split('=== page 7 [ocr] ===')[0]
        ns = [int(x) for x in re.findall(r'(?<!\d)\d{10}(?!\d)', pg)]
        lost = sorted(set(blocks) - set(ns))
        check('78_07 OCR of pdf 6: 98 ten-digit numbers = 93 blocks of pi + the 5 foreign blocks; the two lost blocks restore 5*10^11',
              len(ns) == 98 and len(set(ns) & set(blocks)) == 93 and sorted(set(ns) - set(blocks)) == sorted(foreign)
              and lost == [5493038196, 5982534904] and sum(ns) == 488524426900 and sum(ns) + sum(lost) == 5 * 10 ** 11)
    else:
        print('     (corpus text for 1978_07 not found: OCR comparison skipped)')
    # can removing a weight raise FFD on small lists?
    cnt = 0
    any_raise = 0
    for C in range(2, 11):
        for n in range(2, 9):
            for l in combinations_with_replacement(range(C, 0, -1), n):
                cnt += 1
                base = first_fit(l, C)
                prev = None
                for i in range(n):
                    if l[i] == prev:
                        continue
                    prev = l[i]
                    if first_fit(l[:i] + l[i + 1:], C) > base:
                        any_raise += 1
    check('78_07 capacity <= 10, at most 8 weights (92305 lists): no single removal raises FFD', cnt == 92305 and any_raise == 0)
    cnt = 0
    found = None
    for C in range(2, 14):
        for n in range(2, 10 if SLOW else 9):
            for l in combinations_with_replacement(range(C, 0, -1), n):
                cnt += 1
                if first_fit(l[1:], C) > first_fit(l, C):
                    found = (C, l)
    check('78_07 capacity <= 13, at most %d weights (%d lists%s): removing the LARGEST weight never raises FFD'
          % (9 if SLOW else 8, cnt, '' if SLOW else '; 9 weights, 1143953 lists, with `slow`'),
          found is None and (cnt == 1143953 if SLOW else True))
    rng = random.Random(7)
    trials = 7500000 if SLOW else 250000
    hit_largest = 0
    hit_any = 0
    for _ in range(trials):
        C = rng.randint(10, 60)
        n = rng.randint(6, 16)
        lo = rng.choice([1, 1, 2, C // 10 + 1])
        l = sorted((rng.randint(lo, C) if rng.random() < 0.6 else rng.randint(lo, max(lo, C // 3)) for _ in range(n)), reverse=True)
        base = first_fit(l, C)
        if first_fit(l[1:], C) > base:
            hit_largest += 1
        prev = None
        for i in range(1, n):
            if l[i] == prev:
                continue
            prev = l[i]
            if first_fit(l[:i] + l[i + 1:], C) > base:
                hit_any += 1
                break
    check('78_07 %d random lists (6-16 weights, capacity 10-60): no removal of the largest raises FFD, and no single removal at all'
          % trials, hit_largest == 0 and hit_any == 0)


# ----------------------------------------------------------------------------------------------
# 1980_11  Erdos-Graham monograph, chapter 2 (van der Waerden)
# ----------------------------------------------------------------------------------------------
def check_80_11_weintraub():
    a, d = 3430751869, 87297210
    check('80_11 Weintraub: 3430751869 + 87297210 t is prime for t = 0..16', all(is_prime(a + d * t) for t in range(17)))


def check_80_11_ap_family():
    def aps_through(n, x):
        S = {(x,)}
        for d in range(1, n):
            lo = (x - 1) // d
            hi = (n - x) // d
            for i in range(lo + 1):
                for j in range(hi + 1):
                    if i + j >= 1:
                        S.add(tuple(range(x - i * d, x + j * d + 1, d)))
        return len(S)
    best = [max(aps_through(n, x) for x in range(1, n + 1)) for n in range(1, 13)]
    check('80_11 progressions of [1,n] through the best point, n = 1..12: 1,2,4,7,12,16,22,29,39,45,56,65',
          best == [1, 2, 4, 7, 12, 16, 22, 29, 39, 45, 56, 65])
    check('80_11 the point [n/2] gives only 10 for n = 5 and 34 for n = 9; for n = 11 the best points are 5 and 7, not 6',
          aps_through(5, 2) == 10 and aps_through(9, 4) == 34
          and [x for x in range(1, 12) if aps_through(11, x) == 56] == [5, 7])

    def is_ap(s):
        s = sorted(s)
        return len(s) <= 2 or all(s[i + 1] - s[i] == s[1] - s[0] for i in range(len(s) - 1))

    def maxfam(n):
        sets = [frozenset(c) for r in range(1, n + 1) for c in itertools.combinations(range(1, n + 1), r)]
        m = len(sets)
        adj = [0] * m
        for i in range(m):
            for j in range(i + 1, m):
                I = sets[i] & sets[j]
                if I and is_ap(I):
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
        best = [0, None]

        def bk(Pm, size, chosen):
            if size + bin(Pm).count('1') <= best[0]:
                return
            if Pm == 0:
                best[0] = size
                best[1] = list(chosen)
                return
            while Pm:
                if size + bin(Pm).count('1') <= best[0]:
                    return
                v = (Pm & -Pm).bit_length() - 1
                chosen.append(v)
                bk(Pm & adj[v], size + 1, chosen)
                chosen.pop()
                Pm &= ~(1 << v)
        bk((1 << m) - 1, 0, [])
        return best[0], [sorted(sets[i]) for i in best[1]]
    res = [maxfam(n) for n in range(1, 7)]
    check('80_11 largest family of subsets of [1,n] with pairwise intersections nonempty progressions, n = 1..6: 1,2,4,7,12,17',
          [r[0] for r in res] == [1, 2, 4, 7, 12, 17])
    check('80_11 so for n = 6 the star of progressions through one point (16) is beaten by one set; a 17-family contains non-progressions',
          res[5][0] == best[5] + 1 and any(not is_ap(s) for s in res[5][1]))
    nonap = sorted(s for s in res[5][1] if not is_ap(s))
    check('80_11 the 17-family found for n = 6 contains the non-progressions {1,3,6},{2,3,6},{3,4,6},{3,5,6}',
          all(x in nonap for x in ([1, 3, 6], [2, 3, 6], [3, 4, 6], [3, 5, 6])), nonap)


def check_80_11_Mn():
    M = [None, 1, 2, 4, 10, 20, 48, 104, 282, 496, 1066, 2460, 6128, 12840, 29380, 74904, 212728, 368016, 659296,
         1371056, 2937136]

    def brute(n):
        cnt = 0
        for p in itertools.permutations(range(1, n + 1)):
            pos = [0] * (n + 1)
            for i, v in enumerate(p):
                pos[v] = i
            ok = True
            for a in range(1, n + 1):
                for d in range(1, (n - a) // 2 + 1):
                    x, y, z = pos[a], pos[a + d], pos[a + 2 * d]
                    if x < y < z or x > y > z:
                        ok = False
                        break
                if not ok:
                    break
            cnt += ok
        return cnt
    check('80_11 M(n), n <= 8, by brute force agrees with Table 1 (1,2,4,10,20,48,104,282)',
          [brute(n) for n in range(1, 9)] == M[1:9])
    f = math.factorial
    r = [M[n] ** (1 / n) for n in range(1, 21)]
    check('80_11 M(n)^(1/n): 1.41 at n=2, 2.106 at n=20, local peaks at 8 and 16 (2.024 > 1.993, 2.153 > 2.125)',
          abs(r[1] - 1.414) < .001 and abs(r[19] - 2.106) < .001 and abs(r[7] - 2.024) < .001 and abs(r[8] - 1.993) < .001
          and abs(r[15] - 2.153) < .001 and abs(r[16] - 2.125) < .001)
    q = [M[n + 1] / M[n] for n in range(1, 20)]
    check('80_11 ratios M(n+1)/M(n), n < 20, lie between 1.73 and 2.84', 1.72 < min(q) < 1.74 and 2.83 < max(q) < 2.85,
          '%.3f .. %.3f' % (min(q), max(q)))
    check('80_11 M(2n-1) <= (n!)^2 and M(2n) <= (n+1)(n!)^2 hold on Table 1',
          all(M[2 * n - 1] <= f(n) ** 2 for n in range(1, 11)) and all(M[2 * n] <= (n + 1) * f(n) ** 2 for n in range(1, 11)))
    check('80_11 the printed "M(2n+1) <= (n+1)(n!)^2" fails for n = 1, 2 (4 > 2, 20 > 12) and holds for 3 <= n <= 9',
          [n for n in range(1, 10) if M[2 * n + 1] > (n + 1) * f(n) ** 2] == [1, 2])


def _80_f_nk(n, k, budget):
    """least N such that every +-1 colouring of [1,N] has an n-term progression with |sum| > k (exhaustive DFS)."""
    best = [0]
    col = []
    nodes = [0]

    def ok_last(N):
        for d in range(1, (N - 1) // (n - 1) + 1):
            s = 0
            for u in range(n):
                s += col[N - 1 - u * d]
            if abs(s) > k:
                return False
        return True

    def dfs(N):
        nodes[0] += 1
        if nodes[0] > budget:
            return
        if N > best[0]:
            best[0] = N
        for c in ((1,) if N == 0 else (1, -1)):
            col.append(c)
            if ok_last(N + 1):
                dfs(N + 1)
            col.pop()
    dfs(0)
    return best[0] + 1, nodes[0] <= budget


def check_80_11_fnk():
    want = {2: 3, 3: 9, 4: 13, 5: 22, 6: 11, 7: 49, 8: 57, 9: 65}
    top = 9 if SLOW else 8
    got = {n: _80_f_nk(n, 1, 6000000) for n in range(2, top + 1)}
    check('80_11 f(n,1) = 3,9,13,22,11,49,57,65 for n = 2..9 (exhaustive%s)' % ('' if SLOW else '; n <= 8 here, n = 9 with `slow`'),
          all(got[n] == (want[n], True) for n in got), got)
    check('80_11 even n: f(n,1) = f(n,0) = 2^v (n-1) + 1 with 2^v || n (n = 2,4,6,8)',
          all(want[n] == (n & -n) * (n - 1) + 1 for n in (2, 4, 6, 8)))
    check('80_11 f(4,2) = W(4) = 35 and f(6,2) = 42', _80_f_nk(4, 2, 3000000) == (35, True) and _80_f_nk(6, 2, 3000000) == (42, True))
    if SLOW:
        a = _80_f_nk(8, 3, 6000000)
        b = _80_f_nk(7, 3, 1500000)
        check('80_11 lower bounds f(8,2) = f(8,3) >= 64 and f(7,3) >= 75 (budgeted search)', a[0] >= 64 and b[0] >= 75, (a, b))


_80_H4_WITNESS = ('aaabaabaaabbbcaaababbbcccaacaaabbabbacbbbcccbcbbcaaacccaccab'
                  'abaabbababccbccbcbaacbccbabcbacbccacaaacbbbaaabaa')


def check_80_11_canonical_vdw():
    def H(n, budget):
        best = [0]
        col = []
        nodes = [0]

        def ok_last(N):
            for d in range(1, (N - 1) // (n - 1) + 1):
                s = set(col[N - 1 - u * d] for u in range(n))
                if len(s) == 1 or len(s) == n:
                    return False
            return True

        def dfs(N, mx):
            nodes[0] += 1
            if nodes[0] > budget:
                return
            if N > best[0]:
                best[0] = N
            for c in range(mx + 2):
                col.append(c)
                if ok_last(N + 1):
                    dfs(N + 1, max(mx, c))
                col.pop()
        dfs(0, -1)
        return best[0] + 1, nodes[0] <= budget
    check('80_11 canonical van der Waerden: H(2) = 2, H(3) = 9 (exhaustive over set partitions)',
          H(2, 10 ** 6) == (2, True) and H(3, 10 ** 6) == (9, True))
    w = _80_H4_WITNESS
    bad = 0
    for a in range(len(w)):
        for d in range(1, (len(w) - 1 - a) // 3 + 1):
            s = {w[a], w[a + d], w[a + 2 * d], w[a + 3 * d]}
            if len(s) in (1, 4):
                bad += 1
    check('80_11 H(4) >= 110: a partition of [1,109] with no 4-term progression constant or injective',
          len(w) == 109 and bad == 0, '%d classes' % len(set(w)))
    blk = '11221122'
    check('80_11 the block colouring 1,1,2,2,1,1,2,2 of [1,8] has no monochromatic 3-term progression',
          not any(blk[a] == blk[a + d] == blk[a + 2 * d] for a in range(8) for d in range(1, 4) if a + 2 * d < 8))


def _80_r3(n):
    best = [0]

    def dfs(i, chosen):
        if len(chosen) + (n - i + 1) <= best[0]:
            return
        if i > n:
            best[0] = len(chosen)
            return
        s = set(chosen)
        if all((2 * b - i) not in s for b in chosen):
            dfs(i + 1, chosen + [i])
        dfs(i + 1, chosen)
    dfs(1, [])
    return best[0]


def check_80_11_r3():
    v = [_80_r3(n) for n in range(1, 21)]
    check('80_11 largest subsets of [1,n] without 3-term progressions, n = 1..20; r_3(14) = 8',
          v == [1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9] and v[13] == 8)


def check_80_11_nonaveraging():
    def ok(S):
        for i, a in enumerate(S):
            ss = set()
            for j, x in enumerate(S):
                if j != i:
                    ss |= {s + x - a for s in ss} | {x - a}
            if 0 in ss:
                return False
        return True

    def F(n):
        best = [0]

        def dfs(i, chosen):
            if len(chosen) + (n - i + 1) <= best[0]:
                return
            if i > n:
                best[0] = len(chosen)
                return
            if ok(chosen + [i]):
                dfs(i + 1, chosen + [i])
            dfs(i + 1, chosen)
        dfs(1, [])
        return best[0]
    want = [1, 2, 2, 3, 4, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 8, 8, 8]
    top = 24
    got = [F(n) for n in range(1, top + 1)]
    check('80_11 non-averaging sets: F(n) = 1,2,2,3,4,4,4,4,4,5,6,6,6,6,6,7,7,8,8,8,8,8,8,8 for n = 1..24 (n <= %d here)' % top,
          got == want[:top])
    check('80_11 F(n) first differs from r_3(n) at n = 9 (4 against 5)', want[8] == 4 and _80_r3(9) == 5
          and all(want[n - 1] == _80_r3(n) for n in range(1, 9)))


def check_80_11_abelian():
    def has_power_suffix(w, k):
        n = len(w)
        for L in range(1, n // k + 1):
            b0 = sorted(w[n - L:n])
            if all(sorted(w[n - (j + 1) * L:n - j * L]) == b0 for j in range(1, k)):
                return True
        return False

    def longest(alpha, k, cap):
        best = [0]
        w = []

        def dfs():
            if len(w) > best[0]:
                best[0] = len(w)
            if best[0] >= cap:
                return
            for c in range(alpha):
                if not w and c > 0:
                    break
                w.append(c)
                if not has_power_suffix(w, k):
                    dfs()
                w.pop()
                if best[0] >= cap:
                    return
        dfs()
        return best[0]
    check('80_11 longest binary word without an abelian cube: 9 (every 10-step walk in E^2 has 4 points in progression)',
          longest(2, 3, 200) == 9)
    check('80_11 longest ternary word without an abelian square: 7 (so the E^3 case is a finite check); binary: 3',
          longest(3, 2, 200) == 7 and longest(2, 2, 200) == 3)
    check('80_11 four letters without abelian squares, and two letters without abelian 4th powers, reach length 60 at once',
          longest(4, 2, 60) == 60 and longest(2, 4, 60) == 60)


def check_80_11_sylvester_ap():
    top = 20
    found = []
    for N in range(2, top + 1):
        for mask in range(1 << (N - 1)):
            A = [0] + [i for i in range(1, N) if mask >> (i - 1) & 1] + [N]
            g = 0
            for x in A:
                g = math.gcd(g, x)
            if g != 1:
                continue
            S = set(A)
            good = True
            for a, b in itertools.combinations(A, 2):
                if not ((2 * a - b) in S or (2 * b - a) in S or ((a + b) % 2 == 0 and (a + b) // 2 in S)):
                    good = False
                    break
            if good:
                found.append(A)
    check('80_11 sets in [0,N], N <= %d, containing 0 and N with gcd 1, in which every pair extends to a 3-term progression: '
          'only {0,1,2} and {0,2,3,4,6}' % top,
          found == [[0, 1, 2], [0, 2, 3, 4, 6]], found)


def check_80_11_rudin():
    def sq(a, d, t):
        c = 0
        for k in range(t):
            v = a + k * d
            r = math.isqrt(v)
            c += r * r == v
        return c
    idx = [k for k in range(30) if math.isqrt(1 + 24 * k) ** 2 == 1 + 24 * k]
    check('80_11 squares in 1 + 24k occur at k = 0,1,2,5,7,12,15,22,26 (generalized pentagonal numbers)',
          idx == [0, 1, 2, 5, 7, 12, 15, 22, 26])
    check('80_11 the first 10^4 terms of 1 + 24k contain 163 squares = %.3f sqrt(t); sqrt(8/3) = 1.633' % (sq(1, 24, 10000) / 100),
          sq(1, 24, 10000) == 163)
    B = 400
    best = {t: max(sq(a, d, t) for d in range(1, B) for a in range(0, B)) for t in (10, 20, 30)}
    check('80_11 most squares among the first 10, 20, 30 terms of a + kd with a, d < %d: 5, 7, 9, attained by 1 + 24k' % B,
          best == {10: 5, 20: 7, 30: 9} and [sq(1, 24, t) for t in (10, 20, 30)] == [5, 7, 9])
    check('80_11 49 + 120k has 4 squares among its first 5 terms', sq(49, 120, 5) == 4)


def check_80_11_stanley():
    def stanley(a, count):
        seq = [0, a]
        forbidden = {2 * a}
        x = a
        while len(seq) < count:
            x += 1
            if x in forbidden:
                continue
            for y in seq:
                forbidden.add(2 * x - y)
            seq.append(x)
        return seq
    al = math.log(3) / math.log(2)
    s1 = stanley(1, 2101)

    def no2(n):
        while n:
            if n % 3 == 2:
                return False
            n //= 3
        return True
    check('80_11 Stanley sequence S(0,1) = integers without the digit 2 in base 3 (2000 terms); a_2000 = 88290',
          s1[:2000] == [n for n in range(200000) if no2(n)][:2000] and s1[2000] == 88290)
    s4 = stanley(4, 2101)
    check('80_11 S(0,4) begins 0,4,5,7,11,12,16,23,26,31,33,37,38,44,49,56,73,78,80,85,95,99; a_2000 = 262751',
          s4[:22] == [0, 4, 5, 7, 11, 12, 16, 23, 26, 31, 33, 37, 38, 44, 49, 56, 73, 78, 80, 85, 95, 99] and s4[2000] == 262751)
    r1 = [s1[n] / n ** al for n in range(200, 2100)]
    r4 = [s4[n] / n ** al for n in range(200, 2100)]
    check('80_11 a_n / n^(log 3/log 2), 200 <= n < 2100: within [1/2, 1] for a = 1, within [0.8, 1.7] for a = 4',
          0.5 <= min(r1) and max(r1) <= 1 and 0.8 <= min(r4) and max(r4) <= 1.7)
    g4 = [s4[n] * math.log(n) / n ** 2 for n in (1000, 2000)]
    check('80_11 a = 4: a_n log n / n^2 at n = 1000, 2000 lies in [0.43, 0.54]', all(0.43 <= v <= 0.54 for v in g4), g4)
    others = {a: stanley(a, 2101) for a in (2, 3, 6, 5, 7)}
    okr = all(0.5 <= min(others[a][n] / n ** al for n in range(200, 2100))
              and max(others[a][n] / n ** al for n in range(200, 2100)) <= 1 for a in (2, 3, 6))
    check('80_11 the ratio stays in [1/2, 1] also for a = 2, 3, 6; a_2000 = 236605, 283537 for a = 5, 7',
          okr and others[5][2000] == 236605 and others[7][2000] == 283537)


def check_80_11_klarner_rado():
    def closure(maps, N):
        S = {1}
        stack = [1]
        while stack:
            x = stack.pop()
            for a, b in maps:
                y = a * x + b
                if y <= N and y not in S:
                    S.add(y)
                    stack.append(y)
        return len(S)

    def distinct(maps, L):
        cur = {(1, 0)}
        for _ in range(L):
            cur = {(a * c, a * d + b) for (c, d) in cur for (a, b) in maps}
        return len(cur)
    systems = [([(2, 1), (3, 1), (6, 1)], [.37, .27, .20, .15, .12, .09]),
               ([(2, 0), (3, 2), (6, 3)], [.52, .46, .42, .38, .36, .33]),
               ([(2, 1), (3, 0), (6, 2)], [.38, .37, .36, .33, .32, .30]),
               ([(2, 1), (3, 1)], [.33, .19, .12, .07, .04, .03])]
    top = 7
    ok = True
    for maps, want in systems:
        got = [closure(maps, 10 ** e) / 10 ** e for e in range(2, top + 1)]
        ok = ok and all(abs(g - w) <= 0.0051 for g, w in zip(got, want))
    check('80_11 Klarner-Rado closures of {1}: proportions in [1,10^e], e = 2..%d, as recorded for the four systems' % top, ok)
    check('80_11 {2x+1, 3x+1, 6x+1} is not free: 242 distinct maps among the 243 compositions of length 5',
          distinct(systems[0][0], 5) == 242 and distinct(systems[0][0], 4) == 81)
    check('80_11 {2x, 3x+2, 6x+3} and {2x+1, 3x, 6x+2} are free up to length 7',
          distinct(systems[1][0], 7) == 3 ** 7 and distinct(systems[2][0], 7) == 3 ** 7)


# ----------------------------------------------------------------------------------------------
# 1980_11  chapter 3 (covering congruences)
# ----------------------------------------------------------------------------------------------
def _80_covering(mods, budget=None):
    """Residues a_d (d in mods, distinct moduli) covering Z, or None.  DFS on the least uncovered point, memoised.
    With a budget, raises TimeoutError when it is exhausted."""
    L = lcm_list(mods)
    full = (1 << L) - 1
    masks = {}
    for d in mods:
        base = 0
        for x in range(0, L, d):
            base |= 1 << x
        masks[d] = [((base << r) & full) for r in range(d)]
    seen = set()
    nodes = [0]

    def dfs(cov, unused, assign):
        nodes[0] += 1
        if budget and nodes[0] > budget:
            raise TimeoutError
        if cov == full:
            return dict(assign)
        if not unused:
            return None
        unc = L - bin(cov).count('1')
        if sum(Fr(1, d) for d in unused) * L < unc:
            return None
        key = (cov, unused)
        if key in seen:
            return None
        x = (~cov & full)
        x = (x & -x).bit_length() - 1
        for d in unused:
            res = dfs(cov | masks[d][x % d], tuple(e for e in unused if e != d), assign + [(d, x % d)])
            if res:
                return res
        seen.add(key)
        return None
    return dfs(0, tuple(sorted(mods)), [])


def check_80_11_cover360():
    D = [d for d in range(2, 361) if 360 % d == 0 and is_prime(d + 1)]
    check('80_11 divisors d > 1 of 360 with d + 1 prime: 2,4,6,10,12,18,30,36,40,60,72,180',
          D == [2, 4, 6, 10, 12, 18, 30, 36, 40, 60, 72, 180])
    system = {2: 0, 4: 1, 6: 3, 10: 7, 12: 11, 18: 1, 30: 1, 36: 7, 40: 23, 60: 19, 72: 67, 180: 175}
    check('80_11 the recorded system on these twelve moduli covers a full period',
          sorted(system) == D and all(any(x % d == r for d, r in system.items()) for x in range(360)))
    c = _80_covering(D)
    check('80_11 the search finds a covering on them', c is not None and all(any(x % d == r for d, r in c.items()) for x in range(360)))
    check('80_11 without the modulus 2 the reciprocals sum to 7/9 < 1', sum(Fr(1, d) for d in D if d != 2) == Fr(7, 9))


def check_80_11_Bn():
    check('80_11 no covering system with distinct moduli from {2,3,4,5,6,8,9,10} (exhaustive)',
          _80_covering([2, 3, 4, 5, 6, 8, 9, 10]) is None)
    c = _80_covering([2, 3, 4, 6, 12])
    check('80_11 {2,3,4,6,12} carries a covering system', c is not None and all(any(x % d == r for d, r in c.items()) for x in range(12)))
    check('80_11 7 and 11 are prime to every other modulus in [2,11] (so they cannot help below 12)',
          all(math.gcd(p, m) == 1 for p in (7, 11) for m in range(2, 12) if m != p))


def check_80_11_2r():
    ok = True
    for r in range(1, 9):
        unc = [x for x in range(0, 3 * 2 ** r) if not any(x % 2 ** i == 2 ** (i - 1) for i in range(1, r + 1))]
        ok = ok and unc == list(range(0, 3 * 2 ** r, 2 ** r))
    check('80_11 the congruences 2^(i-1) mod 2^i, 1 <= i <= r, cover exactly the non-multiples of 2^r (r <= 8)', ok)


def check_80_11_lucas_pair():
    Mv = 1786772701928802632268715130455793
    Nv = 1059683225053915111058165141686995
    primes18 = [2, 3, 5, 7, 17, 11, 61, 47, 19, 41, 53, 109, 31, 2207, 5779, 2521, 1087, 4481]
    L = [Mv, Nv]
    for i in range(2, 8640 + 200):
        L.append(L[-1] + L[-2])
    unc = [n for n in range(8640) if all(L[n] % p for p in primes18)]
    check('80_11 printed pair: 43 of the 8640 index classes are covered by none of the 18 primes; all = 31 mod 64; first n = 159',
          len(unc) == 43 and all(n % 64 == 31 for n in unc) and unc[0] == 159 and math.gcd(Mv, Nv) == 1)
    v = L[159]
    check('80_11 L_159 has 67 digits, is composite (Miller-Rabin) and has no prime factor below 2*10^5',
          len(str(v)) == 67 and not is_prime(v) and all(v % p for p in primes_upto(200000)))


def check_80_11_sierpinski():
    cs = [3, 5, 7, 13, 19, 37, 73]
    check('80_11 78557*2^n + 1 is divisible by one of 3,5,7,13,19,37,73 for every n (period 36)',
          all(any((78557 * pow(2, n, p) + 1) % p == 0 for p in cs) for n in range(1, 73))
          and all(pow(2, 36, p) == 1 for p in cs))
    check('80_11 383*2^6393 + 1 passes the strong pseudoprime test to twelve bases', is_prime(383 * 2 ** 6393 + 1))
    small = [k for k in range(1, 3061, 2) if all(not is_prime(k * 2 ** n + 1) for n in range(1, 60))]
    check('80_11 odd k < 3061 with k*2^n + 1 composite for all 1 <= n < 60: 35 of them, the first 47,217,257,383,481,587',
          len(small) == 35 and small[:6] == [47, 217, 257, 383, 481, 587], len(small))


def check_80_11_covering_numbers():
    top = 150
    cov = []
    prim = []
    und = []
    for n in range(2, top + 1):
        D = [d for d in range(2, n + 1) if n % d == 0]
        if sum(Fr(1, d) for d in D) < 1:
            continue
        if any(n % m == 0 for m in prim):
            cov.append(n)
            continue
        try:
            if _80_covering(D, budget=400000):
                cov.append(n)
                prim.append(n)
        except TimeoutError:
            und.append(n)
    want = [12, 24, 36, 48, 60, 72, 80, 84, 90, 96, 108, 120, 132, 144]
    check('80_11 covering numbers up to %d: %s; primitive: 12, 80, 90%s'
          % (top, ','.join(map(str, [w for w in want if w <= top])), ''),
          cov == [w for w in want if w <= top] and prim == [12, 80, 90], 'undecided by the budgeted search: %s' % und)
    check('80_11 126, 140, 150 are not decided by the search (budget 400000 nodes each)', und == [126, 140, 150], und)


def check_80_11_equal_residues():
    bad = 0
    tested = 0
    for k in (2, 3, 4):
        for mods in itertools.combinations(range(2, 11), k):
            L = lcm_list(mods)
            full = (1 << L) - 1
            masks = []
            for d in mods:
                base = 0
                for x in range(0, L, d):
                    base |= 1 << x
                masks.append([((base << r) & full) for r in range(d)])
            base = bin(reduce(lambda a, b: a | b, (m[0] for m in masks))).count('1')
            for res in itertools.product(*[range(d) for d in mods]):
                tested += 1
                c = 0
                for m, r in zip(masks, res):
                    c |= m[r]
                if bin(c).count('1') < base:
                    bad += 1
    check('80_11 2, 3 or 4 distinct moduli in [2,10], all residues (159039 systems): the covered density is never below '
          'that of equal residues', tested == 159039 and bad == 0, tested)


def check_80_11_pow2_squarefree():
    N = 10 ** 6
    sqf = bytearray([1]) * (N + 1)
    sqf[0] = 0
    for p in range(2, int(N ** 0.5) + 1):
        for m in range(p * p, N + 1, p * p):
            sqf[m] = 0
    exc = []
    for n in range(2, N + 1):
        k = 1
        ok = False
        while k < n:
            if sqf[n - k]:
                ok = True
                break
            k *= 2
        if not ok:
            exc.append(n)
    check('80_11 n <= 10^6 not of the form 2^k + squarefree (k >= 0): 6029 integers, all multiples of 4, the first 100,244,344,352,776',
          len(exc) == 6029 and all(e % 4 == 0 for e in exc) and exc[:5] == [100, 244, 344, 352, 776])
    check('80_11 they are exactly the multiples of 4 with n - 1 and n - 2 both non-squarefree',
          exc == [n for n in range(4, N + 1, 4) if not sqf[n - 1] and not sqf[n - 2]])
    check('80_11 a whole residue class mod 900 consists of exceptions (n = 0 mod 4, n = 1 mod 9, n = 2 mod 25)',
          any(r % 4 == 0 and r % 9 == 1 and r % 25 == 2 for r in range(900)))
    Np = 10 ** 5
    isp = bytearray(Np + 1)
    for p in primes_upto(Np):
        isp[p] = 1
    ob = []
    for n in range(1, Np, 2):
        k = 1
        ok = False
        while k < n:
            if isp[n - k]:
                ok = True
                break
            k *= 2
        if not ok:
            ob.append(n)
    check('80_11 odd n < 10^5 not of the form p + 2^k (k >= 0): 3393, beginning 1,127,149,251,331,337,373,509,599,701',
          len(ob) == 3393 and ob[:10] == [1, 127, 149, 251, 331, 337, 373, 509, 599, 701])
    N2 = 200000
    om = [0] * (N2 + 1)
    for p in primes_upto(N2):
        pk = p
        while pk <= N2:
            for m in range(pk, N2 + 1, pk):
                om[m] += 1
            pk *= p
    badn = 0
    for n in range(20, N2 + 1):
        k = 1
        ok = False
        while k < n:
            m = n - k
            if m >= 3 and om[m] < math.log(math.log(m)):
                ok = True
                break
            k *= 2
        badn += not ok
    check('80_11 n <= 2*10^5 not of the form 2^k + m with Omega(m) < log log m: about one in ten',
          0.05 < badn / N2 < 0.2, badn)


# ----------------------------------------------------------------------------------------------
# 1980_11  chapter 4 (unit fractions)
# ----------------------------------------------------------------------------------------------
def _80_u(n):
    """u_1 = 1, u_{k+1} = u_k (u_k + 1): 1, 2, 6, 42, 1806, ...  (returned 1-indexed)."""
    u = [None, 1]
    for _ in range(n - 1):
        u.append(u[-1] * (u[-1] + 1))
    return u


def _80_c0():
    u = _80_u(10)
    getcontext().prec = 80
    return (Decimal(u[10]).ln() / Decimal(2 ** 10)).exp()


def check_80_11_sylvester():
    u = _80_u(9)
    check('80_11 u_k = 1, 2, 6, 42, 1806, 3263442', u[1:7] == [1, 2, 6, 42, 1806, 3263442])
    c0 = _80_c0()
    check('80_11 c_0 = lim u_k^(1/2^k) = 1.264084735305...', str(c0)[:14] == '1.264084735305', str(c0)[:20])
    fl = [int((c0 ** (2 ** k) + 1).to_integral_value(rounding='ROUND_FLOOR')) for k in range(1, 7)]
    check('80_11 [c_0^(2^k) + 1] = 2, 3, 7, 43, 1807, 3263443 = u_k + 1 (so the printed formula describes u_k + 1, not u_k)',
          fl == [2, 3, 7, 43, 1807, 3263443] == [x + 1 for x in u[1:7]])
    check('80_11 sum 1/(u_k + 1) = 1 (partial sums 1 - 1/u_{n+1}), while sum 1/u_{k+1} = 0.69103...',
          all(1 - sum(Fr(1, x + 1) for x in u[1:n + 1]) == Fr(1, u[n + 1]) for n in range(1, 8))
          and abs(float(sum(Fr(1, x) for x in u[2:9])) - 0.691030) < 1e-6)


def check_80_11_curtiss():
    check('80_11 11/24 - (1/4 + 1/5) = 1/120 < 1/72 = 11/24 - (1/3 + 1/9)',
          Fr(11, 24) - Fr(1, 4) - Fr(1, 5) == Fr(1, 120) and Fr(11, 24) - Fr(1, 3) - Fr(1, 9) == Fr(1, 72))
    u = _80_u(8)
    check('80_11 1 - R_n = 1/u_{n+1} for n <= 6, R_n = 1/2 + 1/3 + 1/7 + ... (n terms)',
          all(1 - sum(Fr(1, x + 1) for x in u[1:n + 1]) == Fr(1, u[n + 1]) for n in range(1, 7)))


def check_80_11_greedy():
    def greedy_odd(a, b, maxsteps, maxbits):
        r = Fr(a, b)
        used = 0
        last = 0
        while r > 0:
            m = -(-r.denominator // r.numerator)
            if m % 2 == 0:
                m += 1
            if m <= last:
                m = last + 2
            used += 1
            last = m
            r -= Fr(1, m)
            if used > maxsteps or r.denominator.bit_length() > maxbits:
                return None
        return used, len(str(last))
    fails = []
    worst = (0, None, 0)
    for b in range(3, 100, 2):
        for a in range(1, b):
            if math.gcd(a, b) != 1:
                continue
            g = greedy_odd(a, b, 60, 60000)
            if g is None:
                fails.append((a, b))
            elif g[0] > worst[0]:
                worst = (g[0], (a, b), g[1])
    check('80_11 odd greedy algorithm terminates for every a/b < 1 with odd b < 100; longest: 18 terms for 84/85, last denominator of 3122 digits',
          fails == [] and worst == (18, (84, 85), 3122), (fails[:5], worst))
    check('80_11 odd greedy for 2/43: 12 terms, last denominator of 2473 digits', greedy_odd(2, 43, 60, 60000) == (12, 2473))
    check('80_11 odd greedy for 3/179 has not terminated after 60 steps / 400000-bit denominators', greedy_odd(3, 179, 60, 400000) is None)

    def greedy_sq(r, maxsteps, maxbits):
        used = []
        last = 0
        while r > 0:
            q = r.denominator // r.numerator
            m = max(1, math.isqrt(q))
            while m * m * r.numerator < r.denominator:
                m += 1
            if m <= last:
                m = last + 1
            used.append(m)
            last = m
            r -= Fr(1, m * m)
            if len(used) > maxsteps or r.denominator.bit_length() > maxbits:
                return None
        return used
    tot = 0
    term = 0
    z2 = math.pi ** 2 / 6
    bits = 200000 if SLOW else 20000
    for b in range(1, 41):
        for a in range(1, 2 * b):
            if math.gcd(a, b) != 1:
                continue
            x = a / b
            if not (0 < x < z2 - 1 or 1 <= x < z2):
                continue
            tot += 1
            term += greedy_sq(Fr(a, b), 30, bits) is not None
    check('80_11 greedy algorithm with distinct squares: of the 631 reduced a/b in I with b <= 40, 51 terminate (limit 30 steps / %d bits)' % bits,
          (tot, term) == (631, 51), (tot, term))
    check('80_11 greedy squares: 2/5 = [2,3,6,10,30], 1/8 = [3,9,26,126,1036,121212]',
          greedy_sq(Fr(2, 5), 30, 20000) == [2, 3, 6, 10, 30] and greedy_sq(Fr(1, 8), 30, 20000) == [3, 9, 26, 126, 1036, 121212]
          and sum(Fr(1, m * m) for m in [3, 9, 26, 126, 1036, 121212]) == Fr(1, 8))


def check_80_11_Xn():
    def count(n):
        cnt = [0]

        def dfs(lo, r, c):
            if c == 1:
                if r.numerator == 1 and r.denominator >= lo:
                    cnt[0] += 1
                return
            x = max(lo, r.denominator // r.numerator + 1)
            hi = (c * r.denominator) // r.numerator
            while x <= hi:
                dfs(x + 1, r - Fr(1, x), c - 1)
                x += 1
        dfs(1, Fr(1), n)
        return cnt[0]
    top = 6
    got = [count(n) for n in range(1, top + 1)]
    check('80_11 number of representations of 1 by n distinct unit fractions, n = 1..6: 1, 0, 1, 6, 72, 2320', got == [1, 0, 1, 6, 72, 2320], got)
    c0 = _80_c0()
    u = _80_u(8)
    v = [c0 ** (2 ** (n + 1)) for n in range(3, 7)]
    check('80_11 the bound c_0^(2^(n+1)) is u_{n+1} + 1/2: 42.5, 1806.5, 3263442.5, 1.065e13 for n = 3..6',
          all(abs(v[i] - (u[i + 4] + Decimal('0.5'))) < Decimal('0.01') for i in range(4)) and u[4:8] == [42, 1806, 3263442, 10650056950806])


def _80_min_ratio(n, cap=200):
    """min x_n/x_1 over n distinct integers with reciprocal sum 1: (ratio, x_1, x_n)."""
    def exists(m, M):
        target = Fr(1) - Fr(1, m) - Fr(1, M)

        def dfs(x, r, c):
            if c == 0:
                return r == 0
            if r <= 0 or Fr(c, x) < r or Fr(c, M - 1) > r:
                return False
            y = max(x, math.ceil(1 / r))
            while y <= M - 1:
                if Fr(c, y) < r:
                    break
                if dfs(y + 1, r - Fr(1, y), c - 1):
                    return True
                y += 1
            return False
        return dfs(m + 1, target, n - 2)
    best = None
    for m in range(2, n + 1):
        M = m + n - 1
        while M <= cap:
            if best is not None and Fr(M, m) >= best[0]:
                break
            if exists(m, M):
                best = (Fr(M, m), m, M)
                break
            M += 1
    return best


def check_80_11_min_ratio():
    want = {3: (Fr(3), 2, 6), 4: (Fr(6), 2, 12), 5: (Fr(20, 3), 3, 20), 6: (Fr(5), 3, 15), 7: (Fr(6), 3, 18), 8: (Fr(5), 4, 20),
            9: (Fr(6), 4, 24), 10: (Fr(24, 5), 5, 24), 11: (Fr(14, 3), 6, 28), 12: (Fr(5), 6, 30), 13: (Fr(33, 7), 7, 33),
            14: (Fr(33, 7), 7, 33)}
    top = 14 if VERYSLOW else (12 if SLOW else 10)
    got = {n: _80_min_ratio(n) for n in range(3, top + 1)}
    check('80_11 min x_n/x_1 = 3, 6, 20/3, 5, 6, 5, 6, 24/5, 14/3, 5, 33/7, 33/7 for n = 3..14, with the recorded (x_1, x_n) '
          '(n <= %d here; 11-12 with `slow`, 13-14 with `veryslow`)' % top, all(got[n] == want[n] for n in got),
          {n: str(got[n][0]) for n in got})
    check('80_11 examples {3,4,5,6,20} and {3,4,6,10,12,15} have reciprocal sum 1',
          sum(Fr(1, x) for x in (3, 4, 5, 6, 20)) == 1 and sum(Fr(1, x) for x in (3, 4, 6, 10, 12, 15)) == 1)


def check_80_11_consecutive():
    check('80_11 1/3 + 1/4 + 1/5 = 47/60 (printed 37/60); 1/3 + ... + 1/6 = 19/20',
          sum(Fr(1, k) for k in range(3, 6)) == Fr(47, 60) and sum(Fr(1, k) for k in range(3, 7)) == Fr(19, 20))
    den = [2, 3, 4, 5, 6, 7, 9, 10, 17, 18, 34, 35, 84, 85]
    check("80_11 Montgomery's fourteen denominators (blocks 2-7, 9-10, 17-18, 34-35, 84-85) have reciprocal sum 2",
          sum(Fr(1, d) for d in den) == 2)

    def first_break(a):
        s = Fr(1, a)
        prev = s.denominator
        for b in range(a + 1, 2000):
            s += Fr(1, b)
            if s.denominator < prev:
                return b - 1
            prev = s.denominator
    bs = [first_break(a) for a in range(1, 31)]
    want = [5, 5, 5, 17, 17, 14, 14, 14, 14, 14, 32, 34, 34, 34, 27, 27, 27, 27, 23, 23, 27, 51, 51, 51, 51, 44, 44, 44, 44, 44]
    check('80_11 first b with v_{a,b+1} < v_{a,b}, a = 1..30, as recorded; b(a) <= 2a + 10', bs == want
          and all(b <= 2 * a + 10 for a, b in zip(range(1, 31), bs)))
    L = 1
    s = Fr(0)
    nonred = []
    for n in range(1, 3001):
        L = L * n // math.gcd(L, n)
        s += Fr(1, n)
        if s.denominator != L:
            nonred.append(n)
    check('80_11 (a, L_n) > 1 for 2598 of the n <= 3000 (first 6, 7, 8, then 18..26), = 1 for the other 402',
          len(nonred) == 2598 and nonred[:12] == [6, 7, 8] + list(range(18, 27)), (len(nonred), nonred[:14]))


def _80_usable(N):
    """Integers in [2,N] passing the cancellation test: for each prime p the terms carrying the top power of p
    must contain a subset whose p-free parts cancel mod p (iterated to a fixed point)."""
    C = set(range(2, N + 1))
    primes = primes_upto(N)
    changed = True
    while changed:
        changed = False
        for p in primes:
            mult = [d for d in C if d % p == 0]
            if not mult:
                continue

            def vp(d):
                a = 0
                while d % p == 0:
                    d //= p
                    a += 1
                return a
            a = max(vp(d) for d in mult)
            M = [d for d in mult if vp(d) == a]
            inv = [pow(d // p ** a, -1, p) for d in M]
            good = set()
            for i in range(len(M)):
                reach = {0}
                for j in range(len(M)):
                    if j != i:
                        reach |= {(r + inv[j]) % p for r in reach}
                if (-inv[i]) % p in reach:
                    good.add(M[i])
            for d in M:
                if d not in good:
                    C.discard(d)
                    changed = True
    return sorted(C)


def check_80_11_largest_denominators():
    C = _80_usable(60)
    want = list(range(2, 13)) + [14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 33, 35, 36, 39, 40, 42, 44, 45, 48, 52, 54, 55, 56, 60]
    check('80_11 denominators <= 60 passing the cancellation test: 37 integers as recorded', C == want and len(C) == 37)
    check('80_11 1/26 + 1/39 + 1/52 = 1/12', Fr(1, 26) + Fr(1, 39) + Fr(1, 52) == Fr(1, 12))
    L = lcm_list(C)
    reach = 1
    largest = []
    for d in C:
        if (reach >> (L - L // d)) & 1:
            largest.append(d)
        reach |= reach << (L // d)
        reach &= (1 << (L + 1)) - 1
    check('80_11 integers <= 60 that are the largest denominator of a representation of 1: 6,12,15,18,20,24,28,30,33,35,36,40,42,45,48,52,54,55,56,60',
          largest == [6, 12, 15, 18, 20, 24, 28, 30, 33, 35, 36, 40, 42, 45, 48, 52, 54, 55, 56, 60], largest)


def check_80_11_count_X():
    C = _80_usable(40)
    L = lcm_list(C)
    ways = defaultdict(int)
    ways[0] = 1
    counts = {1: 1}
    for n in range(2, 41):
        if n in C:
            w = L // n
            new = defaultdict(int)
            for s, c in ways.items():
                if s + w <= L:
                    new[s + w] += c
            for s, c in new.items():
                ways[s] += c
        counts[n] = ways[L] + 1
    want = [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 6, 6, 6, 11, 11, 22, 22, 22, 22, 41, 41, 41, 41, 114, 114, 200, 200, 200,
            363, 363, 566, 852, 852, 852, 852, 1655]
    check('80_11 number of subsets of {1..n} with reciprocal sum 1 ({1} included), n = 1..40, as recorded (1655 at n = 40)',
          [counts[n] for n in range(1, 41)] == want)


def check_80_11_avoid_one():
    def solutions(n):
        C = _80_usable(n)
        L = lcm_list(C)
        w = {d: L // d for d in C}
        sols = []
        suf = [0] * (len(C) + 1)
        for i in range(len(C) - 1, -1, -1):
            suf[i] = suf[i + 1] + w[C[i]]

        def dfs(i, rem, cur):
            if rem == 0:
                sols.append(frozenset(cur))
                return
            if i == len(C) or suf[i] < rem:
                return
            d = C[i]
            if w[d] <= rem:
                cur.append(d)
                dfs(i + 1, rem - w[d], cur)
                cur.pop()
            dfs(i + 1, rem, cur)
        dfs(0, L, [])
        return sols

    def min_hit(sols):
        sols = sorted(set(sols), key=len)
        mins = []
        for s in sols:
            if not any(m <= s for m in mins):
                mins.append(s)
        best = [len(set().union(*mins)) + 1 if mins else 0]

        def rec(rem, k):
            if not rem:
                best[0] = min(best[0], k)
                return
            if k + 1 >= best[0]:
                return
            used = set()
            lb = 0
            for s in rem:
                if not (s & used):
                    used |= s
                    lb += 1
            if k + lb >= best[0]:
                return
            s = min(rem, key=len)
            for x in sorted(s, key=lambda x: -sum(1 for r in rem if x in r)):
                rec([r for r in rem if x not in r], k + 1)
        rec(mins, 0)
        return best[0]
    ns = (6, 12, 15, 18, 20, 24, 28, 30, 33, 35, 36, 40)
    wantA = (4, 10, 12, 15, 16, 19, 22, 24, 26, 28, 29, 33)
    wantT = (1, 1, 2, 2, 3, 4, 5, 5, 6, 6, 6, 6)
    tau = [min_hit(solutions(n)) for n in ns]
    check('80_11 largest subset of {2..n} with no subset of reciprocal sum 1: 4,10,12,15,16,19,22,24,26,28,29,33 for '
          'n = 6,12,15,18,20,24,28,30,33,35,36,40 (least hitting sets 1,1,2,2,3,4,5,5,6,6,6,6)',
          tuple(tau) == wantT and tuple(n - 1 - t for n, t in zip(ns, tau)) == wantA, tau)


def check_80_11_xy_divides():
    def mis(adj, verts):
        memo = {}

        def comp_split(vs):
            vs = set(vs)
            comps = []
            while vs:
                s = vs.pop()
                st = [s]
                c = {s}
                while st:
                    u = st.pop()
                    for w in adj[u]:
                        if w in vs:
                            vs.remove(w)
                            c.add(w)
                            st.append(w)
                comps.append(frozenset(c))
            return comps

        def solve(c):
            if len(c) <= 1:
                return len(c)
            if c in memo:
                return memo[c]
            best = None
            bd = -1
            for u in c:
                d = sum(1 for w in adj[u] if w in c)
                if d <= 1:
                    r = 1 + sum(solve(x) for x in comp_split(c - {u} - set(adj[u])))
                    memo[c] = r
                    return r
                if d > bd:
                    bd = d
                    best = u
            u = best
            r1 = sum(solve(x) for x in comp_split(c - {u}))
            r2 = 1 + sum(solve(x) for x in comp_split(c - {u} - set(adj[u])))
            memo[c] = max(r1, r2)
            return memo[c]
        return sum(solve(x) for x in comp_split(verts))

    def best(n, mult):
        adj = {x: set() for x in range(1, n + 1)}
        for x in range(1, n + 1):
            for y in range(x + 1, n + 1):
                if (mult * x * y) % (x + y) == 0:
                    adj[x].add(y)
                    adj[y].add(x)
        return mis(adj, frozenset(range(1, n + 1)))
    ns = (10, 20, 30, 40, 50, 60, 80, 100, 120)
    w1 = (9, 15, 23, 31, 38, 46, 61, 75, 87)
    w2 = (9, 15, 22, 31, 38, 45, 60, 73, 85)
    k = len(ns)
    check('80_11 largest X in [1,n] with x + y not dividing xy (x != y): 9,15,23,31,38,46,61,75,87 for n = 10,...,120 (n <= %d here)' % ns[k - 1],
          tuple(best(n, 1) for n in ns[:k]) == w1[:k])
    check('80_11 the same for x + y not dividing 2xy: 9,15,22,31,38,45,60,73,85 (n <= %d here)' % ns[k - 1],
          tuple(best(n, 2) for n in ns[:k]) == w2[:k])
    check('80_11 if x = y counts, X must consist of odd numbers (2x | x^2 iff x is even), and the odd numbers together are admissible',
          all((x * y) % (x + y) != 0 for x in range(1, 400, 2) for y in range(x, 400, 2))
          and all((x * x) % (2 * x) == 0 for x in range(2, 400, 2)))


def check_80_11_rado_unit_fractions():
    def colourable(N, allow_equal):
        T = set()
        for x in range(1, N + 1):
            for y in range(x if allow_equal else x + 1, N + 1):
                if (x * y) % (x + y) == 0:
                    T.add(tuple(sorted({x, y, x * y // (x + y)})))
        T = sorted(T)
        vs = sorted({v for t in T for v in t})
        occ = {v: [t for t in T if v in t] for v in vs}
        col = {}

        def propagate(stack):
            assigned = []
            while stack:
                v = stack.pop()
                for t in occ[v]:
                    un = [u for u in t if u not in col]
                    cs = set(col[u] for u in t if u in col)
                    if not un:
                        if len(cs) == 1:
                            return False, assigned
                    elif len(un) == 1 and len(cs) == 1:
                        u = un[0]
                        col[u] = 1 - next(iter(cs))
                        assigned.append(u)
                        stack.append(u)
            return True, assigned

        def dfs():
            best = None
            bo = -1
            for v in vs:
                if v not in col and len(occ[v]) > bo:
                    bo = len(occ[v])
                    best = v
            if best is None:
                return True
            for c in (0, 1):
                col[best] = c
                ok, assigned = propagate([best])
                if ok and dfs():
                    return True
                for u in assigned:
                    del col[u]
                del col[best]
            return False
        return dfs()
    check('80_11 1/x + 1/y = 1/z with x = y allowed: [1,59] has a 2-colouring without a monochromatic solution, [1,60] has none',
          colourable(59, True) and not colourable(60, True))
    check('80_11 with x < y required: [1,119] can be 2-coloured, [1,120] cannot',
          colourable(119, False) and not colourable(120, False))
    L = 60
    check('80_11 the substitution x -> L/x turns a + b = c on the divisors of L into 1/x + 1/y = 1/z (Rado/Schur gives regularity)',
          all(Fr(1, L // a) + Fr(1, L // b) == Fr(1, L // (a + b)) for a in range(1, L) for b in range(1, L)
              if L % a == 0 and L % b == 0 and a + b <= L and L % (a + b) == 0))


def check_80_11_divisor_sums():
    ok = True
    for n in range(3, 8):
        N = math.factorial(n)
        ds = [d for d in range(1, N + 1) if N % d == 0]
        best = [None] * N
        best[0] = 0
        for d in ds:
            for s in range(N - 1, d - 1, -1):
                if best[s - d] is not None and (best[s] is None or best[s] > best[s - d] + 1):
                    best[s] = best[s - d] + 1
        ok = ok and all(b is not None and b < n for b in best)
    check('80_11 lemma: every m < n! is a sum of fewer than n distinct divisors of n! (3 <= n <= 7)', ok)

    def divisors(n):
        ds = [d for d in range(1, int(n ** .5) + 1) if n % d == 0]
        return sorted(set(ds + [n // d for d in ds]), reverse=True)

    def ok_nk(n, k, divs):
        best = {0: 0}
        for d in divs:
            new = {}
            for s, c in best.items():
                if c < k and s + d <= n:
                    if (s + d) not in best or best[s + d] > c + 1:
                        if (s + d) not in new or new[s + d] > c + 1:
                            new[s + d] = c + 1
            for s, c in new.items():
                if s not in best or best[s] > c:
                    best[s] = c
        return len(best) == n + 1

    def good(k, lim, step=1):
        out = []
        for n in range(step, lim + 1, step):
            ds = divisors(n)
            if sum(math.comb(len(ds), j) for j in range(0, k + 1)) < n + 1:
                continue
            if ok_nk(n, k, ds):
                out.append(n)
        return out
    lim = 60000 if SLOW else 20000
    g1, g2, g3, g4 = good(1, 2000), good(2, lim), good(3, lim), good(4, lim)
    check('80_11 n_k = largest n all of whose m <= n are sums of at most k distinct divisors of n: n_1 = 2, n_2 = 6, n_3 = 24 (n <= %d)' % lim,
          g1[-1] == 2 and g2[-1] == 6 and g3[-1] == 24)
    check('80_11 k = 4: the largest such n <= %d is 180 (the list ends 96, 120, 126, 168, 180)' % lim, g4[-5:] == [96, 120, 126, 168, 180])
    if SLOW:
        g5 = good(5, 40000, 12)
        check('80_11 k = 5: among multiples of 12 below 40000 the largest is 9240, preceded by 5040', g5[-2:] == [5040, 9240], g5[-4:])


def check_80_11_integers_Sn():
    C = _80_usable(60)
    L = lcm_list(C)
    reach = 1
    first = {}
    for d in range(2, 61):
        if d in C:
            reach |= reach << (L // d)
            reach &= (1 << (2 * L + 1)) - 1
        for m in (1, 2):
            if (reach >> (m * L)) & 1 and m not in first:
                first[m] = d
    check('80_11 a subset of {2..n} has reciprocal sum 1 from n = 6 and sum 2 from n = 24 (so 2 in S_n from 6, 3 in S_n from 24)',
          first == {1: 6, 2: 24}, first)


def check_80_11_near_one():
    def closest(n):
        L = lcm_range(1, n)
        w = [L // k for k in range(2, n + 1)]
        h = len(w) // 2

        def sums(ws):
            s = [0]
            for x in ws:
                s = s + [y + x for y in s]
            return s
        a = sums(w[:h])
        b = sorted(sums(w[h:]))
        best = None
        for x in a:
            i = bisect.bisect_left(b, L - x)
            for t in (i - 1, i, i + 1):
                if 0 <= t < len(b):
                    v = abs(x + b[t] - L)
                    if v and (best is None or v < best):
                        best = v
            j = i
            while j < len(b) and b[j] == L - x:
                j += 1
            if j < len(b):
                v = abs(x + b[j] - L)
                if v and v < best:
                    best = v
        return best
    want = [1, 1, 2, 2, 4, 7, 10, 7, 12, 12, 156, 130, 130, 117, 396, 396, 3900, 3900, 2057, 299, 4845, 4845]
    got = [closest(n) for n in range(3, 25)]
    check('80_11 L_n * min nonzero |1 - sum_T 1/k| (T in [2,n]), n = 3..24, as recorded', got == want, got)
    extra = {28: 6578, 32: 8072701, 36: 4297800}
    ks = (28, 32, 36)
    check('80_11 the same for n = 28, 32, 36: 6578, 8072701, 4297800 (n = %s here)' % (ks,), all(closest(n) == extra[n] for n in ks))
    L = 1
    s = Fr(0)
    eq = []
    for n in range(2, 3001):
        L = L * n // math.gcd(L, n)
        s += Fr(1, n)
        r = int(s * L) % L
        if r in (1, L - 1):
            eq.append(n)
    check('80_11 |sum_{k=2}^n 1/k - integer| = 1/L_n only for n = 2, 3, 4 (n <= 3000)', eq == [2, 3, 4], eq)

    def eps_exact(n):
        s = Fr(0)
        t = n - 1
        while s < 1:
            t += 1
            s += Fr(1, t)
        return s - 1
    check('80_11 eps_2 = 1/12, eps_3 = 13/140, eps_5 = 551/27720',
          (eps_exact(2), eps_exact(3), eps_exact(5)) == (Fr(1, 12), Fr(13, 140), Fr(551, 27720)))
    Nmax = 100000
    H = [0.0] * (3 * Nmax + 10)
    s = 0.0
    c = 0.0
    for k in range(1, len(H)):
        y = 1.0 / k - c
        t = s + y
        c = (t - s) - y
        s = t
        H[k] = s
    t = 1
    st = []
    for n in range(1, Nmax + 1):
        if t < n:
            t = n
        while H[t] - H[n - 1] < 1.0:
            t += 1
        st.append((n, t, H[t] - H[n - 1] - 1.0))
    rec = []
    best = 1e18
    for n, t, e in st:
        if n >= 2 and n * n * e < best:
            best = n * n * e
            rec.append((n, t, round(best, 4)))
    check('80_11 records of n^2 eps_n for 2 <= n <= 10^5 occur at n = 2, 8, 29, 107, 27134 (0.333, 0.3125, 0.277, 0.082, 0.039; t = 73756)',
          [r[0] for r in rec] == [2, 8, 29, 107, 27134] and rec[-1][1] == 73756
          and all(abs(r[2] - w) < 0.001 for r, w in zip(rec, (0.3333, 0.3125, 0.2774, 0.0819, 0.0391))), rec)
    vals = [t * e for n, t, e in st if n > 1000]
    qs = [sum(1 for v in vals if a <= v < a + 0.25) for a in (0, .25, .5, .75)]
    check('80_11 t*eps_n for 1000 < n <= 10^5 is equidistributed in [0,1): quartile counts 24750, 24752, 24750, 24748',
          qs == [24750, 24752, 24750, 24748], qs)


def check_80_11_primary_pseudoperfect():
    ok = True
    for N in (2, 6, 42, 1806, 47058, 2214502422, 52495396602):
        ps = [p for p in primes_upto(300000) if N % p == 0]
        ok = ok and reduce(lambda a, b: a * b, ps, 1) == N and sum(Fr(1, p) for p in ps) + Fr(1, N) == 1
    check('80_11 sum 1/q_i + 1/m = 1 with m = prod q_i for 2, 6, 42, 1806, 47058, 2214502422, 52495396602', ok)
    bad = 0
    for qs in itertools.combinations(primes_upto(60), 3):
        r = 1 - sum(Fr(1, q) for q in qs)
        if r > 0 and r.numerator == 1 and r.denominator != qs[0] * qs[1] * qs[2]:
            bad += 1
    check('80_11 distinct primes with sum 1/q_i = 1 - 1/m force m = prod q_i (triples of primes < 60 as a spot check)', bad == 0)


def _80_can_split(items, N):
    bins = [Fr(0)] * N

    def dfs(i):
        if i == len(items):
            return True
        seen = set()
        for b in range(N):
            if bins[b] in seen:
                continue
            seen.add(bins[b])
            if bins[b] + items[i] <= 1:
                bins[b] += items[i]
                if dfs(i + 1):
                    return True
                bins[b] -= items[i]
        return False
    return dfs(0)


def check_80_11_split():
    seq = [2, 3, 3, 5, 5, 5, 5]
    tot = sum(Fr(1, a) for a in seq)
    splits = [m for m in range(1 << 7) if sum(Fr(1, seq[i]) for i in range(7) if m >> i & 1) <= 1
              and sum(Fr(1, seq[i]) for i in range(7) if not m >> i & 1) <= 1]
    check('80_11 2,3,3,5,5,5,5: total 59/30 = 2 - 1/30, and none of the 128 splits has both parts <= 1', tot == Fr(59, 30) and splits == [])
    exs = ([2, 3, 3, 4] + [11] * 6, [3, 3, 4, 4, 4] + [11] * 6)
    check('80_11 {2,3,3,4,11^6} and {3,3,4,4,4,11^6}: total 259/132 = 2 - 5/132 < 2 - 1/30, not splittable into two parts <= 1',
          all(sum(Fr(1, a) for a in ex) == Fr(259, 132) and not _80_can_split(sorted((Fr(1, a) for a in ex), reverse=True), 2) for ex in exs)
          and Fr(5, 132) > Fr(1, 30))

    def search(D):
        dens = list(range(2, D + 1))
        found = []
        tested = [0]

        def rec(i, cur, total):
            if i == len(dens):
                if total > 1:
                    tested[0] += 1
                    if not _80_can_split(sorted((Fr(1, a) for a in cur), reverse=True), 2):
                        found.append(list(cur))
                return
            a = dens[i]
            k = 0
            while total + Fr(k, a) < 2 - Fr(1, 30) and k <= a:
                rec(i + 1, cur + [a] * k, total + Fr(k, a))
                k += 1
        rec(0, [], Fr(0))
        return tested[0], found
    D = 12 if SLOW else 8
    tested, found = search(D)
    if SLOW:
        check('80_11 multisets with denominators 2..12 (a used at most a times), total in (1, 2 - 1/30): 1619642 tested, exactly the two above unsplittable',
              tested == 1619642 and sorted(found) == sorted(exs), (tested, found))
    else:
        check('80_11 multisets with denominators 2..8, total in (1, 2 - 1/30): none unsplittable (2..12, 1619642 multisets, exactly two: with `slow`)',
              found == [], tested)

    def scan(lo, D, strict):
        dens = list(range(lo, D + 1))
        bad = []
        L = lcm_range(1, D)
        w = [L // d for d in dens]
        n = len(dens)
        for m in range(1 << n):
            tot = 0
            ws = []
            mm = m
            i = 0
            while mm:
                if mm & 1:
                    tot += w[i]
                    ws.append(w[i])
                mm >>= 1
                i += 1
            if tot >= 2 * L or tot <= L:
                continue
            S = {0}
            for x in ws:
                S |= {s + x for s in S}
            if strict:
                ok = any(tot - L < s < L for s in S)
            else:
                ok = any(tot - L <= s <= L for s in S)
            if not ok:
                bad.append([dens[i] for i in range(n) if m >> i & 1])
        return bad
    check('80_11 distinct denominators, strict version (sum < 2 => two parts < 1): no counterexample within [2,14]', scan(2, 14, True) == [])
    b15 = scan(2, 15, True)
    check('80_11 ... and within [2,15] exactly {2,...,10,15} (sum 5029/2520) and {2,3,4,5,6,7,10,11,13,14,15}',
          sorted(b15) == sorted([[2, 3, 4, 5, 6, 7, 8, 9, 10, 15], [2, 3, 4, 5, 6, 7, 10, 11, 13, 14, 15]])
          and sum(Fr(1, d) for d in (2, 3, 4, 5, 6, 7, 8, 9, 10, 15)) == Fr(5029, 2520), b15)
    if SLOW:
        check('80_11 non-strict version (parts <= 1): no counterexample with distinct denominators in [2,18]', scan(2, 18, False) == [])
    if VERYSLOW:
        check('80_11 strict version: 215 counterexamples with distinct denominators in [2,21]', len(scan(2, 21, True)) == 215)


def check_80_11_signed_min():
    def min_signed(n):
        L = lcm_range(1, n)
        w = [L // k for k in range(1, n + 1)]
        h = n // 2

        def sums(ws):
            s = [0]
            for x in ws:
                s = [y + d for y in s for d in (0, x, -x)]
            return s
        a = sorted(set(sums(w[:h])))
        b = sorted(set(sums(w[h:])))
        best = None
        for x in a:
            i = bisect.bisect_left(b, -x)
            for t in (i - 2, i - 1, i, i + 1):
                if 0 <= t < len(b):
                    v = abs(x + b[t])
                    if v != 0 and (best is None or v < best):
                        best = v
        return best, L
    want = [1, 1, 1, 2, 2, 4, 7, 4, 3, 12, 12, 9, 9, 9, 18, 46, 46, 874, 874, 874, 299]
    top = 22
    got = [min_signed(n) for n in range(2, top + 1)]
    check('80_11 L_n * min nonzero |sum delta_k/k| (delta in {0,1,-1}), n = 2..22: 1,1,1,2,2,4,7,4,3,12,12,9,9,9,18,46,46,874,874,874,299 (n <= %d here)' % top,
          [g[0] for g in got] == want[:top - 1], [g[0] for g in got])
    r = {n: 2 ** n * g[0] / g[1] for n, g in zip(range(2, top + 1), got)}
    check('80_11 2^n * min: 0.20 at n = 13, 7.9 at n = 21, and between these for 13 <= n <= 22',
          abs(r[13] - 0.20) < 0.01 and abs(r[21] - 7.9) < 0.1 and all(0.19 < r[n] < 8 for n in range(13, 23)),
          {n: round(v, 3) for n, v in r.items() if n >= 13})


def check_80_11_tn():
    def tcount(n):
        L = lcm_range(1, n)
        S = {0}
        for k in range(1, n + 1):
            w = L // k
            S |= {x + w for x in S}
        return len(S)
    want = [2, 4, 8, 16, 32, 52, 104, 208, 416, 832, 1664, 1856, 3712, 7424, 9664, 19328, 38656, 59264, 118528, 126976, 224128, 448256]
    check('80_11 number of distinct subset sums of 1, 1/2, ..., 1/n for n = 1..22, as recorded (448256 at n = 22)',
          [tcount(n) for n in range(1, 23)] == want)


def check_80_11_An_limit():
    def A_exact(n):
        L = lcm_range(1, n)
        w = [L // k for k in range(1, n + 1)]
        h = n // 2

        def sums(ws):
            s = [0]
            for x in ws:
                s = s + [y + x for y in s]
            return s
        a = sums(w[:h])
        b = sorted(sums(w[h:]))
        return sum(bisect.bisect_left(b, L - x) for x in a if x < L)
    A = {n: A_exact(n) for n in list(range(1, 28)) + [36]}
    check('80_11 number of subsets of {1..n} with reciprocal sum < 1: 1,2,4,7,13,24,44,81,149,274 (n <= 10); A(36) = 2410000999',
          [A[n] for n in range(1, 11)] == [1, 2, 4, 7, 13, 24, 44, 81, 149, 274] and A[36] == 2410000999)
    check('80_11 A(27)/A(26) = 1.8546', abs(A[27] / A[26] - 1.8546) < 1e-4, A[27] / A[26])
    a41, a42 = A_exact(41), A_exact(42)
    check('80_11 A(42) = 100345418183 and A(42)/A(41) = 1.8627', a42 == 100345418183 and abs(a42 / a41 - 1.8627) < 1e-4)

    def integ(f, a, b, n):
        h = (b - a) / n
        s = 0.5 * (f(a) + f(b))
        for i in range(1, n):
            s += f(a + i * h)
        return s * h
    lo, hi = 1e-6, 5.0
    for _ in range(40):
        mid = (lo + hi) / 2
        if integ(lambda u: 1 / (u * (1 + math.exp(u))), mid, mid + 60, 60000) > 1:
            lo = mid
        else:
            hi = mid
    lam = (lo + hi) / 2

    def hent(u):
        p = 1 / (1 + math.exp(u))
        return -(p * math.log(p) + (1 - p) * math.log(1 - p))
    v1 = lam * integ(lambda u: hent(u) / u ** 2, lam, lam + 60, 400000)
    v2 = integ(lambda x: math.log(1 + math.exp(-lam / x)), 1e-12, 1.0, 400000) + lam
    check('80_11 large deviations: lambda = 0.12719161 solves int_lambda^inf du/(u(1+e^u)) = 1', abs(lam - 0.1271916146) < 2e-7, lam)
    check('80_11 log lim A(n)^(1/n) = 0.631573 by both formulas; the limit is 1.880566 = 2^0.91117',
          abs(v1 - 0.631573) < 3e-6 and abs(v2 - 0.631573) < 3e-6 and abs(math.exp(v2) - 1.880566) < 5e-6
          and abs(v2 / math.log(2) - 0.91117) < 1e-5, (v1, v2, math.exp(v2)))


def check_80_11_erdos_straus():
    def es(n):
        for x in range(n // 4 + 1, 3 * n // 4 + 1):
            r = Fr(4, n) - Fr(1, x)
            if r <= 0:
                continue
            a, b = r.numerator, r.denominator
            y = max(x, b // a + 1)
            while a * y <= 2 * b:
                num = a * y - b
                if num > 0 and (b * y) % num == 0:
                    return True
                y += 1
            if a in (1, 2):
                return True
        return False
    check('80_11 4/n = 1/x + 1/y + 1/z is solvable for 2 <= n <= 2000', all(es(n) for n in range(2, 2001)))


# ----------------------------------------------------------------------------------------------
# 1980_11  chapter 5 (bases and related topics)
# ----------------------------------------------------------------------------------------------
def check_80_11_fifth_powers():
    check('80_11 144^5 = 133^5 + 110^5 + 84^5 + 27^5 (Lander-Parkin)', 144 ** 5 == 133 ** 5 + 110 ** 5 + 84 ** 5 + 27 ** 5)
    N = 1500
    arr = [x ** 5 for x in range(1, N + 1)]
    sums = set(arr[i] + arr[j] for i in range(N) for j in range(i, N))
    check('80_11 the 1125750 sums a^5 + b^5, 1 <= a <= b <= 1500, are distinct', len(sums) == N * (N + 1) // 2 == 1125750)


def _80_mian_chowla(nterms, C):
    """Greedy Sidon (B_2) sequence 1, 2, 4, 8, 13, ...: terms below C, and the bitset of their differences."""
    A = [1]
    D = 0
    revA = 1 << (C - 1)
    x = 1
    while len(A) < nterms:
        x += 1
        if x >= C:
            break
        if (revA >> (C - x)) & D:
            continue
        for a in A:
            D |= 1 << (x - a)
        A.append(x)
        revA |= 1 << (C - x)
    return A, D


def check_80_11_mian_chowla():
    full = SLOW
    A, D = _80_mian_chowla(408, 1200000) if full else _80_mian_chowla(150, 120000)
    check('80_11 Mian-Chowla sequence: 1,2,4,8,13,21,31,45,66,81,97,123,148,182,204,252,290,361,401,475',
          A[:20] == [1, 2, 4, 8, 13, 21, 31, 45, 66, 81, 97, 123, 148, 182, 204, 252, 290, 361, 401, 475])
    check('80_11 22 does occur as a difference: 204 - 182 = a_15 - a_14', A[14] - A[13] == 22 and (D >> 22) & 1 == 1)
    miss = [d for d in range(1, 200) if not (D >> d) & 1]
    if full:
        check('80_11 differences below 200 missing among the first 408 terms begin 33,88,98,99,105,106,112,126,130,132,134,150',
              len(A) == 408 and miss[:12] == [33, 88, 98, 99, 105, 106, 112, 126, 130, 132, 134, 150], miss[:14])
        check('80_11 a_50, a_100, a_200, a_300, a_400 = 4851, 27219, 172922, 514644, 1144080',
              [A[n - 1] for n in (50, 100, 200, 300, 400)] == [4851, 27219, 172922, 514644, 1144080])
        cnt = [bin(D & ((1 << (lim + 1)) - 1)).count('1') for lim in (1000, 5000, 20000)]
        check('80_11 83028 differences in all; 695, 2482, 6987 of the integers up to 1000, 5000, 20000 are differences',
              bin(D).count('1') == 408 * 407 // 2 == 83028 and cnt == [695, 2482, 6987], cnt)
    else:
        check('80_11 among the first 150 terms every difference 1..32 occurs and 33 does not (408 terms and the full list with `slow`)',
              len(A) == 150 and miss[0] == 33, miss[:6])
        check('80_11 a_50 = 4851, a_100 = 27219 (a_200, a_300, a_400 with `slow`)', A[49] == 4851 and A[99] == 27219)
    e = [math.log(b / a) / math.log(2) for a, b in ((4851, 27219), (27219, 172922), (172922, 1144080))]
    check('80_11 local growth exponent log2(a_2n/a_n): 2.49 (n = 50), 2.67 (n = 100), 2.73 (n = 200)',
          abs(e[0] - 2.49) < .01 and abs(e[1] - 2.67) < .01 and abs(e[2] - 2.73) < .01, e)


def _80_period(d, minrep=3):
    """(p, start): the difference sequence d is periodic with period p from index start on (at least minrep periods)."""
    n = len(d)
    for p in range(1, n // minrep):
        i = n - p - 1
        while i >= 0 and d[i] == d[i + p]:
            i -= 1
        start = i + 1
        if n - start >= minrep * p:
            return p, start
    return None


def check_80_11_dickson_ulam():
    def dickson(start, nterms, allow_equal):
        A = list(start)
        Am = 0
        S = 0
        for a in A:
            S |= Am << a
            if allow_equal:
                S |= 1 << (2 * a)
            Am |= 1 << a
        while len(A) < nterms:
            a = A[-1]
            y = ~(S >> (a + 1))
            x = a + 1 + (y & -y).bit_length() - 1
            S |= Am << x
            if allow_equal:
                S |= 1 << (2 * x)
            Am |= 1 << x
            A.append(x)
        return A
    nt = 30000
    A = dickson([1, 4, 9, 16, 25], nt, True)
    d = [A[i + 1] - A[i] for i in range(len(A) - 1)]
    pr = _80_period(d)
    check('80_11 Dickson extension of {1,4,9,16,25} (a_i + a_j excluded, i <= j): continues 27,30,33,35,38,40,45,48,53,59,74',
          A[:16] == [1, 4, 9, 16, 25, 27, 30, 33, 35, 38, 40, 45, 48, 53, 59, 74])
    check('80_11 ... differences periodic with period 224 from index 86 (a = 440) on, advance 1176 per period (%d terms)' % nt,
          pr == (224, 86) and A[86] == 440 and sum(d[86:86 + 224]) == 1176, pr)
    A2 = dickson([1, 4, 9, 16, 25], nt, False)
    d2 = [A2[i + 1] - A2[i] for i in range(len(A2) - 1)]
    pr2 = _80_period(d2)
    check('80_11 ... with i < j only: period 10 from index 5 on, advance 41', pr2 == (10, 5) and sum(d2[5:15]) == 41, pr2)

    def ulam(nterms):
        A = [1, 2]
        Am = (1 << 1) | (1 << 2)
        one = 1 << 3
        two = 0
        while len(A) < nterms:
            a = A[-1]
            U = (one & ~two) >> (a + 1)
            x = a + 1 + (U & -U).bit_length() - 1
            T = Am << x
            two |= one & T
            one |= T
            Am |= 1 << x
            A.append(x)
        return A
    U = ulam(20000)
    Us = set(U)
    tw = [a for a in U if a + 2 in Us]
    check('80_11 Ulam sequence 1,2,3,4,6,8,11,13,16,18,26,28,36,38: a_20000 = 268553',
          U[:14] == [1, 2, 3, 4, 6, 8, 11, 13, 16, 18, 26, 28, 36, 38] and U[-1] == 268553)
    dens = [round(n / U[n - 1], 5) for n in (1000, 5000, 10000, 20000)]
    twc = [sum(1 for a in tw if a <= U[n - 1]) for n in (1000, 5000, 10000, 20000)]
    check('80_11 Ulam: n/a_n = 0.08134, 0.07667, 0.07531, 0.07447 and 343, 1800, 3633, 7285 pairs (a, a+2) at n = 1000, 5000, 10000, 20000',
          dens == [0.08134, 0.07667, 0.07531, 0.07447] and twc == [343, 1800, 3633, 7285], (dens, twc))
    du = [U[i + 1] - U[i] for i in range(len(U) - 1)]
    check('80_11 Ulam: no periodicity of the differences within 20000 terms; largest gap 315', _80_period(du) is None and max(du) == 315)


def check_80_11_smooth_sums():
    def m_of(n, X):
        """largest m such that every t in [2,m] is a sum of two integers all of whose prime factors are < n."""
        S = [1]
        for p in primes_upto(n - 1):
            new = []
            for s in S:
                v = s
                while v <= X:
                    new.append(v)
                    v *= p
            S = new
        mask = 0
        for s in S:
            mask |= 1 << s
        two = 0
        for s in S:
            two |= mask << s
        two &= (1 << (X + 1)) - 1
        y = ~(two >> 2)
        t = 2 + (y & -y).bit_length() - 1
        assert t <= X
        return t - 1

    def pstar(n):
        ps = primes_upto(n - 1)
        q = 7
        while True:
            if is_prime(q) and all(pow(p, (q - 1) // 2, q) == 1 for p in ps):
                return q
            q += 8
    m = {3: 6, 4: 22, 6: 70, 8: 310, 12: 478, 14: 1558, 18: 5710, 20: 10558, 24: 18190, 30: 31390, 32: 118270, 38: 366790,
         42: 366790, 44: 2155918, 48: 2155918}
    ps = {3: 7, 4: 23, 6: 71, 8: 311, 12: 479, 14: 1559, 18: 5711, 20: 10559, 24: 18191, 30: 31391, 32: 366791, 38: 366791,
          42: 366791, 44: 4080359, 48: 12537719}
    ns = sorted(m) if SLOW else [n for n in sorted(m) if n <= 30]
    got = {n: m_of(n, 40000 if n <= 20 else (400000 if n <= 32 else 3000000)) for n in ns}
    check('80_11 m(n) = 6,22,70,310,478,1558,5710,10558,18190,31390,118270,366790,366790,2155918,2155918 for '
          'n = 3,4,6,8,12,14,18,20,24,30,32,38,42,44,48 (n <= %d here)' % ns[-1], all(got[n] == m[n] for n in ns), got)
    check('80_11 least prime p = 7 mod 8 with every prime < n a quadratic residue, same n: '
          '7,23,71,311,479,1559,5711,10559,18191,31391,366791,366791,366791,4080359,12537719', all(pstar(n) == ps[n] for n in sorted(m)))
    check('80_11 m(n) = p*(n) - 1 for n <= 30 and n = 38, 42; strictly below for n = 32, 44, 48',
          [n for n in sorted(m) if m[n] == ps[n] - 1] == [3, 4, 6, 8, 12, 14, 18, 20, 24, 30, 38, 42])
    check('80_11 for these primes -1 is a non-residue while every integer composed of primes < n is a residue, so p is not a sum '
          'of two such integers: m(n) <= p*(n) - 1', all(pow(ps[n] - 1, (ps[n] - 1) // 2, ps[n]) == ps[n] - 1 for n in ps))
    check('80_11 m(n) < n^3 for n <= 18 and m(n) > n^3 for 20 <= n <= 48; log m(n)/sqrt(n) lies in [1.78, 2.20] for 8 <= n <= 48',
          all((m[n] > n ** 3) == (n >= 20) for n in m) and all(1.78 <= math.log(m[n]) / math.sqrt(n) <= 2.20 for n in m if n >= 8),
          [round(math.log(m[n]) / math.sqrt(n), 2) for n in sorted(m) if n >= 8])


# ----------------------------------------------------------------------------------------------
# 1980_11  chapter 6 (completeness and subset sums)
# ----------------------------------------------------------------------------------------------
def _80_threshold(terms, B):
    """(theta, run): theta = largest integer <= B that is not a sum of distinct terms (terms increasing);
    run = number of consecutive representable integers verified above it."""
    reach = 1
    mask = (1 << (B + 1)) - 1
    for t in terms:
        if t > B:
            break
        reach |= reach << t
        reach &= mask
    y = (~reach) & mask
    if y == 0:
        return -1, B
    theta = y.bit_length() - 1
    return theta, B - theta


def check_80_11_thresholds():
    ok = []
    for k, B, expect in ((2, 2000, 128), (3, 60000, 12758), (4, 12000000, 5134240), (5, 160000000, 67898771)):
        terms = [x ** k for x in range(1, int(B ** (1 / k)) + 2)]
        th, run = _80_threshold(terms, B)
        ok.append(th == expect)
    check('80_11 largest integers that are not sums of distinct k-th powers: 128, 12758, 5134240, 67898771 (k = 2..5; '
          'searched up to 2000, 60000, 1.2e7, 1.6e8)', all(ok), ok)


def check_80_11_tails():
    vals = {}
    for n in range(1, 81):
        B = max(3000, 40 * n * n)
        vals[n], _ = _80_threshold([x * x for x in range(n, int(B ** .5) + 2)], B)
    want = [128, 192, 223, 384, 492, 636, 636, 944, 992, 1112, 1372, 1532, 1692, 2048, 2112, 2448, 2448, 2812, 3264, 3772, 3788,
            4272, 4272, 4608, 4816, 5504, 5504, 6144, 6144, 6896]
    check('80_11 largest non-sums of distinct squares >= n^2, n = 1..30, as recorded', [vals[n] for n in range(1, 31)] == want)
    check('80_11 the only odd value for n <= 80 is 223 (n = 3)', [(n, v) for n, v in vals.items() if v % 2] == [(3, 223)])
    P = primes_upto(200000)
    out = []
    for n in (1, 2, 3, 5, 10, 20, 50, 100, 200, 500, 1000, 2000):
        pn = P[n - 1]
        th, _ = _80_threshold(P[n - 1:], max(200, 8 * pn))
        out.append((n, pn, th))
    check('80_11 largest non-sums of distinct primes >= p_n: (n, p_n, theta) = (1,2,6),(2,3,9),(3,5,27),(5,11,45),(10,29,105),'
          '(20,71,237),(50,229,717),(100,541,1683),(200,1223,3723),(500,3571,10779),(1000,7919,23859),(2000,17389,52247)',
          out == [(1, 2, 6), (2, 3, 9), (3, 5, 27), (5, 11, 45), (10, 29, 105), (20, 71, 237), (50, 229, 717), (100, 541, 1683),
                  (200, 1223, 3723), (500, 3571, 10779), (1000, 7919, 23859), (2000, 17389, 52247)], out[-3:])
    check('80_11 ... the ratio theta/p_n is 3.018 at n = 500 and 3.005 at n = 2000',
          abs(10779 / 3571 - 3.018) < .001 and abs(52247 / 17389 - 3.005) < .001)


_80_HILL = {
    12: (64, [1, 3, 9, 6, 8, 10, 7, 12, 11, 5, 4, 2]),
    16: (107, [3, 1, 8, 9, 7, 11, 10, 13, 16, 14, 12, 6, 15, 5, 2, 4]),
    24: (220, [3, 18, 8, 10, 6, 22, 16, 15, 7, 19, 24, 23, 11, 5, 14, 17, 20, 1, 13, 21, 2, 4, 9, 12]),
    32: (376, [2, 1, 12, 3, 19, 22, 8, 17, 15, 30, 31, 14, 26, 32, 9, 18, 21, 25, 5, 29, 11, 10, 27, 6, 20, 24, 23,
         28, 16, 7, 4, 13]),
    48: (806, [4, 31, 27, 1, 7, 8, 12, 18, 20, 26, 47, 3, 45, 6, 11, 48, 21, 19, 22, 43, 36, 32, 46, 15, 5, 37, 39,
         40, 35, 41, 44, 33, 24, 25, 28, 30, 42, 34, 16, 10, 13, 29, 23, 38, 17, 2, 14, 9]),
}


def check_80_11_interval_sums():
    def nint(a):
        s = set()
        n = len(a)
        for u in range(n):
            t = 0
            for v in range(u, n):
                t += a[v]
                s.add(t)
        return len(s)
    check('80_11 distinct sums of consecutive blocks of (1,2,...,n): 40,134,713,2598,9662,36468 for n = 10,20,50,100,200,400',
          [nint(list(range(1, n + 1))) for n in (10, 20, 50, 100, 200, 400)] == [40, 134, 713, 2598, 9662, 36468])
    top = 9
    best = []
    for n in range(1, top + 1):
        b = 0
        for p in itertools.permutations(range(1, n + 1)):
            if p[0] > p[-1]:
                continue
            c = nint(p)
            if c > b:
                b = c
        best.append(b)
    check('80_11 maximum over permutations of {1..n}, n = 1..9: 1,3,6,9,13,19,25,32,39', best == [1, 3, 6, 9, 13, 19, 25, 32, 39], best)
    ok = all(sorted(p) == list(range(1, n + 1)) and nint(p) == v for n, (v, p) in _80_HILL.items())
    check('80_11 permutations found by hill-climbing with 64, 107, 220, 376, 806 distinct block sums for n = 12, 16, 24, 32, 48',
          ok and [_80_HILL[n][0] for n in (12, 16, 24, 32, 48)] == [64, 107, 220, 376, 806])

    def reach(n):
        s = set()
        for u in range(1, n + 1):
            t = 0
            for v in range(u, n + 1):
                t += v
                s.add(t)
        m = n + 1
        while m in s:
            m += 1
        return m - 1
    check('80_11 for a_i = i every integer in (n, M] is a block sum with M = 7,15,31,63,127,255 for n = 5,10,20,40,100,200',
          [reach(n) for n in (5, 10, 20, 40, 100, 200)] == [7, 15, 31, 63, 127, 255])


def check_80_11_block_sums():
    def eh(n):
        best = [0]

        def dfs(seq, sums, lo):
            k = len(seq)
            if k > best[0]:
                best[0] = k
            if k + (n - lo + 1) <= best[0]:
                return
            for x in range(lo, n + 1):
                if k + (n - x + 1) <= best[0]:
                    break
                if x in sums:
                    continue
                new = [x]
                t = x
                ok = True
                for y in reversed(seq):
                    t += y
                    if t in sums or t in new:
                        ok = False
                        break
                    new.append(t)
                if not ok:
                    continue
                seq.append(x)
                sums.update(new)
                dfs(seq, sums, x + 1)
                seq.pop()
                sums.difference_update(new)
        dfs([], set(), 1)
        return best[0]
    ns = (5, 10, 15, 20, 25, 30, 35, 40)
    want = (4, 6, 9, 10, 13, 15, 16, 18)
    k = len(ns)
    got = tuple(eh(n) for n in ns[:k])
    check('80_11 longest increasing sequence in [1,n] with all block sums distinct: 4,6,9,10,13,15,16,18 for n = 5,10,...,40 (n <= %d here)' % ns[k - 1],
          got == want[:k], got)


def check_80_11_macmahon():
    def macmahon(k, nterms, LIMIT):
        A = [k]
        S = 1 << k
        while len(A) < nterms:
            a = A[-1]
            y = ~(S >> (a + 1))
            x = a + 1 + (y & -y).bit_length() - 1
            t = x
            S |= 1 << t
            for yv in reversed(A):
                t += yv
                if t > LIMIT:
                    break
                S |= 1 << t
            A.append(x)
        assert A[-1] < LIMIT
        return A
    A = macmahon(1, 6000, 40000)
    check('80_11 MacMahon sequence (least integer not a sum of consecutive earlier terms), a_1 = 1: 1,2,4,5,8,10,14,15,16,21,22,25,26,28,33,34',
          A[:16] == [1, 2, 4, 5, 8, 10, 14, 15, 16, 21, 22, 25, 26, 28, 33, 34])
    check('80_11 (n, a_n) = (500,1477), (1000,3165), (2000,6853), (4000,14624), (6000,22621)',
          [A[n - 1] for n in (500, 1000, 2000, 4000, 6000)] == [1477, 3165, 6853, 14624, 22621])


def check_80_11_classes():
    def f_classes(n, maxc=6, budget=2000000):
        full = (1 << (n + 1)) - 1
        for c in range(1, maxc + 1):
            masks = [1] * c
            nodes = [0]

            def dfs(x):
                if x == 0:
                    return True
                nodes[0] += 1
                if nodes[0] > budget:
                    raise TimeoutError
                used_empty = False
                for i in range(c):
                    mk = masks[i]
                    if mk == 1:
                        if used_empty:
                            continue
                        used_empty = True
                    if (mk >> (n - x)) & 1:
                        continue
                    masks[i] = (mk | (mk << x)) & full
                    if dfs(x - 1):
                        return True
                    masks[i] = mk
                return False
            try:
                if dfs(n - 1):
                    return c
            except TimeoutError:
                return -c
        return None
    top = 37
    got = [f_classes(n) for n in range(2, top + 1)]
    check('80_11 least number of classes of {1..n-1} with n not a sum of distinct elements of one class: 1 (n = 2), 2 (3 <= n <= 11), '
          '3 (12 <= n <= 37) (n <= %d here)' % top, got == [1] + [2] * 9 + [3] * (top - 11), got)


# ==============================================================================================
# 1980_11 chapters 7-8 (irrationality; Diophantine problems) -- fragment written by a forked reader
# ==============================================================================================
import math, itertools, sys, heapq, bisect
from fractions import Fraction as Fr
from decimal import Decimal, getcontext
from collections import Counter, deque

FAILS = []


def _c78_primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b'\x00\x00'
    for i in range(2, int(n ** .5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]

def _c78_is_prime(n):
    if n < 2: return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0: return n == p
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def iroot(n, k):
    """floor of the k-th root of n (exact integer arithmetic)"""
    if n < 2 or k == 1: return n
    if k == 2: return math.isqrt(n)
    x = 1 << (-(-n.bit_length() // k))      # x >= root
    while True:
        y = ((k - 1) * x + n // x ** (k - 1)) // k
        if y >= x: break
        x = y
    return x

def lpf_sieve(n):
    """largest prime factor of every m <= n"""
    P = [0] * (n + 1); P[1] = 1
    for p in range(2, n + 1):
        if P[p] == 0:
            for m in range(p, n + 1, p): P[m] = p
    return P

def spf_sieve(n):
    s = list(range(n + 1))
    for p in range(2, int(n ** .5) + 1):
        if s[p] == p:
            for m in range(p * p, n + 1, p):
                if s[m] == m: s[m] = p
    return s

# ---------- 7: primes with q^2 - p^3 small
def prime_square_near_prime_cube(pmax=10**6):
    out = []
    for p in _c78_primes_upto(pmax):
        c = p ** 3
        q = math.isqrt(c) + 1
        dlt = q * q - c
        if dlt < q and _c78_is_prime(q):
            out.append((math.log(dlt) / math.log(q), p, q, dlt))
    return out

# ---------- 8.1 perfect powers
def perfect_powers(X):
    S = set()
    k = 2
    while 2 ** k <= X:
        b = 2
        while b ** k <= X:
            S.add(b ** k); b += 1
        k += 1
    return sorted(S | {1})

# ---------- 8.2
def binomial_powers(N):
    """n<=N with C(n,3) a perfect power; n<=N with C(n,2) a perfect l-th power, l>=3"""
    c3 = []; c2 = []
    for n in range(4, N + 1):
        v = n * (n - 1) * (n - 2) // 6
        for l in range(2, v.bit_length() + 1):
            r = iroot(v, l)
            if r ** l == v and r > 1: c3.append((n, r, l))
        w = n * (n - 1) // 2
        for l in range(3, w.bit_length() + 1):
            r = iroot(w, l)
            if r ** l == w and r > 1: c2.append((n, r, l))
    return c3, c2

def pomerance_blocks(n):
    b = [(2**(n-1)-1, 2**(n-1), 2**(n-1)+1), (2**n-1, 2**n, 2**n+1),
         (2**(2*n-1)-2, 2**(2*n-1)-1, 2**(2*n-1)), (2**(2*n)-2, 2**(2*n)-1, 2**(2*n))]
    prod = 1
    for t in b:
        for x in t: prod *= x
    root = 2**(3*n) * (2**(2*n-2)-1) * (2**(2*n-1)-1) * (2**(2*n)-1)
    flat = [x for t in b for x in t]
    return prod == root * root, len(set(flat)) == 12

# ---------- 8.3 k-smooth parts
def three_smooth_products(N):
    """records of A(n,3)A(n+1,3)/(n log n)"""
    A = [1] * (N + 2)
    for p in (2, 3):
        q = p
        while q <= N + 1:
            for m in range(q, N + 2, q): A[m] *= p
            q *= p
    rec = []; best = 0
    for n in range(2, N + 1):
        r = A[n] * A[n + 1] / (n * math.log(n))
        if r > best: best = r; rec.append((n, A[n], A[n + 1], round(r, 3)))
    return rec

# ---------- 8.4 powerful numbers
def powerful_upto(X):
    """all powerful numbers <= X as a sorted list: a^2 b^3, b squarefree"""
    B = iroot(X, 3)
    sf = bytearray([1]) * (B + 1)
    for p in _c78_primes_upto(int(B ** .5) + 1):
        sf[p * p::p * p] = bytearray(len(sf[p * p::p * p]))
    out = []
    for b in range(1, B + 1):
        if sf[b]:
            b3 = b ** 3
            amax = math.isqrt(X // b3)
            out.extend(b3 * a * a for a in range(1, amax + 1))
    out.sort()
    return out

def cubefull_upto(X):
    ps = _c78_primes_upto(iroot(X, 3))
    out = []
    def rec(i, cur):
        out.append(cur)
        for j in range(i, len(ps)):
            p = ps[j]
            v = cur * p * p * p
            if v > X: break
            while v <= X:
                rec(j + 1, v)
                v *= p
    rec(0, 1)
    return out

_small = _c78_primes_upto(4000)
def is_powerful(N):
    if N < 1: return False
    lim = iroot(N, 5) + 1
    for p in _small:
        if p > lim: break
        if N % p == 0:
            N //= p
            if N % p: return False
            while N % p == 0: N //= p
    if N == 1: return True
    r = math.isqrt(N)
    if r * r == N: return True
    c = iroot(N, 3)
    return c ** 3 == N

def cubefull_next_to_powerful(X):
    plus = []; minus = []
    for m in cubefull_upto(X):
        if m > 1:
            if is_powerful(m + 1): plus.append(m)       # B3(n)=n, B2(n+1)=n+1 with n=m
            if is_powerful(m - 1): minus.append(m - 1)  # B2(n)=n, B3(n+1)=n+1 with n=m-1
    return sorted(plus), sorted(minus)

def smooth_numbers(ps, X):
    out = [1]
    for p in ps:
        new = []
        for x in out:
            v = x
            while v <= X:
                new.append(v); v *= p
        out = new
    return out

def stormer_table(X, pmax=23):
    ps = _c78_primes_upto(pmax)
    S = smooth_numbers(ps, X + 1)
    Sset = set(S)
    lp = {}
    def P(n):
        r = 1
        for p in ps:
            if n % p == 0: r = p
        return r
    best = {p: 0 for p in ps}
    for n in S:
        if n + 1 in Sset:
            pp = max(P(n), P(n + 1)) if n > 1 else P(2)
            for p in ps:
                if p >= pp and n > best[p]: best[p] = n
    return best


def lpf_stats(N):
    P = lpf_sieve(N + 3)
    gt = sum(1 for n in range(2, N + 1) if P[n] > P[n + 1])
    pats = {'up-up': 0, 'up-down': 0, 'down-up': 0, 'down-down': 0}
    for n in range(2, N + 1):
        a = 'up' if P[n] < P[n + 1] else 'down'
        b = 'up' if P[n + 1] < P[n + 2] else 'down'
        pats[a + '-' + b] += 1
    al = math.exp(-0.5)
    dens = sum(1 for n in range(2, N + 1) if P[n] < n ** al)
    both = sum(1 for n in range(2, N + 1) if P[n] ** 2 < n and P[n + 1] ** 2 < n + 1)
    return gt, pats, dens, both

def two_smooth_summands(N):
    """y(n) = min over a+b=n of max(P(a),P(b)); returns max over n<=N and argmax, and worst log ratio for n>=100"""
    P = lpf_sieve(N + 1)
    worst = (0, 0); worst_ratio = (0, 0, 0)
    for n in range(2, N + 1):
        y = min(max(P[a], P[n - a]) for a in range(1, n // 2 + 1))
        if y > worst[0]: worst = (y, n)
        if n >= 100:
            r = math.log(y) / math.log(n)
            if r > worst_ratio[0]: worst_ratio = (r, n, y)
    return worst, worst_ratio

def factorial_products(N):
    """nontrivial n! = a_1! a_2! ... with n-2 >= a_1 >= a_2 >= ... >= 2, n <= N"""
    ps = _c78_primes_upto(N)
    import bisect
    sols = []
    fact = [1]
    for i in range(1, 60): fact.append(fact[-1] * i)
    def split(m, amax, cur):
        # m = product of factorials a! with 2<=a<=amax
        if m == 1:
            yield list(cur); return
        a = 2
        while a + 1 <= amax and a + 1 < len(fact) and fact[a + 1] <= m: a += 1
        while a >= 2:
            if m % fact[a] == 0:
                cur.append(a)
                yield from split(m // fact[a], a, cur)
                cur.pop()
            a -= 1
    for n in range(4, N + 1):
        i = bisect.bisect_right(ps, n) - 1
        p = ps[i]                       # largest prime <= n: need a_1 >= p
        for a1 in range(max(p, 2), n - 1):
            m = 1
            for t in range(a1 + 1, n + 1): m *= t
            # the largest prime factor of m must be <= largest factorial used, and a_2 <= a_1
            for rest in split(m, min(a1, 59), []):
                sols.append((n, [a1] + rest))
    return sols

def grimm_ok(N):
    """Grimm's conjecture for every gap of consecutive primes below N (bipartite matching)"""
    spf = spf_sieve(N)
    ps = _c78_primes_upto(N)
    worst = 0
    for i in range(len(ps) - 1):
        a, b = ps[i] + 1, ps[i + 1] - 1
        if a > b: continue
        nums = list(range(a, b + 1))
        fac = []
        for m in nums:
            s = set(); x = m
            while x > 1:
                s.add(spf[x]); x //= spf[x]
            fac.append(sorted(s, reverse=True))
        match = {}
        def aug(u, seen):
            for p in fac[u]:
                if p in seen: continue
                seen.add(p)
                if p not in match or aug(match[p], seen):
                    match[p] = u; return True
            return False
        for u in range(len(nums)):
            if not aug(u, set()): return False, nums
        worst = max(worst, len(nums))
    return True, worst

def carries(a, b, p):
    c = 0; carry = 0
    while a or b or carry:
        s = a % p + b % p + carry
        carry = 1 if s >= p else 0
        c += carry
        a //= p; b //= p
    return c

def central_binomial_max_exponent(N):
    """f(n) = max_p v_p(C(2n,n)); returns list f[0..N]"""
    ps = _c78_primes_upto(int((2 * N) ** .5) + 1)
    f = [0] * (N + 1)
    for n in range(1, N + 1):
        best = 1    # some prime in (n,2n] divides exactly once
        for p in ps:
            if p * p > 2 * n: break
            c = 0; carry = 0; x = n
            while x or carry:
                s = 2 * (x % p) + carry
                carry = 1 if s >= p else 0
                c += carry; x //= p
            if c > best: best = c
        f[n] = best
    return f

def squarefree_row_counts(N):
    """r(n) = number of k in [1,n-1] with C(n,k) squarefree"""
    ps = _c78_primes_upto(int(N ** .5) + 1)
    r = [0] * (N + 1)
    for n in range(2, N + 1):
        cnt = 0
        for k in range(1, n // 2 + 1):
            ok = True
            for p in ps:
                if p * p > n: break
                if carries(k, n - k, p) >= 2: ok = False; break
            if ok: cnt += 2 if 2 * k != n else 1
        r[n] = cnt
    return r

def max_row_exponents(N):
    """s(n)=max_k max_p v_p(C(n,k)); S(n)=min_{1<=k<n} max_p v_p(C(n,k))"""
    ps = _c78_primes_upto(N)
    s = [0] * (N + 1); S = [0] * (N + 1)
    for n in range(2, N + 1):
        mx = 0; mn = 10 ** 9
        for k in range(1, n // 2 + 1):
            b = 0
            for p in ps:
                if p > n: break
                c = carries(k, n - k, p)
                if c > b: b = c
                if p * p > n and b >= 1: break
            if b > mx: mx = b
            if b < mn: mn = b
        s[n] = mx; S[n] = mn
    return s, S


def carries2(n, p):
    """carries when n is added to itself in base p = v_p(C(2n,n))"""
    c = 0; carry = 0
    while n or carry:
        s = 2 * (n % p) + carry
        carry = 1 if s >= p else 0
        c += carry; n //= p
    return c

def sparse_central(bits, maxbit, t):
    """all n < 2^maxbit with at most `bits` binary ones and max_p v_p(C(2n,n)) <= t"""
    out = []
    pr = _c78_primes_upto(iroot(2 ** (maxbit + 1), t + 1) + 1)
    for r in range(1, bits + 1):
        for pos in itertools.combinations(range(maxbit), r):
            n = sum(1 << i for i in pos)
            ok = True
            lim = iroot(2 * n, t + 1)
            for p in pr:
                if p > lim: break
                if p == 2: continue
                if carries2(n, p) > t: ok = False; break
            if ok: out.append(n)
    return sorted(out)

def first_S_at_least(t, N):
    """n <= N with S(n) >= t, S(n) = min_{1<=k<n} max_p v_p(C(n,k))"""
    out = []
    for n in range(2, N + 1):
        ps = [p for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47) if p ** t <= n]
        if not ps: continue
        # quick: k=1 -> n must be divisible by p^t
        if not any(n % (p ** t) == 0 for p in ps): continue
        ok = True
        for k in range(1, n // 2 + 1):
            if not any(carries(k, n - k, p) >= t for p in ps):
                ok = False; break
        if ok: out.append(n)
    return out

def p_squared_blocks(pmax, kmax):
    """primes p<=pmax with P(prod_{i=0}^k (p^2+i)) = p, for k=1..kmax"""
    ps = _c78_primes_upto(pmax)
    res = {k: [] for k in range(1, kmax + 1)}
    for idx, p in enumerate(ps):
        k = 0
        while k < kmax:
            m = p * p + k + 1
            for q in ps[:idx + 1]:
                while m % q == 0: m //= q
                if m == 1: break
            if m != 1: break
            k += 1
        for j in range(1, k + 1): res[j].append(p)
    return res

def F_minus_n(N):
    """F(n)=max_{m<n, m composite}(m+p(m)); returns list of n<=N with F(n)<=n, and min of F(n)-n on dyadic ranges"""
    spf = spf_sieve(N)
    best = 0
    bad = []
    mins = {}
    for n in range(5, N + 1):
        m = n - 1
        if spf[m] != m:
            v = m + spf[m]
            if v > best: best = v
        d = best - n
        if d <= 0: bad.append(n)
        e = n.bit_length()
        if e not in mins or d < mins[e][0]: mins[e] = (d, n)
    return bad, mins

def consecutive_prime_products(X, pmax):
    """products of >=2 consecutive primes (starting at a prime <= pmax) that are <= X"""
    ps = _c78_primes_upto(pmax + 400)
    out = []
    for i, p in enumerate(ps):
        if p > pmax: break
        prod = p; j = i + 1
        while j < len(ps):
            prod *= ps[j]
            if prod > X: break
            out.append((prod, p, ps[j]))
            j += 1
    return out

def binomials_as_consecutive_prime_products(X=10**18, pmax=10**6):
    """C(n,2) = product of >=3 consecutive primes <= X; C(n,k), 3<=k<=6, likewise"""
    found = []
    for prod, p, q in consecutive_prime_products(X, pmax):
        if q == p: continue
        r = math.isqrt(8 * prod + 1)
        if r * r == 8 * prod + 1:
            found.append(((r + 1) // 2, 2, p, q))
        for k in range(3, 7):
            n0 = iroot(prod * math.factorial(k), k)
            for n in range(n0, n0 + k + 2):
                if n >= 2 * k and math.comb(n, k) == prod: found.append((n, k, p, q))
    return sorted(found)

def small_binomials_consecutive_primes(N):
    """all (n,k), 2<=k<=n/2, n<=N, with C(n,k) squarefree and its prime factors consecutive primes"""
    ps = _c78_primes_upto(N)
    out = []
    for n in range(4, N + 1):
        pn = [p for p in ps if p <= n]
        for k in range(2, n // 2 + 1):
            c2 = bin(k).count('1') + bin(n - k).count('1') - bin(n).count('1')
            if c2 > 1: continue
            ex = []
            ok = True
            for p in pn:
                c = carries(k, n - k, p)
                if c > 1: ok = False; break
                ex.append(c)
            if not ok: continue
            idx = [i for i, e in enumerate(ex) if e]
            if idx and idx[-1] - idx[0] + 1 == len(idx): out.append((n, k, pn[idx[0]], pn[idx[-1]]))
    return out

def equal_block_products(X=10**18, X2=10**12):
    """coincidences of products of disjoint blocks of consecutive integers:
       all pairs with both lengths >=3 and product <= X; all pairs (2, >=3) with product <= X; pairs (2,2) impossible"""
    table = {}
    hits = []
    k = 3
    while math.factorial(k) <= X:
        m = 0; prod = math.factorial(k)
        while prod <= X:
            # block m+1..m+k
            if prod in table:
                for (m2, k2) in table[prod]:
                    hits.append((prod, (m2 + 1, m2 + k2), (m + 1, m + k)))
                table[prod].append((m, k))
            else:
                table[prod] = [(m, k)]
            r = math.isqrt(4 * prod + 1)
            if r * r == 4 * prod + 1:
                a = (r - 1) // 2
                hits.append((prod, (a, a + 1), (m + 1, m + k)))
            prod = prod // (m + 1) * (m + k + 1)
            m += 1
        k += 1
    return sorted(hits)

def same_radical_blocks(N, kmax=5):
    spf = spf_sieve(N + kmax + 1)
    rad = [1] * (N + kmax + 2)
    for m in range(2, N + kmax + 2):
        p = spf[m]; q = m // p
        rad[m] = rad[q] if q % p == 0 else rad[q] * p
    res = {}
    for k in range(2, kmax + 1):
        d = {}
        for m in range(1, N + 1):
            s = set()
            r = 1
            for i in range(k):
                r = r * rad[m + i] // math.gcd(r, rad[m + i])
            d.setdefault(r, []).append(m)
        groups = []
        for r, ms in d.items():
            # disjoint pairs
            pr = [(a, b) for i, a in enumerate(ms) for b in ms[i + 1:] if b >= a + k]
            groups.extend(pr)
        res[k] = sorted(groups)
    return res


def erdos_straus_block_divisibility(n, K):
    """least k<=K with prod_{i<=k}(n+i) | prod_{i<=k}(n+k+i), i.e. v_p C(n+2k,k) >= v_p C(n+k,k) for all p"""
    ps = _c78_primes_upto(n + K + 1)
    for k in range(1, K + 1):
        ok = True
        for p in ps:
            if p > n + k: break
            if carries(n + k, k, p) < carries(n, k, p): ok = False; break
        if ok: return k
    return None

def t2_sum(X):
    """t_2(n) = least m>=0 with n | (m+1)(m+2); returns partial sums at powers of ten"""
    spf = spf_sieve(X)
    tot = 0; out = {}
    marks = set(10 ** e for e in range(2, 9))
    for n in range(1, X + 1):
        # prime power factorisation
        pp = []; x = n
        while x > 1:
            p = spf[x]; q = 1
            while x % p == 0: x //= p; q *= p
            pp.append(q)
        best = n      # m = n-1 or n-2 always works
        r = len(pp)
        for mask in range(1 << r):
            a = 1; b = 1
            for i in range(r):
                if mask >> i & 1: a *= pp[i]
                else: b *= pp[i]
            # m = -1 mod a, m = -2 mod b, m >= 0
            if b == 1: m = a - 1
            elif a == 1: m = b - 2 if b >= 2 else 0
            else:
                # m = a*t - 1, a*t = -1 mod b  -> t = -a^{-1} mod b
                t = (-pow(a, -1, b)) % b
                if t == 0: t = b
                m = a * t - 1
            if m < best: best = m
        tot += best
        if n in marks: out[n] = tot
    return out

def lcm_block_collisions(nmax, X):
    hits = []
    for n in range(2, nmax + 1):
        seen = {}
        for x in range(0, X):
            L = 1
            for i in range(1, n + 1): L = L * (x + i) // math.gcd(L, x + i)
            if L in seen:
                for y in seen[L]:
                    hits.append((n, y, x, L, 'disjoint' if y + n <= x else 'overlap'))
                seen[L].append(x)
            else: seen[L] = [x]
    return hits

def central_product_relations(M):
    """nontrivial relations prod C(2m,m)^{e_m} = 1 with e in {-1,0,1}, 1<=m<=M (meet in the middle)"""
    ps = _c78_primes_upto(2 * M)
    def vec(m):
        return tuple(carries2(m, p) for p in ps)
    V = {m: vec(m) for m in range(1, M + 1)}
    ms = list(range(1, M + 1)); h = M // 2
    A = ms[:h]; Bm = ms[h:]
    def all_sums(idx):
        d = {tuple([0] * len(ps)): [()]}
        cur = [(tuple([0] * len(ps)), ())]
        for m in idx:
            nxt = []
            for v, lab in cur:
                nxt.append((v, lab))
                nxt.append((tuple(a + b for a, b in zip(v, V[m])), lab + ((m, 1),)))
                nxt.append((tuple(a - b for a, b in zip(v, V[m])), lab + ((m, -1),)))
            cur = nxt
        return cur
    SA = {}
    for v, lab in all_sums(A): SA.setdefault(v, []).append(lab)
    rel = []
    for v, lab in all_sums(Bm):
        neg = tuple(-a for a in v)
        if neg in SA:
            for la in SA[neg]:
                if la or lab:
                    full = la + lab
                    if full[0][1] == 1: rel.append(full)   # normalise sign
    return rel

def brocard(N):
    f = 1; out = []
    for n in range(1, N + 1):
        f *= n
        r = math.isqrt(f + 1)
        if r * r == f + 1: out.append((n, r))
    return out

def factorial_pronic(N):
    f = 1; out = []
    for n in range(1, N + 1):
        f *= n
        r = math.isqrt(4 * f + 1)
        if r * r == 4 * f + 1: out.append((n, (r - 1) // 2))
    return out

def even_exponent_firsts(K, N):
    """n_k = least n>=2 such that the exponents of the first k primes in n! are all even"""
    ps = _c78_primes_upto(200)[:K]
    par = 0; first = {}
    for n in range(2, N + 1):
        x = n
        for i, p in enumerate(ps):
            while x % p == 0:
                x //= p; par ^= (1 << i)
        low = (~par) & ((1 << K) - 1)
        # number of trailing zero bits in par = number of leading primes with even exponent
        k = 0
        while k < K and not (par >> k) & 1: k += 1
        for j in range(1, k + 1):
            if j not in first: first[j] = n
        if len(first) == K: break
    return first


def central_family(k):
    A, B, C = 3 * k + 1, 6 * k + 4, 2 * k + 1
    D = A * B * (4 * k + 1)
    lhs = (2 - Fr(1, A)) * (2 - Fr(1, B)); rhs = (2 - Fr(1, C)) * (2 - Fr(1, D))
    idx = [A - 1, A, B - 1, B, C - 1, C, D - 1, D]
    return lhs == rhs, len(set(idx)) == 8, (A, B, C, D)

def central_identity_exact(A, B, C, D):
    cb = lambda m: math.comb(2 * m, m)
    return cb(A) * cb(B) * cb(C - 1) * cb(D - 1) == cb(A - 1) * cb(B - 1) * cb(C) * cb(D)

def gcd_conjecture_exhaustive(n, M):
    """all n-subsets A of [1,M] with max a/gcd(a,a') <= n ; returns (number with max<n, list with max==n and gcd 1)"""
    less = 0; eq = []
    def ok(a, b, lim):
        g = math.gcd(a, b)
        return a // g <= lim and b // g <= lim
    def rec(start, cur):
        nonlocal less
        if len(cur) == n:
            mx = max(a // math.gcd(a, b) for a in cur for b in cur)
            if mx < n: less += 1
            elif mx == n:
                g = 0
                for a in cur: g = math.gcd(g, a)
                if g == 1: eq.append(tuple(cur))
            return
        for x in range(start, M + 1):
            if all(ok(x, y, n) for y in cur):
                cur.append(x); rec(x + 1, cur); cur.pop()
    rec(1, [])
    return less, eq

def ratio_set_sizes(nmax):
    """for A = {1..n}: number of distinct a/gcd(a,a')"""
    return [len({a // math.gcd(a, b) for a in range(1, n + 1) for b in range(1, n + 1)}) for n in range(1, nmax + 1)]

def consecutive_factorial_sums_squares(N, R):
    fact = [1]
    for i in range(1, N + R + 2): fact.append(fact[-1] * i)
    out = []
    for n in range(0, N + 1):
        s = 0
        for r in range(0, R + 1):
            s += fact[n + r]
            q = math.isqrt(s)
            if q * q == s: out.append((n, r, q))
    return out

def wilson_type(pmax=31, kmax=300):
    """(p-1)! + a^(p-1) = p^k"""
    out = []
    for p in _c78_primes_upto(pmax):
        f = math.factorial(p - 1)
        for k in range(1, kmax + 1):
            v = p ** k - f
            if v <= 0: continue
            a = iroot(v, p - 1)
            if a ** (p - 1) == v: out.append((p, a, k))
            if p == 2 and k > 6: break
    return out

def wilson_type_powers(pmax=13, amax=2000):
    out = []
    for p in _c78_primes_upto(pmax):
        if p == 2: continue
        f = math.factorial(p - 1)
        for a in range(2, amax + 1):
            v = f + a ** (p - 1)
            for l in range(2, v.bit_length()):
                r = iroot(v, l)
                if r ** l == v: out.append((p, a, r, l)); break
    return out

def ternary_powers_of_two(N, digits_allowed):
    """n<=N such that 2^n has only the allowed ternary digits; modular prefilter with 3^K"""
    K = 30; M = 3 ** K
    out = []
    x = 1
    for n in range(0, N + 1):
        y = x; ok = True
        if n > 48:
            for _ in range(K):
                if (y % 3) not in digits_allowed: ok = False; break
                y //= 3
            if ok:
                z = pow(2, n)
                while z:
                    if (z % 3) not in digits_allowed: ok = False; break
                    z //= 3
        else:
            z = 1 << n
            while z:
                if (z % 3) not in digits_allowed: ok = False; break
                z //= 3
        if ok: out.append(n)
        x = x * 2 % M
    return out

def newman_w(X):
    from collections import Counter
    c = Counter()
    p2 = [2 ** a for a in range(0, X.bit_length() + 1) if 2 ** a <= X]
    p3 = []
    v = 1
    while v <= X: p3.append(v); v *= 3
    sm = sorted({a * b for a in p2 for b in p3 if a * b <= X})
    for A in p2:
        for Bv in p3:
            if A + Bv > X: break
            for s in sm:
                t = A + Bv + s
                if t > X: break
                c[t] += 1
    mx = max(c.values())
    return mx, sorted(n for n, v in c.items() if v == mx)[:5], c

def g2_table(N):
    """g_2(n) = max (a+b-n) with a! b! | n!"""
    ps = _c78_primes_upto(N)
    def vf(n, p):
        e = 0
        while n: n //= p; e += n
        return e
    out = [0] * (N + 1)
    pc = lambda x: bin(x).count('1')
    for n in range(2, N + 1):
        best = 0
        gmax = 2 * n.bit_length()
        vn = [vf(n, p) for p in ps if p <= n]
        pl = [p for p in ps if p <= n]
        for g in range(gmax, 0, -1):
            found = False
            for a in range((n + g + 1) // 2, n):
                b = n + g - a
                if b < 1: break
                # 2-adic: a+b - s(a)-s(b) <= n - s(n)
                if g > pc(a) + pc(b) - pc(n): continue
                if all(vf(a, p) + vf(b, p) <= v for p, v in zip(pl, vn)):
                    found = True; break
            if found: best = g; break
        out[n] = best
    return out


def factorial_sum_tree_mod(p, amin, maxblock, budget=200000):
    """Depth-first search for sets S (min S = amin) with sum of a!, a in S, divisible by high powers of p.
       Arithmetic modulo a power of p.  Returns dict: exhausted (whole tree explored without hitting maxblock),
       best = largest exact valuation of a terminated branch, deep = (block reached, witness set) if maxblock reached."""
    sys.setrecursionlimit(1000000)
    def vfact(j):
        e = 0; q = p
        while q <= j: e += j // q; q *= p
        return e
    b0 = amin // p
    W0 = vfact((maxblock + 2) * p) - vfact(b0 * p) + 80
    res = {'exhausted': True, 'best': -1, 'best_set': None, 'deep': None, 'nodes': 0}
    # iterative DFS
    def vp_mod(x, W):
        if x == 0: return None
        e = 0
        while x % p == 0: x //= p; e += 1
        return e
    u0 = math.factorial(b0 * p)
    e0 = vfact(b0 * p)
    u0 //= p ** e0
    stack = [(b0, 0, u0 % (p ** W0), W0, e0, ())]
    while stack:
        b, s, u, W, e, S = stack.pop()
        res['nodes'] += 1
        if res['nodes'] > budget:
            res['exhausted'] = False; break
        if b > maxblock:
            res['exhausted'] = False
            if res['deep'] is None or b > res['deep'][0]: res['deep'] = (b, S, e)
            break
        mod = p ** W
        terms = []
        t = u
        for j in range(b * p, b * p + p):
            if j > b * p: t = t * j % mod
            if j >= max(amin, 1): terms.append((j, t))
        unext_full = t * ((b + 1) * p) % mod     # ((b+1)p)! / p^e  mod p^W
        d = vfact((b + 1) * p) - e
        pd = p ** d
        forced = [x for x in terms if x[0] == amin]
        free = [x for x in terms if x[0] != amin]
        children = []
        for r in range(len(free) + 1):
            for T in itertools.combinations(free, r):
                T2 = list(T) + forced
                if not T2 and s == 0: continue
                s2 = (s + sum(x[1] for x in T2)) % mod
                if s2 % pd == 0:
                    children.append((b + 1, s2 // pd, (unext_full // pd) % (p ** (W - d)), W - d, e + d, S + tuple(x[0] for x in T2)))
                else:
                    v = e + vp_mod(s2, W)
                    if v > res['best']:
                        res['best'] = v; res['best_set'] = S + tuple(x[0] for x in T2)
        stack.extend(children)
    return res

def exact_valuation(S, p):
    f = 1; tot = 0; j = 0
    Sset = set(S)
    for j in range(1, max(S) + 1):
        f *= j
        if j in Sset: tot += f
    e = 0
    while tot % p == 0: tot //= p; e += 1
    return e

def min_smooth_part_table(K, N):
    """max over 1<=n<=N of min_{1<=j<=k} A(n+j,k), A(m,k) = k-smooth part of m; returns {k: (max, first n)}"""
    res = {}
    for k in range(2, K + 1):
        A = [1] * (N + k + 2)
        for p in _c78_primes_upto(k):
            q = p
            while q <= N + k + 1:
                for m in range(q, N + k + 2, q): A[m] *= p
                q *= p
        best = 0; arg = None
        dq = deque()
        for m in range(2, N + k + 1):
            while dq and A[dq[-1]] >= A[m]: dq.pop()
            dq.append(m)
            if dq[0] <= m - k: dq.popleft()
            if m >= k + 1:
                v = A[dq[0]]
                if v > best: best = v; arg = m - k
        res[k] = (best, arg)
    return res

def t_of_n(n):
    """t(n) = max a_1 with n! = a_1...a_n, a_1<=...<=a_n (exact; dynamic programme over the divisors of n!)"""
    ps = _c78_primes_upto(n)
    divs = [1]
    for p in ps:
        e = 0; q = p
        while q <= n: e += n // q; q *= p
        divs = [d * p ** j for d in divs for j in range(e + 1)]
    divs.sort()
    N = divs[-1]
    def feasible(m):
        best = {}
        cand = [d for d in divs if d >= m]
        for D in divs:
            if D < m: continue
            b = 1
            for d in cand:
                if d * d > D: break
                if D % d == 0:
                    v = best.get(D // d, 0)
                    if v and v + 1 > b: b = v + 1
            best[D] = b
        return best.get(N, 0) >= n
    lo = 1; hi = n
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if feasible(mid): lo = mid
        else: hi = mid - 1
    return lo

def falling_divides_central(n, k, spf=None):
    """does n(n-1)...(n-k) divide C(2n,n)?"""
    need = {}
    for i in range(k + 1):
        x = n - i
        d = 2
        while d * d <= x:
            while x % d == 0:
                need[d] = need.get(d, 0) + 1; x //= d
            d += 1
        if x > 1: need[x] = need.get(x, 0) + 1
    return all(carries2(n, p) >= e for p, e in need.items())

def first_falling_divides_central(K, N):
    spf = spf_sieve(N)
    first = {k: None for k in range(K + 1)}
    for n in range(2, N + 1):
        need = {}
        k = 0
        while k <= K and n - k >= 2:
            x = n - k; ok = True
            while x > 1:
                p = spf[x]; e = 0
                while x % p == 0: x //= p; e += 1
                need[p] = need.get(p, 0) + e
                if carries2(n, p) < need[p]: ok = False; break
            if not ok: break
            if first[k] is None: first[k] = n
            k += 1
    return first

# =====================================================================  chapter 7
def endpoint_n_over_2n(n, maxm):
    """least M such that n/2^n = sum_{a in A} a/2^a for some A within (n, M]; state R = remainder * 2^m"""
    cur = {n}
    for m in range(n, maxm):
        nxt = set(); lim = m + 3
        for R in cur:
            R2 = 2 * R
            if R2 <= lim: nxt.add(R2)
            R3 = R2 - (m + 1)
            if R3 >= 0: nxt.add(R3)
        if 0 in nxt: return m + 1
        cur = nxt
    return None

def check_80_11_sqrt2_bits():
    N = 10 ** 5
    frac = bin(math.isqrt(2 << (2 * N)))[3:]
    runs = max(len(r) for r in frac.split('1'))
    check('sqrt2: longest run of zeros among the first 10^5 binary digits is 18', runs == 18, runs)
    check('sqrt2: 49790 ones among the first 10^5 binary digits', frac.count('1') == 49790, frac.count('1'))
    runs4 = max(len(r) for r in frac[:10 ** 4].split('1'))
    check('sqrt2: longest run of zeros among the first 10^4 digits is 12', runs4 == 12, runs4)

def check_80_11_lambert():
    N = 300
    om = [0] * (N + 1); d = [0] * (N + 1)
    P = _c78_primes_upto(N)
    for p in P:
        for m in range(p, N + 1, p): om[m] += 1
    for k in range(1, N + 1):
        for m in range(k, N + 1, k): d[m] += 1
    A = sum(Fr(om[n], 2 ** n) for n in range(1, N + 1)); B = sum(Fr(1, 2 ** p - 1) for p in P)
    C = sum(Fr(d[n], 2 ** n) for n in range(1, N + 1)); D = sum(Fr(1, 2 ** n - 1) for n in range(1, N + 1))
    check('sum omega(n)/2^n = sum over primes 1/(2^p-1) = 0.5169428198...', abs(A - B) < Fr(1, 2 ** 280) and abs(float(A) - 0.5169428198056404) < 1e-13, float(A))
    check('sum d(n)/2^n = sum 1/(2^n-1) = 1.6066951524...', abs(C - D) < Fr(1, 2 ** 280) and abs(float(C) - 1.6066951524152917) < 1e-13, float(C))

def check_80_11_n_over_2n():
    val = lambda A: sum(Fr(a, 2 ** a) for a in A)
    check('n/2^n examples: 2/4 = 4/16+5/32+6/64, 3/8 = 4/16+6/64+8/256, 4/16 = 5/32+6/64, 1/2 = 3/8+6/64+8/256',
          val([4, 5, 6]) == Fr(2, 4) and val([4, 6, 8]) == Fr(3, 8) and val([5, 6]) == Fr(4, 16) and val([3, 6, 8]) == Fr(1, 2))
    ends = [endpoint_n_over_2n(n, 13000) for n in range(1, 501)]
    check('n/2^n = sum_{t>1} a_k/2^{a_k} solvable for every n <= 500, with all a_k <= 12230',
          all(e is not None for e in ends) and max(ends) == 12230, max(e for e in ends if e))
    check('least possible largest term: 6, 8, 6, 14, 14, 24, 32, 14, 392 for n = 2..10', ends[1:10] == [6, 8, 6, 14, 14, 24, 32, 14, 392], ends[:10])
    check('n = 12230, 50000 solvable (largest terms 55328, 460536)', endpoint_n_over_2n(12230, 60000) == 55328 and endpoint_n_over_2n(50000, 500000) == 460536)
    # Borwein-Loring family [external]: n = 2^(m+1)-m-2, A = {n+1..n+m}
    check('family n = 2^(m+1)-m-2: n/2^n = sum_{n<k<=n+m} k/2^k (m = 2..12)',
          all(val(range(2 ** (m + 1) - m - 1, 2 ** (m + 1) - 1)) == Fr(2 ** (m + 1) - m - 2, 2 ** (2 ** (m + 1) - m - 2)) for m in range(2, 13)))
    tail = lambda m: Fr(m + 1, 2 ** (m - 1))            # sum_{a>=m} a/2^a
    check('tail formula sum_{a>=m} a/2^a = (m+1)/2^(m-1)', all(abs(float(tail(m)) - sum(a / 2 ** a for a in range(m, m + 200))) < 1e-12 for m in range(1, 12)))
    check('1/2 has two infinite representations: {3} + {a>=7} and {4,5,7} + {a>=9}',
          Fr(3, 8) + tail(7) == Fr(1, 2) and Fr(4, 16) + Fr(5, 32) + Fr(7, 128) + tail(9) == Fr(1, 2))

def check_80_11_cantor():
    S1 = Fr(2, 3) * (1 + Fr(1, 2) + Fr(1, 3))           # sum_{n>=3} 2/((n-2)(n+1)) telescopes
    num1 = sum(2 / ((n - 2) * (n + 1)) for n in range(3, 400000)); num2 = sum(2 / (n * (n - 1)) for n in range(3, 400000))
    check('a_n = C(n,2)-1 (n>=3): sum 1/a_n = 11/9 and sum 1/(a_n+1) = 1', S1 == Fr(11, 9) and abs(num1 - 11 / 9) < 1e-5 and abs(num2 - 1) < 1e-5, (num1, num2))
    lit = sum(2 / (n * n - n + 2) for n in range(2, 400000)) + 2 / 400000
    cf = 2 * math.pi / math.sqrt(7) * math.tanh(math.pi * math.sqrt(7) / 2) - 1
    check('literal a_n = C(n,2): sum 1/(1+a_n) = (2pi/sqrt7) tanh(pi sqrt7/2) - 1 = 1.37365...', abs(lit - cf) < 1e-9 and abs(cf - 1.3736546754) < 1e-9, (lit, cf))
    check('n^2-n+2 has negative discriminant (no linear factors)', 1 - 8 < 0)

def check_80_11_cubic_pair():
    p = lambda x: x ** 3 + 6 * x * x + 5 * x
    check('p(x)+8 has no integer root (irreducible cubic)', not [x for x in range(-50, 51) if p(x) + 8 == 0])
    check('p(x) = x(x+1)(x+5) and p(x)-12 = (x-1)(x+3)(x+4)', all(p(x) == x * (x + 1) * (x + 5) and p(x) - 12 == (x - 1) * (x + 3) * (x + 4) for x in range(-60, 60)))
    q = lambda x: x * (x + 4) * (x + 5)
    check('q(x) = x(x+4)(x+5), q(x)+12 = (x+1)(x+2)(x+6)', all(q(x) + 12 == (x + 1) * (x + 2) * (x + 6) for x in range(-60, 60)))
    H = lambda n: sum(Fr(1, k) for k in range(1, n + 1))
    sa = Fr(1, 4) * H(4) - Fr(1, 5) * H(5)
    sb = -Fr(1, 5) * H(1) + Fr(1, 4) * H(2) - Fr(1, 20) * H(6)
    na = sum(1 / q(n) for n in range(1, 100000)); nb = sum(1 / (q(n) + 12) for n in range(1, 100000))
    check('sum 1/q(n) = 77/1200 and sum 1/(q(n)+12) = 21/400', sa == Fr(77, 1200) and sb == Fr(21, 400) and abs(na - 77 / 1200) < 1e-9 and abs(nb - 21 / 400) < 1e-9, (sa, sb))

def check_80_11_fibonacci_sums():
    getcontext().prec = 60
    F = [0, 1]
    for i in range(2, 1100): F.append(F[-1] + F[-2])
    s = sum(Decimal(1) / Decimal(F[2 ** n]) for n in range(0, 11))
    check('sum_{n>=0} 1/F_{2^n} = (7-sqrt5)/2 (50 digits)', abs(s - (Decimal(7) - Decimal(5).sqrt()) / 2) < Decimal(10) ** -50, s)
    L = lambda n: F[n - 1] + F[n + 1]
    a = sum(Decimal(1) / Decimal(F[2 ** n + 1]) for n in range(1, 11)); b = sum(Decimal(1) / Decimal(L(2 ** n)) for n in range(0, 11))
    c = sum(Decimal(1) / Decimal(F[n]) for n in range(1, 400))
    check('sum 1/F_{2^n+1} = 0.7300382225..., sum 1/L_{2^n} = 1.4979203809..., sum 1/F_n = 3.3598856662...',
          str(a).startswith('0.7300382225') and str(b).startswith('1.4979203809') and str(c).startswith('3.3598856662'), (a, b, c))

def check_80_11_lcm_series():
    def smooth(Q, count):
        out = []; h = [1]; seen = {1}
        while len(out) < count:
            x = heapq.heappop(h); out.append(x)
            for q in Q:
                if x * q not in seen: seen.add(x * q); heapq.heappush(h, x * q)
        return out
    def val(Q):
        L = 1; s = Fr(0)
        for x in smooth(Q, 300):
            L = L * x // math.gcd(L, x); s += Fr(1, L)
        return s
    check('Q = {2}: sum 1/lcm = 2 (rational)', abs(val((2,)) - 2) < Fr(1, 2 ** 200))
    v = val((2, 3))
    check('Q = {2,3}: sum 1/lcm(a_1..a_n) = 1.93294997736922...', abs(float(v) - 1.93294997736922) < 1e-13, float(v))

def check_80_11_hansen():
    s1 = sum(Fr(1, math.comb(2 * n, n)) for n in range(1, 80)); s2 = sum(Fr((-1) ** (n - 1), math.comb(2 * n, n)) for n in range(1, 80))
    check('sum 1/C(2n,n) = 1/3 + 2pi/3^(5/2)', abs(float(s1) - (1 / 3 + 2 * math.pi / 3 ** 2.5)) < 1e-14, float(s1))
    check('sum (-1)^(n-1)/C(2n,n) = 1/5 + (4/5^(3/2)) log((1+sqrt5)/2)', abs(float(s2) - (1 / 5 + 4 / 5 ** 1.5 * math.log((1 + 5 ** .5) / 2))) < 1e-14, float(s2))
    s3 = sum(Fr(math.factorial(n), math.factorial(2 * n)) for n in range(1, 40))
    check('sum_{n>=1} n!/(2n)! = (sqrt(pi)/2) e^(1/4) erf(1/2) = 0.59229653646...', abs(float(s3) - math.sqrt(math.pi) / 2 * math.exp(.25) * math.erf(.5)) < 1e-14 and abs(float(s3) - 0.5922965364693) < 1e-12, float(s3))

def check_80_11_prime_square_cube():
    r = prime_square_near_prime_cube(10 ** 6)
    check('2049 primes p < 10^6 with q = ceil(sqrt(p^3)) prime and q^2 - p^3 < q', len(r) == 2049, len(r))
    c9 = sum(1 for x in r if x[0] < 0.9); c8 = sum(1 for x in r if x[0] < 0.8)
    check('of these, 304 have q^2-p^3 < q^0.9 and 44 have q^2-p^3 < q^0.8', (c9, c8) == (304, 44), (c9, c8))
    check('examples: 47^2 - 13^3 = 12, 773863^2 - 8429^3 = 5180', 47 ** 2 - 13 ** 3 == 12 and 773863 ** 2 - 8429 ** 3 == 5180 and _c78_is_prime(773863) and _c78_is_prime(8429))

# =====================================================================  chapter 8
def check_80_11_perfect_power_gaps():
    pp = perfect_powers(10 ** 12)
    check('1010196 perfect powers (with 1) up to 10^12', len(pp) == 1010196, len(pp))
    gaps = [(pp[i + 1] - pp[i], i + 1, pp[i]) for i in range(len(pp) - 1)]
    last = lambda g: max((i, a) for d, i, a in gaps if d <= g)
    check('last gap <= 1 below 10^12: 8,9; <= 5: 125,128; <= 10: 97336,97344', last(1) == (3, 8) and last(5) == (15, 125) and last(10) == (361, 97336), (last(1), last(5), last(10)))
    check('last gap <= 20: 143384152904 -> 143384152921; last gap <= 100: 542939080312 -> 542939080336',
          last(20) == (384026, 143384152904) and last(100) == (745174, 542939080312), (last(20), last(100)))
    check('5234^3 + 17 = 378661^2 (the gap 17)', 143384152904 == 5234 ** 3 and 143384152921 == 378661 ** 2, (iroot(143384152904, 3), math.isqrt(143384152921)))
    mn = min((math.log(d) / math.log(i), i, a, d) for d, i, a in gaps if i >= 100)
    check('min of log(gap)/log(n) over 100 <= n: 0.2203 (gap 17 at n = 384026)', abs(mn[0] - 0.2203) < 1e-4 and mn[1] == 384026, mn)

def check_80_11_binomial_powers():
    c3, c2 = binomial_powers(20000)
    check('C(n,3) a perfect power for 4 <= n <= 20000 only at n = 4 (=2^2) and n = 50 (=140^2); C(n,2) never an l-th power, l >= 3',
          c3 == [(4, 2, 2), (50, 140, 2)] and c2 == [], (c3, c2))
    check('Pomerance: four blocks of three consecutive integers with square product (n = 3..12; blocks disjoint)', all(pomerance_blocks(n) == (True, True) for n in range(3, 13)))

def check_80_11_smooth_parts():
    tab = min_smooth_part_table(13, 360400)
    exp = {2: 1, 3: 2, 4: 1, 5: 2, 6: 1, 7: 4, 8: 3, 9: 2, 10: 1, 11: 2, 12: 2, 13: 4}
    check('max_n min_{1<=j<=k} A(n+j,k) for k = 2..13 (full periods scanned): 1,2,1,2,1,4,3,2,1,2,2,4', {k: v[0] for k, v in tab.items()} == exp, tab)
    check('k = 12: first window with every 12-smooth part >= 2 is 114..125', tab[12][1] == 113)
    def part(m, p):
        r = 1
        while m % p == 0: m //= p; r *= p
        return r
    A3 = lambda m: part(m, 2) * part(m, 3)
    n = 3 ** 14 * 311
    r = A3(n) * A3(n + 1) / (n * math.log(n))
    check('A(n,3)A(n+1,3)/(n log n) = 4.9887 at n = 3^14*311 (n+1 = 2^15*45395); = 3/log 2 = 4.3281 at n = 2, 8',
          abs(r - 4.9887) < 1e-4 and n + 1 == 2 ** 15 * 45395 and abs(A3(8) * A3(9) / (8 * math.log(8)) - 3 / math.log(2)) < 1e-12, r)
    best = max(A3(m) * A3(m + 1) / (m * math.log(m)) for m in range(2, 200001))
    check('no n <= 2*10^5 beats 3/log 2', abs(best - 3 / math.log(2)) < 1e-9, best)

def check_80_11_powerful_neighbours():
    X = 10 ** 12
    pw = powerful_upto(X)
    pairs = [pw[i] for i in range(len(pw) - 1) if pw[i + 1] - pw[i] == 1]
    exp = [8, 288, 675, 9800, 12167, 235224, 332928, 465124, 1825200, 11309768, 384199200, 592192224, 4931691075,
           5425069447, 13051463048, 221322261600, 443365544448, 865363202000]
    check('2158391 powerful numbers and 18 pairs of consecutive powerful numbers below 10^12', len(pw) == 2158391 and pairs == exp, (len(pw), len(pairs)))
    check('no three consecutive powerful numbers below 10^12', not any(pw[i + 2] - pw[i] == 2 for i in range(len(pw) - 2)))
    S = set(pw)
    def odd(m):
        while m % 2 == 0: m //= 2
        return m
    check('no powerful m <= 10^12 with (m-1)m(m+1) powerful', not [m for m in pw if m > 1 and m % 2 == 1 and odd(m - 1) in S and odd(m + 1) in S])
    plus, minus = cubefull_next_to_powerful(10 ** 15)
    check('cube-full n <= 10^15 with n+1 powerful: n = 8 and n = 12167 = 23^3 (12168 = 2^3 3^2 13^2)', plus == [8, 12167] and 12168 == 2 ** 3 * 3 ** 2 * 13 ** 2 and 12167 == 23 ** 3, plus)
    check('no powerful n with n+1 cube-full below 10^15', minus == [], minus)
    def Br(n, r):
        out = 1; p = 2; m = n
        while p * p <= m:
            if m % p == 0:
                e = 0
                while m % p == 0: m //= p; e += 1
                if e >= r: out *= p ** e
            p += 1
        return out
    ok = True
    for p in (2, 3, 5, 7):
        x = p ** 3 - 1; n = x ** 3 - 1
        ok = ok and Br(n + 1, 3) * Br(n + 2, 3) >= x ** 3 * p ** 3 and x ** 3 * p ** 3 > n ** (4 / 3)
    check('B_3(n+1)B_3(n+2) > n^(4/3) for n = (p^3-1)^3 - 1, p = 2,3,5,7', ok)

def check_80_11_stormer():
    st = stormer_table(10 ** 12, 29)
    exp = {2: 1, 3: 8, 5: 80, 7: 4374, 11: 9800, 13: 123200, 17: 336140, 19: 11859210, 23: 11859210, 29: 177182720}
    check('largest n <= 10^12 with n(n+1) p-smooth, p = 2..29', st == exp, st)
    check('p/(log n)^2 at these n lies between 0.07 and 0.14 for 7 <= p <= 29', all(0.07 < p / math.log(v) ** 2 < 0.14 for p, v in st.items() if p >= 7))

def check_80_11_largest_prime_patterns():
    gt, pats, dens, both = lpf_stats(10 ** 6)
    check('P(n) > P(n+1) for 499851 of the n <= 10^6', gt == 499851, gt)
    check('patterns of (P(n),P(n+1),P(n+2)) for n <= 10^6: up-up 164232, up-down 335916, down-up 335916, down-down 163935',
          pats == {'up-up': 164232, 'up-down': 335916, 'down-up': 335916, 'down-down': 163935}, pats)
    check('proportion of n <= 10^6 with P(n) < n^(1/sqrt e) is 0.4578', abs(dens / 10 ** 6 - 0.45783) < 1e-5, dens)
    check('63102 n <= 10^6 with P(n) < sqrt(n) and P(n+1) < sqrt(n+1)', both == 63102, both)
    P = lambda m: max(p for p in range(2, m + 1) if m % p == 0 and all(p % q for q in range(2, int(p ** .5) + 1)))
    check('n = x^2-1, x odd composite: P(n) < sqrt n and P(n+1) < sqrt(n+1) (x = 9, 15, ..., 99)',
          all(P(x * x - 1) ** 2 < x * x - 1 and P(x * x) < x for x in range(9, 100, 2) if not _c78_is_prime(x)))

def check_80_11_two_smooth_summands():
    worst, wr = two_smooth_summands(3000)
    check('every n <= 3000 is a + b with P(a), P(b) <= 17; 17 is needed first at n = 1559', worst == (17, 1559), worst)
    check('worst log y(n)/log n for 100 <= n <= 3000 is 0.418 (n = 311, y = 11)', wr[1:] == (311, 11) and abs(wr[0] - 0.4178) < 1e-3, wr)

def check_80_11_hickerson():
    sols = factorial_products(1500)
    check('nontrivial n! = product of factorials, n <= 1500: 9! = 7!3!3!2!, 10! = 7!6! = 7!5!3!, 16! = 14!5!2! only',
          sols == [(9, [7, 3, 3, 2]), (10, [7, 6]), (10, [7, 5, 3]), (16, [14, 5, 2])], sols)

def check_80_11_grimm():
    ok, worst = grimm_ok(200000)
    check('Grimm: distinct prime divisors for the composites between consecutive primes below 2*10^5 (longest run 85)', ok and worst == 85, (ok, worst))

def check_80_11_central_exponent():
    a = sparse_central(2, 45, 2)
    check('f(n) = max_p v_p C(2n,n) <= 2 for exactly 35 values of n < 2^45, the largest 1056', len(a) == 35 and a[-1] == 1056, (len(a), a[-3:]))
    b = sparse_central(3, 40, 3)
    check('f(n) <= 3 for exactly 247 values of n < 2^40, the largest 540928', len(b) == 247 and b[-1] == 540928, (len(b), b[-3:]))
    check('f(n) = 1 only for n = 1, 2, 4 (n < 2^45)', [n for n in a if all(carries2(n, p) <= 1 for p in _c78_primes_upto(200))][:4] == [1, 2, 4])

def check_80_11_squarefree_rows():
    r = squarefree_row_counts(1000)
    z = [n for n in range(2, 101) if r[n] == 0]
    check('rows n <= 100 with no squarefree C(n,k), 0<k<n: 9,16,18,27,32,36,48,49,50,56,64,72,80,81,96,98,99,100',
          z == [9, 16, 18, 27, 32, 36, 48, 49, 50, 56, 64, 72, 80, 81, 96, 98, 99, 100], z)
    s1 = sum(1 for n in range(2, 501) if r[n] == 0) / 499; s2 = sum(1 for n in range(501, 1001) if r[n] == 0) / 500
    check('share of rows with no squarefree entry: 0.186 (n <= 500), 0.188 (500 < n <= 1000)', abs(s1 - 0.186) < 2e-3 and abs(s2 - 0.188) < 2e-3, (s1, s2))
    c = Counter(r[n] for n in range(501, 1001))
    check('shares of rows with exactly 2, 4, 6 squarefree entries (500 < n <= 1000): 0.148, 0.134, 0.090', (c[2], c[4], c[6]) == (74, 67, 45), (c[2], c[4], c[6]))
    check('row 23 is the last row <= 1000 all of whose entries are squarefree', max(n for n in range(2, 1001) if r[n] == n - 1) == 23)
    s4 = first_S_at_least(4, 5000)
    check('S(n) >= 4 first at n = 4375 = 5^4*7 (S(n) = min_k max_p v_p C(n,k))', s4[:1] == [4375], s4[:3])
    n = 177152
    ok = all(any(carries(k, n - k, p) >= 5 for p in (2, 3, 5, 7, 11)) for k in range(1, n // 2 + 1))
    check('S(177152) >= 5 (177152 = 2^10*173)', ok and n == 2 ** 10 * 173)

def check_80_11_p_squared_blocks():
    r = p_squared_blocks(20000, 6)
    check('primes p <= 20000 with P(prod_{i<=k}(p^2+i)) = p: 579, 137, 40, 3, 1, 0 for k = 1..6',
          [len(r[k]) for k in range(1, 7)] == [579, 137, 40, 3, 1, 0], [len(r[k]) for k in range(1, 7)])
    check('k = 4: p = 8663, 15361, 16223; k = 5: p = 15361; least p for k = 1,2,3: 7, 41, 443',
          r[4] == [8663, 15361, 16223] and r[5] == [15361] and (r[1][0], r[2][0], r[3][0]) == (7, 41, 443))

def check_80_11_least_prime_factor():
    c = math.comb(62, 6)
    check('C(62,6) = 19*29*31*59*61: least prime factor 19 > 62/6 although 62 > 36', c == 19 * 29 * 31 * 59 * 61)

def check_80_11_F_of_n():
    bad, mins = F_minus_n(10 ** 6)
    check('F(n) <= n for exactly 100 values of n <= 10^6; the last are 5882, 8742, 267672, 267680', len(bad) == 100 and bad[-4:] == [5882, 8742, 267672, 267680], (len(bad), bad[-5:]))
    check('first exceptions: 6, 8, 12, 14, 18, 20, 24, 30, 32, 42', bad[:10] == [6, 8, 12, 14, 18, 20, 24, 30, 32, 42], bad[:10])
    def lp(m):
        d = 2
        while d * d <= m:
            if m % d == 0: return d
            d += 1
        return m
    ok = all(all(lp(n - j) == n - j or lp(n - j) <= j for j in range(1, 600)) for n in (267672, 267680))
    check('direct: for n = 267672, 267680 every n-j (j < 600) is prime or has a prime factor <= j', ok)
    check('min of F(n)-n over 2^19 <= n < 2^20 is 161 (n = 569929)', mins[20] == (161, 569929), mins[20])

def check_80_11_consecutive_prime_binomials():
    f = binomials_as_consecutive_prime_products()
    exp = [(4, 2, 2, 3), (6, 2, 3, 5), (7, 3, 5, 7), (10, 4, 2, 7), (14, 4, 7, 13), (15, 2, 3, 7), (15, 6, 5, 13), (21, 2, 2, 7), (715, 2, 3, 17)]
    check('C(n,k) <= 10^18, 2 <= k <= 6, equal to a product of consecutive primes: nine cases', f == exp, f)
    g = small_binomials_consecutive_primes(400)
    check('all 2 <= k <= n/2, n <= 400: the same list without (715,2)', g == exp[:-1], g)
    check('C(7,3) = 5*7, C(10,4) = 2*3*5*7, C(14,4) = 7*11*13, C(15,6) = 5*7*11*13, C(715,2) = 3*5*7*11*13*17',
          math.comb(7, 3) == 35 and math.comb(10, 4) == 210 and math.comb(14, 4) == 1001 and math.comb(15, 6) == 5005 and math.comb(715, 2) == 3 * 5 * 7 * 11 * 13 * 17)

def check_80_11_block_products():
    h = equal_block_products()
    dis = [(v, a, b) for v, a, b in h if a[1] < b[0] or b[1] < a[0]]
    exp = [(210, (14, 15), (5, 7)), (720, (8, 10), (1, 6)), (720, (8, 10), (2, 6)), (175560, (55, 57), (19, 22)), (17297280, (63, 66), (8, 14))]
    check('equal products of two disjoint blocks (lengths >= 2, not both 2), product <= 10^18: 14*15 = 5*6*7, 8*9*10 = 6!, 55*56*57 = 19*..*22, 63*..*66 = 8*..*14', dis == exp, dis)
    sr = same_radical_blocks(200000, 5)
    check('pairs of disjoint blocks of k consecutive integers <= 2*10^5 with the same prime factors: 603, 16, 5, 2 for k = 2,3,4,5',
          [len(sr[k]) for k in (2, 3, 4, 5)] == [603, 16, 5, 2], [len(sr[k]) for k in (2, 3, 4, 5)])
    check('k = 4: (12,25),(13,25),(14,48),(19,54),(152,340); k = 5: (12,24),(13,48)', sr[4] == [(12, 25), (13, 25), (14, 48), (19, 54), (152, 340)] and sr[5] == [(12, 24), (13, 48)], (sr[4], sr[5]))

def check_80_11_erdos_straus_blocks():
    ks = [erdos_straus_block_divisibility(n, 9000) for n in range(1, 9)]
    check('least k with prod(n+i) | prod(n+k+i): 5, 4, 207, 206, 2475, 984, 8171, 8170 for n = 1..8', ks == [5, 4, 207, 206, 2475, 984, 8171, 8170], ks)
    ps = _c78_primes_upto(2 * 3648841 + 5)
    def es_ok(n, k):
        for p in ps:
            if p > n + k: break
            if carries(n + k, k, p) < carries(n, k, p): return False
        return True
    check('n = 9, k = 45144 and n = 10, k = 45143 work (Kummer, all primes)', es_ok(9, 45144) and es_ok(10, 45143))
    check('n = 11, k = 3648830 and n = 12, k = 3648829 work; n = 13 fails with n+k = 3648841', es_ok(11, 3648830) and es_ok(12, 3648829) and not es_ok(13, 3648828))
    n, k = 10, 45143
    A = 1; B = 1
    for i in range(1, k + 1): A *= n + i; B *= n + k + i
    check('n = 10, k = 45143 by exact division of the two products', B % A == 0)
    # equivalence with C(2N,n) | C(2N,N), N = n+k
    ok = all((math.comb(2 * (n + k), n + k) % math.comb(2 * (n + k), n) == 0) == (math.prod(range(n + k + 1, n + 2 * k + 1)) % math.prod(range(n + 1, n + k + 1)) == 0)
             for n in range(1, 8) for k in range(1, 60))
    check('condition is equivalent to C(2N,n) | C(2N,N), N = n+k (n < 8, k < 60)', ok)

def check_80_11_factorial_factorizations():
    t = [t_of_n(n) for n in range(1, 13)]
    check('t(n) = 1,1,1,2,2,2,2,2,3,3,3,3 for n = 1..12', t == [1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3], t)
    check('n! = m(m+1) only for n = 2, 3 (n <= 600)', factorial_pronic(600) == [(2, 1), (3, 2)])

def check_80_11_t2_average():
    ts = t2_sum(10 ** 5)
    check('sum_{n<=x} t_2(n) = 2401, 185466, 15013431, 1282097485 for x = 10^2..10^5', ts == {100: 2401, 1000: 185466, 10000: 15013431, 100000: 1282097485}, ts)
    r = [ts[x] / x ** 2 for x in (100, 1000, 10000, 100000)]
    check('sum/x^2 = 0.240, 0.185, 0.150, 0.128; times sqrt(log x): 0.515, 0.488, 0.456, 0.435; times log x: 1.11, 1.28, 1.38, 1.48',
          [round(v, 3) for v in r] == [0.24, 0.185, 0.15, 0.128] and [round(v * math.log(x), 2) for v, x in zip(r, (100, 1000, 10000, 100000))] == [1.11, 1.28, 1.38, 1.48], r)
    check('t_2(p) = p-2 for primes p >= 5 (so the mean of t_2 is unbounded)', all(min(m for m in range(p) if (m + 1) * (m + 2) % p == 0) == p - 2 for p in (5, 7, 11, 13, 101)))

def check_80_11_lcm_blocks():
    h = lcm_block_collisions(12, 3000)
    check('lcm(x+1..x+n) = lcm(y+1..y+n) has no solution with disjoint blocks for n <= 12, x,y < 3000 (98 overlapping coincidences, e.g. lcm(3,4,5) = lcm(4,5,6))',
          len(h) == 98 and not [t for t in h if t[4] == 'disjoint'] and (3, 2, 3, 60, 'overlap') in h, len(h))

def check_80_11_central_divisors():
    first = first_falling_divides_central(4, 50000)
    check('least n >= k+2 with n(n-1)...(n-k) | C(2n,n): 2, 210, 2480, 8178, 45153 for k = 0..4', first == {0: 2, 1: 210, 2: 2480, 3: 8178, 4: 45153}, first)
    check('k = 5: n = 3648841 works (and fails for k = 6)', falling_divides_central(3648841, 5) and not falling_divides_central(3648841, 6))
    l0 = [n for n in range(1, 150) if math.comb(2 * n, n) % n == 0]
    check('n | C(2n,n): 1, 2, 6, 15, 20, 28, 42, 45, 66, 77, 88, 91, 104, 110, 126, 140', l0 == [1, 2, 6, 15, 20, 28, 42, 45, 66, 77, 88, 91, 104, 110, 126, 140], l0)

def check_80_11_central_products():
    ok = all(central_family(k)[0] for k in range(1, 200)) and all(central_family(k)[1] for k in range(2, 200))
    check('(2-1/A)(2-1/B) = (2-1/C)(2-1/D) for A=3k+1, B=6k+4, C=2k+1, D=(3k+1)(6k+4)(4k+1); eight distinct indices for k >= 2', ok)
    check('exact: C(14,7)C(32,16)C(8,4)C(2014,1007) = C(12,6)C(30,15)C(10,5)C(2016,1008) (k = 2), and k = 3', central_identity_exact(7, 16, 5, 1008) and central_identity_exact(*central_family(3)[2]))
    cb = lambda m: math.comb(2 * m, m)
    check('smallest instance: C(2,1)C(18,9)C(22,11)C(34,17) = C(4,2)C(8,4)C(14,7)C(20,10)C(32,16)', cb(1) * cb(9) * cb(11) * cb(17) == cb(2) * cb(4) * cb(7) * cb(10) * cb(16))
    check('no relation among the C(2m,m), m <= 16, with exponents in {-1,0,1}; two with m <= 17', central_product_relations(16) == [] and len(central_product_relations(17)) == 2)

def check_80_11_brocard_parity():
    check('n! + 1 a square only for n = 4, 5, 7 (n <= 600)', brocard(600) == [(4, 5), (5, 11), (7, 71)])
    first = even_exponent_firsts(18, 300000)
    exp = {1: 6, 2: 6, 3: 10, 4: 20, 5: 48, 6: 54, 7: 338, 8: 816, 9: 816, 10: 816, 11: 816, 12: 816, 13: 37514, 14: 37514, 15: 37514, 16: 37514, 17: 268836, 18: 268836}
    check('least n >= 2 with even exponents of the first k primes in n!, k = 1..18', first == exp, first)

def check_80_11_g2():
    g = g2_table(400)
    m1 = sum(g[n] / math.log(n) for n in range(100, 201)) / 101; m2 = sum(g[n] / math.log(n) for n in range(200, 401)) / 201
    check('mean of g_2(n)/log n: 0.903 for 100 <= n <= 200, 0.963 for 200 <= n <= 400 (a, b < n)', abs(m1 - 0.903) < 2e-3 and abs(m2 - 0.963) < 2e-3, (m1, m2))

def check_80_11_gcd_conjecture():
    exp = {3: [(1, 2, 3), (2, 3, 6)], 4: [(1, 2, 3, 4), (2, 3, 4, 6), (3, 4, 6, 12)], 5: [(1, 2, 3, 4, 5), (12, 15, 20, 30, 60)], 6: [(1, 2, 3, 4, 5, 6), (10, 12, 15, 20, 30, 60)]}
    ok = True; out = {}
    for n in (3, 4, 5, 6):
        less, eq = gcd_conjecture_exhaustive(n, 60)
        out[n] = (less, eq)
        ok = ok and less == 0 and eq == exp[n]
    check('Graham gcd conjecture for n = 3..6, all subsets of [1,60]: never below n; equality (gcd 1) only for {1..n}, {L/1..L/n} and {2,3,4,6}', ok, out)
    check('{1..n} has exactly n distinct ratios a/gcd(a,b) (n <= 20)', ratio_set_sizes(20) == list(range(1, 21)))

def check_80_11_factorial_sums():
    r = factorial_sum_tree_mod(2, 2, 3000, budget=100000)
    check('Lin: the largest power of 2 dividing a sum of distinct factorials with least term 2! is 2^254 (tree exhausted: 3247 nodes)',
          r['exhausted'] and r['best'] == 254 and r['nodes'] == 3247 and exact_valuation(r['best_set'], 2) == 254, (r['best'], r['nodes']))
    vals = []
    for a1 in list(range(3, 14)) + [16]:
        t = factorial_sum_tree_mod(2, a1, 3000, budget=100000)
        vals.append(t['best'] if t['exhausted'] else None)
    check('max power of 2 for least term a_1 = 3..13 and 16: 1, 6, 3, 133, 4, 13, 7, 14, 8, 13, 10; 548', vals == [1, 6, 3, 133, 4, 13, 7, 14, 8, 13, 10, 548], vals)
    r3 = factorial_sum_tree_mod(3, 1, 400, budget=300000)
    d = r3['deep']
    v = exact_valuation(d[1], 3) if d else None
    check('p = 3, least term 1: a branch survives 400 blocks; its 782 factorials (largest 1202!) have sum divisible by exactly 3^598',
          d is not None and len(d[1]) == 782 and max(d[1]) == 1202 and v == 598, (d and (d[0], len(d[1])), v))
    dead = {a1: factorial_sum_tree_mod(3, a1, 400, budget=300000) for a1 in (2, 3, 5, 6, 8, 11)}
    check('p = 3: finite trees for least term 2, 3, 5, 6, 8, 11 (maxima 0, 3, 1, 3, 2, 4)', all(dead[a]['exhausted'] for a in dead) and [dead[a]['best'] for a in (2, 3, 5, 6, 8, 11)] == [0, 3, 1, 3, 2, 4])
    fact = math.factorial
    check('2!+3!+5! = 2^7; 1!+2!+3! = 3^2, 1!+2!+4! = 3^3, 1!+2!+3!+6! = 3^6', fact(2) + fact(3) + fact(5) == 2 ** 7 and 1 + 2 + 6 == 9 and 1 + 2 + 24 == 27 and 1 + 2 + 6 + 720 == 3 ** 6)
    def pure_power(v, p):
        while v % p == 0: v //= p
        return v == 1
    two = []; three = []
    for mask in range(1, 1 << 14):
        S = [j + 1 for j in range(14) if mask >> j & 1]
        v = sum(fact(a) for a in S)
        if pure_power(v, 2): two.append(S)
        if pure_power(v, 3): three.append(S)
    check('sums of distinct factorials a! (1 <= a <= 14) that are powers of 2: 1!, 2!, 2!+3! = 2^3, 2!+3!+4! = 2^5, 2!+3!+5! = 2^7; powers of 3: the five of Lin',
          two == [[1], [2], [2, 3], [2, 3, 4], [2, 3, 5]] and three == [[1], [1, 2], [1, 2, 3], [1, 2, 4], [1, 2, 3, 6]], (two, three))
    sq = consecutive_factorial_sums_squares(150, 150)
    check('sums of consecutive factorials that are squares (n, r <= 150): 0!, 1!, 0!+1!+2! = 2^2, 1!+2!+3! = 3^2, 4!+5! = 12^2', sq == [(0, 0, 1), (0, 2, 2), (1, 0, 1), (1, 2, 3), (4, 1, 12)], sq)

def check_80_11_wilson_type():
    w = wilson_type()
    check('(p-1)! + a^(p-1) = p^k, p <= 31, k <= 300: p = 2 (a = 2^k - 1, all k), and (p,a,k) = (3,1,1), (3,5,3), (5,1,2)',
          [t for t in w if t[0] > 2] == [(3, 1, 1), (3, 5, 3), (5, 1, 2)] and [t for t in w if t[0] == 2] == [(2, 2 ** k - 1, k) for k in range(1, 8)], w)
    check('(p-1)! + a^(p-1) a perfect power, 3 <= p <= 13, 2 <= a <= 2000: 2 + 5^2 = 3^3 and 6! + 2^6 = 28^2 only', wilson_type_powers() == [(3, 5, 3, 3), (7, 2, 28, 2)])

def check_80_11_ternary():
    check('2^n has only the ternary digits 0, 1 for n = 0, 2, 8 only (n <= 10^6)', ternary_powers_of_two(10 ** 6, (0, 1)) == [0, 2, 8])
    check('2^n has no ternary digit 0 for n = 0, 1, 2, 3, 4, 15 only (n <= 10^6)', ternary_powers_of_two(10 ** 6, (1, 2)) == [0, 1, 2, 3, 4, 15])
    check('3 does not divide C(2^(n+1), 2^n) exactly for n = 0, 2, 8 (n <= 12)', [n for n in range(0, 13) if math.comb(2 ** (n + 1), 2 ** n) % 3] == [0, 2, 8])

def check_80_11_newman():
    mx, arg, c = newman_w(10 ** 10)
    check('max number of representations n = 2^a + 3^b + 2^c 3^d for n <= 10^10 is 12, attained only at n = 37', mx == 12 and [n for n, v in c.items() if v == 12] == [37], (mx, arg))
    check('w(83) = w(161) = 11', c[83] == 11 and c[161] == 11)

def count_square_sequences(N, b, amin=1):
    """number of sequences amin <= a_1 < ... < a_t <= N (t >= 2), all gaps < b, whose product is a square"""
    ps = _c78_primes_upto(N); idx = {p: i for i, p in enumerate(ps)}
    def vec(m):
        v = 0
        for p in ps:
            while m % p == 0:
                m //= p; v ^= 1 << idx[p]
        return v
    dp = {}; total = 0
    for m in range(amin, N + 1):
        vm = vec(m)
        d = {vm: 1}
        for g in range(1, b):
            if m - g in dp:
                for par, c in dp[m - g].items():
                    d[par ^ vm] = d.get(par ^ vm, 0) + c
        dp[m] = d
        if m - b in dp: del dp[m - b]
        total += d.get(0, 0) - (1 if vm == 0 else 0)
    return total

def check_80_11_near_consecutive_squares():
    c = [count_square_sequences(N, 3) for N in (10, 20, 30)]
    check('sequences in [1,N] with gaps 1 or 2 (b = 3) and square product: 14, 118, 2585 for N = 10, 20, 30', c == [14, 118, 2585], c)
    check('with all gaps 1 (consecutive integers, t >= 2): none up to 30 (Erdos-Selfridge)', count_square_sequences(30, 2) == 0)
    sq = lambda L: math.isqrt(math.prod(L)) ** 2 == math.prod(L)
    # construction: N with v_2(N!) even; delete from 1..N the odd primes with odd exponent in N!
    ps = _c78_primes_upto(400); good = 0; ok = True
    for N in range(6, 401):
        e = {p: sum(N // p ** j for j in range(1, 10)) for p in ps if p <= N}
        if e[2] % 2: continue
        D = {p for p in e if p > 2 and e[p] % 2}
        seq = [m for m in range(1, N + 1) if m not in D]
        ok = ok and sq(seq) and all(seq[i + 1] - seq[i] <= 2 for i in range(len(seq) - 1)); good += 1
    check('for every N <= 400 with v_2(N!) even (%d values): 1..N minus the odd primes of odd exponent in N! has gaps <= 2 and square product' % good, ok and good > 150, good)
    check('1*2*3*4*6 = 12^2, 1*3*4*6*8 = 24^2, 22*24*25*27*28*30*32*33*35 is a square', sq([1, 2, 3, 4, 6]) and sq([1, 3, 4, 6, 8]) and sq([22, 24, 25, 27, 28, 30, 32, 33, 35]))


def check_80_11_squarefree_binomial_density():
    N = 8000
    ps = _c78_primes_upto(int(N ** .5) + 1)
    def dens(k):
        cnt = 0
        for n in range(2 * k, N + 1):
            ok = True
            for p in ps:
                if p * p > n: break
                if carries(k, n - k, p) >= 2: ok = False; break
            cnt += ok
        return cnt / (N + 1 - 2 * k)
    d = {k: dens(k) for k in (2, 3, 4, 8, 16, 24, 32, 48, 64)}
    exp = {2: 0.4844, 3: 0.251, 4: 0.3614, 8: 0.1066, 16: 0.1168, 24: 0.0078, 32: 0.0588, 48: 0.0015, 64: 0.0151}
    check('proportion of n <= 8000 with C(n,k) squarefree: 0.484, 0.251, 0.361, 0.107, 0.117, 0.008, 0.059, 0.0015, 0.015 for k = 2,3,4,8,16,24,32,48,64',
          all(abs(d[k] - exp[k]) < 6e-4 for k in exp), d)
    ok = True
    for a in (4, 10, 16):
        n = 2 ** a
        ok = ok and all((carries(k, n - k, 2) >= 2) or (k == n // 2 and carries(k, k, 3) >= 2) for k in range(1, n // 2 + 1))
    check('rows n = 2^a, a = 4, 10, 16 (a = 4 mod 6): 4 | C(n,k) for k != n/2 and 9 | C(n,n/2)', ok)
    def rad(x):
        r = 1; p = 2
        while p * p <= x:
            if x % p == 0:
                r *= p
                while x % p == 0: x //= p
            p += 1
        return r * (x if x > 1 else 1)
    check('n = 2^a - 2: n(n+1) and n(n+2)*(n+1)^2 have the same prime factors (a = 2..15)',
          all(rad((2 ** a - 2) * (2 ** a - 1)) == rad((2 ** a - 2) * 2 ** a * (2 ** a - 1) ** 2) for a in range(2, 16)))


# ==============================================================================================
# 1980_11 chapter 9 (miscellaneous problems) and Added in proof -- fragment written by a forked reader
# ==============================================================================================
import sys, os, math, time, heapq, itertools, bisect, random
from collections import Counter
from fractions import Fraction as Fr

FULL = SLOW or os.environ.get('FULL') == '1'
_c9_FAILS = []
EXPECT = {          # figures for the reduced ranges (obtained from a first run of the same code)
    'barriers_2e6': (9798, 828),
    'spiro_2e4': (12, 24),
    'third': list(range(3, 40, 3)),
    'spp_over': list(range(35, 61)),
    'g_log_2e5': [0.2174, 0.0952, 0.0238, 0.0006],
    'fmax_5000': ((32, 44293), 189),
}
sys.setrecursionlimit(100000)




# ----------------------------------------------------------------- arithmetic helpers
def sieve_spf(N):
    spf = list(range(N + 1))
    for i in range(2, int(N ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


_ARITH = {}


def arith(N):
    """(spf, phi, sigma, d, omega, largest prime factor) for 0..N; cached."""
    if N in _ARITH:
        return _ARITH[N]
    spf = sieve_spf(N)
    phi = [0] * (N + 1); sig = [0] * (N + 1); d = [0] * (N + 1); om = [0] * (N + 1); big = [0] * (N + 1)
    phi[1] = sig[1] = d[1] = 1; big[1] = 1
    for n in range(2, N + 1):
        p = spf[n]; m = n // p; e = 1; pe = p
        while m % p == 0:
            m //= p; e += 1; pe *= p
        phi[n] = phi[m] * (pe - pe // p)
        sig[n] = sig[m] * ((pe * p - 1) // (p - 1))
        d[n] = d[m] * (e + 1)
        om[n] = om[m] + 1
        big[n] = max(p, big[m]) if m > 1 else p
    _ARITH[N] = (spf, phi, sig, d, om, big)
    return _ARITH[N]


SIEVE = 6 * 10 ** 6 if FULL else 2 * 10 ** 6      # size of the shared sieve


def _c9_primes_upto(N):
    b = bytearray([1]) * (N + 1); b[0:2] = b'\x00\x00'
    for i in range(2, int(N ** 0.5) + 1):
        if b[i]:
            b[i * i::i] = bytearray(len(b[i * i::i]))
    return [i for i in range(N + 1) if b[i]]


def _c9_is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1; s = 0
    while d % 2 == 0:
        d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


_RNG = random.Random(1980)


def _rho(n):
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    while True:
        c = _RNG.randrange(1, n); x = y = _RNG.randrange(2, n); g = 1
        while g == 1:
            x = (x * x + c) % n; y = (y * y + c) % n; y = (y * y + c) % n
            g = math.gcd(abs(x - y), n)
        if g != n:
            return g


def factor(n):
    f = {}

    def rec(n):
        if n == 1:
            return
        if _c9_is_prime(n):
            f[n] = f.get(n, 0) + 1
            return
        g = _rho(n); rec(g); rec(n // g)
    for p in (2, 3, 5, 7, 11, 13):
        while n % p == 0:
            f[p] = f.get(p, 0) + 1; n //= p
    rec(n)
    return f


def phi_any(n):
    if n <= SIEVE:
        return arith(SIEVE)[1][n]
    r = n
    for p in factor(n):
        r = r // p * (p - 1)
    return r


def sigma_any(n):
    if n <= SIEVE:
        return arith(SIEVE)[2][n]
    s = 1
    for p, e in factor(n).items():
        s *= (p ** (e + 1) - 1) // (p - 1)
    return s


def prime_any(n):
    if n <= SIEVE:
        return n > 1 and arith(SIEVE)[0][n] == n
    return _c9_is_prime(n)


def divisors_from_spf(n, spf):
    ds = [1]
    while n > 1:
        p = spf[n]; e = 0
        while n % p == 0:
            n //= p; e += 1
        ds = [dd * p ** i for dd in ds for i in range(e + 1)]
    ds.sort()
    return ds


# ============================================================ pp.80-84
def check_80_11_phi_plus_one():
    """p.81: n -> phi(n)+1 until a prime is reached (Finucane)."""
    N = 10 ** 6
    spf, phi = arith(SIEVE)[0], arith(SIEVE)[1]
    steps = [0] * (N + 1); term = [0] * (N + 1)
    for n in range(2, N + 1):
        if spf[n] == n:
            term[n] = n
        else:
            m = phi[n] + 1; steps[n] = steps[m] + 1; term[n] = term[m]
    mx = max(steps)
    check('phi_plus_one: at most 28 steps for n<=1e6, first at 838307', mx == 28 and steps.index(28) == 838307)
    check('phi_plus_one: maxima for n<=10^k, k=1..6', [max(steps[2:10 ** k + 1]) for k in range(1, 7)] == [1, 4, 7, 11, 18, 28])
    basin = {}
    for n in range(2, N + 1):
        if term[n] <= 61:
            basin.setdefault(term[n], []).append(n)
    check('phi_plus_one: basins of 3 and 5', basin[3] == [3, 4, 6] and basin[5] == [5, 8, 10, 12])
    check('phi_plus_one: basins of 7, 11, 13, 17, 61 (size, largest)',
          [(len(basin[p]), basin[p][-1]) for p in (7, 13, 61)] == [(9, 30), (31, 138), (57, 4314)]
          and len(basin[11]) == 2 and len(basin[17]) == 6,
          [(p, len(basin[p]), basin[p][-1]) for p in (7, 11, 13, 17, 61)])
    top = Counter(term[2:]).most_common(3)
    check('phi_plus_one: most popular end points 36721 (6843 values), 119233, 63361',
          top[0] == (36721, 6843) and [t[0] for t in top] == [36721, 119233, 63361], top)


def check_80_11_sigma_minus_one():
    """p.81: n -> sigma(n)-1 until a prime is reached (Weintraub: fewer than 50 steps)."""
    M = 10 ** 6 if FULL else 10 ** 5
    best = (0, 0); big_it = 0
    for n in range(2, M + 1):
        x = n; k = 0
        while not prime_any(x):
            x = sigma_any(x) - 1; k += 1
            if x > big_it:
                big_it = x
            if k > 300:
                break
        if k > best[0]:
            best = (k, n)
    if FULL:
        check('sigma_minus_one (FULL): n<=1e6 longest chain 45 steps at 701823, largest number met 90614567',
              best == (45, 701823) and big_it == 90614567, (best, big_it))
    else:
        check('sigma_minus_one: n<=1e5 longest chain 25 steps at 83161, largest number met 4314383',
              best == (25, 83161) and big_it == 4314383, (best, big_it))


def _orbit(n, K):
    o = [n]
    for _ in range(K):
        o.append(o[-1] + phi_any(o[-1]))
    return o


def check_80_11_n_plus_phi():
    """p.81: g(n)=n+phi(n); orbits with g_{k+r}=c*g_k."""
    N = 10 ** 6
    phi = arith(SIEVE)[1]
    sol = [n for n in range(1, N + 1) if (lambda a: a + phi[a] == 2 * n)(n + phi[n])]
    fam = set()
    for base, a0 in ((1, 2), (3, 1), (10, 0), (14, 0), (70, 0), (94, 0)):
        a = a0
        while base * 2 ** a <= N:
            fam.add(base * 2 ** a); a += 1
    check('n_plus_phi: g(g(n))=2n has 98 solutions n<=1e6, namely 2^a, 3*2^a, 10*2^a, 14*2^a, 70*2^a, 94*2^a',
          len(sol) == 98 and set(sol) == fam, len(sol))
    check('n_plus_phi: 4->6->8, 10->14->20, 70->94->140->188', _orbit(4, 2) == [4, 6, 8] and _orbit(10, 2) == [10, 14, 20] and _orbit(70, 3) == [70, 94, 140, 188])
    o = _orbit(3114, 62)
    ks = [k for k in range(0, 37) if o[k + 25] == 729 * o[k]]
    check('n_plus_phi: g_{k+25}(3114)=729 g_k(3114) exactly from k=5 on', ks == list(range(5, 37)), ks[:3])
    check('n_plus_phi: 738->978->1302->1662->2214=3*738', _orbit(738, 4) == [738, 978, 1302, 1662, 2214] and 2214 == 3 * 738)
    o = _orbit(530, 44)
    k3 = [k for k in range(0, 40) if o[k + 4] == 3 * o[k]]
    check('n_plus_phi: the orbit of 530 runs into the orbit of 738 (g_{k+4}=3g_k from some point on)',
          k3 and k3 == list(range(k3[0], 40)) and any(o[k3[0]] == 3 ** j * x for j in range(12) for x in (738, 978, 1302, 1662)), (k3[:1], o[k3[0]] if k3 else None))
    s9 = [x for x in range(2, 28003) if _orbit(x, 9)[9] == 9 * x]
    check('n_plus_phi: the least x with g_9(x)=9x is 28002', s9 == [28002], s9[:3])
    o = _orbit(1994, 50)
    k9 = [k for k in range(0, 41) if o[k + 9] == 9 * o[k]]
    o2 = _orbit(28002, 9)
    check('n_plus_phi: the orbit of 1994 multiplies by 9 every 9 steps from its 30th term on', k9 == list(range(30, 41)), (k9[:2], o[30]))
    check('n_plus_phi: g_30(1994)=8892342, which is not on the orbit of 28002 (a second orbit with ratio 9)',
          o[30] == 8892342 and o[39] == 9 * o[30] and not any(o[30 + i] == 9 ** j * x for i in range(9) for j in range(12) for x in o2[:9]))
    if FULL:
        found = {}
        for n in range(1, 2001):
            o = _orbit(n, 56)
            for r in range(1, 13):
                if o[30 + r] % o[30] == 0 and all(o[j + r] * o[30] == o[j] * o[30 + r] for j in (31, 32, 36, 40)):
                    found.setdefault((r, o[30 + r] // o[30]), []).append(n)
                    break
        cnt = {k: len(v) for k, v in found.items()}
        check('n_plus_phi (FULL): n<=2000: 535 doubling, 24 tripling (least 530), one (1994) with (9,9), 1440 without a return',
              cnt == {(2, 2): 535, (4, 3): 24, (9, 9): 1} and found[(4, 3)][0] == 530 and found[(9, 9)] == [1994], cnt)
        p43 = [x for x in range(2, 20001) if _orbit(x, 4)[4] == 3 * x]
        check('n_plus_phi (FULL): further orbits with g_4(x)=3x through 11202 and 13890', 11202 in p43 and 13890 in p43, p43[:12])


def check_80_11_barriers():
    """pp.81-82: barriers for n+omega(n), n+Omega(n), n+d(n); merging; Spiro's alternating map."""
    M = SIEVE
    spf, phi, sig, d, om, big = arith(SIEVE)

    def barriers(f, slack):
        out = []; mx = 0
        for n in range(1, M + 1):
            if mx <= n + slack:
                out.append(n)
            v = n + f[n]
            if v > mx:
                mx = v
        return out
    bo = barriers(om, 0)
    Om = [0] * (M + 1)
    for n in range(2, M + 1):
        Om[n] = Om[n // spf[n]] + 1
    bO = barriers(Om, 0)
    check('barriers: omega-barriers begin 1,2,3,4,5,6,8,9,10,12,14,17,18,20,24', bo[:15] == [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 17, 18, 20, 24])
    check('barriers: Omega-barriers begin 1,2,3,4,6,8,12,24,48,60,108,168', bO[:12] == [1, 2, 3, 4, 6, 8, 12, 24, 48, 60, 108, 168], bO[:14])
    if FULL:
        check('barriers (FULL): 22266 omega-barriers and 1838 Omega-barriers below 6e6', (len(bo), len(bO)) == (22266, 1838), (len(bo), len(bO)))
    else:
        check('barriers: number of omega- and Omega-barriers below 2e6', (len(bo), len(bO)) == EXPECT.get('barriers_2e6'), (len(bo), len(bO)))
    check('barriers: for d(n) with margin 2 the barriers below the sieve bound are exactly 1,2,3,4,5,6,8,10,12,24',
          barriers(d, 2) == [1, 2, 3, 4, 5, 6, 8, 10, 12, 24])
    check('barriers: with margin 0 or 1 only 1,2 resp. 1,2,3,4,6 qualify (so a margin of 2 is needed to reach 24)', barriers(d, 0) == [1, 2] and barriers(d, 1) == [1, 2, 3, 4, 6])

    def merge(f, S, start):
        onpath = bytearray(M + 1); x = start
        while x <= M:
            onpath[x] = 1; x += f[x]
        worst = 0; fail = 0
        for n in range(start, S + 1):
            x = n
            while x <= M and not onpath[x]:
                x += f[x]
            if x > M:
                fail += 1
            elif x > worst:
                worst = x
        return worst, fail
    check('barriers: trajectories of n+d(n), n<=20000, all join that of 1, the last at 27270', merge(d, 20000, 1) == (27270, 0), merge(d, 20000, 1))
    check('barriers: likewise for n+omega(n) and n+Omega(n) (from 2)', merge(om, 20000, 2)[1] == 0 and merge(Om, 20000, 2)[1] == 0)
    S = 10 ** 5 if FULL else 2 * 10 ** 4
    res = Counter(); maxper = 0; maxpre = 0; zeros = []
    for n in range(1, S + 1):
        x = n - d[n]; k = 1; seen = {}
        while True:
            if x <= 0:
                res['zero'] += 1; zeros.append(n); break
            key = (x, k & 1)
            if key in seen:
                res['cycle'] += 1
                maxper = max(maxper, k - seen[key]); maxpre = max(maxpre, seen[key])
                break
            seen[key] = k
            k += 1
            x = x + d[x] if k % 2 == 0 else x - d[x]
    check('barriers: Spiro map n-d, +d, -d, ...: every n<=%d cycles except 1,2,3,4,6 (which reach 0)' % S, zeros == [1, 2, 3, 4, 6] and res['cycle'] == S - 5, (zeros[:8], dict(res)))
    if FULL:
        check('barriers (FULL): Spiro map, n<=1e5: longest period 16, longest pre-period 25', (maxper, maxpre) == (16, 25), (maxper, maxpre))
    else:
        check('barriers: Spiro map, n<=2e4: longest period and pre-period', (maxper, maxpre) == EXPECT.get('spiro_2e4'), (maxper, maxpre))


def check_80_11_totient_counts():
    """p.82: q(x) = number of totients <= x, q'(x) = number of distinct phi(m), m<=x."""
    X = 10 ** 6 if FULL else 10 ** 5
    phi = arith(SIEVE)[1]
    assert 6 * X <= SIEVE or FULL
    tot = bytearray(X + 1)
    for m in range(1, min(6 * X, SIEVE) + 1):
        if phi[m] <= X:
            tot[phi[m]] = 1
    pref = list(itertools.accumulate(tot))
    seen = bytearray(X + 1); qp = [0] * (X + 1); c = 0
    for m in range(1, X + 1):
        if not seen[phi[m]]:
            seen[phi[m]] = 1; c += 1
        qp[m] = c
    check('totient_counts: q(10^k)=291,2374,20254 and q\'(10^k)=264,2160,18412 for k=3,4,5',
          [pref[10 ** k] for k in (3, 4, 5)] == [291, 2374, 20254] and [qp[10 ** k] for k in (3, 4, 5)] == [264, 2160, 18412])
    check('totient_counts: q/q\' = 1.1023, 1.0991, 1.1000', [round(pref[10 ** k] / qp[10 ** k], 4) for k in (3, 4, 5)] == [1.1023, 1.0991, 1.1])
    check('totient_counts: q(x)/q(x/2) = 1.842, 1.881, 1.918', [round(pref[10 ** k] / pref[10 ** k // 2], 3) for k in (3, 4, 5)] == [1.842, 1.881, 1.918],
          [round(pref[10 ** k] / pref[10 ** k // 2], 3) for k in (3, 4, 5)])
    if FULL:
        check('totient_counts (FULL): q(1e6)=180184, q\'(1e6)=163861, ratio 1.0996 (1.1001 at 5e5), q(x)/q(x/2)=1.936',
              pref[10 ** 6] == 180184 and qp[10 ** 6] == 163861 and round(pref[10 ** 6] / qp[10 ** 6], 4) == 1.0996
              and round(pref[5 * 10 ** 5] / qp[5 * 10 ** 5], 4) == 1.1001 and round(pref[10 ** 6] / pref[5 * 10 ** 5], 3) == 1.936)


def check_80_11_sigma_phi_common():
    """pp.82-83: common values of sigma and phi; integers not of the form sigma(n)-n."""
    X = 10 ** 6 if FULL else 10 ** 5
    spf, phi, sig = arith(SIEVE)[:3]
    tot = bytearray(X + 1); sv = bytearray(X + 1)
    for m in range(1, min(6 * X, SIEVE) + 1):
        if phi[m] <= X:
            tot[phi[m]] = 1
    for m in range(1, X + 1):
        if sig[m] <= X:
            sv[sig[m]] = 1
    both = [sum(1 for t in range(1, 10 ** k + 1) if sv[t] and tot[t]) for k in (3, 4, 5)]
    check('sigma_phi_common: common values of sigma and phi below 10^3, 10^4, 10^5: 178, 1368, 11116', both == [178, 1368, 11116], both)
    if FULL:
        b6 = sum(1 for t in range(1, X + 1) if sv[t] and tot[t])
        check('sigma_phi_common (FULL): below 1e6: 180184 totients, 189511 sigma-values, 95145 common', (sum(tot), sum(sv), b6) == (180184, 189511, 95145), (sum(tot), sum(sv), b6))
    B = 1000
    al = bytearray(B + 1)
    for m in range(2, B * B + 1):
        v = sig[m] - m
        if v <= B:
            al[v] = 1
    unt = [n for n in range(2, B + 1) if not al[n]]
    check('sigma_phi_common: 89 integers <=1000 are not of the form sigma(n)-n: 2,5,52,88,96,120,...', len(unt) == 89 and unt[:6] == [2, 5, 52, 88, 96, 120], (len(unt), unt[:8]))


def check_80_11_noncototients():
    """p.83: integers not of the form n-phi(n)."""
    phi = arith(SIEVE)[1]
    B = 1000
    cot = bytearray(B + 1)
    for m in range(2, B * B + 1):
        v = m - phi[m]
        if v <= B:
            cot[v] = 1
    non = [n for n in range(1, B + 1) if not cot[n]]
    check('noncototients: 98 integers <=1000 are not of the form n-phi(n), all even: 10,26,34,50,52,58,86,100,116,122,...',
          len(non) == 98 and all(n % 2 == 0 for n in non) and non[:10] == [10, 26, 34, 50, 52, 58, 86, 100, 116, 122], (len(non), non[:10]))
    check('noncototients: pq-phi(pq)=p+q-1 (so an odd target 2k+1 needs 2k+2=p+q)', all(p * q - phi[p * q] == p + q - 1 for p in (3, 5, 7, 11) for q in (13, 17, 19)))


def check_80_11_factorial_divisors():
    """p.83: limit points of d((n+1)!)/d(n!)."""
    LIMN = 3000
    spf = arith(SIEVE)[0]
    ex = Counter(); ratios = []; ok_formula = True
    for n in range(1, LIMN + 1):
        m = n + 1; r = Fr(1)
        while m > 1:
            p = spf[m]; e = 0
            while m % p == 0:
                m //= p; e += 1
            r *= Fr(ex[p] + e + 1, ex[p] + 1); ex[p] += e
        ratios.append((n, r))
    # direct verification of the product formula for small n
    def dfact(n):
        t = 1
        for p in _c9_primes_upto(n):
            v = 0; q = p
            while q <= n:
                v += n // q; q *= p
            t *= v + 1
        return t
    check('factorial_divisors: product formula agrees with d((n+1)!)/d(n!) for n<=60', all(Fr(dfact(n + 1), dfact(n)) == ratios[n - 1][1] for n in range(1, 61)))
    check('factorial_divisors: the ratio is exactly 2 when n+1 is prime, and otherwise only for n=3 (n<=3000)',
          [n for n, r in ratios if (r == 2) != (spf[n + 1] == n + 1)] == [3])
    near = lambda x: sum(1 for n, r in ratios if n > 1000 and abs(float(r) - x) < 0.01)
    check('factorial_divisors: 1000<n<=3000: 263, 144, 101, 79 values within 0.01 of 2, 3/2, 4/3, 5/4',
          [near(1 + 1 / k) for k in (1, 2, 3, 4)] == [263, 144, 101, 79], [near(1 + 1 / k) for k in (1, 2, 3, 4)])
    check('factorial_divisors: none near 1.42, 1.45, 1.6, 1.7, 1.8', [near(x) for x in (1.42, 1.45, 1.6, 1.7, 1.8)] == [0] * 5)
    # limit points 1+1/k: n+1=k*q, q prime > sqrt(n)
    dev = max(abs(float(r) - (1 + 1 / ((n + 1) // big))) for (n, r), big in ((x, arith(SIEVE)[5][x[0] + 1]) for x in ratios[2000:]) if big * big > n + 1)
    check('factorial_divisors: for n+1=kq, q>sqrt(n+1) prime, the ratio is within 0.07 of 1+1/k (2000<n<=3000)', dev < 0.07, round(dev, 4))


def check_80_11_hofstadter():
    """pp.83-84: three self-generating sequences of Hofstadter."""
    NQ = 2 * 10 ** 6 if FULL else 3 * 10 ** 5
    f = [0, 1, 1] + [0] * (NQ - 2)
    ok = True
    for n in range(3, NQ + 1):
        a = n - f[n - 1]; b = n - f[n - 2]
        if a < 1 or b < 1:
            ok = False; break
        f[n] = f[a] + f[b]
    check('hofstadter: Q-sequence f(n)=f(n-f(n-1))+f(n-f(n-2)) is defined up to n=%d' % NQ, ok)
    hit = bytearray(NQ + 2)
    for n in range(1, NQ + 1):
        if f[n] <= NQ:
            hit[f[n]] = 1
    miss = [v for v in range(1, 10 ** 4 + 1) if not hit[v]]
    check('hofstadter: values never taken begin 7,13,15,18,27,29,34,36,49,51,59,67,70,74,81,89,95,97,98,99; 169 below 1e3, 1397 below 1e4',
          miss[:20] == [7, 13, 15, 18, 27, 29, 34, 36, 49, 51, 59, 67, 70, 74, 81, 89, 95, 97, 98, 99]
          and sum(1 for v in miss if v <= 1000) == 169 and len(miss) == 1397, (sum(1 for v in miss if v <= 1000), len(miss)))
    if FULL:
        m5 = sum(1 for v in range(1, 10 ** 5 + 1) if not hit[v])
        dev = max(abs(f[n] - n / 2) for n in range(1, NQ + 1))
        check('hofstadter (FULL): 13805 values below 1e5 missed; max |f(n)-n/2| = 107361.5 (<=107362) for n<=2e6', m5 == 13805 and dev == 107361.5, (m5, dev))
    # (ii) A: 1,2 and then every integer that is a sum of two or more consecutive earlier terms
    K = 4000 if FULL else 1000
    a = [1, 2]; S = {3}
    while len(a) < K:
        x = a[-1] + 1
        while x not in S:
            x += 1
        a.append(x); s = x
        for j in range(len(a) - 2, -1, -1):
            s += a[j]; S.add(s)
    check('hofstadter: A = 1,2,3,5,6,8,10,11,14,16,17,18,19,21,22,24,25,29,30', a[:19] == [1, 2, 3, 5, 6, 8, 10, 11, 14, 16, 17, 18, 19, 21, 22, 24, 25, 29, 30])
    sa = set(a)
    check('hofstadter: integers missing from A begin 4,7,9,12,13,15,20,23', [x for x in range(1, 40) if x not in sa][:8] == [4, 7, 9, 12, 13, 15, 20, 23])
    check('hofstadter: a_n/n = 1.46, 1.149 at n=100, 1000', (round(a[99] / 100, 2), round(a[999] / 1000, 3)) == (1.46, 1.149))
    if FULL:
        check('hofstadter (FULL): a_n/n = 1.0945, 1.0597 at n=2000, 4000; a_4000=4239 (239 integers missed)',
              (round(a[1999] / 2000, 4), round(a[3999] / 4000, 4), a[3999]) == (1.0945, 1.0597, 4239), (a[1999], a[3999]))
    # (iii) B: closure of {2,3} under (x,y) -> xy-1, x != y
    N = 10 ** 7 if FULL else 10 ** 5
    inB = bytearray(N + 1); inB[2] = inB[3] = 1; el = []
    for b in range(2, N + 1):
        if not inB[b]:
            continue
        for c in el:
            v = b * c - 1
            if v > N:
                break
            inB[v] = 1
        el.append(b)
    check('hofstadter: with b_1=1, b_2=2 the rule gives nothing new (1*2-1=1); the closure of {2,3} begins 2,3,5,9,14,17,26,27', el[:8] == [2, 3, 5, 9, 14, 17, 26, 27], el[:10])
    dens = [round(sum(inB[:10 ** k + 1]) / 10 ** k, 3) for k in range(2, 6)]
    check('hofstadter: proportion of B in [1,10^k], k=2..5: 0.23, 0.25, 0.321, 0.398', dens == [0.23, 0.25, 0.321, 0.398], dens)
    if FULL:
        d67 = [round(sum(inB[:10 ** k + 1]) / 10 ** k, 3) for k in (6, 7)]
        top = round(sum(inB[5 * 10 ** 6 + 1:]) / (5 * 10 ** 6), 3)
        check('hofstadter (FULL): proportion 0.458, 0.495 for k=6,7 and 0.505 in (5e6,1e7]', d67 == [0.458, 0.495] and top == 0.505, (d67, top))


# ============================================================ pp.85-87
def check_80_11_prime_sums_mod_d():
    """p.85: for every n and d some block p_{n+1}+...+p_{n+k} is divisible by d."""
    P = _c9_primes_upto(400000)
    worst = (0, 0, 0); fail = []
    for dd in range(2, 201):
        for n in range(0, 201):
            s = 0; k = 0
            while True:
                s += P[n + k]; k += 1
                if s % dd == 0:
                    break
                if k > 20000:
                    fail.append((n, dd)); break
            if k > worst[0]:
                worst = (k, n, dd)
    check('prime_sums_mod_d: a block of consecutive primes after p_n with sum divisible by d exists for all d<=200, n<=200', not fail)
    check('prime_sums_mod_d: the largest least k is 2085 (n=15, d=169)', worst == (2085, 15, 169), worst)


def check_80_11_selfridge_greedy():
    """p.85: a_1=1, a_k least > a_{k-1} with all prime factors of n-a_k exceeding a_k (Selfridge)."""
    N = 10 ** 7 if FULL else 10 ** 6
    spf = sieve_spf(N + 10) if FULL else arith(SIEVE)[0]
    # direct definition
    def seq(n):
        a = [1]
        for x in range(2, n - 1):
            if spf[n - x] > x:
                a.append(x)
        return a
    check('selfridge_greedy: n=30 gives a=1,7,11,13 and n-a=29,23,19,17', seq(30) == [1, 7, 11, 13])
    direct = [n for n in range(4, 3001) if all(spf[n - a] == n - a for a in seq(n)[1:])]
    # n is exceptional iff no composite m has m+2 <= n <= m+spf(m)-1
    diff = [0] * (N + 3)
    for m in range(9, N + 1, 2):
        p = spf[m]
        if p != m:
            diff[m + 2] += 1
            e = m + p
            diff[e if e <= N + 1 else N + 2] -= 1
    cov = 0; exc = []
    for n in range(4, N + 1):
        cov += diff[n]
        if cov == 0:
            exc.append(n)
    check('selfridge_greedy: interval description agrees with the definition for n<=3000', [n for n in exc if n <= 3000] == direct, len(direct))
    check('selfridge_greedy: exactly 391 integers 4<=n<=%d have all n-a_k (k>=2) prime' % N, len(exc) == 391 and exc[:9] == [4, 5, 6, 7, 8, 9, 10, 12, 13], len(exc))
    check('selfridge_greedy: they end ...,8750,10350,12284,14790,17346,22152,33644,63732 and the cluster 267672,267673,267674,267680,267681,267682,267684',
          exc[-15:] == [8750, 10350, 12284, 14790, 17346, 22152, 33644, 63732, 267672, 267673, 267674, 267680, 267681, 267682, 267684], exc[-15:])
    exc1 = [n for n in exc if spf[n - 1] == n - 1]
    check('selfridge_greedy: with n-1 prime as well: 101 integers, the last 8742, 267672, 267680', len(exc1) == 101 and exc1[-3:] == [8742, 267672, 267680], (len(exc1), exc1[-3:]))


def _frob(gens):
    """(largest non-representable integer, number of non-representable integers) of the semigroup."""
    a = min(gens); dist = [None] * a; dist[0] = 0; pq = [(0, 0)]
    while pq:
        dd, r = heapq.heappop(pq)
        if dd > dist[r]:
            continue
        for g in gens:
            nr = (r + g) % a; nd = dd + g
            if dist[nr] is None or nd < dist[nr]:
                dist[nr] = nd; heapq.heappush(pq, (nd, nr))
    return max(dist) - a, sum((x - r) // a for r, x in enumerate(dist))


def _gcdl(c):
    g = 0
    for x in c:
        g = math.gcd(g, x)
    return g


def check_80_11_frobenius():
    """pp.85-86: g(n,t), number of gaps, binomial coefficients."""
    ok2 = all(max(_frob([a, b])[0] for a in range(1, t + 1) for b in range(a + 1, t + 1) if math.gcd(a, b) == 1) == (t - 1) * (t - 2) - 1 for t in range(3, 31))
    check('frobenius: g(2,t)=(t-1)(t-2)-1 for 3<=t<=30', ok2)
    ok3 = all(max(_frob(c)[0] for c in itertools.combinations(range(1, t + 1), 3) if _gcdl(c) == 1) == (t - 2) ** 2 // 2 - 1 for t in range(4, 23))
    check('frobenius: g(3,t)=[(t-2)^2/2]-1 for 4<=t<=22', ok3)
    rows = []
    for k in (2, 3, 4):
        for n in range(k + 2, 19):
            best = max(_frob(c)[1] for c in itertools.combinations(range(2, n + 1), k) if _gcdl(c) == 1)
            top = tuple(range(n - k + 1, n + 1)); sh = tuple(range(n - k, n))
            rows.append((k, n, best, _frob(top)[1], _frob(sh)[1] if _gcdl(sh) == 1 else None))
    check('frobenius: the number of non-representable integers is maximised by {n-k+1,...,n} in all %d cases k=2,3,4, n<=18' % len(rows), len(rows) == 42 and all(r[2] == r[3] for r in rows))
    check('frobenius: the set {n-k,...,n-1} (the printed a_i=n-i with i from 1) is never optimal there', all(r[4] is None or r[4] < r[2] for r in rows))
    check('frobenius: {n-1,n} has (n-1)(n-2)/2 gaps', all(_frob([n - 1, n])[1] == (n - 1) * (n - 2) // 2 for n in range(3, 40)))
    bn = {}
    for n in range(2, 41):
        if len(factor(n)) > 1:
            bn[n] = _frob(sorted({math.comb(n, i) for i in range(1, n // 2 + 1)}))[0]
    check('frobenius: largest integer not a combination of C(n,i): n=6:49, 10:1043, 12:989, 14:20669, 15:12907, 18:99007, 20:67031, 21:700319, 22:7054529, 24:750397',
          [bn[n] for n in (6, 10, 12, 14, 15, 18, 20, 21, 22, 24)] == [49, 1043, 989, 20669, 12907, 99007, 67031, 700319, 7054529, 750397])
    check('frobenius: gcd of C(n,i), 0<i<n, is 1 exactly when n is not a prime power (n<=40)', all((_gcdl([math.comb(n, i) for i in range(1, n)]) == 1) == (len(factor(n)) > 1) for n in range(2, 41)))


def _Lambda(k, m, B, budget):
    """max over all assignments chi: primes<=B+m -> Z_k of the least r with chi(r)=...=chi(r+m-1)=0
    (chi completely additive); by Kummer every assignment is realised by infinitely many primes p.
    Returns (value or None if the node budget is exhausted, nodes); value 10**9 = no run up to B."""
    ps = _c9_primes_upto(B + m)
    spf = sieve_spf(B + m + 1)
    fac = [[] for _ in range(B + m + 1)]
    for n in range(2, B + m + 1):
        x = n; f = {}
        while x > 1:
            f[spf[x]] = f.get(spf[x], 0) + 1; x //= spf[x]
        fac[n] = sorted(f.items())
    maxp = [1, 1] + [fac[n][-1][0] for n in range(2, B + m + 1)]
    chi = {}; st = {'best': 0, 'nodes': 0, 'over': False}

    def first_run(lp):
        run = 0
        for n in range(1, B + m):
            if maxp[n] <= lp and sum(chi[p] * e for p, e in fac[n]) % k == 0:
                run += 1
                if run == m:
                    return n - m + 1
            else:
                run = 0
        return None

    def rec(i):
        st['nodes'] += 1
        if st['nodes'] > budget:
            st['over'] = True; return
        r = first_run(ps[i - 1] if i > 0 else 1)
        if r is not None:
            if r <= st['best']:
                return
            if i == len(ps):
                st['best'] = max(st['best'], r); return
        elif i == len(ps):
            st['best'] = 10 ** 9; return
        for c in range(k):
            chi[ps[i]] = c
            rec(i + 1)
            if st['best'] >= 10 ** 9 or st['over']:
                return
        del chi[ps[i]]
    rec(0)
    return (None if st['over'] else st['best']), st['nodes']


def check_80_11_lehmer():
    """pp.86-87: Lambda(k,m) of D. H. and E. Lehmer."""
    check('lehmer: Lambda(2,2)=9 (91 nodes)', _Lambda(2, 2, 30, 10 ** 6) == (9, 91), _Lambda(2, 2, 30, 10 ** 6))
    check('lehmer: Lambda(3,2)=77 (1090 nodes)', _Lambda(3, 2, 120, 10 ** 6) == (77, 1090), _Lambda(3, 2, 120, 10 ** 6))
    check('lehmer: Lambda(2,3)>400 and Lambda(3,3)>400 (an assignment with no run up to 400 exists)', _Lambda(2, 3, 400, 10 ** 6)[0] == 10 ** 9 and _Lambda(3, 3, 400, 10 ** 6)[0] == 10 ** 9)
    if FULL:
        check('lehmer (FULL): Lambda(4,2)=1224 (62085 nodes)', _Lambda(4, 2, 1500, 10 ** 6) == (1224, 62085))
    # direct search over primes for k=3, m=2
    mx = 0
    for p in _c9_primes_upto(200000):
        if p < 1000 or p % 3 != 1:
            continue
        e = (p - 1) // 3; run = 0; r = None
        for a in range(1, 90):
            if pow(a, e, p) == 1:
                run += 1
                if run == 2:
                    r = a - 1; break
            else:
                run = 0
        mx = max(mx, r if r is not None else 10 ** 9)
    check('lehmer: the largest r(3,2,p) for primes 1000<p<2e5, p=1 mod 3, is only 52 (Lambda(3,2)=77 is not reached)', mx == 52, mx)


def _spp_best(x):
    """largest number of square partial products for a_1<...<a_k<=x (DP over the parity vector of the product)."""
    pr = _c9_primes_upto(x); idx = {p: i for i, p in enumerate(pr)}

    def vec(n):
        v = 0
        for p in pr:
            if p * p > n:
                break
            while n % p == 0:
                n //= p; v ^= 1 << idx[p]
        if n > 1:
            v ^= 1 << idx[n]
        return v
    st = {0: 0}
    for a in range(1, x + 1):
        va = vec(a)
        if any((va >> idx[p]) & 1 for p in pr if 2 * p > x):
            continue                  # a prime > x/2 could never be cancelled
        new = dict(st)
        for v, c in st.items():
            w = v ^ va; c2 = c + (1 if w == 0 else 0)
            if new.get(w, -1) < c2:
                new[w] = c2
        st = new
    return max(st.values())


def check_80_11_square_partial_products():
    """p.87: how many partial products a_1, a_1a_2, ... of a_1<...<a_k<=x can be squares."""
    xs = (4, 9, 10, 16, 20, 25, 30, 36, 40, 45, 50, 55, 60)
    vals = [_spp_best(x) for x in xs]
    check('square_partial_products: maxima 2,3,3,4,4,5,5,7,7,7,8,8,8 for x=4,9,10,16,20,25,30,36,40,45,50,55,60', vals == [2, 3, 3, 4, 4, 5, 5, 7, 7, 7, 8, 8, 8], vals)
    over = [x for x in range(1, 61) if _spp_best(x) > math.sqrt(x)]
    check('square_partial_products: the maximum exceeds sqrt(x) for x in ' + str(EXPECT.get('spp_over')), over == EXPECT.get('spp_over'), over)


def _mis(adj, n):
    """maximum independent set size; adj = list of bitmasks."""
    st = {'best': 0}

    def rec(cand, size):
        if size + bin(cand).count('1') <= st['best']:
            return
        if cand == 0:
            st['best'] = size; return
        v = -1; bd = -1; c = cand
        while c:
            u = (c & -c).bit_length() - 1; c &= c - 1
            dg = bin(adj[u] & cand).count('1')
            if dg > bd:
                bd = dg; v = u
        if bd == 0:
            st['best'] = max(st['best'], size + bin(cand).count('1')); return
        rec(cand & ~adj[v] & ~(1 << v), size + 1)
        rec(cand & ~(1 << v), size)
    rec((1 << n) - 1, 0)
    return st['best']


_COL85 = [1,3,2,1,3,1,2,2,3,3,2,2,1,1,2,2,1,1,2,1,3,3,2,3,1,1,2,1,3,3,2,3,1,1,2,2,3,3,2,1,3,1,2,2,3,3,2,3,1,3,2,1,3,1,2,3,1,3,2,2,3,1,2,3,1,3,2,2,3,1,2,2,1,3,2,1,3,1,2,2,3,3,2,1,3]


def _square_colourable(N, r, budget=10 ** 7):
    """exhaustive DSATUR: can 1..N be r-coloured with no two distinct numbers of one colour summing to a square?"""
    nb = [[] for _ in range(N + 1)]
    for a in range(1, N + 1):
        for b in range(1, N + 1):
            if a != b and math.isqrt(a + b) ** 2 == a + b:
                nb[a].append(b)
    col = [0] * (N + 1); st = {'nodes': 0}

    def rec(left):
        if left == 0:
            return True
        st['nodes'] += 1
        if st['nodes'] > budget:
            return None
        bk = None; bv = None
        for v in range(1, N + 1):
            if col[v]:
                continue
            forb = {col[u] for u in nb[v] if col[u]}
            key = (r - len(forb), -sum(1 for u in nb[v] if not col[u]))
            if bk is None or key < bk:
                bk = key; bv = (v, forb)
            if key[0] == 0:
                break
        v, forb = bv
        for c in range(1, r + 1):
            if c not in forb:
                col[v] = c
                t = rec(left - 1)
                if t:
                    return True
                if t is None:
                    col[v] = 0; return None
        col[v] = 0
        return False
    return rec(N)


def check_80_11_square_sums():
    """p.87 and Added in proof (ii), p.107: sets with no two elements summing to a square."""
    R = [1, 5, 9, 13, 14, 17, 21, 25, 26, 29, 30]
    sq32 = {x * x % 32 for x in range(32)}
    check('square_sums: squares mod 32 are 0,1,4,9,16,17,25', sorted(sq32) == [0, 1, 4, 9, 16, 17, 25])
    check('square_sums: the 11 residues of Massias avoid them in all sums (doubles included)', len(R) == 11 and all((a + b) % 32 not in sq32 for a in R for b in R))
    dens = {}
    for m in range(2, 41):
        sq = {x * x % m for x in range(m)}
        verts = [s for s in range(m) if (2 * s) % m not in sq]
        idx = {s: i for i, s in enumerate(verts)}
        adj = [0] * len(verts)
        for a in verts:
            for b in verts:
                if a != b and (a + b) % m in sq:
                    adj[idx[a]] |= 1 << idx[b]
        dens[m] = Fr(_mis(adj, len(verts)), m)
    best = max(dens.values())
    check('square_sums: max |S|/m over m<=40 (S+S free of squares mod m) is 11/32, attained only at m=32', best == Fr(11, 32) and [m for m in dens if dens[m] == best] == [32])
    third = [m for m in dens if dens[m] == Fr(1, 3)]
    check('square_sums: density exactly 1/3 for m in ' + str(EXPECT.get('third')), third == EXPECT.get('third'), third)
    NN = 60 if FULL else 40
    res = []
    for n in range(1, NN + 1):
        adj = [0] * n
        for a in range(1, n + 1):
            for b in range(1, n + 1):
                if a != b and math.isqrt(a + b) ** 2 == a + b:
                    adj[a - 1] |= 1 << (b - 1)
        res.append(_mis(adj, n))
    exp40 = [1, 2, 2, 3, 3, 4, 4, 4, 5, 6, 7, 7, 7, 7, 8, 8, 8, 9, 9, 10, 11, 11, 11, 12, 12, 13, 13, 14, 14, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19]
    check('square_sums: exact maxima of A in [1,n], n=1..40', res[:40] == exp40, res[:40])
    exc = [res[n - 1] - math.ceil(11 * n / 32) for n in range(20, NN + 1)]
    check('square_sums: for 20<=n<=%d the maximum exceeds ceil(11n/32) by 3 to 5' % NN, min(exc) >= 3 and max(exc) <= 5, (min(exc), max(exc)))
    if FULL:
        check('square_sums (FULL): maxima for n=41..60', res[40:] == [19, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26], res[40:])
    check('square_sums: two classes suffice for {1..14} and not for {1..15}', _square_colourable(14, 2) is True and _square_colourable(15, 2) is False)
    ok = len(_COL85) == 85 and all(not (_COL85[a - 1] == _COL85[b - 1] and math.isqrt(a + b) ** 2 == a + b) for a in range(1, 86) for b in range(a + 1, 86))
    check('square_sums: the stored 3-colouring of {1..85} is proper', ok)
    check('square_sums: {1..86} is not 3-colourable (exhaustive search), so the chromatic number is at least 4', _square_colourable(86, 3) is False)


def _max_clique_lcm(x):
    n = x
    adj = [0] * (n + 1)
    for a in range(1, n + 1):
        for b in range(a + 1, n + 1):
            if a * b // math.gcd(a, b) <= x:
                adj[a] |= 1 << b; adj[b] |= 1 << a
    st = {'best': 0, 'set': None}

    def colour_bound(cand):
        cols = 0; c = cand
        while c:
            cols += 1; q = c
            while q:
                v = (q & -q).bit_length() - 1
                q &= ~adj[v]; q &= ~(1 << v); c &= ~(1 << v)
        return cols

    def rec(cand, size, cur):
        if cand == 0:
            if size > st['best']:
                st['best'] = size; st['set'] = sorted(cur)
            return
        if size + bin(cand).count('1') <= st['best'] or size + colour_bound(cand) <= st['best']:
            return
        c = cand; v = -1; bd = -1
        while c:
            u = (c & -c).bit_length() - 1; c &= c - 1
            dg = bin(adj[u] & cand).count('1')
            if dg > bd:
                bd = dg; v = u
        cur.append(v); rec(cand & adj[v], size + 1, cur); cur.pop()
        rec(cand & ~(1 << v), size, cur)
    rec(((1 << (n + 1)) - 1) & ~1, 0, [])
    return st['best'], st['set']


def _lcm_conj(x):
    a = math.sqrt(x / 2); b = math.sqrt(2 * x)
    S = [k for k in range(1, x + 1) if k <= a] + [k for k in range(1, x + 1) if a < k <= b and k % 2 == 0]
    assert all(u * v // math.gcd(u, v) <= x for u in S for v in S)
    return len(S)


def check_80_11_lcm_cliques():
    """p.87: largest set in [1,n] with all pairwise lcm <= n versus the conjectured extremal set."""
    tab = {x: (_max_clique_lcm(x)[0], _lcm_conj(x)) for x in range(1, 161)}
    check('lcm_cliques: for 4<=n<=160 the conjectured set is never optimal (it is for n=2,3)', all(tab[x][0] > tab[x][1] for x in range(4, 161)) and tab[2][0] == tab[2][1] and tab[3][0] == tab[3][1])
    check('lcm_cliques: n=12: 6 (the divisors of 12) against 3; n=60: 12 against 8; n=120: 16 against 11', (tab[12], tab[60], tab[120]) == ((6, 3), (12, 8), (16, 11)) and _max_clique_lcm(12)[1] == [1, 2, 3, 4, 6, 12])
    big = {360: (24, 20), 720: (30, 27), 1000: (34, 33), 1260: (38, 38), 1680: (44, 42)}
    got = {x: (_max_clique_lcm(x)[0], _lcm_conj(x)) for x in big}
    check('lcm_cliques: n=360: 24/20, 720: 30/27, 1000: 34/33, 1260: 38/38, 1680: 44/42 (maximum/conjectured set)', got == big, got)
    S = list(range(1, 25)) + list(range(26, 43, 2)) + [46]
    check('lcm_cliques: [1,24] with 26,28,...,42,46 is a 34-element set for n=1000', len(S) == 34 and all(u * v // math.gcd(u, v) <= 1000 for u in S for v in S))
    check('lcm_cliques: for n=1000, 1260, 1680 the maximum is within 1 of sqrt(9n/8)', all(abs(got[x][0] - math.sqrt(9 * x / 8)) < 1 for x in (1000, 1260, 1680)))


# ============================================================ pp.88-91
def check_80_11_common_values():
    """p.88: common values of k(m-k), 1<=k<=m/2, and l(n-l), 1<=l<=n/2."""
    def common(m, n):
        return len({k * (m - k) for k in range(1, m // 2 + 1)} & {l * (n - l) for l in range(1, n // 2 + 1)})

    def formula(m, n):
        D = m * m - n * n; c = 0
        for u in range(m - n + 1, math.isqrt(D) + 1):
            if D % u == 0:
                v = D // u
                if (u + v) % 2 == 0 and ((u + v) // 2 - m) % 2 == 0 and ((v - u) // 2 - n) % 2 == 0:
                    c += 1
        return c
    ok = True; mx = (0, 0, 0)
    for m in range(2, 161):
        for n in range(2, m):
            c = common(m, n)
            if c != formula(m, n):
                ok = False
            if c > mx[0]:
                mx = (c, m, n)
    check('common_values: brute force = divisor formula for all n<m<=160', ok)
    check('common_values: at most 8 common values there, first at (m,n)=(131,121)', mx == (8, 131, 121), mx)
    A = {k * 53 - k * k: k for k in range(1, 27)}; B = {l * 52 - l * l: l for l in range(1, 27)}
    check('common_values: m=53, n=52: 17*36=18*34, 20*33=22*30, 21*32=24*28', sorted((v, A[v], B[v]) for v in set(A) & set(B)) == [(612, 17, 18), (660, 20, 22), (672, 21, 24)])
    fam = [common(n + 1, n) for n in (52, 157, 472, 1732, 5197)]
    dd = [sum(1 for u in range(1, 2 * n + 2) if (2 * n + 1) % u == 0) for n in (52, 157, 472, 1732, 5197)]
    check('common_values: m=n+1 with 2n+1=105,315,945,3465,10395 gives 3,5,7,11,15 = (d(2n+1)-2)/2 common values (unbounded)',
          fam == [3, 5, 7, 11, 15] and [(x - 2) // 2 for x in dd] == fam, fam)


def check_80_11_sum_product():
    """p.88: number of distinct sums x_i+x_j and products x_ix_j, i<j."""
    def sp(A):
        A = sorted(A); S = set()
        for i in range(len(A)):
            for j in range(i + 1, len(A)):
                S.add(A[i] + A[j]); S.add(A[i] * A[j])
        return len(S)
    v = [sp(range(1, n + 1)) for n in (10, 20, 50, 100, 200, 400)]
    check('sum_product: {1..n}: 40, 144, 784, 2874, 11060, 41730 for n=10,20,50,100,200,400', v == [40, 144, 784, 2874, 11060, 41730], v)
    check('sum_product: that is 0.40, 0.36, 0.31, 0.29, 0.28, 0.26 times n^2', [round(x / n ** 2, 2) for x, n in zip(v, (10, 20, 50, 100, 200, 400))] == [0.4, 0.36, 0.31, 0.29, 0.28, 0.26])
    mins = [min((sp(c), c) for c in itertools.combinations(range(1, 17), n)) for n in range(2, 9)]
    check('sum_product: minimum over n-subsets of {1..16}: 2,5,8,12,16,22 (n=2..7, attained by {1..n}) and 25 for n=8 ({1,2,3,4,5,6,8,10})',
          [m[0] for m in mins] == [2, 5, 8, 12, 16, 22, 25] and all(sp(range(1, n + 1)) == mins[n - 2][0] for n in range(2, 8)) and sp((1, 2, 3, 4, 5, 6, 8, 10)) == 25, mins[-1])


def check_80_11_inverse_pairs():
    """p.89: two integers a, b in a short interval with ab = 1 (mod p)."""
    def window(p):
        need = [p] * p
        for a in range(1, p):
            b = pow(a, p - 2, p)
            if a <= b:
                for u in range(p):
                    v = max((a - u) % p, (b - u) % p) + 1
                    if v < need[u]:
                        need[u] = v
        return max(need)
    ps = (101, 211, 503, 1009, 2003) if FULL else (101, 211, 503, 1009)
    w = [window(p) for p in ps]
    check('inverse_pairs: least w(p) with every window of w consecutive residues containing a,b with ab=1: 21, 32, 61, 86 for p=101,211,503,1009', w[:4] == [21, 32, 61, 86], w)
    check('inverse_pairs: w/sqrt(p) = 2.1, 2.2, 2.7, 2.7 and log w/log p = 0.66, 0.65, 0.66, 0.64',
          [round(x / math.sqrt(p), 1) for x, p in zip(w, ps)][:4] == [2.1, 2.2, 2.7, 2.7] and [round(math.log(x) / math.log(p), 2) for x, p in zip(w, ps)][:4] == [0.66, 0.65, 0.66, 0.64])
    if FULL:
        check('inverse_pairs (FULL): w(2003)=131, w/sqrt p=2.9, log w/log p=0.64', w[4] == 131 and round(131 / math.sqrt(2003), 1) == 2.9 and round(math.log(131) / math.log(2003), 2) == 0.64)


def _eps_exact(n):
    """exact densities of the integers with at least one / exactly one divisor d, n<d<2n."""
    state = {1: {0: 1}}
    for dd in range(n + 1, 2 * n):
        new = {}
        for l, sz in state.items():
            l2 = l * dd // math.gcd(l, dd)
            tgt = new.setdefault(l2, {})
            for s, c in sz.items():
                tgt[s + 1] = tgt.get(s + 1, 0) + c
        for l, sz in new.items():
            tgt = state.setdefault(l, {})
            for s, c in sz.items():
                tgt[s] = tgt.get(s, 0) + c
    atleast = Fr(0); exactly = Fr(0)
    for l, sz in state.items():
        for s, c in sz.items():
            if s:
                sign = 1 if s % 2 else -1
                atleast += Fr(sign * c, l); exactly += Fr(sign * c * s, l)
    return atleast, exactly


def check_80_11_divisor_interval():
    """p.89: density eps_n of integers with a divisor in (n,2n); eps'_n for exactly one."""
    alpha = 1 - (1 + math.log(math.log(2))) / math.log(2)
    check('divisor_interval: alpha = 1-(1+log log 2)/log 2 = 0.0860713...', abs(alpha - 0.0860713) < 1e-7, alpha)
    top = 22 if FULL else 16
    rows = {n: _eps_exact(n) for n in range(2, top + 1)}
    # brute-force cross-check of the inclusion-exclusion for n=5: period lcm(6..9)=504
    cnt1 = sum(1 for x in range(1, 505) if sum(1 for dd in range(6, 10) if x % dd == 0) >= 1)
    cnt2 = sum(1 for x in range(1, 505) if sum(1 for dd in range(6, 10) if x % dd == 0) == 1)
    check('divisor_interval: inclusion-exclusion agrees with direct counting over a period for n=5', rows[5] == (Fr(cnt1, 504), Fr(cnt2, 504)))
    e = [round(float(rows[n][0]), 4) for n in range(2, top + 1)]
    r = [round(float(rows[n][1] / rows[n][0]), 4) for n in range(2, top + 1)]
    E = [0.3333, 0.4, 0.4286, 0.4048, 0.4459, 0.4219, 0.4219, 0.4283, 0.4353, 0.4121, 0.4363, 0.4125, 0.4135, 0.4216, 0.4262, 0.4099, 0.4194, 0.4081, 0.4143, 0.4166, 0.4188]
    Rr = [1.0, 0.875, 0.822, 0.716, 0.759, 0.704, 0.6995, 0.6925, 0.6905, 0.6725, 0.6837, 0.6521, 0.6461, 0.6542, 0.6672, 0.6443, 0.6544, 0.6444, 0.6434, 0.6457, 0.6561]
    check('divisor_interval: eps_n for n=2..%d' % top, e == E[:top - 1], e)
    check('divisor_interval: eps\'_n/eps_n for n=2..%d (1, 0.875, 0.822, 0.716, ...)' % top, all(abs(a - b) < 6e-4 for a, b in zip(r, Rr)), r)
    if FULL:
        check('divisor_interval (FULL): the ratio stays between 0.64 and 0.66 for 13<=n<=22 except 0.667 at n=16', all(0.64 < x < 0.668 for x in r[11:]), r[11:])


def check_80_11_close_divisors():
    """p.89: two divisors d1<d2<2d1; tau*(n) = number of dyadic intervals containing a divisor."""
    N = 10 ** 6 if FULL else 10 ** 5
    spf = arith(SIEVE)[0]
    cnt = 0; st = 0; stau = 0; small = 0; out = {}
    for n in range(1, N + 1):
        ds = divisors_from_spf(n, spf)
        if any(ds[i + 1] < 2 * ds[i] for i in range(len(ds) - 1)):
            cnt += 1
        ts = len({x.bit_length() for x in ds})
        st += ts; stau += len(ds)
        if 2 * ts < len(ds):
            small += 1
        if n in (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6):
            out[n] = (round(cnt / n, 3), round(st / n, 1), round(stau / n, 1), round(small / n, 4))
    check('close_divisors: proportion with d1<d2<2d1: 0.392, 0.431, 0.457 for x=1e3,1e4,1e5', [out[10 ** k][0] for k in (3, 4, 5)] == [0.392, 0.431, 0.457], [out[10 ** k][0] for k in (3, 4, 5)])
    check('close_divisors: mean tau*/mean tau: 5.6/7.1, 7.0/9.4, 8.4/11.7', [out[10 ** k][1:3] for k in (3, 4, 5)] == [(5.6, 7.1), (7.0, 9.4), (8.4, 11.7)], [out[10 ** k][1:3] for k in (3, 4, 5)])
    check('close_divisors: proportion with tau*<tau/2: 0.027, 0.0456, 0.0565', [out[10 ** k][3] for k in (3, 4, 5)] == [0.027, 0.0456, 0.0565], [out[10 ** k][3] for k in (3, 4, 5)])
    if FULL:
        check('close_divisors (FULL): at x=1e6: 0.476, 9.6/14.0, 0.062', out[10 ** 6] == (0.476, 9.6, 14.0, 0.062), out[10 ** 6])


def check_80_11_nk():
    """p.89: n_k = least n>2k such that (n-1)...(n-k) has no prime factor in (k,2k)."""
    P = _c9_primes_upto(100)
    top = 40 if FULL else 35
    res = {}
    for k in range(2, top + 1):
        ps = [p for p in P if k < p < 2 * k]
        n = 2 * k + 1
        while not all(n % p == 0 or n % p > k for p in ps):
            n += 1
        res[k] = n
    exp = [6, 9, 20, 13, 21, 21, 22, 65, 220, 51, 338, 133, 321, 339, 340, 113, 114, 368, 550, 805, 2691, 1884, 2664, 7653, 7654, 36887, 36888, 21234, 21235]
    check('nk: n_k for k=2..30', [res[k] for k in range(2, 31)] == exp, [res[k] for k in range(2, 31)])
    check('nk: definition check for k=10: 219...210 have no prime factor 11,13,17,19 and no smaller n>20 works',
          all(m % p for m in range(210, 220) for p in (11, 13, 17, 19)) and res[10] == 220)
    check('nk: log n_k/log k is about 1.6 at k=5 and exceeds 3 at k=27', round(math.log(res[5]) / math.log(5), 1) == 1.6 and math.log(res[27]) / math.log(27) > 3)
    if FULL:
        check('nk (FULL): n_36=579124, n_40=1702197, log n_37/log 37 = 3.2', res[36] == 579124 and res[40] == 1702197 and round(math.log(res[37]) / math.log(37), 1) == 3.2, (res[36], res[37], res[40]))


def check_80_11_coprime_gaps():
    """pp.89-90: sum of squares of gaps between the integers prime to n."""
    def val(n):
        prev = 1; s = 0; ph = 1
        for a in range(2, n):
            if math.gcd(a, n) == 1:
                s += (a - prev) ** 2; prev = a; ph += 1
        return s * ph / n ** 2
    top = 3000 if FULL else 1500
    vals = [(val(n), n) for n in range(3, top + 1)]
    check('coprime_gaps: phi(n)/n^2 * sum of squared gaps is below 1.2723 for n<=%d' % top, max(vals)[0] < 1.2723 + (1e-4 if FULL else 0), max(vals))
    pr = [round(val(n), 3) for n in (6, 30, 210, 2310, 30030, 510510)]
    check('coprime_gaps: 0.889, 1.138, 1.228, 1.272, 1.307, 1.334 at n=6,30,210,2310,30030,510510', pr == [0.889, 1.138, 1.228, 1.272, 1.307, 1.334], pr)
    if FULL:
        check('coprime_gaps (FULL): maximum over n<=3000 is 1.2723 at n=2310', max(vals)[1] == 2310 and round(max(vals)[0], 4) == 1.2723, max(vals))


def check_80_11_omega_runs():
    """p.90: longest run of consecutive n<=x with omega(n)>log log x."""
    X = 10 ** 7 if FULL else 10 ** 6
    if FULL:
        spf = sieve_spf(X); om = [0] * (X + 1)
        for n in range(2, X + 1):
            p = spf[n]; m = n // p
            om[n] = om[m] + (0 if m % p == 0 else 1)
    else:
        om = arith(SIEVE)[4]
    out = []
    for x in (10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7):
        if x > X:
            break
        th = math.log(math.log(x)); run = br = 0; where = 0
        for n in range(2, x + 1):
            if om[n] > th:
                run += 1
                if run > br:
                    br = run; where = n
            else:
                run = 0
        out.append((br, where, round(math.log(x) / th ** 2, 2)))
    check('omega_runs: longest runs 7, 11, 21 for x=1e4,1e5,1e6, ending at 9066, 48928, 512842', [o[:2] for o in out[:3]] == [(7, 9066), (11, 48928), (21, 512842)], out)
    check('omega_runs: log x/(log log x)^2 is 1.87, 1.93, 2.0 there', [o[2] for o in out[:3]] == [1.87, 1.93, 2.0], [o[2] for o in out])
    if FULL:
        check('omega_runs (FULL): longest run 25 for x=1e7, ending at 7319824; log x/(log log x)^2 = 2.09', out[3] == (25, 7319824, 2.09), out[3])


def check_80_11_good_primes():
    """p.90: Pomerance: p_n^2 > p_{n-i}p_{n+i} for all i<n; f(n)=min_i(p_{n+i}+p_{n-i})."""
    K = 20000 if FULL else 5000
    P = _c9_primes_upto(600000 if FULL else 120000)
    good = []; fmax = (0, 0); pos = 0
    for n in range(2, K + 1):
        pn = P[n - 1]; ok = True; fmin = None
        for i in range(1, n):
            a = P[n - 1 - i]; b = P[n - 1 + i]
            if ok and a * b >= pn * pn:
                ok = False
            s = a + b
            if fmin is None or s < fmin:
                fmin = s
            if b > 3 * pn:
                break
        if ok:
            good.append(n)
        df = fmin - 2 * pn
        if df > 0:
            pos += 1
        if df > fmax[0]:
            fmax = (df, pn)
    gp = [P[n - 1] for n in good]
    check('good_primes: 5,11,17,29,37,41,53,59,67,71,97,101,127,149,179,191,223,227,251,257,269,307,311,331,347',
          gp[:25] == [5, 11, 17, 29, 37, 41, 53, 59, 67, 71, 97, 101, 127, 149, 179, 191, 223, 227, 251, 257, 269, 307, 311, 331, 347], gp[:25])
    check('good_primes: 437 among the first 5000 primes', sum(1 for n in good if n <= 5000) == 437, sum(1 for n in good if n <= 5000))
    best = (0, 0)
    for n in range(2, 5001):
        pn = P[n - 1]
        m = max(P[n - 1 - i] * P[n - 1 + i] for i in range(1, min(n, 400)))
        v = (pn * pn - m) / pn
        if v > best[0]:
            best = (v, pn)
    check('good_primes: max (p_n^2-max_i p_{n+i}p_{n-i})/p_n for n<=5000 is 43.97 at p_n=28277', round(best[0], 2) == 43.97 and best[1] == 28277, best)
    check('good_primes: p_n^2-p_{n-i}p_{n+i} = p_n(a-b)+ab with a=p_n-p_{n-i}, b=p_{n+i}-p_n',
          all(P[n] ** 2 - P[n - i] * P[n + i] == P[n] * ((P[n] - P[n - i]) - (P[n + i] - P[n])) + (P[n] - P[n - i]) * (P[n + i] - P[n]) for n in range(50, 60) for i in range(1, 20)))
    if FULL:
        blocks = [sum(1 for n in good if a < n <= b) for a, b in ((0, 5000), (5000, 10000), (10000, 15000), (15000, 20000))]
        check('good_primes (FULL): 1083 among the first 20000 primes (437, 258, 202, 186 per 5000)', len(good) == 1083 and blocks == [437, 258, 202, 186], (len(good), blocks))
        check('good_primes (FULL): f(n)-2p_n reaches 58 at p_n=155921 and is positive for 486 n<=20000', fmax == (58, 155921) and pos == 486, (fmax, pos))
    else:
        check('good_primes: f(n)-2p_n for n<=5000: maximum and number of positive values', (fmax, pos) == EXPECT.get('fmax_5000'), (fmax, pos))


def check_80_11_richter():
    """pp.90-91: primes with nondecreasing gaps (Richter); the greedy sequence."""
    big = _c9_primes_upto(3 * 10 ** 7 + 10 ** 6 if FULL else 5 * 10 ** 6)
    q = [2, 3]
    top = 2362 if FULL else 1000
    while len(q) < top:
        i = bisect.bisect_left(big, 2 * q[-1] - q[-2])
        q.append(big[i])
    check('richter: greedy sequence 2,3,5,7,11,17,23,29,37,47,59,71,83,97,113,131', q[:16] == [2, 3, 5, 7, 11, 17, 23, 29, 37, 47, 59, 71, 83, 97, 113, 131])
    check('richter: gaps are nondecreasing', all(q[i + 1] - q[i] >= q[i] - q[i - 1] for i in range(1, len(q) - 1)))
    check('richter: q_n/n^2 = 0.47, 2.131, 4.535 at n=10,100,1000', [round(q[n - 1] / n ** 2, 3) for n in (10, 100, 1000)] == [0.47, 2.131, 4.535], (q[9], q[99], q[999]))
    check('richter: q_n/(n^2 log n) = 0.46, 0.66 at n=100, 1000', [round(q[n - 1] / (n * n * math.log(n)), 2) for n in (100, 1000)] == [0.46, 0.66])
    if FULL:
        check('richter (FULL): q_n/n^2 = 5.38 and q_n/(n^2 log n) = 0.69 at n=2362', round(q[2361] / 2362 ** 2, 2) == 5.38 and round(q[2361] / (2362 ** 2 * math.log(2362)), 2) == 0.69, q[2361])


def check_80_11_sn_mn():
    """p.91: s_n = least prime = 1 mod n, m_n = least m with n | phi(m)."""
    M = SIEVE; NN = 5000
    spf, phi = arith(SIEVE)[0], arith(SIEVE)[1]
    first = {}
    sn = [0] * (NN + 1); mn = [0] * (NN + 1)
    for n in range(1, NN + 1):
        p = n + 1
        while spf[p] != p:
            p += n
        sn[n] = p
    lim = max(sn)
    for m in range(1, lim + 1):
        t = phi[m]
        if t not in first:
            first[t] = m
    for n in range(1, NN + 1):
        best = sn[n]                      # phi(s_n)=s_n-1 is a multiple of n, so m_n<=s_n
        for t in range(n, sn[n], n):      # only values phi(m)=t<s_n can give a smaller m
            fm = first.get(t)
            if fm and fm < best:
                best = fm
        mn[n] = best
    check('sn_mn: brute-force m_n for n<=60', all(mn[n] == next(m for m in range(1, 10 ** 5) if phi[m] % n == 0) for n in range(1, 61)))
    fr = [sum(1 for n in range(a + 1, b + 1) if sn[n] > mn[n]) for a, b in ((1, 100), (100, 1000), (1000, 5000))]
    check('sn_mn: s_n>m_n for 14 of the n in [2,100], 212 in (100,1000], 1070 in (1000,5000]: proportions 0.14, 0.24, 0.27', fr == [14, 212, 1070], fr)
    P = [p for p in range(2, NN + 2) if spf[p] == p]
    only = [p for p in P if [n for n in range(1, p) if (p - 1) % n == 0 and mn[n] == p] == [p - 1]]
    check('sn_mn: 152 of the 669 primes p<=5001 have m_n=p only for n=p-1: 3,5,13,17,37,41,61,73,89,97,109,113,157,193,...',
          len(P) == 669 and len(only) == 152 and only[:14] == [3, 5, 13, 17, 37, 41, 61, 73, 89, 97, 109, 113, 157, 193], (len(P), len(only), only[:14]))


def check_80_11_g_log():
    """p.91: g(n,k) = least prime not dividing (n+1)...(n+k), k=[log n]."""
    P = _c9_primes_upto(400)
    N = 10 ** 6 if FULL else 2 * 10 ** 5
    rec = []; best = 0; cnt = Counter(); tot = 0
    for n in range(3, N + 1):
        k = int(math.log(n)); lg = math.log(n)
        for p in P:
            j = (p - n % p) % p
            if j == 0:
                j = p
            if j > k:
                g = p; break
        ratio = g / lg
        if ratio > best:
            best = ratio; rec.append((n, k, g, round(ratio, 2)))
        if n >= 1000 and (n - 1000) % 3 == 0:
            tot += 1
            for th in (2.0, 2.5, 3.0, 4.0):
                if ratio > th:
                    cnt[th] += 1
    check('g_log: direct check g(151,5)=23: 152..156 are divisible by 2,3,5,7,11,13,17,19 between them but not by 23',
          all(any(m % p == 0 for m in range(152, 157)) for p in (2, 3, 5, 7, 11, 13, 17, 19)) and all(m % 23 for m in range(152, 157)))
    check('g_log: record ratios g/log n: 4.58 (n=151), 4.77 (436), 4.95 (1764), 5.07 (n=113729, k=11, g=59)',
          rec[-4:] == [(151, 5, 23, 4.58), (436, 6, 29, 4.77), (1764, 7, 37, 4.95), (113729, 11, 59, 5.07)], rec[-4:])
    fr = [round(cnt[th] / tot, 4) for th in (2.0, 2.5, 3.0, 4.0)]
    if FULL:
        check('g_log (FULL): g>c log n for 26%, 6%, 1.7%, 0.03% of 1e3<=n<=1e6 (c=2, 2.5, 3, 4; every third n)', fr == [0.2604, 0.0607, 0.017, 0.0003], fr)
    else:
        check('g_log: proportions with g>c log n, c=2,2.5,3,4, for 1e3<=n<=2e5 (every third n)', fr == EXPECT.get('g_log_2e5'), fr)


def check_80_11_lcm_prime_gap():
    """p.91: A_n = lcm(1..n); A_{p_{k+1}-1} < p_k A_{p_k}; proper prime powers between consecutive primes."""
    X = 10 ** 12 if FULL else 10 ** 10
    pw = []
    for q in _c9_primes_upto(math.isqrt(X)):
        v = q * q
        while v <= X:
            pw.append((v, q)); v *= q
    pw.sort()

    def prime_between(a, b):
        return any(_c9_is_prime(m) for m in range(a + 1, b))

    def prevprime(n):
        n -= 1
        while not _c9_is_prime(n):
            n -= 1
        return n
    clusters = []; cur = [pw[0]]
    for i in range(1, len(pw)):
        a = pw[i - 1][0]; b = pw[i][0]
        if b - a < 1600 and not prime_between(a, b):
            cur.append(pw[i])
        else:
            if len(cur) > 1:
                clusters.append(cur)
            cur = [pw[i]]
    if len(cur) > 1:
        clusters.append(cur)
    out = []
    for c in clusters:
        pk = prevprime(c[0][0]); prod = 1
        for v, q in c:
            prod *= q
        out.append((pk, [v for v, q in c], Fr(prod, pk)))
    if FULL:
        check('lcm_prime_gap (FULL): 80070 proper prime powers below 1e12', len(pw) == 80070, len(pw))
    check('lcm_prime_gap: below %g exactly five gaps between consecutive primes contain two proper prime powers: after 7, 23, 113, 2179, 32749' % X,
          [(o[0], o[1]) for o in out] == [(7, [8, 9]), (23, [25, 27]), (113, [121, 125]), (2179, [2187, 2197]), (32749, [32761, 32768])], [(o[0], o[1]) for o in out])
    check('lcm_prime_gap: the ratios A_{p_{k+1}-1}/(p_k A_{p_k}) there are 6/7, 15/23, 55/113, 39/2179, 362/32749',
          [o[2] for o in out] == [Fr(6, 7), Fr(15, 23), Fr(55, 113), Fr(39, 2179), Fr(362, 32749)])
    single = max(Fr(q, prevprime(v)) for v, q in pw[:2000])
    check('lcm_prime_gap: a gap with a single prime power q^a gives q/p_k <= 2/3 (first 2000 prime powers)', single == Fr(2, 3), single)
    check('lcm_prime_gap: so the inequality holds for all p_k below the bound, and no gap contains two squares of primes',
          all(o[2] < 1 for o in out) and not any(sum(1 for v in o[1] if _c9_is_prime(math.isqrt(v)) and math.isqrt(v) ** 2 == v) >= 2 for o in out))
    # direct check with actual lcms for small primes
    ps = _c9_primes_upto(3000); A = [1] * 3001
    for n in range(1, 3001):
        A[n] = A[n - 1] * n // math.gcd(A[n - 1], n)
    check('lcm_prime_gap: direct check with lcm(1..n) for p_k<3000', all(A[ps[i + 1] - 1] < ps[i] * A[ps[i]] for i in range(len(ps) - 1)))
    best = (0, 0, None)
    for i in range(len(pw)):
        n = pw[i][0] - 1; hi = n + math.isqrt(n); prod = 1; j = i
        while j < len(pw) and pw[j][0] <= hi:
            prod *= pw[j][1]; j += 1
        if j - i >= 2:
            r = math.log(prod) / math.log(n)
            if r > best[0]:
                best = (r, n, [pw[t][0] for t in range(i, j)])
    check("lcm_prime_gap: A'_{n+[sqrt n]}/A'_n < n throughout; closest call n=120 (121,125,128 in the window, ratio 110)",
          best[0] < 1 and best[1] == 120 and best[2] == [121, 125, 128] and 11 * 5 * 2 == 110, (round(best[0], 3), best[1], best[2]))


def check_80_11_f_u():
    """p.91: f(u) = largest v such that no m in (u,v) is composed entirely of primes dividing uv."""
    top = 60 if FULL else 30
    spf = arith(SIEVE)[0]
    pr = _c9_primes_upto(4000); bit = {p: 1 << i for i, p in enumerate(pr)}

    def mask(n):
        m = 0
        while n > 1:
            m |= bit[spf[n]]; n //= spf[n]
        return m

    def f(u):
        ps = set(); x = u
        while x > 1:
            ps.add(spf[x]); x //= spf[x]
        cap = min(next(p ** a for a in range(1, 60) if p ** a > u) for p in ps)
        mu = mask(u); ms = [mask(m) for m in range(u + 1, cap + 1)]
        best = u + 1
        for v in range(u + 2, cap + 1):
            allowed = mu | ms[v - u - 1]
            if all(ms[m - u - 1] & ~allowed for m in range(u + 1, v)):
                best = v
        return best
    fu = [f(u) for u in range(2, top + 1)]
    exp = [4, 9, 8, 25, 8, 49, 16, 27, 16, 121, 16, 169, 16, 25, 32, 289, 24, 361, 25, 27, 32, 529, 27, 125, 32, 81, 32, 841, 32,
           961, 64, 81, 64, 49, 48, 1369, 64, 81, 50, 1681, 48, 1849, 64, 75, 64, 2209, 54, 343, 64, 81, 64, 2809, 64, 121, 64, 81, 64, 3481, 64]
    check('f_u: f(u) for u=2..%d' % top, fu == exp[:top - 1], fu)
    check('f_u: f(p)=p^2 for primes and f(p^a)=p^(a+1) for prime powers (u<=%d)' % top,
          all(fu[u - 2] == u * spf[u] for u in range(2, top + 1) if mask(u) == bit[spf[u]]))
    if FULL:
        comp = [fu[u - 2] / u for u in range(2, 61) if spf[u] != u]
        check('f_u (FULL): for composite u<=60, 1.07<=f(u)/u<=7; f(45)=75, f(48)=54, f(60)=64', round(min(comp), 2) == 1.07 and max(comp) == 7 and (fu[43], fu[46], fu[58]) == (75, 54, 64), (min(comp), max(comp)))


def check_80_11_ees():
    """p.91: Eggleton-Erdos-Selfridge: a_0=n, a_1=1, a_k least with (n-a_k, n-a_i)=1 for i<k."""
    spf = arith(SIEVE)[0]

    def ees(n):
        used = set(); a = []; s1 = 0.0; s2 = 0.0
        for x in range(1, n):
            y = n - x; fs = set()
            while y > 1:
                p = spf[y]; fs.add(p)
                while y % p == 0:
                    y //= p
            if fs & used:
                continue
            used |= fs; a.append(x)
            if not fs or min(fs) > x:
                s1 += 1 / x
            else:
                s2 += 1 / x
        return a, s1, s2
    a, s1, s2 = ees(100)
    check('ees: n=100: the n-a_k are pairwise coprime and the choice is greedy', all(math.gcd(100 - x, 100 - y) == 1 for x in a for y in a if x < y)
          and all(any(math.gcd(100 - x, 100 - y) > 1 for y in a if y < x) for x in range(1, 100) if x not in a))
    exp = {10 ** 2: (23, 2.55, 1.71, 0.83), 10 ** 3: (160, 3.02, 2.06, 0.96), 10 ** 4: (1205, 3.18, 2.13, 1.05), 10 ** 5: (9535, 3.35, 2.32, 1.03),
           10 ** 6: (78336, 3.37, 2.44, 0.93), 2 * 10 ** 6: (148716, 3.25, 2.48, 0.77)}
    got = {}
    for n in exp:
        a, s1, s2 = ees(n)
        got[n] = (len(a), round(s1 + s2, 2), round(s1, 2), round(s2, 2))
    check('ees: (terms, g, Sigma_1, Sigma_2) for n=1e2, 1e3, 1e4, 1e5, 1e6, 2e6', got == exp, got)
    if FULL:
        vals = [ees(n)[1:] for n in range(10 ** 5, 10 ** 5 + 300)]
        m = (round(sum(v[0] + v[1] for v in vals) / 300, 2), round(sum(v[0] for v in vals) / 300, 2), round(sum(v[1] for v in vals) / 300, 2))
        check('ees (FULL): means over n in [1e5,1e5+300): g=3.22, Sigma_1=2.56, Sigma_2=0.67', m == (3.22, 2.56, 0.67), m)


# ============================================================ pp.91-94
def check_80_11_distinct_smooth_parts():
    """pp.91-92: f(n,t) = number of distinct t-smooth parts among n+1,...,n+t."""
    N = 3 * 10 ** 5 if FULL else 3000
    spf = arith(SIEVE)[0]

    def minimum(t):
        sp = [1] * (N + t + 2)
        for m in range(2, N + t + 2):
            p = spf[m]
            sp[m] = sp[m // p] * p if p < t else 1
        best = (10 ** 9, 0)
        for n in range(0, N + 1):
            s = len(set(sp[n + 1:n + t + 1]))
            if s < best[0]:
                best = (s, n)
        return best
    # the smooth part computed that way is correct only if larger primes are dropped as well: check directly
    def direct(n, t):
        out = set()
        for m in range(n + 1, n + t + 1):
            a = 1; x = m
            while x > 1:
                p = spf[x]
                while x % p == 0:
                    x //= p
                    if p < t:
                        a *= p
            out.add(a)
        return len(out)
    res = {t: minimum(t) for t in (5, 10, 15, 20, 40, 60)}
    check('smooth_parts: minima 3 (n=9), 6 (2514), 9 (352), 12 (2457), 24 (1281), 36 (533) for t=5,10,15,20,40,60',
          res == {5: (3, 9), 10: (6, 2514), 15: (9, 352), 20: (12, 2457), 40: (24, 1281), 60: (36, 533)}, res)
    check('smooth_parts: direct recomputation at the minimisers', all(direct(n, t) == s for t, (s, n) in res.items()))
    if FULL:
        r30 = minimum(30)
        check('smooth_parts (FULL): t=30: minimum 17 over n<=3e5, at n=183992 (ratio 0.567); the others are unchanged', r30 == (17, 183992) and direct(183992, 30) == 17, r30)


def check_80_11_lpf_sums():
    """p.92: sum of p(n)/n over composite n (p = least prime factor)."""
    N = 10 ** 7 if FULL else 10 ** 6
    spf = sieve_spf(N + 10) if FULL else arith(SIEVE)[0]
    pre = [0.0] * (N + 1); s = 0.0
    for n in range(4, N + 1):
        p = spf[n]
        if p != n:
            s += p / n
        pre[n] = s
    v = [round(pre[x] * math.log(x) ** 2 / math.sqrt(x), 1) for x in (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6)]
    check('lpf_sums: S(x) log^2 x/sqrt x = 19.0, 20.0, 18.1, 15.6 for x=1e3..1e6', v == [19.0, 20.0, 18.1, 15.6], v)
    # heuristic constant 8: sum over primes p<=sqrt x of log(log(x/p)/log p) against sqrt(x)/log^2 x is slowly convergent; only the sign of the trend is checked
    check('lpf_sums: the normalised sum decreases from 1e4 on (towards the limit c=8)', v[1] > v[2] > v[3] > 8)

    def interval(c, lo, hi, step):
        vals = []
        for x in range(lo, hi, step):
            L = int(c * math.sqrt(x) * math.log(x) ** 2)
            if x + L > N:
                break
            vals.append(pre[x + L] - pre[x - 1])
        return vals
    if FULL:
        v3 = [round(pre[x] * math.log(x) ** 2 / math.sqrt(x), 1) for x in (3 * 10 ** 6, 10 ** 7)]
        vals = interval(1.0, 10 ** 5, 9 * 10 ** 6, 97)
        check('lpf_sums (FULL): 14.6, 13.6 at x=3e6, 1e7', v3 == [14.6, 13.6], v3)
        check('lpf_sums (FULL): sums over [x,x+sqrt(x)log^2 x], 91753 samples in [1e5,9e6): between 4.21 and 4.30, mean 4.24',
              len(vals) == 91753 and 4.21 <= min(vals) and max(vals) <= 4.305 and round(sum(vals) / len(vals), 2) == 4.24, (len(vals), min(vals), max(vals)))
    else:
        vals = interval(1.0, 10 ** 5, 7 * 10 ** 5, 97)
        check('lpf_sums: sums over [x,x+sqrt(x)log^2 x] for x in [1e5,7e5): all between 4.2 and 4.35', 4.2 < min(vals) and max(vals) < 4.35, (len(vals), round(min(vals), 3), round(max(vals), 3)))


def check_80_11_composite_above():
    """p.92: composite m>n+c with m-p(m)<n."""
    M2 = 2 * 10 ** 6 if FULL else 5 * 10 ** 5
    spf = arith(SIEVE)[0]
    best = [0] * (M2 + 2)
    for m in range(9, M2 + 1, 2):
        p = spf[m]
        if p != m:
            for n in range(m - p + 1, m):
                if m - n > best[n]:
                    best[n] = m - n
    top = M2 - 3000
    res = {}
    for c in (1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20):
        bad = [n for n in range(2, top) if best[n] <= c]
        res[c] = (len(bad), bad[-1])
    check('composite_above: n<%d without a composite m>n+c, m-p(m)<n: 379 for c=1 and 581 for c=2, the last being 32488' % top, res[1] == (379, 32488) and res[2] == (581, 32488), (res[1], res[2]))
    check('composite_above: 768, 955, 1145, 1335, 1725, 2187, 2653, 3323, 4491 for c=3,4,5,6,8,10,12,15,20, the last always n=267380',
          [res[c] for c in (3, 4, 5, 6, 8, 10, 12, 15, 20)] == [(x, 267380) for x in (768, 955, 1145, 1335, 1725, 2187, 2653, 3323, 4491)], res)


def check_80_11_gap_patterns():
    """p.92: order patterns of three consecutive prime gaps."""
    P = _c9_primes_upto(10 ** 7)
    g = [P[i + 1] - P[i] for i in range(len(P) - 1)]
    pat = Counter()
    for i in range(1, len(g) - 2):
        a, b, c = g[i], g[i + 1], g[i + 2]
        if a == b or b == c or a == c:
            pat['ties'] += 1
        else:
            pat[(a < b, b < c, a < c)] += 1
    tot = sum(pat.values())
    fr = {k: round(v / tot, 3) for k, v in pat.items()}
    names = {'a<b<c': (True, True, True), 'a<c<b': (True, False, True), 'c<a<b': (True, False, False), 'b<a<c': (False, True, True), 'b<c<a': (False, True, False), 'c<b<a': (False, False, False)}
    six = sorted(fr[k] for k in names.values())
    check('gap_patterns: primes below 1e7: ties 0.136; the six strict orders 0.140, 0.140, 0.143, 0.145, 0.148, 0.149', fr['ties'] == 0.136 and six == [0.14, 0.14, 0.143, 0.145, 0.148, 0.149], (fr['ties'], six))
    check('gap_patterns: the two monotone orders are the most frequent', sorted([fr[names['a<b<c']], fr[names['c<b<a']]]) == [0.148, 0.149], (fr[names['a<b<c']], fr[names['c<b<a']]))
    run = best = 0
    for i in range(1, len(g) - 1):
        if (g[i] - g[i - 1]) * (g[i + 1] - g[i]) < 0:
            run += 1; best = max(best, run)
        else:
            run = 0
    check('gap_patterns: longest strictly alternating stretch has 29 gaps', best + 2 == 29, best + 2)


def check_80_11_largest_prime_factor():
    """p.92: proportion of n with P(n+1)>P(n)."""
    N = 10 ** 7 if FULL else 10 ** 6
    if FULL:
        spf = sieve_spf(N + 2); big = [0] * (N + 2)
        for n in range(2, N + 2):
            p = spf[n]; m = n // p
            big[n] = p if m == 1 else max(p, big[m])
    else:
        big = arith(SIEVE)[5]
    c = 0; out = {}
    for n in range(2, N):
        if big[n + 1] > big[n]:
            c += 1
        if n + 1 in (10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7):
            out[n + 1] = round(c / (n - 1), 5)
    check('largest_prime_factor: proportion of n<x with P(n+1)>P(n): 0.50080, 0.50079, 0.50015 for x=1e4,1e5,1e6', [out[10 ** k] for k in (4, 5, 6)] == [0.5008, 0.50079, 0.50015], out)
    if FULL:
        check('largest_prime_factor (FULL): 0.49999 at x=1e7', out[10 ** 7] == 0.49999, out[10 ** 7])


def check_80_11_sieve_split():
    """p.93: split the primes <n into two classes, each covering 1..n-1 with one residue class per prime."""
    ps = _c9_primes_upto(5000)
    n = 3
    while sum(-(-(n - 1) // p) for p in ps if p < n) < 2 * (n - 1):
        n += 1
    check('sieve_split: sum_{p<n} ceil((n-1)/p) >= 2(n-1) first holds at n=138', n == 138, n)
    check('sieve_split: sum of 1/p for p<138 is 1.873', round(sum(1 / p for p in ps if p < 138), 3) == 1.873)
    # a class a mod q covers at most ceil((n-1)/q) of 1..n-1
    check('sieve_split: a residue class mod q contains at most ceil((n-1)/q) of 1..n-1', all(max(sum(1 for x in range(1, n) if x % q == a) for a in range(q)) == -(-(n - 1) // q) for n in (10, 37, 138) for q in (2, 3, 5, 7, 11)))


def check_80_11_divisor_partial_sums():
    """p.93: partial sums d_1, d_1+d_2, ... of the divisors of n; f(N) = least n giving N."""
    LN, NB = (400000, 40000) if FULL else (120000, 4000)
    spf = arith(SIEVE)[0]
    fa = [0] * (NB + 1); fb = [0] * (NB + 1)
    for n in range(1, LN + 1):
        ds = divisors_from_spf(n, spf)
        s = 0
        for dv in ds:
            s += dv
            if s > NB:
                break
            if fa[s] == 0:
                fa[s] = n
        if n <= 120000:
            s = 0
            for dv in ds[1:]:
                s += dv
                if s > 4000:
                    break
                if fb[s] == 0:
                    fb[s] = n
    check('divisor_partial_sums: every N<=4000 occurs except 2 and 5 (all divisors) resp. 1 and 4 (divisors >1)',
          [N for N in range(1, 4001) if not fa[N]] == [2, 5] and [N for N in range(1, 4001) if not fb[N]] == [1, 4])
    check('divisor_partial_sums: f(9)=15, f(10)=12, f(11)=21', (fa[9], fa[10], fa[11]) == (15, 12, 21))
    check('divisor_partial_sums: no N<=%d has f(N)<N/4' % NB, all(4 * fa[N] >= N for N in range(1, NB + 1) if fa[N]))
    check('divisor_partial_sums: f(N)<=N-1 when N-1 is prime (N<=4000)', all(fa[N] <= N - 1 for N in range(4, 4001) if spf[N - 1] == N - 1))

    def stats(a, b):
        rat = sorted((fa[N] / N if fa[N] else float('inf')) for N in range(a + 1, b + 1))
        return (round(rat[len(rat) // 2], 2), round(sum(1 for r in rat if r < 1) / len(rat), 2), round(sum(1 for r in rat if r < .5) / len(rat), 3), sum(1 for r in rat if r < .25))
    check('divisor_partial_sums: 100<N<=1000: median f(N)/N 1.24, f(N)<N for 41%, f(N)<N/2 for 7.9%, never f(N)<N/4', stats(100, 1000) == (1.24, 0.41, 0.079, 0), stats(100, 1000))
    if FULL:
        got = [stats(a, b) for a, b in ((1000, 5000), (5000, 20000), (20000, 40000))]
        check('divisor_partial_sums (FULL): medians 1.33, 1.36, 1.39; f(N)<N for 36%, 34%, 33%; f(N)<N/2 for 6.3%, 5.3%, 4.9%; none with f(N)<N/4 up to 40000',
              got == [(1.33, 0.36, 0.063, 0), (1.36, 0.34, 0.053, 0), (1.39, 0.33, 0.049, 0)], got)
        low = min((fa[N] / N, N, fa[N]) for N in range(100, NB + 1) if fa[N])
        check('divisor_partial_sums (FULL): the smallest f(N)/N for 100<=N<=40000 is 0.256 (N=39312, n=10080); only 2, 5 and 39475 are not reached by n<=4e5',
              low[1:] == (39312, 10080) and round(low[0], 3) == 0.256 and [N for N in range(1, NB + 1) if not fa[N]] == [2, 5, 39475], low)


def check_80_11_weird():
    """pp.93-94: primitive pseudoperfect numbers, distinct subset sums of divisors, weird numbers."""
    B = 20000
    spf = arith(SIEVE)[0]
    pseudo = bytearray(B + 1); abundant = bytearray(B + 1)
    for n in range(2, B + 1):
        ds = divisors_from_spf(n, spf)[:-1]
        if sum(ds) >= n:
            abundant[n] = 1
            bits = 1
            for dv in ds:
                bits |= bits << dv
            if (bits >> n) & 1:
                pseudo[n] = 1
    weird = [n for n in range(2, B + 1) if abundant[n] and not pseudo[n]]
    check('weird: weird numbers below 20000: 70, 836, 4030, 5830, 7192, 7912, 9272, 10430, ... (36 of them), none odd',
          weird[:8] == [70, 836, 4030, 5830, 7192, 7912, 9272, 10430] and len(weird) == 36 and all(w % 2 == 0 for w in weird), len(weird))
    ws = set(weird)
    check('weird: the primitive ones are 70, 836, 4030, 5830, 7192, 7912, 9272, 10792, 17272',
          [w for w in weird if not any(dv in ws for dv in divisors_from_spf(w, spf)[:-1])] == [70, 836, 4030, 5830, 7192, 7912, 9272, 10792, 17272])
    pp = [n for n in range(2, B + 1) if pseudo[n] and not any(pseudo[dv] for dv in divisors_from_spf(n, spf)[:-1])]
    check('weird: primitive pseudoperfect numbers 6,20,28,88,104,272,304,350,368,464,490,496,550,572,650,748; 19 below 1e3, 128 below 1e4, 163 below 2e4',
          pp[:16] == [6, 20, 28, 88, 104, 272, 304, 350, 368, 464, 490, 496, 550, 572, 650, 748] and [sum(1 for n in pp if n <= x) for x in (10 ** 3, 10 ** 4, 2 * 10 ** 4)] == [19, 128, 163])
    check('weird: their reciprocal sum up to 2e4 is 0.333', round(sum(1 / n for n in pp), 3) == 0.333, sum(1 / n for n in pp))
    check('weird: 350=5*70 is primitive pseudoperfect although its divisor 70 is abundant (70 is weird)', 350 in pp and abundant[70] and not pseudo[70])
    B3 = 3000
    dss = bytearray(B3 + 1)
    for n in range(1, B3 + 1):
        ok = True; bits = 1
        for dv in divisors_from_spf(n, spf):
            if bits & (bits << dv):
                ok = False; break
            bits |= bits << dv
        dss[n] = ok
    nd = [n for n in range(1, B3 + 1) if not dss[n] and all(dss[dv] for dv in divisors_from_spf(n, spf)[:-1])]
    check('weird: n<=3000 whose divisors do not have distinct subset sums while those of every proper divisor do: 166, beginning 6,20,28,45,63,70,88,99,104,105,110; reciprocal sum 0.568',
          len(nd) == 166 and nd[:11] == [6, 20, 28, 45, 63, 70, 88, 99, 104, 105, 110] and round(sum(1 / n for n in nd), 3) == 0.568, (len(nd), nd[:11]))


def check_80_11_ulam():
    """p.94: two prime-generating processes of Ulam."""
    isp = bytearray(200001)
    for p in _c9_primes_upto(200000):
        isp[p] = 1
    Q = {3, 5, 7, 11}; sizes = [4]; hist = []
    for _ in range(4):
        L = sorted(Q)
        new = {a + b + c for a, b, c in itertools.combinations(L, 3) if isp[a + b + c]}
        Q |= new; sizes.append(len(Q)); hist.append(sorted(Q))
    check('ulam: from {3,5,7,11}: sizes 4, 6, 12, 29, 69 after 0..4 rounds', sizes == [4, 6, 12, 29, 69], sizes)
    check('ulam: first two rounds {3,5,7,11,19,23} and {3,5,7,11,19,23,29,31,37,41,47,53}', hist[0] == [3, 5, 7, 11, 19, 23] and hist[1] == [3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53])
    q = [3, 5]; alive = True
    while len(q) < 3000 and alive:
        nxt = next((q[-1] + x - 1 for x in q[:-1] if isp[q[-1] + x - 1]), None)
        if nxt is None:
            alive = False
        else:
            q.append(nxt)
    odd = [p for p in _c9_primes_upto(101) if p > 2]
    check('ulam: Q* from {3,5} is every odd prime up to 89, then 101 (97 is missed)', q[:len(odd) - 1] == [p for p in odd if p != 97][:len(odd) - 1] and q[22] == 89 and q[23] == 101, q[18:25])
    check('ulam: 89+q-1 is composite for q=3,5,7,11 and 9 is not a term', not any(isp[89 + x - 1] for x in (3, 5, 7, 11)) and isp[97] and isp[101])
    check('ulam: still alive after 3000 terms, q_3000=46273', alive and len(q) == 3000 and q[-1] == 46273, q[-1])
    steps = Counter(q[i] - q[i - 1] for i in range(1, len(q))).most_common(6)
    check('ulam: steps most used: 6 (634 times), 2 (558), 12 (403), 18 (298), 4 (232), 30 (215)', steps == [(6, 634), (2, 558), (12, 403), (18, 298), (4, 232), (30, 215)], steps)


def check_80_11_segal_watts():
    """p.94: greedy permutation with adjacent sums prime (Segal, Watts)."""
    K = 60000
    isp = bytearray(2 * K + 2000)
    for p in _c9_primes_upto(2 * K + 1999):
        isp[p] = 1
    used = bytearray(K + 1000); g = [1]; used[1] = 1; low = 2
    while len(g) < K:
        x = low; gn = g[-1]
        while used[x] or not isp[gn + x]:
            x += 1
        g.append(x); used[x] = 1
        while used[low]:
            low += 1
    check('segal_watts: greedy sequence 1,2,3,4,7,6,5,8,9,10,13,16,15,14,17,12,11,18,19,22,21,20,23,24,29,30,31,28,25,34',
          g[:30] == [1, 2, 3, 4, 7, 6, 5, 8, 9, 10, 13, 16, 15, 14, 17, 12, 11, 18, 19, 22, 21, 20, 23, 24, 29, 30, 31, 28, 25, 34])
    check('segal_watts: after 60000 terms the least unused integer is 59994 and the largest used 60028', low == 59994 and max(g) == 60028, (low, max(g)))
    pos = {v: i + 1 for i, v in enumerate(g)}
    check('segal_watts: all integers <=9990 occur among the first 9998 terms', max(pos[v] for v in range(1, 9991)) == 9998, max(pos[v] for v in range(1, 9991)))
    check('segal_watts: all integers <=196 occur among the first 202 terms', max(pos[v] for v in range(1, 197)) == 202)
    sums = {g[i] + g[i + 1] for i in range(K - 1)}
    # a prime p<low can only be the sum of two terms <p, all of which (and their neighbours) are among the computed terms
    never = [p for p in _c9_primes_upto(20000) if p > 2 and p not in sums]
    check('segal_watts: 197 never occurs as a sum g_n+g_{n+1} (no a<197 has 197-a as a neighbour)', 197 in never and not any(abs(pos[a] - pos[197 - a]) == 1 for a in range(1, 197)))
    check('segal_watts: 167 primes below 20000 never occur: 197,199,317,467,563,599,653,811,829,863,977,1019,1039,1093,1097,1103,...',
          len(never) == 167 and never[:16] == [197, 199, 317, 467, 563, 599, 653, 811, 829, 863, 977, 1019, 1039, 1093, 1097, 1103], (len(never), never[:16]))
    check('segal_watts: every odd prime below 197 does occur', all(p in sums for p in _c9_primes_upto(196) if p > 2))

    def prime_path(n, budget=200000):
        pr = set(_c9_primes_upto(2 * n))
        nb = {a: [b for b in range(1, n + 1) if b != a and a + b in pr] for a in range(1, n + 1)}
        st = {'nodes': 0}

        def rec(path, usedp):
            st['nodes'] += 1
            if st['nodes'] > budget:
                return None
            if len(path) == n:
                return list(path)
            cands = [b for b in nb[path[-1]] if not usedp[b]]
            cands.sort(key=lambda b: sum(1 for c in nb[b] if not usedp[c]))
            for b in cands:
                usedp[b] = True; path.append(b)
                r = rec(path, usedp)
                if r:
                    return r
                path.pop(); usedp[b] = False
            return None
        for s in range(1, n + 1):
            usedp = [False] * (n + 1); usedp[s] = True
            r = rec([s], usedp)
            if r:
                return r
        return None
    top = 200 if FULL else 100
    paths = {n: prime_path(n) for n in range(1, top + 1)}
    ok = all(paths[n] is not None and sorted(paths[n]) == list(range(1, n + 1)) and all(isp[paths[n][i] + paths[n][i + 1]] for i in range(n - 1)) for n in paths)
    check('segal_watts: {1..n} can be arranged with all adjacent sums prime for every n<=%d; n=10: 1,6,5,2,3,8,9,4,7,10' % top, ok and paths[10] == [1, 6, 5, 2, 3, 8, 9, 4, 7, 10], paths[10])


# ============================================================ pp.94-96 and p.107
def check_80_11_no_consecutive_sum():
    """pp.94-95: b_{n+1} = least integer that is not an interval sum of b_1..b_n; general sequences."""
    K = 4000 if FULL else 2000
    b = [1]; S = {1}
    while len(b) < K:
        x = b[-1] + 1
        while x in S:
            x += 1
        b.append(x); s = 0
        for j in range(len(b) - 1, -1, -1):
            s += b[j]; S.add(s)
    check('no_consecutive_sum: the rule gives 1,2,4,5,8,10,14,15,16,21,22,25,26,28,33,34,35,36,38,40,42,46',
          b[:22] == [1, 2, 4, 5, 8, 10, 14, 15, 16, 21, 22, 25, 26, 28, 33, 34, 35, 36, 38, 40, 42, 46], b[:22])
    check('no_consecutive_sum: 23=5+8+10 is an interval sum, so the printed term 23 is a misprint', 23 not in b and b[3:6] == [5, 8, 10] and 5 + 8 + 10 == 23)
    r = [(round(b[n - 1] / n, 2), round(b[n - 1] / (n * math.log(n)), 2)) for n in (100, 1000, 2000)]
    check('no_consecutive_sum: b_n/n = 2.74, 3.17 (3.165), 3.43 and b_n/(n log n) = 0.60 (0.595), 0.46, 0.45 at n=100, 1000, 2000',
          (b[99], round(b[999] / 1000, 3), round(b[1999] / 2000, 2)) == (274, 3.165, 3.43) and [x[1] for x in r] == [0.59, 0.46, 0.45], (b[99], b[999], b[1999], r))
    if FULL:
        check('no_consecutive_sum (FULL): b_n/n = 3.66 and b_n/(n log n) = 0.44 at n=4000', (round(b[3999] / 4000, 2), round(b[3999] / (4000 * math.log(4000)), 2)) == (3.66, 0.44), b[3999])

    def valid(a):
        sa = set(a)
        for i in range(len(a)):
            s = a[i]
            for j in range(i + 1, len(a)):
                s += a[j]
                if s in sa:
                    return False
        return True
    blk1 = list(range(10, 20)); M2 = 200
    suff = set(); s = 0
    for x in reversed(blk1):
        s += x; suff.add(M2 + s)
    a = blk1 + [x for x in range(M2, 2 * M2) if x not in suff]
    check('no_consecutive_sum: block construction [10,20) and [200,400) minus 10 numbers: no term is a sum of consecutive terms; 200 terms below 400 (density 1/2)',
          valid(a) and len(a) == 200 and a[-1] == 399 and M2 > sum(blk1))
    check('no_consecutive_sum: without the deletions the construction fails (so they are needed)', not valid(blk1 + list(range(M2, 2 * M2))))


def _has_order(A, p, rng, budget=3000):
    """randomised DFS for an ordering of A with distinct partial sums mod p; True / False (exhausted) / None (budget)."""
    st = {'nodes': 0}

    def dfs(rem, s, seen):
        if not rem:
            return True
        st['nodes'] += 1
        if st['nodes'] > budget:
            return None
        cand = [a for a in rem if not (seen >> ((s + a) % p)) & 1]
        rng.shuffle(cand)
        for a in cand:
            t = (s + a) % p
            r = dfs(rem - {a}, t, seen | (1 << t))
            if r:
                return True
            if r is None:
                return None
        return False
    return dfs(frozenset(A), 0, 0)


def check_80_11_rearrangement():
    """p.95: Graham's rearrangement conjecture: distinct nonzero residues mod p can be ordered with distinct partial sums."""
    rng = random.Random(5)
    res = {}
    for p in (5, 7, 11, 13, 17):
        cnt = 0; bad = 0
        for mask in range(1, 1 << (p - 1)):
            A = [i + 1 for i in range(p - 1) if (mask >> i) & 1]
            small = False
            for u in range(2, p):                    # only the least mask of each class under multiplication by units
                m2 = 0
                for a in A:
                    m2 |= 1 << ((a * u) % p - 1)
                if m2 < mask:
                    small = True; break
            if small:
                continue
            cnt += 1
            ok = False
            for _ in range(200):
                r = _has_order(A, p, rng)
                if r:
                    ok = True; break
                if r is False:
                    break
            if not ok:
                bad += 1
        res[p] = (cnt, bad)
    check('rearrangement: true for every nonempty set of nonzero residues mod p, p=5,7,11,13,17 (4115 classes under dilation for p=17)',
          all(v[1] == 0 for v in res.values()) and res[17][0] == 4115, res)
    # an explicit instance: the full set mod 7
    check('rearrangement: e.g. the full set mod 7 in the order 1,3,2,6,4,5 has partial sums 1,4,6,5,2,0',
          [sum((1, 3, 2, 6, 4, 5)[:i]) % 7 for i in range(1, 7)] == [1, 4, 6, 5, 2, 0])


def check_80_11_erdos_heilbronn():
    """p.95: Erdos-Heilbronn (restricted sumsets) and White's 2k-1 theorem in cyclic groups."""
    ok = True
    for p in (5, 7, 11, 13, 17):
        for mask in range(1, 1 << p, 2):             # translate so that 0 is in A
            A = [i for i in range(p) if mask >> i & 1]; k = len(A)
            if k < 2:
                continue
            S = 0
            for i in range(k):
                for j in range(i + 1, k):
                    S |= 1 << ((A[i] + A[j]) % p)
            if bin(S).count('1') < min(p, 2 * k - 3):
                ok = False
    check('erdos_heilbronn: |{a_i+a_j: i<j}| >= min(p, 2k-3) for all sets of residues mod p, p<=17', ok)
    check('erdos_heilbronn: equality for an arithmetic progression', len({(a + b) % 17 for a in range(5) for b in range(a + 1, 5)}) == 7)
    okW = True; eq4 = []
    for m in range(2, 25):
        full = (1 << m) - 1

        def dfs(start, sums, k, A):
            nonlocal okW
            for a in range(start, m):
                if (sums >> ((m - a) % m)) & 1:
                    continue                           # a subset containing a would sum to 0
                s2 = sums | (((sums << a) | (sums >> (m - a))) & full)
                c = bin(s2).count('1') - 1             # distinct non-empty subset sums
                if c < 2 * (k + 1) - 1:
                    okW = False
                if c == 2 * (k + 1) - 1 and k + 1 >= 4:
                    eq4.append((m, A + [a]))
                dfs(a + 1, s2, k + 1, A + [a])
        dfs(1, 1, 0, [])
    check('erdos_heilbronn: White: k distinct elements of Z_m (m<=24) with no zero subset sum have at least 2k-1 distinct subset sums, with equality only for k<=3', okW and not eq4, eq4[:2])


def _zsf_max(m, allowed):
    """largest zero-sum-free set of distinct residues mod m inside `allowed`; returns (size, list of all maximum sets)."""
    full = (1 << m) - 1; st = {'best': 0, 'sets': []}

    def dfs(idx, sums, A):
        if len(A) > st['best']:
            st['best'] = len(A); st['sets'] = [A[:]]
        elif len(A) == st['best'] and A:
            st['sets'].append(A[:])
        if len(A) + len(allowed) - idx < st['best']:
            return
        for j in range(idx, len(allowed)):
            a = allowed[j]
            if (sums >> ((m - a) % m)) & 1:
                continue
            A.append(a); dfs(j + 1, sums | (((sums << a) | (sums >> (m - a))) & full), A); A.pop()
    dfs(0, 1, [])
    return st['best'], st['sets']


def check_80_11_zero_sum_free():
    """p.95: a(m) = largest set of distinct residues mod m with no zero subset sum (Selfridge; Devitt-Lam)."""
    top = 44 if FULL else 36
    a = {m: _zsf_max(m, list(range(1, m)))[0] for m in range(2, top + 1)}
    check('zero_sum_free: a(m) for m=2..32', [a[m] for m in range(2, 33)] == [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [a[m] for m in range(2, 33)])
    check('zero_sum_free: a(33)=7, a(34)=a(35)=a(36)=8', [a[m] for m in (33, 34, 35, 36)] == [7, 8, 8, 8])
    form = lambda m: (math.isqrt(8 * m + 9) - 1) // 2
    diff = {m: a[m] - form(m) for m in a}
    check('zero_sum_free: a(m)=[(-1+sqrt(8m+9))/2] for m<=36 except m=2,3,5 (one less) and m=25,26,34 (one more)',
          [m for m in diff if diff[m] == -1] == [2, 3, 5] and [m for m in diff if diff[m] == 1 and m <= 36] == [25, 26, 34] and all(abs(x) <= 1 for x in diff.values()), {m: x for m, x in diff.items() if x})
    if FULL:
        check('zero_sum_free (FULL): a(37..41)=8, a(42)=9, a(43)=8, a(44)=9; exceptions to the formula up to 44: 2,3,5 and 25,26,34,42',
              [a[m] for m in range(37, 45)] == [8, 8, 8, 8, 8, 9, 8, 9] and [m for m in diff if diff[m] == 1] == [25, 26, 34, 42] and [m for m in diff if diff[m] == -1] == [2, 3, 5], [a[m] for m in range(37, 45)])

    def selfridge(p):
        t = form(p); S = [p - 2, 1] + list(range(3, t + 1)); sums = 1
        for x in S:
            if sums >> ((p - x) % p) & 1:
                return False
            sums |= ((sums << x) | (sums >> (p - x))) & ((1 << p) - 1)
        return len(set(S)) == t
    ps = [p for p in _c9_primes_upto(43 if FULL else 31) if p >= 7]
    check('zero_sum_free: Selfridge\'s set {-2,1,3,4,...,t}, t=[(-1+sqrt(8p+9))/2], is zero-sum-free of maximum size a(p) for the primes 7<=p<=%d' % ps[-1], all(selfridge(p) and a[p] == form(p) for p in ps))
    check('zero_sum_free: the formula is the size of Selfridge\'s set: largest t with t(t+1)/2 <= m+1', all(form(m) == max(t for t in range(1, 60) if t * (t + 1) // 2 <= m + 1) for m in range(2, 200)))
    nu = {}
    for m in range(4, 37):
        non = [x for x in range(1, m) if math.gcd(x, m) > 1]
        if non:
            r = _zsf_max(m, non)
            if r[0] == a[m]:
                nu[m] = r[1]
    check('zero_sum_free: a maximum set without units exists, for m<=36, exactly when m=12,18,24,30', sorted(nu) == [12, 18, 24, 30], sorted(nu))
    check('zero_sum_free: for m=12 exactly the four sets +-{3,4,6,10}, +-{4,6,9,10}; for m=18 e.g. {2,3,6,8,14}',
          sorted(map(tuple, nu[12])) == [(2, 3, 6, 8), (2, 6, 8, 9), (3, 4, 6, 10), (4, 6, 9, 10)] and [2, 3, 6, 8, 14] in nu[18])


def check_80_11_polynomial_summand():
    """pp.95-96: can {f(1), f(2), ...} be a direct summand of Z?"""
    def maxT(D, L):
        st = {'best': []}

        def ext(T, start):
            if len(T) > len(st['best']):
                st['best'] = T[:]
            for x in range(start, L + 1):
                if all((x - t) not in D for t in T):
                    T.append(x); ext(T, x + 1); T.pop()
        ext([0], 1)
        return st['best']
    sq = [k * k for k in range(1, 400)]
    D = {b - a for a in sq for b in sq if b > a}
    check('polynomial_summand: differences of two positive squares = odd numbers >=3 and multiples of 4 that are >=8 (below 300)',
          all((n in D) == ((n % 2 == 1 and n >= 3) or (n % 4 == 0 and n >= 8)) for n in range(1, 300)))
    T = maxT(D, 80)
    check('polynomial_summand: a set T in [0,80] with T-T avoiding them has at most 4 elements ({0,2,4,6})', len(T) == 4 and T == [0, 2, 4, 6], T)
    tri = [k * (k + 1) // 2 for k in range(1, 700)]
    D2 = {b - a for a in tri for b in tri if b > a}
    check('polynomial_summand: every n>=2 is a difference of two triangular numbers (n<300), so |T|<=2', all(n in D2 for n in range(2, 300)) and 1 not in D2 and len(maxT(D2, 140)) == 2)
    cu = [k ** 3 for k in range(1, 100)]
    D3 = sorted({b - a for a in cu for b in cu if b > a and b - a < 100})
    check('polynomial_summand: differences of two positive cubes below 100 are only 7,19,26,37,56,61,63,91,98', D3 == [7, 19, 26, 37, 56, 61, 63, 91, 98], D3)


def check_80_11_factorial_residues():
    """p.96: |{k! mod p: 1<=k<p}|/p against 1-1/e."""
    out = []
    for lo, cnt in ((10 ** 3, 8), (10 ** 4, 8), (10 ** 5, 8)) + (((10 ** 6, 3),) if FULL else ()):
        ps = [p for p in range(lo, lo + 400) if _c9_is_prime(p)][:cnt]; rs = []
        for p in ps:
            seen = set(); f = 1
            for k in range(1, p):
                f = f * k % p; seen.add(f)
            rs.append(len(seen) / p)
        out.append((round(sum(rs) / len(rs), 4), round(max(rs) - min(rs), 4)))
    check('factorial_residues: mean |S_p|/p over the first 8 primes after 1e3, 1e4, 1e5: 0.6319, 0.6329, 0.6326 (1-1/e=0.6321)',
          [o[0] for o in out[:3]] == [0.6319, 0.6329, 0.6326] and round(1 - 1 / math.e, 4) == 0.6321, out)
    check('factorial_residues: the spread max-min falls from 0.048 to 0.003', out[0][1] == 0.0481 and out[2][1] <= 0.003, [o[1] for o in out])
    if FULL:
        check('factorial_residues (FULL): first 3 primes after 1e6: mean 0.6324, spread 0.0006', out[3] == (0.6324, 0.0006), out[3])


def check_80_11_two_to_n():
    """p.96: Graham's conjecture: 2^n = k (mod n) infinitely often for every k != 1."""
    n0 = 4700063497
    check('two_to_n: 2^n = 3 (mod n) for n=4700063497 = 19*47*5263229 (all prime)', pow(2, n0, n0) == 3 and 19 * 47 * 5263229 == n0 and _c9_is_prime(5263229))
    check('two_to_n: 2^n != 1 (mod n) for 1<n<=1e5', all(pow(2, n, n) != 1 for n in range(2, 10 ** 5 + 1)))
    N = 2300000 if FULL else 300000
    least = {}
    for n in range(2, N):
        r = pow(2, n, n)
        for k in (r, r - n):
            if -12 <= k <= 12 and n > abs(k) and k not in least:
                least[k] = n
    exp = {2: 3, 4: 6, 5: 19147, 6: 10669, 7: 25, 8: 9, 10: 18, 11: 262279, 12: 3763,
           -1: 3, -2: 6, -3: 5, -4: 20, -5: 7, -6: 10, -7: 15, -8: 12, -9: 11, -10: 14, -11: 13, -12: 28}
    check('two_to_n: least n>|k| with 2^n = k (mod n), |k|<=12 (k=3, 9 apart): 3, 6, 19147, 10669, 25, 9, 18, 262279, 3763 and 3,6,5,20,7,10,15,12,11,14,13,28 for k=-1..-12',
          all(least.get(k) == v for k, v in exp.items()), {k: least.get(k) for k in sorted(exp)})
    check('two_to_n: no n with 1<n<%d has 2^n = 3 (mod n); 2^n = 9 (mod n) at n=2228071' % N, 3 not in least and pow(2, 2228071, 2228071) == 9 and (9 not in least or FULL))
    if FULL:
        check('two_to_n (FULL): 2228071 is the least n>9 for k=9, and k=3 has no solution below 2.3e6', least.get(9) == 2228071 and 3 not in least, least.get(9))
    check('two_to_n: k=-1: 2^n = -1 (mod n) for n=3^j, j<=7', all(pow(2, 3 ** j, 3 ** j) == 3 ** j - 1 for j in range(1, 8)))
    ok = True; cnt = 0
    for i in range(1, 9):
        io = i
        while io % 2 == 0:
            io //= 2
        o = 1
        if io > 1:
            x = 2 % io
            while x != 1:
                x = x * 2 % io; o += 1
        for p in _c9_primes_upto(400):
            if p > 2 ** i and (p - 1) % o == 0 and i % p:
                cnt += 1
                if pow(2, i * p, i * p) != 2 ** i:
                    ok = False
    check('two_to_n: k=2^i: 2^n = 2^i (mod n) for n=ip, p>2^i prime, p = 1 mod ord(2 mod odd part of i) (i<=8, p<400: %d cases)' % cnt, ok and cnt > 300)


def check_80_11_newman_chung_graham():
    """p.96 and Added in proof (iii), p.107: Newman's question; the Chung-Graham constant alpha_0."""
    F = [0, 1]
    for _ in range(120):
        F.append(F[-1] + F[-2])
    a0 = 1 + sum(Fr(1, F[2 * k]) for k in range(1, 50))
    check('newman: alpha_0 = 1+sum 1/F_{2k} = 2.5353705088...', abs(float(a0) - 2.5353705088) < 1e-9, float(a0))
    check('newman: alpha_0 > sqrt 5 = 2.2360680, so 1/(alpha_0 n) < 1/(n sqrt 5): the Chung-Graham bound implies the printed inequality', float(a0) > math.sqrt(5) and abs(math.sqrt(5) - 2.236068) < 1e-6)
    check('newman: 1/alpha_0 = 0.39441967', abs(1 / float(a0) - 0.39441967) < 1e-8)
    from decimal import Decimal, getcontext
    getcontext().prec = 60
    tau = (Decimal(5).sqrt() - 1) / 2

    def dist(n):
        x = tau * n; fr = x - int(x)
        return min(fr, 1 - fr)
    vals = [float(n * dist(n)) for n in range(1, 3000)]
    check('newman: for x_k={k tau}: inf_n n||n tau|| = (3-sqrt 5)/2 = 0.381966, attained at n=1', abs(min(vals) - (3 - math.sqrt(5)) / 2) < 1e-12 and vals.index(min(vals)) == 0)
    check('newman: 0.381966 = 1/2.618 < 1/alpha_0: the golden-ratio sequence is not extremal', (3 - math.sqrt(5)) / 2 < 1 / float(a0) and abs(2 / (3 - math.sqrt(5)) - 2.618034) < 1e-6)
    # |x_{m+1}-x_m| takes the values tau and 1-tau; the smaller one occurs for infinitely many m
    xs = [float(tau * k - int(tau * k)) for k in range(1, 2000)]
    d1 = sorted({round(abs(xs[i + 1] - xs[i]), 9) for i in range(len(xs) - 1)})
    check('newman: |x_{m+1}-x_m| takes exactly the values 0.381966 and 0.618034 for x_k={k tau}', d1 == [0.381966011, 0.618033989], d1)
    fib = [F[k] for k in range(3, 30)]
    lim = [float(n * dist(n)) for n in fib]
    check('newman: along Fibonacci n, n||n tau|| -> 1/sqrt 5 = 0.4472 (Hurwitz), alternately from both sides', abs(lim[-1] - 1 / math.sqrt(5)) < 1e-6 and (lim[-1] - 1 / math.sqrt(5)) * (lim[-2] - 1 / math.sqrt(5)) < 0)


def check_80_11_affine_splitting():
    """p.96: T: x -> a_1x+b_1, ..., a_rx+b_r with sum 1/a_i > 1; and the cut identity at sum 1/a_i = 1."""
    maps = [(2, 0), (2, 1), (3, 0)]
    lo, hi = 1.0, 10.0
    for _ in range(100):
        mid = (lo + hi) / 2
        if sum(a ** -mid for a, b in maps) > 1:
            lo = mid
        else:
            hi = mid
    s = lo; C = 1 + max(b for a, b in maps); B = (C ** s / (s - 1)) ** (1 / (s - 1))
    check('affine_splitting: for x->2x, 2x+1, 3x: s=1.3646, C=2, bound B<213.1', round(s, 4) == 1.3646 and C == 2 and round(B, 1) == 213.1, (s, B))
    rng = random.Random(1)
    leaves = [(1, 1)]
    for _ in range(200):
        x, P = leaves.pop(rng.randrange(len(leaves)))
        for a, b in maps:
            leaves.append((a * x + b, P * a))
    check('affine_splitting: Kraft identity sum P^-s = 1 on a random tree with 401 leaves, and value <= C*P', len(leaves) == 401 and abs(sum(P ** -s for x, P in leaves) - 1) < 1e-9 and all(x <= C * P for x, P in leaves))
    # forced expansion: one of two equal leaves, or (if all are distinct) the least leaf
    steps = 10 ** 5 if FULL else 20000
    cnt = Counter({1: 1}); heap = [1]; dups = set(); recs = []; best = 0; snaps = {}
    for st in range(steps):
        if dups:
            x = min(dups)
        else:
            while cnt[heap[0]] == 0:
                heapq.heappop(heap)
            x = heap[0]
            if x > best:
                best = x; recs.append(x); snaps[x] = sorted(k for k, v in cnt.items() if v)
        cnt[x] -= 1
        if cnt[x] <= 1:
            dups.discard(x)
        for a, b in maps:
            y = a * x + b
            if cnt[y] == 0:
                heapq.heappush(heap, y)
            cnt[y] += 1
            if cnt[y] >= 2:
                dups.add(y)
    check('affine_splitting: the forced expansion reaches distinct leaves with minimum 1, 2, 3 ({2,3,6,7,9}, {3,4,5,6,7,9,12,13,18}) and never again in %d steps' % steps,
          recs == [1, 2, 3] and snaps[2] == [2, 3, 6, 7, 9] and snaps[3] == [3, 4, 5, 6, 7, 9, 12, 13, 18] and len(dups) > 0, (recs, len(dups)))

    def cut(maps, X):
        out = []; stack = [(1, 1)]
        while stack:
            v, P = stack.pop()
            if P >= X:
                out.append((v, P)); continue
            for a, b in maps:
                stack.append((a * v + b, P * a))
        return out
    exp = {((2, 0), (3, 2), (6, 3)): [0.75, 0.70, 0.66, 0.60], ((2, 1), (3, 0), (6, 2)): [0.66, 0.64, 0.61, 0.60], ((2, 1), (3, 1), (6, 1)): [0.39, 0.31, 0.24, 0.19]}
    Xs = (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6) if FULL else (10 ** 3, 10 ** 4, 10 ** 5)
    ok = True; got = {}
    for mp, e in exp.items():
        fr = []
        for X in Xs:
            L = cut(mp, X); Cm = 1 + max(b for a, b in mp); am = max(a for a, b in mp)
            if abs(sum(Fr(1, P) for v, P in L) - 1) != 0 or not (X <= len(L) < am * X) or max(v for v, P in L) >= Cm * am * X:
                ok = False
            fr.append(round(len({v for v, P in L}) / len(L), 2))
        got[mp] = fr
        if fr != e[:len(Xs)]:
            ok = False
    check('affine_splitting: reciprocal sum 1: the cut {P>=X} has sum 1/P = 1, between X and a_max X leaves, all values < C a_max X; proportions of distinct values as quoted', ok, got)


def check_80_11_graham_pollak():
    """p.96: a_1=1, a_{n+1}=[sqrt2 (a_n+1/2)]; d_n = a_{2n+1}-2a_{2n-1} are the binary digits of sqrt 2."""
    a = [1]
    for _ in range(700):
        x = a[-1]
        a.append(math.isqrt(2 * x * x + 2 * x))      # [sqrt2 (x+1/2)] = [sqrt(2x^2+2x+1/2)] = [sqrt(2x(x+1))]
    check('graham_pollak: a_n = 1,2,3,4,6,9,13,19,27,38,54,77', a[:12] == [1, 2, 3, 4, 6, 9, 13, 19, 27, 38, 54, 77])
    from decimal import Decimal, getcontext
    getcontext().prec = 50
    r2 = Decimal(2).sqrt()
    check('graham_pollak: [sqrt2 (x+1/2)] = [sqrt(2x(x+1))] for x<=20000 (so the monograph\'s recurrence is that of 1970_02)',
          all(int(r2 * (Decimal(x) + Decimal(1) / 2)) == math.isqrt(2 * x * x + 2 * x) for x in range(1, 20001)))
    digs = [a[2 * n] - 2 * a[2 * n - 2] for n in range(1, 301)]
    bits = bin(math.isqrt(2 << 800))[2:]
    check('graham_pollak: d_n is the n-th binary digit of sqrt 2 = 1.0110101000001001111... for n<=300', all(digs[i] == int(bits[i]) for i in range(300)) and bits[:20] == '10110101000001001111', bits[:20])
    check('graham_pollak: the printed expansion 1.01101000... is wrong in the 7th binary place', bits[1:9] == '01101010' and '01101000' != bits[1:9] and bits[7] == '1')


# ==============================================================================================
# 1980_11 chapter 10 (remarks on an earlier paper), references, 1979_09 -- fragment written by a forked reader
# ==============================================================================================
import sys, math, time, bisect, itertools
from fractions import Fraction as Fr
from collections import defaultdict

sys.setrecursionlimit(100000)
_c10_FAILS = []




def _c10_primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b'\0\0'
    for i in range(2, int(n ** .5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def _c10_lpf_sieve(n):
    l = list(range(n + 1))
    for i in range(2, int(n ** .5) + 1):
        if l[i] == i:
            for j in range(i * i, n + 1, i):
                if l[j] == j:
                    l[j] = i
    return l


def is_prime_mr(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def maxset(arr, add, state0, free=0):
    """largest subset of arr with a hereditary property; add(state, S, a) returns the new
    state or None if S+[a] violates the property."""
    best = [0, None]

    def dfs(i, S, st):
        if len(S) + len(arr) - i <= best[0]:
            return
        if i == len(arr):
            best[0] = len(S)
            best[1] = list(S)
            return
        a = arr[i]
        st2 = add(st, S, a)
        if st2 is not None:
            S.append(a)
            dfs(i + 1, S, st2)
            S.pop()
        dfs(i + 1, S, st)
    dfs(0, [], state0)
    return best[0] + free, best[1]


# ---------------------------------------------------------------- Problem 3 (p.97)
def check_80_11_p03_power_products():
    pi = lambda x: len(_c10_primes_upto(x))

    def add(st, S, a):
        T = S + [a]
        P = 1
        for u in T:
            P *= u
        return 0 if all((P // u) % u != 0 for u in T) else None
    vals = [maxset(list(range(2, x + 1)), add, 0)[0] for x in range(2, 25)]
    check('p03: largest set in [2,x] with no term dividing the product of the others = pi(x), x<=24',
          vals == [pi(x) for x in range(2, 25)], vals)

    def expvec(n, ps):
        v = []
        for p in ps:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            v.append(e)
        return v

    def rank(rows):
        rows = [[Fr(v) for v in r] for r in rows]
        rk = 0
        for c in range(len(rows[0])):
            piv = next((r for r in range(rk, len(rows)) if rows[r][c] != 0), None)
            if piv is None:
                continue
            rows[rk], rows[piv] = rows[piv], rows[rk]
            for r in range(len(rows)):
                if r != rk and rows[r][c] != 0:
                    f = rows[r][c] / rows[rk][c]
                    rows[r] = [a - f * b for a, b in zip(rows[r], rows[rk])]
            rk += 1
        return rk
    ok = True
    for x in (10, 30, 60):
        ps = _c10_primes_upto(x)
        ok &= rank([expvec(n, ps) for n in range(2, x + 1)]) == len(ps)
    check('p03: exponent vectors of 2..x have rank pi(x) (so at most pi(x) multiplicatively independent integers), x=10,30,60', ok)


# ---------------------------------------------------------------- Problem 4 (p.97)
def _isolated_exists(a, b, lpf):
    # m in [a,b] is prime to all the others iff lpf(m) > max(m-a, b-m)
    for m in range(a, b + 1):
        l = lpf[m] if m > 1 else 10 ** 9
        if l > m - a and l > b - m:
            return True
    return False


def check_80_11_p04_pillai():
    N = 330000
    lpf = _c10_lpf_sieve(N + 100)
    ok = all(_isolated_exists(a, a + k - 1, lpf) for k in range(2, 17) for a in range(2, 30033))
    check('p04: every block of k<=16 consecutive integers has a member prime to all the others (a full period of starts)', ok)
    first = {}
    for k in range(17, 25):
        for a in range(2, N - k):
            if not _isolated_exists(a, a + k - 1, lpf):
                first[k] = a
                break
    check('p04: first block of k consecutive integers with no such member, k=17..24',
          first == {17: 2184, 18: 27829, 19: 27828, 20: 87890, 21: 87890, 22: 171054, 23: 171054, 24: 323510}, first)


def _bad_numbers(N):
    """isbad[m]=1 iff m lies in a block of consecutive integers none of which is prime to
    all the others (such a block contains no prime, by Bertrand)."""
    lpf = _c10_lpf_sieve(N + 200)
    isbad = bytearray(N + 201)
    ps = [p for p in range(2, N + 200) if lpf[p] == p]
    for q, q2 in zip(ps, ps[1:]):
        if q2 - q < 18:
            continue
        lo, hi = q + 1, q2 - 1
        for a in range(lo, hi - 15):
            reach = a - 1
            for b in range(a, hi + 1):
                l = lpf[b]
                if b - l < a and b + l - 1 > reach:
                    reach = b + l - 1
                if reach < b and b - a + 1 >= 17:
                    for m in range(a, b + 1):
                        isbad[m] = 1
    return isbad


def check_80_11_p04_good_numbers():
    N = 10 ** 6
    isbad = _bad_numbers(N)
    counts = [sum(isbad[:10 ** e + 1]) for e in (4, 5, 6)]
    check('p04: numbers that are not good up to 10^4, 10^5, 10^6', counts == [17, 125, 1954], counts)
    bads = [m for m in range(N + 1) if isbad[m]]
    check('p04: the first not-good numbers are 2184..2200 (among them 2187=3^7 and 2197=13^3)', bads[:17] == list(range(2184, 2201)))
    ps = _c10_primes_upto(1000)
    check('p04: 9 and every prime square below 10^6 is good', not isbad[9] and not any(isbad[p * p] for p in ps))
    bad = []
    for p in _c10_primes_upto(3000):
        if p < 3:
            continue
        if not (any(is_prime_mr(m) for m in range(p * p - p + 1, p * p)) and any(is_prime_mr(m) for m in range(p * p + 1, p * p + p))):
            bad.append(p)
    check('p04: Oppermann at prime squares: primes in (p^2-p,p^2) and (p^2,p^2+p) for all primes 3<=p<3000', bad == [], bad)


# ---------------------------------------------------------------- Problems 5, 6, 7 (pp.97-98)
def _beta(n):
    t = n
    while True:
        def dfs(last, cnt, mask):
            if cnt == n:
                return True
            for a in range(last - 1, 0, -1):
                if a < n - cnt:
                    break
                if mask & (mask << a) == 0:
                    if dfs(a, cnt + 1, mask | (mask << a)):
                        return True
            return False
        if dfs(t, 1, 1 | (1 << t)):
            return t
        t += 1


def check_80_11_p05_p06_p07_products():
    pi = lambda x: len(_c10_primes_upto(x))

    def add5(st, S, a):       # no term divides the product of two others
        for i, u in enumerate(S):
            for v in S[i + 1:]:
                if (u * v) % a == 0:
                    return None
        for u in S:
            for v in S:
                if v != u and (a * v) % u == 0:
                    return None
        return 0
    r5 = [maxset(list(range(2, x + 1)), add5, 0)[0] for x in range(4, 31)]
    check('p05: max k (no a_i divides a product of two others) equals pi(x) for 4<=x<=29 and pi(30)+1 at x=30',
          [r - pi(x) for r, x in zip(r5, range(4, 31))] == [0] * 26 + [1], r5)

    def add6(st, S, a):       # all products a_i a_j (i<j) distinct; st = frozenset of products
        new = set()
        for u in S:
            p = u * a
            if p in st or p in new:
                return None
            new.add(p)
        return st | new
    r6 = [maxset(list(range(1, x + 1)), add6, frozenset())[0] for x in range(4, 25)]
    check('p06: max k (pair products distinct, 1 allowed) for x=4..24',
          r6 == [4, 5, 5, 6, 6, 7, 7, 8, 9, 10, 10, 10, 11, 12, 12, 13, 13, 13, 14, 15, 15], r6)
    check('p06: excess over pi(x) for x=4..24', [r - pi(x) for r, x in zip(r6, range(4, 25))] ==
          [2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6])
    B = [_beta(n) for n in range(1, 7)]
    check('p07: beta(1..6) = 1,2,4,7,13,24', B == [1, 2, 4, 7, 13, 24], B)

    def dss(S):
        m = 1
        for a in S:
            if m & (m << a):
                return False
            m |= m << a
        return True
    check('p07: {6,9,11,12,13} has distinct subset sums', dss([6, 9, 11, 12, 13]))

    def add7(st, S, a):       # all subset products distinct; st = frozenset of subset products
        new = {p * a for p in st}
        if new & st:
            return None
        return st | new

    def ep(x):                # size of the Erdos-Posa set
        tot = 0
        for p in _c10_primes_upto(x):
            n = 0
            while n < len(B) and p ** B[n] <= x:
                n += 1
            tot += n
        return tot
    ok = True
    r7 = []
    for x in range(4, 23):
        ps = _c10_primes_upto(x)
        free = [p for p in ps if 2 * p > x]
        arr = [n for n in range(2, x + 1) if n not in free]
        b = maxset(arr, add7, frozenset([1]), free=len(free))[0]
        r7.append(b)
        ok &= b == ep(x)
    check('p07: the Erdos-Posa set is a largest set with distinct subset products for every 4<=x<=22', ok, r7)
    x = 10 ** 6
    check('p07: pi(sqrt x) = 168 is smaller than (x/log x)^(1/2) = 269 at x=10^6 (the printed error term swallows the second main term)',
          len(_c10_primes_upto(1000)) == 168 and 268 < (x / math.log(x)) ** .5 < 270)


# ---------------------------------------------------------------- Problem 13 (p.99)
def check_80_11_p09_cross_products():
    """A = integers <= n with no prime factor > n/log n, B = primes in (n/log n, n]:
    all products ab distinct, |A||B| = (1-o(1)) n^2/log n."""
    out = []
    for n in (3000, 100000):
        y = n / math.log(n)
        ps = _c10_primes_upto(n)
        B = [p for p in ps if p > y]
        big = bytearray(n + 1)
        for p in B:
            for m in range(p, n + 1, p):
                big[m] = 1
        A = [a for a in range(1, n + 1) if not big[a]]
        if n == 3000:
            prods = set()
            for a in A:
                for b in B:
                    prods.add(a * b)
            check('p09: n=3000: the products ab (a with no prime factor > n/log n, b a prime in (n/log n, n]) are all distinct',
                  len(prods) == len(A) * len(B), (len(A), len(B)))
        out.append(round(len(A) * len(B) / (n * n / math.log(n)), 3))
    check('p09: |A||B| / (n^2/log n) = 0.717, 0.782 for n = 3000, 10^5', out == [0.717, 0.782], out)


def check_80_11_p35_squares_density():
    """A = {n = 1 mod q}, q = 15015: Schnirelmann density 1/q, while A + squares lies in
    1008 residue classes mod q (density 0.0671 = q^(-0.281))."""
    q = 3 * 5 * 7 * 11 * 13
    res = {(1 + x * x) % q for x in range(1, q + 1)}
    check('p35: 1 + x^2 takes 1008 residues mod 15015; 1008/15015 = 0.0671 = 15015^(-0.281)',
          len(res) == 1008 and round(len(res) / q, 4) == 0.0671 and round(-math.log(len(res) / q) / math.log(q), 3) == 0.281,
          (len(res), len(res) / q, -math.log(len(res) / q) / math.log(q)))
    N = 20 * q
    A = range(1, N + 1, q)
    inS = bytearray(N + 1)
    for a in A:
        x = 1
        while a + x * x <= N:
            inS[a + x * x] = 1
            x += 1
    cnt = sum(inS)
    check('p35: up to 20q the set A + squares has density below 0.0671, far above q^(-3/4) = 0.00074',
          cnt / N < 0.0671 and cnt / N > q ** -0.75 and round(q ** -0.75, 5) == 0.00074, (cnt / N, q ** -0.75))


def _p13(n, allow_one=True):
    arr = list(range(2, n + 1))
    best = [Fr(1) if allow_one else Fr(0), [1] if allow_one else []]
    suf = [Fr(0)] * (len(arr) + 1)
    for i in range(len(arr) - 1, -1, -1):
        suf[i] = suf[i + 1] + Fr(1, arr[i])

    def dfs(i, S, s):
        if s > best[0]:
            best[0] = s
            best[1] = list(S)
        if i == len(arr) or s + suf[i] <= best[0]:
            return
        a = arr[i]
        if all(a * b // math.gcd(a, b) > n for b in S):
            S.append(a)
            dfs(i + 1, S, s + Fr(1, a))
            S.pop()
        dfs(i + 1, S, s)
    dfs(0, [], Fr(0))
    return best


def check_80_11_p13_lcm():
    res = {n: _p13(n) for n in range(1, 37)}
    exc = {n: r[0] for n, r in res.items() if r[0] != 1}
    check('p13: max of sum 1/a_i (a_i<=n, pairwise lcm > n) is 1 for all n<=36 except 31/30 at n=5 and 4699/4620 at n=11',
          exc == {5: Fr(31, 30), 11: Fr(4699, 4620)}, exc)
    check('p13: extremal sets {2,3,5} and {3,4,5,7,11}', res[5][1] == [2, 3, 5] and res[11][1] == [3, 4, 5, 7, 11])
    b = _p13(30, allow_one=False)
    check('p13: without the set {1} the maximum at n=30 is 0.957 < 1', abs(float(b[0]) - 0.95705) < 1e-4, (float(b[0]), b[1]))


# ---------------------------------------------------------------- Problem 15 (p.99)
def check_80_11_p15_block_divisor():
    def f(n):
        k = 1
        while True:
            block = range(n, n + k + 1)
            P = 1
            for m in block:
                P *= m
            if any((P // m) % m == 0 for m in block):
                return k
            k += 1
    vals = [f(n) for n in range(1, 3001)]
    check('p15: f(1..12) = 1,2,3,4,4,3,5,4,5,5,5,4', vals[:12] == [1, 2, 3, 4, 4, 3, 5, 4, 5, 5, 5, 4], vals[:12])
    rec = []
    mx = 0
    for n, v in enumerate(vals, 1):
        if v > mx:
            mx = v
            rec.append((n, v))
    check('p15: record values of f(n), n<=3000: 20 records from (1,1) to (1808,25),(2053,26),(2113,29)',
          rec == [(1, 1), (2, 2), (3, 3), (4, 4), (7, 5), (13, 7), (26, 8), (50, 10), (106, 11), (146, 14), (361, 16), (456, 17),
                  (541, 18), (651, 20), (902, 21), (1028, 22), (1236, 24), (1808, 25), (2053, 26), (2113, 29)], rec)


# ---------------------------------------------------------------- Problem 26 (p.100)
def check_80_11_p26_pair_sum_primes():
    N, PR = 120, 40

    def max_clique(adj):
        best = []

        def bk(R, P):
            nonlocal best
            if len(R) > len(best):
                best = list(R)
            if len(R) + len(P) <= len(best):
                return
            for v in sorted(P):
                bk(R + [v], {u for u in P if u > v and u in adj[v]})
        bk([], set(adj))
        return best
    ps = _c10_primes_upto(PR)
    b1 = []
    b2 = []
    for i, p in enumerate(ps):
        for q in [None] + ps[i + 1:]:
            S = set()
            x = 1
            while x <= 2 * N:
                y = x
                while y <= 2 * N:
                    S.add(y)
                    if q is None:
                        break
                    y *= q
                x *= p
            S.discard(1)
            adj = {a: {b for b in range(1, N + 1) if b != a and a + b in S} for a in range(1, N + 1)}
            c = max_clique(adj)
            if q is None:
                if len(c) > len(b1):
                    b1 = c
            elif len(c) > len(b2):
                b2 = c
    check('p26: in [1,120] at most 2 integers have all pair sums powers of one prime (<=37)', len(b1) == 2, b1)
    check('p26: in [1,120] at most 4 integers have all pair sums composed of two primes (<=37), e.g. {1,5,7,11}', len(b2) == 4, b2)


# ---------------------------------------------------------------- Problem 31 (pp.100-101)
def check_80_11_p31_conway_guy():
    u = [0, 1]
    for n in range(1, 70):
        r = int(math.floor(math.sqrt(2 * n) + 0.5))
        u.append(2 * u[n] - u[n - r])
    check('p31: Conway-Guy numbers 1,2,4,7,13,24,44,84,161,309', u[1:11] == [1, 2, 4, 7, 13, 24, 44, 84, 161, 309])
    check('p31: least n with u_{n+2} < 2^n is 21 (u_23 = 2095003 < 2^21 = 2097152 < ... while u_22 = 1051905 > 2^20)',
          min(n for n in range(1, 60) if u[n + 2] < 2 ** n) == 21 and u[23] == 2095003 and u[22] == 1051905)
    check('p31: u_{n+2} < 2^n for all 21<=n<=60, and u_{n+3} < 2^n for no n<=60',
          all(u[n + 2] < 2 ** n for n in range(21, 61)) and not any(u[n + 3] < 2 ** n for n in range(1, 61)))
    S = [u[23] - u[i] for i in range(23)]
    m = 1
    ok = True
    for a in S:
        if m & (m << a):
            ok = False
            break
        m |= m << a
    check('p31: the 23 numbers u_23 - u_i (i<23), all below 2^21, have distinct subset sums', ok and max(S) < 2 ** 21)


def check_80_11_p31_sidon():
    def golomb(k, L):
        def dfs(marks, diffs, last):
            if len(marks) == k - 1:
                nd = [L - x for x in marks]
                return len(set(nd)) == len(nd) and not (set(nd) & diffs)
            need = k - 1 - len(marks)
            for x in range(last + 1, L - need * (need + 1) // 2 + 1):
                s = {x - y for y in marks}
                if s & diffs:
                    continue
                if dfs(marks + [x], diffs | s, x):
                    return True
            return False
        return dfs([0], set(), 0)
    G = {1: 0}
    for k in range(2, 10):
        L = G[k - 1] + 1
        while not golomb(k, L):
            L += 1
        G[k] = L
    check('p31: shortest intervals holding a k-element set with distinct pair sums have lengths 1,2,4,7,12,18,26,35,45 (k=1..9)',
          [G[k] + 1 for k in range(1, 10)] == [1, 2, 4, 7, 12, 18, 26, 35, 45])
    ex = [round(k - math.sqrt(G[k] + 1), 3) for k in range(2, 10)]
    check('p31: f(x) - sqrt(x) at these x: 0.586, 1.0, 1.354, 1.536, 1.757, 1.901, 2.084, 2.292',
          ex == [0.586, 1.0, 1.354, 1.536, 1.757, 1.901, 2.084, 2.292], ex)


def check_80_11_p31_sidon_cyclic():
    """Least modulus n for which an optimal Sidon set of [1,x] (optimal Golomb ruler) still has
    all differences distinct mod n: k(k-1)+1 (a perfect difference set) for k<=6, but 2L+1 for k=8,9."""
    def rulers(k, L):
        out = []

        def dfs(marks, diffs):
            if len(marks) == k - 1:
                nd = {L - x for x in marks}
                if len(nd) == len(marks) and not (nd & diffs):
                    out.append(marks + [L])
                return
            need = k - 1 - len(marks)
            for x in range(marks[-1] + 1, L - need * (need + 1) // 2 + 1):
                sd = {x - y for y in marks}
                if sd & diffs:
                    continue
                dfs(marks + [x], diffs | sd)
        dfs([0], set())
        return out

    def least_mod(A):
        k = len(A)
        n = k * (k - 1) + 1
        while len({(a - b) % n for a in A for b in A if a != b}) < k * (k - 1):
            n += 1
        return n
    L = {3: 3, 4: 6, 5: 11, 6: 17, 7: 25, 8: 34, 9: 44}
    best = {k: min(least_mod(r) for r in rulers(k, L[k])) for k in L}
    check('p31: least cyclic modulus of an optimal k-element Sidon set of an interval: 7,13,21,31,49,69,89 for k=3..9',
          [best[k] for k in range(3, 10)] == [7, 13, 21, 31, 49, 69, 89], best)
    check('p31: it equals k(k-1)+1 for k=3..6 (perfect difference sets) and the trivial 2L+1 for k=8,9',
          all(best[k] == k * (k - 1) + 1 for k in range(3, 7)) and all(best[k] == 2 * L[k] + 1 for k in (8, 9)))


# ---------------------------------------------------------------- Problem 39 (p.102)
def check_80_11_p39_sumfree_reciprocals():
    def sumfree(S):
        for a in S:
            m = 1
            for b in S:
                if b != a:
                    m |= m << b
            if (m >> a) & 1:
                return False
        return True
    A = [1, 2, 4, 10, 19, 28, 37, 46, 55]
    B = [1, 2, 4] + list(range(11, 102, 10))
    check('p39: {1,2,4,10,19,28,37,46,55}: no term is a sum of other terms, reciprocal sum 2.00529 > 2',
          sumfree(A) and abs(sum(1 / a for a in A) - 2.00529) < 1e-5)
    check('p39: {1,2,4,11,21,...,101}: no term is a sum of other terms, reciprocal sum 2.0285',
          sumfree(B) and abs(sum(1 / a for a in B) - 2.0285) < 1e-4, sum(1 / a for a in B))
    check('p39: 64 = 10+19+28+(1+2+4) is why the progression 10,19,... stops at 55', not sumfree(A + [64]))

    def best_in(N):
        best = [0.0, None]

        def dfs(last, S, mask, s):
            if s > best[0]:
                best[0] = s
                best[1] = list(S)
            rem = 0.0
            mm = mask >> (last + 1)
            x = last + 1
            cand = []
            while x <= N:
                if not (mm & 1):
                    rem += 1.0 / x
                    cand.append(x)
                mm >>= 1
                x += 1
            if s + rem <= best[0] + 1e-12:
                return
            for a in cand:
                S.append(a)
                dfs(a, S, mask | (mask << a), s + 1.0 / a)
                S.pop()
        dfs(0, [], 1, 0.0)
        return best
    b32 = best_in(32)
    b64 = best_in(64)
    check('p39: exhaustive: the best such subset of [1,32] is the powers of 2 (1.96875)', b32[1] == [1, 2, 4, 8, 16, 32])
    check('p39: exhaustive: the best such subset of [1,64] is {1,2,4,10,19,...,55}', b64[1] == A, b64)


# ---------------------------------------------------------------- Problem 40 (p.102)
def check_80_11_p40_square_sums():
    issq = lambda n: n >= 0 and math.isqrt(n) ** 2 == n
    allsq = lambda S: all(issq(a + b) for a, b in itertools.combinations(S, 2))
    check('p40: {6,19,30}: all pair sums squares', allsq([6, 19, 30]))
    check('p40: {7442,28658,148583,177458,763442}: all 10 pair sums squares', allsq([7442, 28658, 148583, 177458, 763442]))
    check('p40: {-15863902,17798783,21126338,49064546,82221218,447422978}: all 15 pair sums squares',
          allsq([-15863902, 17798783, 21126338, 49064546, 82221218, 447422978]))
    N = 5000
    sq = [i * i for i in range(2, math.isqrt(2 * N) + 1)]
    nb = {a: [s - a for s in sq if a < s - a <= N] for a in range(1, N + 1)}
    sets = {a: set(v) for a, v in nb.items()}
    out = []

    def ext(R, cand):
        if len(R) == 4:
            out.append(list(R))
            return
        for v in cand:
            ext(R + [v], [w for w in cand if w > v and w in sets[v]])
    for a in range(1, N + 1):
        ext([a], nb[a])
    out.sort(key=lambda S: (max(S), S))
    check('p40: the 4 positive integers with all pair sums squares and smallest maximum are {2,359,482,3362}',
          out[0] == [2, 359, 482, 3362], out[:3])


# ---------------------------------------------------------------- Problem 41 (p.102)
def check_80_11_p41_pseudoprimes():
    N = 10 ** 6
    s = bytearray([1]) * (N + 1)
    s[0:2] = b'\0\0'
    for i in range(2, 1001):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    psp = [n for n in range(2, N + 1) if not s[n] and pow(2, n, n) == 2 % n]
    counts = [sum(1 for n in psp if n <= 10 ** e) for e in (3, 4, 5, 6)]
    check('p41: composite n with 2^n = 2 (mod n): 3, 22, 78, 247 below 10^3..10^6', counts == [3, 22, 78, 247], counts)
    check('p41: the even ones below 10^6 are 161038 and 215326', [n for n in psp if n % 2 == 0] == [161038, 215326])
    check('p41: exp((log x)^(5/14)) is 12.9 at x=10^6', abs(math.exp(math.log(1e6) ** (5 / 14)) - 12.9) < 0.1)


# ---------------------------------------------------------------- Problem 44 (p.103)
def check_80_11_p44_zero_sum_free():
    def k44(n):
        best = [0]
        full = (1 << n) - 1

        def rot(m, r):
            return ((m << r) | (m >> (n - r))) & full

        def dfs(start, cnt, mask):
            if cnt > best[0]:
                best[0] = cnt
            if cnt + (n - start) <= best[0]:
                return
            for r in range(start, n):
                if (mask >> ((n - r) % n)) & 1:
                    continue
                dfs(r + 1, cnt + 1, mask | rot(mask, r))
        dfs(1, 0, 1)
        return best[0]
    ks = [k44(n) for n in range(2, 33)]
    check('p44: k(n) for n=2..32 (distinct residues, no nonempty subset sum 0)',
          ks == [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], ks)
    tri = lambda n: max(k for k in range(1, n + 1) if k * (k + 1) // 2 < n)     # {1,...,k} works iff k(k+1)/2 < n
    prim = [p for p in range(3, 33) if all(p % d for d in range(2, p))]
    check('p44: for the primes 3<=p<=31, k(p) = max{k: k(k+1)/2 < p} (the set {1,...,k} is extremal)',
          all(ks[p - 2] == tri(p) for p in prim), [(p, ks[p - 2]) for p in prim])
    exc = [n for n in range(3, 33) if ks[n - 2] > tri(n)]
    check('p44: composite n<=32 where k(n) exceeds that value: 6, 9, 10, 14, 15, 20, 21, 25, 26, 27, 28', exc == [6, 9, 10, 14, 15, 20, 21, 25, 26, 27, 28], exc)
    check('p44: k(n)^2 <= 2n for all 2<=n<=32 (largest k/sqrt(n) is 1.4 at n=25)', all(k * k <= 2 * n for k, n in zip(ks, range(2, 33))))

    def zero_free(n, S):
        sums = {0}
        for r in S:
            new = {(t + r) % n for t in sums}
            if 0 in new:
                return False
            sums |= new
        return True
    ex = [(6, [1, 3, 4]), (9, [1, 3, 4, 7]), (10, [1, 2, 5, 6]), (25, [1, 5, 6, 10, 11, 16, 21])]
    check('p44: {1,3,4} mod 6, {1,3,4,7} mod 9, {1,2,5,6} mod 10, {1,5,6,10,11,16,21} mod 25 have no nonempty zero subset sum',
          all(zero_free(n, S) for n, S in ex))


def check_80_11_p44_reciprocals_mod_p():
    def cover(p, k):
        G = [pow(i, -1, p) for i in range(1, k + 1)]
        full = (1 << p) - 1

        def rot(m, r):
            return ((m << r) | (m >> (p - r))) & full
        reach = 1
        steps = 0
        while reach != full:
            new = reach
            for g in G:
                new |= rot(reach, g)
            steps += 1
            if new == reach or steps > 200:
                return None
            reach = new
        return steps
    table = {p: [cover(p, int(p ** e)) for e in (0.5, 1 / 3, 0.25)] for p in (101, 1009, 10007, 100003)}
    check('p44: least f with every residue mod p a sum of at most f of 1/1,...,1/k (repetition allowed), k=[p^(1/2)],[p^(1/3)],[p^(1/4)]',
          table == {101: [4, 10, 18], 1009: [4, 7, 22], 10007: [3, 6, 15], 100003: [3, 6, 11]}, table)


# ---------------------------------------------------------------- Problem 46 (p.103)
def check_80_11_p46_mersenne(slow=False):
    def LL(p):
        M = (1 << p) - 1
        s = 4
        for _ in range(p - 2):
            s = s * s - 2
            s = (s & M) + (s >> p)
            if s >= M:
                s -= M
        return s == 0
    exps = (19937, 21701, 23209, 44497) if (slow or SLOW) else (19937,)
    for p in exps:
        check('p46: 2^%d - 1 is prime (Lucas-Lehmer)' % p, LL(p))


# ---------------------------------------------------------------- Problem 47 (p.103)
def check_80_11_p47_aliquot():
    PR = _c10_primes_upto(10 ** 6)

    def sigma(n):
        m = n
        s = 1
        for p in PR:
            if p * p > m:
                break
            if m % p == 0:
                t = 1
                pk = 1
                while m % p == 0:
                    m //= p
                    pk *= p
                    t += pk
                s *= t
        if m > 1:
            s *= (m + 1)
        return s

    def aliquot(n, cap=10 ** 12):
        seen = set()
        seq = [n]
        while True:
            m = seq[-1]
            if m == 1:
                return 'ends', len(seq) - 1, max(seq)
            if m in seen:
                return 'cycle', len(seq) - 1, max(seq)
            seen.add(m)
            if m > cap:
                return 'open', len(seq) - 1, max(seq)
            seq.append(sigma(m) - m)
    res = {n: aliquot(n) for n in range(2, 300)}
    check('p47: below 300 only the aliquot sequence of 276 exceeds 10^12 without terminating', [n for n in res if res[n][0] == 'open'] == [276])
    check('p47: the sequence of 138 reaches 179931895322 and ends at 1 after 177 steps', res[138] == ('ends', 177, 179931895322), res[138])


# ---------------------------------------------------------------- Problem 48 (pp.103-104)
def check_80_11_p48_totients():
    N = 10 ** 6
    phi = list(range(N + 2))
    for p in range(2, N + 2):
        if phi[p] == p:
            for j in range(p, N + 2, p):
                phi[j] -= phi[j] // p
    check('p48: no composite n <= 10^6 has phi(n) | n-1', not any(phi[n] != n - 1 and (n - 1) % phi[n] == 0 for n in range(4, N + 1)))
    sol = defaultdict(list)
    for n in range(1, N + 1):
        f = phi[n]
        k = (-n) % f
        k += f * ((12 - k) // f)          # largest k <= 12 with f | n+k
        while k >= -6:
            if n + k > 0:
                sol[k].append(n)
            k -= f
    cnt = {k: len(sol[k]) for k in range(-6, 13)}
    check('p48: number of n<=10^6 with phi(n) | n+k, k=-6..12',
          cnt == {-6: 15227, -5: 3, -4: 22045, -3: 3, -2: 41538, -1: 78498, 0: 130, 1: 6, 2: 10, 3: 11, 4: 13, 5: 7, 6: 12,
                  7: 7, 8: 16, 9: 15, 10: 19, 11: 6, 12: 15}, cnt)
    check('p48: k=1: n = 1,2,3,15,255,65535 only; k=-3: 9,195,5187; k=-5: 25,165,64005',
          sol[1] == [1, 2, 3, 15, 255, 65535] and sol[-3] == [9, 195, 5187] and sol[-5] == [25, 165, 64005])
    ps = _c10_primes_upto(2000)
    ok = all((m * p - m) % phi[m * p] == 0 for m in (1, 2, 4, 6, 8, 12, 16, 18, 24) for p in ps if m % p and m * p <= N)
    check('p48: for m = 2^a 3^b (a>=1) or m=1, and every prime p not dividing m, phi(mp) | mp - m (so k=-m has infinitely many n)', ok)
    eq = [n for n in range(1, N) if phi[n] == phi[n + 1]]
    def phi_td(n):
        r, m, d = n, n, 2
        while d * d <= m:
            if m % d == 0:
                r -= r // d
                while m % d == 0:
                    m //= d
            d += 1
        if m > 1:
            r -= r // m
        return r
    check('p48: three more n with phi(n) | n+1: 83623935 = 3*5*17*353*929, 2^32-1 and 6992962672132095 (n+1 = 2 phi(n) in each case)',
          3 * 5 * 17 * 353 * 929 == 83623935 and all(2 * phi_td(n) == n + 1 for n in (83623935, 2 ** 32 - 1, 6992962672132095)))
    check('p48: phi(n)=phi(n+1) has 10, 17, 36, 68 solutions below 10^3..10^6, beginning 1,3,15,104,164,194,255,495',
          [sum(1 for n in eq if n < 10 ** e) for e in (3, 4, 5, 6)] == [10, 17, 36, 68] and eq[:8] == [1, 3, 15, 104, 164, 194, 255, 495])
    M = 200
    K = M * M + 10
    sg = [1] * (K + 1)
    sg[0] = 0
    for d in range(2, K + 1):
        for j in range(d, K + 1, d):
            sg[j] += d
    cot = {k - phi[k] for k in range(2, K)}
    ali = {sg[k] - k for k in range(2, K)}
    check('p48: n<=200 not of the form k-phi(k): 10,26,34,50,52,58,86,100,116,122,130,134,146,154,170,172,186',
          [n for n in range(1, M + 1) if n not in cot] == [10, 26, 34, 50, 52, 58, 86, 100, 116, 122, 130, 134, 146, 154, 170, 172, 186])
    check('p48: n<=200 not of the form sigma(k)-k: 2,5,52,88,96,120,124,146,162,188',
          [n for n in range(1, M + 1) if n not in ali] == [2, 5, 52, 88, 96, 120, 124, 146, 162, 188])
    V = 10 ** 4
    phis = {phi[n] for n in range(1, N + 1) if phi[n] <= V}
    sg2 = [1] * (V + 1)
    for d in range(2, V + 1):
        for j in range(d, V + 1, d):
            sg2[j] += d
    sigs = {sg2[n] for n in range(1, V + 1)}
    check('p48: 1368 integers up to 10^4 are values of both phi and sigma', len(phis & sigs) == 1368, len(phis & sigs))


# ---------------------------------------------------------------- Problems 49, 51 (p.104)
def check_80_11_p49_golubev():
    ip = lambda n: n > 1 and all(n % d for d in range(2, math.isqrt(n) + 1))
    check('p49: 23143 + 30030k is prime for 0<=k<=11 and composite for k=12',
          all(ip(23143 + 30030 * k) for k in range(12)) and not ip(23143 + 30030 * 12))


# ---------------------------------------------------------------- Problem 52 (p.104)
def check_80_11_p52_reduced_residues():
    def S(n):
        red = [a for a in range(1, n) if math.gcd(a, n) == 1]
        g = [red[i + 1] - red[i] for i in range(len(red) - 1)] + [2]
        return sum(x * x for x in g), len(red)
    best = (0, None)
    for n in range(3, 3001):
        s, ph = S(n)
        r = s * ph / n / n
        if r > best[0]:
            best = (r, n)
    check('p52: max over 3<=n<=3000 of phi(n)/n^2 * (sum of squared gaps between reduced residues) is 1.2727 at n=1155',
          best[1] == 1155 and abs(best[0] - 1.27266) < 1e-4, best)
    pr = [round(S(n)[0] * S(n)[1] / n / n, 4) for n in (6, 30, 210, 2310, 30030)]
    check('p52: the ratio at the primorials 6..30030: 1.1111, 1.1733, 1.2321, 1.2727, 1.307', pr == [1.1111, 1.1733, 1.2321, 1.2727, 1.307], pr)


# ---------------------------------------------------------------- Problem 54 (pp.104-105)
def check_80_11_p54_minus_powers_of_two():
    N = 2 * 10 ** 6
    s = bytearray([1]) * (N + 1)
    s[0:2] = b'\0\0'
    for i in range(2, int(N ** .5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    good = []
    for n in range(3, N + 1):
        p = 2
        ok = True
        while p < n:
            if not s[n - p]:
                ok = False
                break
            p *= 2
        if ok:
            good.append(n)
    check('p54: the n<=2*10^6 with n-2^k prime for all 2<=2^k<n are 4,7,15,21,45,75,105', good == [4, 7, 15, 21, 45, 75, 105], good)


def check_80_11_p54_admissible():
    def rho(x):
        full = (1 << x) - 1

        def feasible(k):
            ps = [p for p in _c10_primes_upto(max(2, k)) if p <= k]
            masks = {p: [sum(1 << i for i in range(r, x, p)) for r in range(p)] for p in ps}

            def dfs(i, rem):
                if bin(rem).count('1') < k:
                    return False
                if i == len(ps):
                    return True
                p = ps[i]
                if any(rem & m == 0 for m in masks[p]):
                    return dfs(i + 1, rem)
                seen = set()
                for m in masks[p]:
                    r2 = rem & ~m
                    if r2 in seen:
                        continue
                    seen.add(r2)
                    if dfs(i + 1, r2):
                        return True
                return False
            return dfs(0, full)
        k = 1
        while feasible(k + 1):
            k += 1
        return k
    vals = [rho(x) for x in range(1, 61)]
    firsts = [next(x for x in range(1, 61) if vals[x - 1] >= k) for k in range(2, 16)]
    check('p54: shortest interval holding k integers that miss a residue class modulo every prime: 3,7,9,13,17,21,27,31,33,37,43,49,51,57 (k=2..15)',
          firsts == [3, 7, 9, 13, 17, 21, 27, 31, 33, 37, 43, 49, 51, 57], firsts)
    check('p54: at x=60 the maximum is 15 = 1.02 x/log x (pi(60)=17)', vals[59] == 15 and abs(15 * math.log(60) / 60 - 1.024) < 1e-3)


# ---------------------------------------------------------------- Problem 56 (p.105)
def check_80_11_p56_prime_differences():
    P = _c10_primes_upto(40000)
    n = 3000
    v = [sum(1.0 / (P[j] - P[i]) for i in range(j)) for j in range(n)]      # v[j-1] = f(p_j), f(p_1) = 0
    m100, m1000, m3000 = sum(v[:100]) / 100, sum(v[:1000]) / 1000, sum(v) / n
    check('p56: mean of f(p_j) over j<=100, 1000, 3000 is 0.887, 0.937, 0.943',
          abs(m100 - 0.8870) < 1e-3 and abs(m1000 - 0.9368) < 1e-3 and abs(m3000 - 0.9428) < 1e-3, (m100, m1000, m3000))
    lo = min(v[1500:])
    i = v.index(lo)
    hi = max(v)
    k = v.index(hi)
    check('p56: min of f(p_j) over 1500<j<=3000 is 0.63, at p=19373 (which follows a gap of 40); max over j<=3000 is 1.59, at p=9439',
          abs(lo - 0.6295) < 1e-3 and P[i] == 19373 and P[i] - P[i - 1] == 40 and abs(hi - 1.5887) < 1e-3 and P[k] == 9439,
          (lo, P[i], hi, P[k]))


# ---------------------------------------------------------------- Problem 60 (pp.105-106)
def check_80_11_p60_same_radicals():
    N = 1100000
    rad = [1] * (N + 2)
    for p in range(2, N + 2):
        if rad[p] == 1:
            for j in range(p, N + 2, p):
                rad[j] *= p
    d = defaultdict(list)
    for n in range(1, N + 1):
        d[(rad[n], rad[n + 1])].append(n)
    pairs = sorted((v[i], v[j]) for v in d.values() if len(v) > 1 for i in range(len(v)) for j in range(i + 1, len(v)))
    fam = [(2 ** k - 2, 2 ** k * (2 ** k - 2)) for k in range(2, 11)]
    check('p60: pairs m<n<=1.1*10^6 with the same prime factors, m+1 and n+1 also: the family (2^k-2, 2^k(2^k-2)), k=2..10, and (75,1215)',
          pairs == sorted(fam + [(75, 1215)]), pairs)


# ---------------------------------------------------------------- Problem 61 (p.106)
def check_80_11_p61_two_squares_gaps():
    M = 10 ** 6
    is2 = bytearray(M + 1)
    x = 0
    while x * x <= M:
        y = x
        while x * x + y * y <= M:
            is2[x * x + y * y] = 1
            y += 1
        x += 1
    u = [n for n in range(1, M + 1) if is2[n]]
    rec = []
    mg = 0
    for a, b in zip(u, u[1:]):
        if b - a > mg:
            mg = b - a
            rec.append((a, b - a))
    check('p61: record gaps between sums of two squares up to 10^6 end with (241882,31),(284002,34),(685541,35)',
          rec[-3:] == [(241882, 31), (284002, 34), (685541, 35)], rec)
    r1 = max((b - a) / a ** .25 for a, b in zip(u, u[1:]) if a >= 1000)
    r2 = max((b - a) / a ** .25 for a, b in zip(u, u[1:]) if a >= 10 ** 5)
    check('p61: max gap/u^(1/4) is 2.413 for u>=10^3 (at 1493) and 1.609 for u>=10^5', abs(r1 - 2.4131) < 1e-3 and abs(r2 - 1.6088) < 1e-3, (r1, r2))


# ---------------------------------------------------------------- Problem 62 (p.106)
def check_80_11_p62_ko_and_factorials():
    X, Y, Z = 2 ** 12 * 3 ** 6, 2 ** 8 * 3 ** 8, 2 ** 11 * 3 ** 7

    def e(n, p):
        k = 0
        while n % p == 0:
            n //= p
            k += 1
        return k
    check('p62: Ko: x=2^12 3^6, y=2^8 3^8, z=2^11 3^7 satisfy x^x y^y = z^z',
          all(e(X, p) * X + e(Y, p) * Y == e(Z, p) * Z for p in (2, 3)) and X * Y * Z == 2 ** 31 * 3 ** 21)
    B = 600
    tab = [z * math.log(z) for z in range(1, 2 * B + 2)]
    found = []
    for x in range(2, B + 1):
        lx = x * math.log(x)
        for y in range(x, B + 1):
            L = lx + y * math.log(y)
            i = bisect.bisect_left(tab, L - 1e-7)
            for z in (i, i + 1, i + 2):
                if 1 <= z <= len(tab) and abs(tab[z - 1] - L) < 1e-6 * L and z > y and pow(x, x) * pow(y, y) == pow(z, z):
                    found.append((x, y, z))
    check('p62: no solution of x^x y^y = z^z with 1 < x <= y <= 600', found == [], found)
    B = 120
    tab = [w * math.log(w) for w in range(1, 4 * B)]
    found = []
    for x in range(2, B + 1):
        lx = x * math.log(x)
        for y in range(x + 1, B + 1):
            ly = lx + y * math.log(y)
            for z in range(y + 1, B + 1):
                L = ly + z * math.log(z)
                i = bisect.bisect_left(tab, L - 1e-7)
                for w in (i, i + 1, i + 2):
                    if 1 <= w <= len(tab) and abs(tab[w - 1] - L) < 1e-7 * L and pow(x, x) * pow(y, y) * pow(z, z) == pow(w, w):
                        found.append((x, y, z, w))
    check('p62: no solution of x^x y^y z^z = w^w with 1 < x < y < z <= 120', found == [], found)
    N = 10 ** 5
    lpf = _c10_lpf_sieve(N + 10)
    fact = [1]
    while fact[-1] < N ** 40:
        fact.append(fact[-1] * len(fact))
    fidx = {f: i for i, f in enumerate(fact)}
    sol = []
    triv = []
    lastprime = 2
    for n in range(3, N + 1):
        if lpf[n] == n:
            lastprime = n
            continue
        P = 1
        a = n
        while a > lastprime:      # a prime in (a, n] would divide n! but not a! b!
            P *= a
            a -= 1
            b = fidx.get(P)
            if b is not None and 2 <= b <= a:
                (sol if a <= n - 2 else triv).append((n, a, b))
    check('p62: n! = a! b! with 2 <= b <= a <= n-2 and n <= 10^5: only 10! = 7! 6!', sol == [(10, 7, 6)], sol)
    check('p62: the trivial solutions n = b!, a = n-1 are found too', triv == [(6, 5, 3), (24, 23, 4), (120, 119, 5), (720, 719, 6), (5040, 5039, 7), (40320, 40319, 8)])


# ---------------------------------------------------------------- Problem 64 (p.106)
def check_80_11_p64_fixed_sum_products():
    def distinct(n):
        seen = set()
        for c in range(1, n // 3 + 1):
            for b in range(c + 1, (n - c) // 2 + 1):
                a = n - b - c
                if a <= b:
                    continue
                p = a * b * c
                if p in seen:
                    return False
                seen.add(p)
        return True
    dp = [n for n in range(6, 601) if distinct(n)]
    check('p64: the n<=600 for which all products abc (a>b>c>0, a+b+c=n) are distinct are 6..18 and 22', dp == list(range(6, 19)) + [22], dp)
    check('p64: 19 = 9+8+2 = 12+4+3 with 9*8*2 = 12*4*3 = 144', 9 + 8 + 2 == 12 + 4 + 3 == 19 and 9 * 8 * 2 == 12 * 4 * 3 == 144)


# ---------------------------------------------------------------- Problem 65 (p.106)
def check_80_11_p65_sum_equals_product():
    K = 10 ** 4
    cnt = [0] * (K + 1)

    def rec(last, P, S, m):
        y = last
        while True:
            P2 = P * y
            S2 = S + y
            m2 = m + 1
            k = P2 - S2 + m2      # number of variables when the other variables are 1
            if m2 >= 2:
                if k > K:
                    break
                cnt[k] += 1
            elif (y - 1) * (y - 1) + 1 > K:
                break
            rec(y, P2, S2, m2)
            y += 1
    rec(2, 1, 0, 0)
    uniq = [k for k in range(2, K + 1) if cnt[k] == 1]
    check('p65: x_1+...+x_k = x_1...x_k has exactly one solution precisely for k = 2,3,4,6,24,114,174,444 (k<=10^4)',
          uniq == [2, 3, 4, 6, 24, 114, 174, 444], uniq)
    check('p65: every 2<=k<=10^4 has a solution; numbers of solutions for k=2..12: 1,1,1,3,1,2,2,2,2,3,2',
          min(cnt[2:]) >= 1 and cnt[2:13] == [1, 1, 1, 3, 1, 2, 2, 2, 2, 3, 2])


# ---------------------------------------------------------------- Problem 76 (p.106)
def check_80_11_p76_equal_products():
    def holds(A):
        d = {}
        for r in range(len(A) + 1):
            for T in itertools.combinations(A, r):
                p = 1
                for t in T:
                    p *= t
                if d.setdefault(p, r) != r:
                    return False
        return True

    def best(n):
        arr = list(range(2, n + 1))
        res = [0, None]

        def dfs(i, S, prods):
            if len(S) + len(arr) - i <= res[0]:
                return
            if i == len(arr):
                res[0] = len(S)
                res[1] = list(S)
                return
            a = arr[i]
            new = {}
            ok = True
            for p, c in prods.items():
                q = p * a
                if prods.get(q, c + 1) != c + 1:
                    ok = False
                    break
                new[q] = c + 1
            if ok:
                merged = dict(prods)
                merged.update(new)
                S.append(a)
                dfs(i + 1, S, merged)
                S.pop()
            dfs(i + 1, S, prods)
        dfs(0, [], {1: 0})
        return res
    vals = [best(n) for n in range(2, 21)]
    check('p76: largest A in [2,n] in which equal products force equal cardinalities, n=2..20',
          [v[0] for v in vals] == [1, 2, 3, 4, 4, 5, 6, 6, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 13], [v[0] for v in vals])
    check('p76: the extremal sets found for n=10, 16, 20 do have the property (independent test)',
          all(holds(vals[n - 2][1]) for n in (10, 16, 20)), (vals[8][1], vals[18][1]))
    def dens(S):
        prod = 1.0
        for q in S:
            prod *= 1 - 1 / q
        return prod * sum(1 / q for q in S)
    ps = _c10_primes_upto(60)[:14]
    bd = (0, None)
    for r in range(1, 1 << 14):
        S = [ps[i] for i in range(14) if r >> i & 1]
        d = dens(S)
        if d > bd[0]:
            bd = (d, S)
    check('p76: density of {n: exactly one prime factor from S, with multiplicity} is 1/4 for S={2}; best S within the first 14 primes is {5,...,43} with density 0.3431',
          dens([2]) == 0.25 and bd[1] == [p for p in ps if p >= 5] and abs(bd[0] - 0.3431) < 1e-4, bd)
    vals2 = [round(dens([p for p in _c10_primes_upto(int(y ** math.e)) if p > y]), 4) for y in (10, 100)]
    check('p76: S = primes in (y, y^e]: densities 0.3611, 0.3675 for y=10, 100 (limit 1/e = 0.3679)', vals2 == [0.3611, 0.3675], vals2)


# ==============================================================================================
# 1981_01, 1981_02, 1981_04 -- fragment written by a forked reader
# ==============================================================================================
import sys
import itertools
import random
from math import gcd, factorial, log, isqrt

sys.setrecursionlimit(100000)




# ----------------------------------------------------------------------------------------------
# 1981_01  Fault-free tilings of rectangles
# ----------------------------------------------------------------------------------------------
def _81_make_T(a, b):
    """T(h, w) = number of tilings of an h x w rectangle by a x b tiles (both orientations).
    Fill the topmost-leftmost empty cell; state = column heights relative to the lowest column."""
    orient = {(a, b), (b, a)}
    memo = {}

    def f(state, rem):
        if rem == 0:
            return 1
        key = (state, rem)
        v = memo.get(key)
        if v is not None:
            return v
        W = len(state)
        c = state.index(0)
        total = 0
        for th, tw in orient:
            if th > rem or c + tw > W:
                continue
            if any(state[j] for j in range(c, c + tw)):
                continue
            new = list(state)
            for j in range(c, c + tw):
                new[j] = th
            m = min(new)
            if m:
                new = [x - m for x in new]
            total += f(tuple(new), rem - m)
        memo[key] = total
        return total

    def T(h, w):
        if h < w:
            h, w = w, h
        return f((0,) * w, h)
    return T


def _81_partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield []
        return
    for k in range(min(n, maxpart), 0, -1):
        for rest in _81_partitions(n - k, k):
            yield [k] + rest


def _81_faultfree_count(T, p, q):
    """Number of fault-free tilings of p x q by inclusion-exclusion over the sets of fault lines:
    sum over compositions of p and of q of (-1)^(parts-2) * product of T(h_i, w_j)."""
    total = 0
    for lam in _81_partitions(p):
        k = len(lam)
        mult = factorial(k)
        for part in set(lam):
            mult //= factorial(lam.count(part))
        c = [0] * (q + 1)
        for w in range(1, q + 1):
            prod = 1
            for h in lam:
                prod *= T(h, w)
                if prod == 0:
                    break
            c[w] = prod
        S = [0] * (q + 1)
        for n in range(1, q + 1):
            s = c[n]
            for w in range(1, n):
                if c[w]:
                    s -= c[w] * S[n - w]
            S[n] = s
        total += (-1) ** (k - 1) * mult * S[q]
    return total


def _81_reps(m, a, b):
    """number of ways m = x a + y b with x, y >= 1"""
    return sum(1 for x in range(1, m // a + 1) if m - x * a > 0 and (m - x * a) % b == 0)


def _81_predicted(a, b, p, q):
    """Graham's theorem (p.125): conditions 1', 2', 3'."""
    if p * q <= a * b:
        return False
    c1 = (p % a == 0 or q % a == 0) and (p % b == 0 or q % b == 0)
    c2 = _81_reps(p, a, b) >= 2 and _81_reps(q, a, b) >= 2
    c3 = not ({a, b} == {1, 2} and (p, q) == (6, 6))
    return c1 and c2 and c3


def _81_brute(a, b, p, q, want_example=False, collect=None):
    """Enumerate all tilings of p x q (p rows, q columns); return (#tilings, #fault-free, one fault-free tiling).
    If collect is a list, every fault-free tiling is appended to it."""
    grid = [[0] * q for _ in range(p)]
    cnt = [0, 0]
    vcross = [0] * (q + 1)
    hcross = [0] * (p + 1)
    tiles = []
    example = []

    def rec():
        for r in range(p):
            row = grid[r]
            for c in range(q):
                if not row[c]:
                    break
            else:
                continue
            break
        else:
            cnt[0] += 1
            if all(vcross[t] for t in range(1, q)) and all(hcross[s] for s in range(1, p)):
                cnt[1] += 1
                if want_example and not example:
                    example.extend(tiles)
                if collect is not None:
                    collect.append(list(tiles))
            return
        for th, tw in sorted({(a, b), (b, a)}):
            if r + th > p or c + tw > q:
                continue
            if any(grid[r + i][c + j] for i in range(th) for j in range(tw)):
                continue
            for i in range(th):
                for j in range(tw):
                    grid[r + i][c + j] = 1
            for t in range(c + 1, c + tw):
                vcross[t] += 1
            for s in range(r + 1, r + th):
                hcross[s] += 1
            tiles.append((r, c, th, tw))
            rec()
            tiles.pop()
            for t in range(c + 1, c + tw):
                vcross[t] -= 1
            for s in range(r + 1, r + th):
                hcross[s] -= 1
            for i in range(th):
                for j in range(tw):
                    grid[r + i][c + j] = 0
    rec()
    return cnt[0], cnt[1], list(example)


def _81_is_faultfree(tiles, p, q):
    """tiles: list of (row, col, height, width); checks exact cover of p x q and that every grid line is cut."""
    cover = [[0] * q for _ in range(p)]
    v = [0] * (q + 1)
    h = [0] * (p + 1)
    for r, c, th, tw in tiles:
        for i in range(th):
            for j in range(tw):
                if not (0 <= r + i < p and 0 <= c + j < q):
                    return False
                cover[r + i][c + j] += 1
        for t in range(c + 1, c + tw):
            v[t] += 1
        for s in range(r + 1, r + th):
            h[s] += 1
    if any(x != 1 for row in cover for x in row):
        return False
    return all(v[t] for t in range(1, q)) and all(h[s] for s in range(1, p))


def _81_frame(tiles, p, q):
    """Fig. 8: surround a domino tiling of p x q by a pinwheel ring of width 2 -> (p+4) x (q+4).
    Each of the four 2 x L strips is filled with dominoes across its midline, except one 2 x 2 block of
    dominoes along the strip placed so as to cut the line at distance 2 from the far side."""
    P, Q = p + 4, q + 4          # P rows, Q columns
    new = [(r + 2, c + 2, th, tw) for r, c, th, tw in tiles]
    # top strip: rows 0-1, columns 0..Q-3 ; vertical dominoes, but columns 1-2 carry two horizontal ones
    new += [(0, 0, 2, 1), (0, 1, 1, 2), (1, 1, 1, 2)] + [(0, c, 2, 1) for c in range(3, Q - 2)]
    # right strip: columns Q-2..Q-1, rows 0..P-3 ; horizontal dominoes, rows 1-2 carry two vertical ones
    new += [(0, Q - 2, 1, 2), (1, Q - 2, 2, 1), (1, Q - 1, 2, 1)] + [(r, Q - 2, 1, 2) for r in range(3, P - 2)]
    # bottom strip: rows P-2..P-1, columns 2..Q-1
    new += [(P - 2, Q - 1, 2, 1), (P - 2, Q - 3, 1, 2), (P - 1, Q - 3, 1, 2)] + [(P - 2, c, 2, 1) for c in range(2, Q - 3)]
    # left strip: columns 0-1, rows 2..P-1
    new += [(P - 1, 0, 1, 2), (P - 3, 0, 2, 1), (P - 3, 1, 2, 1)] + [(r, 0, 1, 2) for r in range(2, P - 3)]
    return new, P, Q


def _81_crossings(tiles, p, q):
    """(v, h): v[t] = number of tiles crossing the vertical line between columns t-1 and t, h[s] likewise for rows"""
    v = [0] * (q + 1)
    h = [0] * (p + 1)
    for r, c, th, tw in tiles:
        for t in range(c + 1, c + tw):
            v[t] += 1
        for s in range(r + 1, r + th):
            h[s] += 1
    return v, h


def _81_stretch(tiles, p, q, L):
    """Reader's construction: cut a domino tiling of p x q along the vertical line L (between columns L-1, L),
    move the right part two columns to the right, turn every domino that crossed L into two dominoes end to end,
    and fill the remaining 2-cell gaps by horizontal dominoes.  Result: a tiling of p x (q+2)."""
    new = []
    crossed = set()
    for r, c, th, tw in tiles:
        if c + tw <= L:
            new.append((r, c, th, tw))
        elif c >= L:
            new.append((r, c + 2, th, tw))
        else:                                   # a horizontal domino on columns L-1, L
            crossed.add(r)
            new.append((r, L - 1, 1, 2))
            new.append((r, L + 1, 1, 2))
    new += [(r, L, 1, 2) for r in range(p) if r not in crossed]
    return new


def _81_transpose(tiles):
    return [(c, r, tw, th) for r, c, th, tw in tiles]


def _81_kfold(tiles, p, q, k):
    cover = [[0] * q for _ in range(p)]
    for r, c, th, tw in tiles:
        for i in range(th):
            for j in range(tw):
                if not (0 <= r + i < p and 0 <= c + j < q):
                    return False
                cover[r + i][c + j] += 1
    if any(x != 1 for row in cover for x in row):
        return False
    v, h = _81_crossings(tiles, p, q)
    return all(v[t] >= k for t in range(1, q)) and all(h[s] >= k for s in range(1, p))


def _81_kfault_count(p, q, k):
    """Number of domino tilings of p x q in which every grid line is crossed by at least k dominoes
    (column-by-column transfer; state = profile and, for each horizontal line, the crossings so far capped at k)."""
    trans = {}

    def gen(mask):
        res = []

        def rec(r, newmask, vmask):
            if r == p:
                res.append((newmask, vmask))
                return
            if mask >> r & 1:
                rec(r + 1, newmask, vmask)
                return
            rec(r + 1, newmask | (1 << r), vmask)
            if r + 1 < p and not (mask >> (r + 1) & 1):
                rec(r + 2, newmask, vmask | (1 << r))
        rec(0, 0, 0)
        return res
    for mask in range(1 << p):
        trans[mask] = gen(mask)
    base = k + 1
    pw = [base ** s for s in range(p - 1)]
    full = base ** (p - 1) - 1
    addmemo = {}

    def add(code, vmask):
        key = (code, vmask)
        v = addmemo.get(key)
        if v is None:
            v = code
            s = 0
            vm = vmask
            while vm:
                if vm & 1 and (code // pw[s]) % base < k:
                    v += pw[s]
                vm >>= 1
                s += 1
            addmemo[key] = v
        return v
    popc = [bin(m).count('1') for m in range(1 << p)]
    cur = {(0, 0): 1}
    for col in range(q):
        nxt = {}
        last = (col == q - 1)
        for (mask, code), cnt in cur.items():
            for newmask, vmask in trans[mask]:
                if last:
                    if newmask:
                        continue
                elif popc[newmask] < k:
                    continue
                key = (newmask, add(code, vmask))
                nxt[key] = nxt.get(key, 0) + cnt
        cur = nxt
    return cur.get((0, full), 0)


def _81_counting_ok(p, q, k):
    """Golomb-Jewett count for dominoes: a line at distance t from a side of length-p rows is crossed by a
    number of dominoes congruent to p*t mod 2; every domino crosses exactly one line."""
    def need(par):
        return k if k % 2 == par else k + 1
    tot = sum(need((p * t) % 2) for t in range(1, q)) + sum(need((q * s) % 2) for s in range(1, p))
    return tot <= p * q // 2


def _81_box_search(dims, count_all=False):
    """1x1x2 bricks in an X x Y x Z box.  count_all=False: is there a tiling in which every one of the
    (X-1)+(Y-1)+(Z-1) dividing planes is crossed by a brick?  (depth-first, with pruning on the x-planes).
    count_all=True: return (#tilings, #tilings without fault-plane) by plain enumeration."""
    X, Y, Z = dims
    n = X * Y * Z
    filled = [False] * n
    cx = [0] * (X + 1)
    cy = [0] * (Y + 1)
    cz = [0] * (Z + 1)
    tot = [0, 0]

    def rec(pos):
        while pos < n and filled[pos]:
            pos += 1
        if pos == n:
            tot[0] += 1
            if all(cx[t] for t in range(1, X)) and all(cy[t] for t in range(1, Y)) and all(cz[t] for t in range(1, Z)):
                tot[1] += 1
                return not count_all
            return False
        x, rem = divmod(pos, Y * Z)
        y, z = divmod(rem, Z)
        if not count_all and any(cx[t] == 0 for t in range(1, x)):
            return False
        filled[pos] = True
        for step, cnt, c, okdir in ((1, cz, z + 1, z + 1 < Z), (Z, cy, y + 1, y + 1 < Y), (Y * Z, cx, x + 1, x + 1 < X)):
            if okdir and not filled[pos + step]:
                filled[pos + step] = True
                cnt[c] += 1
                r = rec(pos + 1)
                cnt[c] -= 1
                filled[pos + step] = False
                if r:
                    filled[pos] = False
                    return True
        filled[pos] = False
        return False
    r = rec(0)
    return (tot[0], tot[1]) if count_all else r


def _81_box_counting_ok(dims):
    """Golomb-Jewett count for 1x1x2 bricks: a plane at distance t from a face, with cross-section A, is
    crossed by a number of bricks congruent to A*t mod 2; every brick crosses exactly one plane."""
    V = dims[0] * dims[1] * dims[2]
    need = 0
    for ax in range(3):
        A = V // dims[ax]
        need += sum(1 if (A * t) % 2 else 2 for t in range(1, dims[ax]))
    return need <= V // 2


def check_1981_01():
    print('--- 1981_01 fault-free tilings')
    T12 = _81_make_T(1, 2)
    check('81_01 domino tilings of 8x8 = 12988816 (transfer method sane)', T12(8, 8) == 12988816)
    # inclusion-exclusion against brute force
    b56 = _81_brute(1, 2, 5, 6, want_example=True)
    check('81_01 5x6: 1183 domino tilings, 6 fault-free (Fig. 3 is one of six); brute = inclusion-exclusion',
          b56[:2] == (1183, 6) and _81_faultfree_count(T12, 5, 6) == 6)
    b66 = _81_brute(1, 2, 6, 6)
    check('81_01 6x6: 6728 domino tilings, none fault-free; 4x6: 281, none',
          b66[:2] == (6728, 0) and _81_faultfree_count(T12, 6, 6) == 0 and _81_brute(1, 2, 4, 6)[:2] == (281, 0))
    T13 = _81_make_T(1, 3)
    check('81_01 1x3 tiles on 6x6: 64 tilings, none fault-free (brute = inclusion-exclusion)',
          _81_brute(1, 3, 6, 6)[:2] == (64, 0) and T13(6, 6) == 64 and _81_faultfree_count(T13, 6, 6) == 0)
    # the domino theorem (conditions 1, 2, 3 of p.124)
    bad = []
    tab = {}
    for p in range(1, 13):
        for q in range(p, 13):
            F = _81_faultfree_count(T12, p, q) if (p * q) % 2 == 0 else 0
            tab[p, q] = F
            want = (p * q % 2 == 0) and p >= 5 and q >= 5 and (p, q) != (6, 6)
            if p * q > 2 and (F > 0) != want:
                bad.append((p, q))
    check('81_01 dominoes, all p<=q<=12: fault-free tiling exists iff pq even, p,q>=5, (p,q)!=(6,6)', not bad)
    check('81_01 numbers of fault-free domino tilings: 5x6:6, 5x8:108, 6x7:124, 6x8:62, 7x8:13514, 8x8:25506',
          (tab[5, 6], tab[5, 8], tab[6, 7], tab[6, 8], tab[7, 8], tab[8, 8]) == (6, 108, 124, 62, 13514, 25506))
    # the general theorem
    ranges = [(1, 3, 12, 13), (2, 3, 18, 18), (1, 4, 12, 16), (1, 5, 13, 16), (2, 5, 24, 25), (3, 4, 27, 28)]
    allbad = []
    positives = {}
    for a, b, P, Q in ranges:
        T = _81_make_T(a, b)
        yes = []
        for p in range(1, P + 1):
            for q in range(p, Q + 1):
                if p * q <= a * b:
                    continue
                F = 0 if (p * q) % (a * b) else _81_faultfree_count(T, p, q)
                if (F > 0) != _81_predicted(a, b, p, q):
                    allbad.append((a, b, p, q, F))
                if F > 0:
                    yes.append((p, q, F))
        positives[a, b] = yes
        if (a, b) == (2, 3):
            T23 = T
    check('81_01 Theorem (p.125) verified for tiles 1x3 (<=12x13), 2x3 (<=18x18), 1x4 (<=12x16), 1x5 (<=13x16), '
          '2x5 (<=24x25), 3x4 (<=27x28)', not allbad)
    check('81_01 3x2 tiles: 11x18 and 14x15 have fault-free tilings (168 and 364), 12x12 has 316 tilings, none fault-free',
          _81_faultfree_count(T23, 11, 18) == 168 and _81_faultfree_count(T23, 14, 15) == 364
          and T23(12, 12) == 316 and _81_faultfree_count(T23, 12, 12) == 0)
    check('81_01 3x2 tiles: 11x18 (area 198) and 14x15 (210) are the two smallest rectangles with fault-free tilings',
          sorted((p * q, p, q) for p, q, F in positives[2, 3])[:2] == [(198, 11, 18), (210, 14, 15)])
    check('81_01 smallest fault-free cases: 1x3 -> 7x9 (32 tilings); 1x4 -> 9x12 (90); 2x5 -> 22x25; 3x4 -> 27x28',
          positives[1, 3][0] == (7, 9, 32) and positives[1, 4][0] == (9, 12, 90)
          and positives[2, 5][0][:2] == (22, 25) and positives[3, 4][0][:2] == (27, 28))
    table = {(5, 10): 1182, (5, 12): 10338, (6, 9): 1646, (6, 10): 1630, (6, 11): 18120, (6, 12): 25654,
             (7, 10): 765182, (7, 12): 32046702, (8, 9): 991186, (8, 10): 3103578, (8, 11): 57718190,
             (8, 12): 238225406, (9, 10): 262834138, (9, 12): 47462718048, (10, 10): 1759280998,
             (10, 11): 68264577610, (10, 12): 600712496787, (11, 12): 50430759494352,
             (12, 12): 854818404562894}
    check('81_01 table of fault-free domino tilings up to 12x12 as quoted in the notes (e.g. 6x10: 1630 < 6x9: 1646; 10x12: 600712496787)',
          all(tab[k] == v for k, v in table.items()) and tab[6, 8] < tab[6, 7] and tab[6, 10] < tab[6, 9])
    d13 = dict(((p, q), F) for p, q, F in positives[1, 3])
    d23 = dict(((p, q), F) for p, q, F in positives[2, 3])
    check('81_01 fault-free counts for 1x3 tiles (7x9:32, 7x12:1026, 8x9:48, 8x12:1942, 9x9:16, 9x10:1336, 9x11:2974, 9x12:3158, 9x13:41002) '
          'and 2x3 tiles (11x18:168 of 3229, 13x18:448, 14x15:364, 14x18:2712, 15x16:1024, 15x18:3632)',
          [d13[k] for k in ((7, 9), (7, 12), (8, 9), (8, 12), (9, 9), (9, 10), (9, 11), (9, 12), (9, 13))]
          == [32, 1026, 48, 1942, 16, 1336, 2974, 3158, 41002]
          and [d23[k] for k in ((11, 18), (13, 18), (14, 15), (14, 18), (15, 16), (15, 18))] == [168, 448, 364, 2712, 1024, 3632]
          and T23(11, 18) == 3229)
    # the remark on representations (p.125-126) and its Frobenius form
    ok = True
    for a in range(1, 10):
        for b in range(a + 1, 10):
            if gcd(a, b) != 1:
                continue
            good = [m for m in range(1, 4 * a * b + 40) if _81_reps(m, a, b) >= 2]
            for m in range(1, 4 * a * b + 40):
                if (_81_reps(m, a, b) >= 2) != (m > a * b and _81_reps(m - a * b, a, b) >= 1):
                    ok = False
            if good[0] != a * b + a + b:
                ok = False
            if max(m for m in range(1, 4 * a * b + 40) if _81_reps(m, a, b) < 2) != 2 * a * b:
                ok = False
    check('81_01 m has two representations xa+yb (x,y>0) iff m-ab has one; least such m is ab+a+b, largest failure is 2ab',
          ok)
    check('81_01 for a=2,b=1 the admissible sides are exactly m>=5; for a=3,b=2 they are 11 and all m>=13',
          [m for m in range(1, 12) if _81_reps(m, 2, 1) >= 2] == list(range(5, 12))
          and [m for m in range(1, 20) if _81_reps(m, 3, 2) >= 2] == [11] + list(range(13, 20)))
    # erratum: "(p+2r+2) by (q+s+2) for any positive integers r and s"
    check('81_01 erratum p.124: from 5x6 with r=s=1 the printed formula gives 9x9, of odd area', (5 + 2 + 2) * (6 + 1 + 2) % 2 == 1)
    # Fig. 8: the frame construction, iterated from a fault-free 5x6
    tiles, p, q = b56[2], 5, 6
    okf = _81_is_faultfree(tiles, p, q)
    for _ in range(3):
        tiles, p, q = _81_frame(tiles, p, q)
        okf = okf and _81_is_faultfree(tiles, p, q)
    check('81_01 Fig. 8: a width-2 pinwheel frame turns a fault-free p x q into a fault-free (p+4)x(q+4) (5x6 -> 9x10 -> 13x14 -> 17x18)',
          okf and (p, q) == (17, 18))
    # the size condition and the 6x6 exception are one counting condition
    okc = True
    for p in range(1, 61):
        for q in range(1, 61):
            if p * q % 2 or p * q <= 2:
                continue
            want = p >= 5 and q >= 5 and (p, q) != (6, 6)
            if _81_counting_ok(p, q, 1) != want:
                okc = False
    check('81_01 [reader] for dominoes "p,q>=5 and not 6x6" <=> the Golomb-Jewett count fits (all p,q<=60)', okc)
    # "What if we require each fault-line to be broken by at least 2 tiles?"
    check('81_01 transfer count with k=1 reproduces the fault-free numbers (5x6:6, 6x7:124, 6x8:62)',
          (_81_kfault_count(5, 6, 1), _81_kfault_count(6, 7, 1), _81_kfault_count(6, 8, 1)) == (6, 124, 62))
    mism = []
    two = {}
    for p in range(2, 9):
        for q in range(p, 15):
            if p * q % 2:
                continue
            c = _81_kfault_count(p, q, 2)
            two[p, q] = c
            if (c > 0) != _81_counting_ok(p, q, 2):
                mism.append((p, q))
    check('81_01 [reader] every line cut by >=2 dominoes: exists iff the count fits, all p<=8, q<=14', not mism)
    check('81_01 [reader] k=2 counts: 6x8:62, 8x8:25506 (even x even: automatic), 7x10:744, 6x11:620, 8x9:22528; none for 7x8, 6x9, 5xq',
          (two[6, 8], two[8, 8], two[7, 10], two[6, 11], two[8, 9]) == (62, 25506, 744, 620, 22528)
          and two[7, 8] == 0 and two[6, 9] == 0 and all(two[5, q] == 0 for q in range(6, 15, 2)))
    # reader's stretching construction: p x q -> p x (q+2), preserving "every line cut at least k times"
    ff56 = []
    _81_brute(1, 2, 5, 6, collect=ff56)
    ff68 = []
    _81_brute(1, 2, 6, 8, collect=ff68)
    oks = len(ff56) == 6 and len(ff68) == 62 and all(_81_kfold(t, 6, 8, 2) for t in ff68)
    nstretch = 0
    for tilings, p, q, k in ((ff56, 5, 6, 1), (ff68, 6, 8, 2)):
        for t in tilings:
            for tt, pp, qq in ((t, p, q), (_81_transpose(t), q, p)):
                v, h = _81_crossings(tt, pp, qq)
                good = [L for L in range(1, qq) if pp - v[L] >= k]
                if not good:
                    oks = False
                for L in good:
                    nstretch += 1
                    if not _81_kfold(_81_stretch(tt, pp, qq, L), pp, qq + 2, k):
                        oks = False
    check('81_01 [reader] stretching by 2 along any line L not cut in more than p-k rows keeps "every line cut >= k times": '
          'all %d stretches of the 6 fault-free 5x6 tilings (k=1) and the 62 of 6x8 (k=2, both directions)' % nstretch, oks)
    t, p, q = ff56[0], 5, 6
    okr = True
    for target in ((5, 12), (9, 12), (9, 14)):
        while q < target[1]:
            v, h = _81_crossings(t, p, q)
            t, q = _81_stretch(t, p, q, min(L for L in range(1, q) if p - v[L] >= 1)), q + 2
        while p < target[0]:
            tt = _81_transpose(t)
            v, h = _81_crossings(tt, q, p)
            t, p = _81_transpose(_81_stretch(tt, q, p, min(L for L in range(1, p) if q - v[L] >= 1))), p + 2
        okr = okr and (p, q) == target and _81_kfold(t, p, q, 1)
    check('81_01 [reader] iterating the stretch from one fault-free 5x6 gives fault-free 5x12, 9x12, 9x14', okr)
    need2 = lambda p, q: (p - 5) * (q - 4) >= 12
    check('81_01 [reader] k=2, odd x even: the count fits iff (p-5)(q-4)>=12; minimal cases 7x10, 9x8, 11x6 (all have tilings: 744, 22528, 620)',
          all(_81_counting_ok(p, q, 2) == need2(p, q) for p in range(1, 60, 2) for q in range(2, 60, 2))
          and [(p, q) for p in range(1, 40, 2) for q in range(2, 40, 2) if need2(p, q) and not (p > 5 and need2(p - 2, q)) and not (q > 4 and need2(p, q - 2))]
          == [(7, 10), (9, 8), (11, 6)])
    wit = {(7, 10): ['<><><><>^^', '<>^<>^<>vv', '<>v<>v^<>^', '^<>^<>v<>v', 'v<>v^<>^<>', '^^<>v<>v<>', 'vv<><><><>'],
           (8, 9): ['<><>^<>^^', '<><>v^^vv', '<>^<>vv^^', '<>v^<>^vv', '^<>v^^v<>', 'v<>^vv<>^', '^^^v<><>v', 'vvv<><><>'],
           (6, 11): ['<><><><>^^^', '<><><>^^vvv', '^<><>^vv<>^', 'v<>^^v<><>v', '^^^vv<><><>', 'vvv<><><><>']}
    okw = True
    for (p, q), rows in wit.items():
        tiles = [(r, c, 1, 2) for r in range(p) for c in range(q) if rows[r][c] == '<'] \
              + [(r, c, 2, 1) for r in range(p) for c in range(q) if rows[r][c] == '^']
        v, h = _81_crossings(tiles, p, q)
        okw = okw and len(tiles) == p * q // 2 and _81_kfold(tiles, p, q, 2) and sum(v) + sum(h) == p * q // 2
    check('81_01 [reader] explicit tilings of 7x10, 8x9, 6x11 with every line cut at least twice (the three base cases; 7x10 is tight: 35 forced crossings, 35 dominoes)',
          okw and 5 * 10 // 2 + 2 * 7 - 4 == 35)
    # "What about these same questions in 3 (or more) dimensions?"
    fails = [(p, q, r) for p in range(2, 13) for q in range(p, 13) for r in range(q, 13)
             if (p * q * r) % 2 == 0 and not _81_box_counting_ok((p, q, r))]
    mism = []
    nbox = 0
    for p in range(2, 5):
        for q in range(p, 7):
            for r in range(q, 13):
                if (p * q * r) % 2 or p * q * r > 72:
                    continue
                nbox += 1
                if _81_box_search((r, q, p)) != _81_box_counting_ok((p, q, r)):
                    mism.append((p, q, r))
    check('81_01 [reader] 1x1x2 bricks, boxes with sides >=2: the count fails exactly for 2x2xr (sides <=12)',
          fails == [(2, 2, r) for r in range(2, 13)])
    check('81_01 [reader] 3-D: a tiling without fault-plane exists iff the count fits, for all %d even boxes with p<=4, q<=6, volume <=72' % nbox,
          not mism and nbox == 38)
    check('81_01 [reader] the 2x3x3 box: 229 brick tilings, 12 without fault-plane (the count is tight: 9 bricks, 9 forced crossings); 2x2x2: 9 tilings, none',
          _81_box_search((3, 3, 2), count_all=True) == (229, 12) and _81_box_search((2, 2, 2), count_all=True) == (9, 0))
    if 'heavy' in sys.argv or VERYSLOW:
        mism = [(p, q) for p in range(9, 11) for q in range(p, 21) if p * q % 2 == 0
                and (_81_kfault_count(p, q, 2) > 0) != _81_counting_ok(p, q, 2)]
        check('81_01 [heavy] the same for p = 9, 10 and q <= 20', not mism)


# ----------------------------------------------------------------------------------------------
# 1981_02  Monochromatic lines in partitions of Z^n
# ----------------------------------------------------------------------------------------------
def _81_g(a, x):
    """g_a(x) = binomial(x, a) mod 2 for x >= 0 (Fact 1: 1 iff the binary digits of x dominate those of a)"""
    return 1 if (x & a) == a else 0


def _81_par(x):
    return bin(x).count('1') & 1


def _81_run(seq):
    """longest run of equal values in a cyclic 0/1 sequence (10**9 if constant)"""
    if all(s == seq[0] for s in seq):
        return 10 ** 9
    dbl = seq + seq
    best = run = 1
    for i in range(1, len(dbl)):
        run = run + 1 if dbl[i] == dbl[i - 1] else 1
        if run > best:
            best = run
    return best


def _81_ell(tab, n, P, sample=None, seed=1):
    """longest monochromatic run of a colouring of Z^n with period P in each coordinate (given as a table on
    Z_P^n) over all lines c + d u with some d_i odd; exhaustive over c, d mod P, or a random sample of lines"""
    pts = list(itertools.product(range(P), repeat=n))
    dirs = [d for d in pts if any(x & 1 for x in d)]
    if sample is None:
        it = ((c, d) for d in dirs for c in pts)
    else:
        rnd = random.Random(seed)
        it = ((rnd.choice(pts), rnd.choice(dirs)) for _ in range(sample))
    best = 0
    for c, d in it:
        r = _81_run([tab[tuple((ci + di * u) % P for ci, di in zip(c, d))] for u in range(P)])
        if r > best:
            best = r
    return best


def _81_make_h(k, all_decompositions=False):
    """h_k of p.42: one term G_I for every nonempty I in {1..w(k)}, G_I = prod_{i in I} g_{a_i}(z_i) with
    sum a_i = k without carries.  Default: one (canonical) decomposition per I, as in the example h_5;
    all_decompositions=True sums over every decomposition (the other reading of the sentence)."""
    b = [1 << i for i in range(k.bit_length()) if k >> i & 1]
    w = len(b)
    terms = []
    for r in range(1, w + 1):
        for I in itertools.combinations(range(w), r):
            if not all_decompositions:
                parts = [b[j] for j in range(r - 1)] + [sum(b[r - 1:])]
                terms.append(list(zip(I, parts)))
            else:
                for assign in itertools.product(range(r), repeat=w):
                    if len(set(assign)) < r:
                        continue
                    parts = [sum(b[j] for j in range(w) if assign[j] == i) for i in range(r)]
                    terms.append(list(zip(I, parts)))

    def h(z):
        s = 0
        for term in terms:
            v = 1
            for i, a in term:
                if not _81_g(a, z[i]):
                    v = 0
                    break
            s ^= v
        return s
    return h, w


def _81_chi_star(n, all_decompositions=False):
    hs = [_81_make_h(k, all_decompositions) for k in range(n, 2 * n)]
    N = sum(w for _, w in hs)

    def chi(z):
        s = 0
        pos = 0
        for h, w in hs:
            s ^= h(z[pos:pos + w])
            pos += w
        return s
    return chi, N


def _81_grid_colourable(k, L=3):
    """Is there a 2-colouring of [0,k)^2 with no monochromatic geometric line of L points (primitive step)?"""
    cells = [(x, y) for x in range(k) for y in range(k)]
    idx = {c: i for i, c in enumerate(cells)}
    lines = set()
    for (x, y) in cells:
        for dx in range(-k, k):
            for dy in range(0, k):
                if (dx, dy) == (0, 0) or (dy == 0 and dx < 0) or gcd(abs(dx), dy) != 1:
                    continue
                pts = [(x + i * dx, y + i * dy) for i in range(L)]
                if all(pt in idx for pt in pts):
                    lines.add(tuple(sorted(idx[pt] for pt in pts)))
    bylast = [[] for _ in cells]
    for ln in lines:
        bylast[ln[-1]].append(ln[:-1])
    col = [-1] * len(cells)

    def rec(i):
        if i == len(cells):
            return True
        for c in ((0, 1) if i else (0,)):
            if all(any(col[j] != c for j in ln) for ln in bylast[i]):
                col[i] = c
                if rec(i + 1):
                    return True
                col[i] = -1
        return False
    return rec(0), len(lines)


def _81_cover_search(n):
    """4-periodic 2-colourings of Z^n without a monochromatic line reduce to: give every coset a of 2Z^n
    (a in F_2^n) a value in F_2^n minus 0 (an affine function on the coset with that linear part), or Z0 / Z1
    (a constant coset), so that for all a != b:  <l_a,a+b>=1 or <l_b,a+b>=1 or {val_a,val_b}={Z0,Z1}.
    Exhaustive forward-checking search with the smallest-domain-first rule.  Returns (found, assignment, nodes)."""
    V = 1 << n
    mask1 = [0] * V
    for e in range(V):
        m = 0
        for l in range(1, V):
            if _81_par(l & e):
                m |= 1 << l
        mask1[e] = m
    full = (1 << (V + 1)) - 1          # value 0 = constant colour 0, value V = constant colour 1
    val = [None] * V
    nodes = [0]

    def rec(doms, nassigned):
        nodes[0] += 1
        if nassigned == V:
            return True
        best = bc = None
        for b in range(V):
            if val[b] is None:
                c = bin(doms[b]).count('1')
                if c == 0:
                    return False
                if bc is None or c < bc:
                    bc, best = c, b
        a = best
        for la in range(V + 1):
            if not doms[a] >> la & 1:
                continue
            val[a] = la
            nd = doms[:]
            ok = True
            for b in range(V):
                if val[b] is None:
                    e = a ^ b
                    if la == 0:
                        nd[b] &= mask1[e] | (1 << V)
                    elif la == V:
                        nd[b] &= mask1[e] | 1
                    elif not _81_par(la & e):
                        nd[b] &= mask1[e]
                    if nd[b] == 0:
                        ok = False
                        break
            if ok and rec(nd, nassigned + 1):
                return True
            val[a] = None
        return False
    r = rec([full] * V, 0)
    return r, val[:], nodes[0]


def _81_gf2_rank(rows):
    rows = list(rows)
    rank = 0
    while rows:
        piv = rows.pop()
        if piv == 0:
            continue
        rank += 1
        low = piv & -piv
        rows = [r ^ piv if r & low else r for r in rows]
    return rank


def check_1981_02():
    print('--- 1981_02 monochromatic lines')
    from math import comb
    table1 = ["11111111", "01010101", "00110011", "00010001", "00001111", "00000101", "00000011", "00000001"]
    check('81_02 Table 1 (p.37) = binomial(x,a) mod 2 for 0<=a,x<=7',
          all(str(comb(x, a) % 2) == table1[a][x] == str(_81_g(a, x)) for a in range(8) for x in range(8)))
    ok = True
    for a in range(1, 64):
        t = a.bit_length() - 1
        P = 1 << (t + 1)
        if any(_81_g(a, x + P) != _81_g(a, x) for x in range(3 * P)):
            ok = False
        if all(_81_g(a, x + P // 2) == _81_g(a, x) for x in range(P)):
            ok = False                       # the period is exactly 2^(t+1)
        if any(_81_g(a, x) for x in range(a)) or not _81_g(a, a):
            ok = False
    check('81_02 Facts 2, 3: for 2^t<=a<2^(t+1), g_a has period exactly 2^(t+1); g_a(x)=0 for x<a, g_a(a)=1 (a<64)', ok)

    def expand(vals, P):
        eps = [0] * P
        for i in range(P):
            s = sum(eps[j] * _81_g(j, i) for j in range(i)) % 2
            eps[i] = (vals[i] - s) % 2
        return eps
    ok4 = ok5 = True
    for a in range(1, 32):
        P = 1 << a.bit_length()
        e = expand([_81_g(a, x + 1) for x in range(P)], P)
        if not (e[a] == 1 and e[a - 1] == 1 and sum(e) == 2):
            ok4 = False
        for d in range(0, 2 * P + 1):
            for c in range(3):
                e = expand([_81_g(a, c + d * x) for x in range(P)], P)
                top = max([i for i in range(P) if e[i]], default=-1)
                if (d % 2 == 1 and top != a) or (d % 2 == 0 and top > a // 2):
                    ok5 = False
    check('81_02 Fact 4: g_a(x+1) = g_a(x) + g_{a-1}(x) (Pascal), a<32', ok4)
    check('81_02 Fact 5: g_a(c+dx) has leading term g_a for d odd and only terms g_i, i<=a/2, for d even (a<32)', ok5)
    ok6 = True
    for t in range(5):
        P = 1 << (t + 1)
        for a in range(P):
            for b in range(P):
                s = sum(_81_g(a, x) * _81_g(b, x) for x in range(P)) % 2
                if s != (1 if (a | b) == P - 1 else 0):
                    ok6 = False
                if a + b < P and s != (1 if a + b == P - 1 else 0):
                    ok6 = False
    check('81_02 Facts 6, 7: sum over a period of g_a g_b is odd iff a OR b = 2^(t+1)-1 (t<=4)', ok6)
    okL = True
    tight = True
    for a in range(1, 11):
        P = 1 << a.bit_length()
        gv = [[_81_g(i, x) for x in range(P)] for i in range(a + 1)]
        worst = 0
        for bits in range(1 << a):
            f = gv[a][:]
            for i in range(a):
                if bits >> i & 1:
                    f = [u ^ v for u, v in zip(f, gv[i])]
            worst = max(worst, _81_run(f))
        okL = okL and worst <= a
        tight = tight and worst == a
    check('81_02 Lemma (p.39): sum_{i<=a} eps_i g_i with eps_a=1 has at most a consecutive equal values (all 2^a cases, a<=10)', okL)
    check('81_02 the bound a in the Lemma is attained for every a<=10', tight)
    # reader's one-line proof: the a-th difference of f is eps_a
    okd = True
    for a in range(1, 9):
        P = 1 << a.bit_length()
        rnd = random.Random(a)
        for _ in range(20):
            eps = [rnd.randrange(2) for _ in range(a)] + [1]
            f = [sum(eps[i] * _81_g(i, x) for i in range(a + 1)) % 2 for x in range(3 * P)]
            for x in range(P):
                if sum(comb(a, j) * f[x + j] for j in range(a + 1)) % 2 != 1:
                    okd = False
    check('81_02 [reader] Delta^a f = eps_a (mod 2): the Lemma is a finite-difference statement', okd)
    # the colouring chi of (6)
    for n, P in ((2, 4), (3, 8)):
        tab = {x: sum(_81_g(n - 1 + k, x[k - 1]) for k in range(1, n + 1)) & 1
               for x in itertools.product(range(P), repeat=n)}
        check('81_02 (7): chi = sum g_{n-1+k}(x_k) has longest monochromatic line exactly 2n-1 for n=%d' % n,
              _81_ell(tab, n, P) == 2 * n - 1)
    # the colouring chi* (p.43)
    chi, N = _81_chi_star(2)
    tab = {x: chi(x) for x in itertools.product(range(4), repeat=N)}
    check('81_02 (9), n=2: chi* = h_2 + h_3 colours Z^3 with no 4 consecutive collinear points of one colour (so rho(3)<=3)',
          N == 3 and _81_ell(tab, 3, 4) == 3)
    chi, N = _81_chi_star(3)
    tab = {x: chi(x) for x in itertools.product(range(8), repeat=N)}
    check('81_02 (9), n=3: chi* on Z^5 has runs <=5 on 20000 random lines', N == 5 and _81_ell(tab, 5, 8, sample=20000) <= 5)
    chi, N = _81_chi_star(3, all_decompositions=True)
    tab = {x: chi(x) for x in itertools.product(range(8), repeat=N)}
    check('81_02 reading of h_k: summing over ALL carry-free decompositions gives monochromatic infinite lines (so one G_I per I is meant)',
          _81_ell(tab, 5, 8, sample=20000) >= 10 ** 9)

    def W(m):
        return sum(bin(j).count('1') for j in range(1, m + 1))
    check('81_02 N(n) = W(2n-1)-W(n-1) = 3, 5, 8, 10, 13, 16, 20, 22, 25, 28 for n = 2..11',
          [W(2 * n - 1) - W(n - 1) for n in range(2, 12)] == [3, 5, 8, 10, 13, 16, 20, 22, 25, 28])
    ratios = []
    for j in (10, 20, 40, 80, 160, 320, 640):
        n = 1 << j
        Nn = (j + 1) * (1 << j) - j * (1 << (j - 1))          # W(2^(j+1)-1) - W(2^j-1)
        ratios.append((2 * n - 1) * log(Nn) / (Nn * log(2)))
    check('81_02 erratum (10): from (9), rho(N)*log N/(N log 2) -> 4, not 2 (values %s)' % ', '.join('%.3f' % x for x in ratios),
          all(x > 4 for x in ratios) and ratios[-1] < 4.05 and all(ratios[i] > ratios[i + 1] for i in range(1, len(ratios) - 1)))
    check('81_02 the journal version (1981_10, Theorem 2) has 2n r log r/((r-1)^2 log n): for r=2 this is 4 n log 2/log n',
          abs(2 * 2 * log(2) / (2 - 1) ** 2 - 4 * log(2)) < 1e-12)
    # exact small values
    g4, _ = _81_grid_colourable(4)
    g5, nl = _81_grid_colourable(5)
    check('81_02 [reader] every 2-colouring of the 5x5 grid has 3 consecutive collinear points of one colour (60 lines); 4x4 has a colouring without: rho(2)=3',
          g4 and (not g5) and nl == 60)
    lam4 = [10, 3, 1, 12, 5, 14, 7, 8, 3, 10, 12, 1, 14, 5, 8, 7]

    def colour_from_lambda(n, lam):
        tab = {}
        for x in itertools.product(range(4), repeat=n):
            a = sum((xi & 1) << i for i, xi in enumerate(x))
            t = sum(((xi >> 1) & 1) << i for i, xi in enumerate(x))
            tab[x] = _81_par(lam[a] & t)
        return tab
    check('81_02 [reader] explicit 4-periodic colouring of Z^4 (affine on each coset of 2Z^4) with no 4 consecutive collinear points of one colour: rho(4)=3',
          _81_ell(colour_from_lambda(4, lam4), 4, 4) == 3)
    # the covering condition and the rank argument on this example
    V = 16
    C = [[_81_par(lam4[a] & (a ^ b)) for b in range(V)] for a in range(V)]
    okcov = all(C[a][b] or C[b][a] for a in range(V) for b in range(V) if a != b)
    doubles = sum(1 for a in range(V) for b in range(a) if C[a][b] and C[b][a])
    rC = _81_gf2_rank([sum(C[a][b] << b for b in range(V)) for a in range(V)])
    rS = _81_gf2_rank([sum((C[a][b] ^ C[b][a]) << b for b in range(V)) for a in range(V)])
    check('81_02 [reader] n=4 example: every pair of cosets covered, exactly 2^(n-1)=8 pairs covered twice, rank(C)<=n+1, 2^(n-1)-1 <= rank(C+C^T) <= 2n+2',
          okcov and doubles == 8 and rC <= 5 and 7 <= rS <= 10)
    f3 = _81_cover_search(3)
    f4 = _81_cover_search(4)
    f5 = _81_cover_search(5)
    check('81_02 [reader] covering problem solvable for n=3, 4; exhaustive search: NOT solvable for n=5 (%d nodes)' % f5[2],
          f3[0] and f4[0] and f5[0] is False)
    check('81_02 [reader] rank obstruction 2^(n-1)-1 > 2n+2 holds exactly for n>=5',
          [n for n in range(2, 12) if 2 ** (n - 1) - 1 > 2 * n + 2] == list(range(5, 12)))
    # Knuth arrows (p.46)
    def arrow(a, k, n):
        if k == 1:
            return a ** n
        if n == 1:
            return a
        return arrow(a, k - 1, arrow(a, k, n - 1))
    check('81_02 arrows: 3^^3 = 3^27 = 7625597484987; 2^^^3 = 2^^4 = 65536 (F(3,3) of the 1971 paper)',
          arrow(3, 2, 3) == 7625597484987 and arrow(2, 3, 3) == 65536 == arrow(2, 2, 4))


# ----------------------------------------------------------------------------------------------
# 1981_04  On trees containing all small trees
# ----------------------------------------------------------------------------------------------
def _81_uniform_sizes(maxdeg, N):
    """dict size -> number of uniform rooted trees T(b_0..b_{k-1}), 1<=b_j<=maxdeg, with at most N vertices"""
    cnt = {}

    def rec(size, width):
        cnt[size] = cnt.get(size, 0) + 1
        for b in range(1, maxdeg + 1):
            w = width * b
            if size + w > N:
                break
            rec(size + w, w)
    rec(1, 1)
    return cnt


_81_tree_memo = {}


def _81_rooted_trees(m):
    """all rooted trees with m vertices; canonical form = sorted tuple of the children's canonical forms"""
    if m in _81_tree_memo:
        return _81_tree_memo[m]
    if m == 1:
        res = ((),)
    else:
        out = set()

        def rec(remaining, maxsize, maxidx, acc):
            if remaining == 0:
                out.add(tuple(sorted(acc, reverse=True)))
                return
            for s in range(min(remaining, maxsize), 0, -1):
                ts = _81_rooted_trees(s)
                for i, t in enumerate(ts):
                    if s == maxsize and i > maxidx:
                        break
                    rec(remaining - s, s, i, acc + [t])
        rec(m - 1, m - 1, 10 ** 9, [])
        res = tuple(sorted(out))
    _81_tree_memo[m] = res
    return res


def _81_size(t):
    return 1 + sum(_81_size(c) for c in t)


_81_uni_memo = {}


def _81_uniform_set(t):
    """set of sequences (b_0..b_{k-1}) such that the uniform tree T(b) embeds at the root of t"""
    if t in _81_uni_memo:
        return _81_uni_memo[t]
    S = {()}
    cnt = {}
    for c in t:
        for s in _81_uniform_set(c):
            cnt[s] = cnt.get(s, 0) + 1
    for s, c in cnt.items():
        for j in range(1, c + 1):
            S.add((j,) + s)
    S = frozenset(S)
    _81_uni_memo[t] = S
    return S


_81_cont_memo = {}


def _81_contains(B, A):
    """rooted tree A embeds in rooted tree B, root to root (bipartite matching on the children)"""
    key = (B, A)
    if key in _81_cont_memo:
        return _81_cont_memo[key]
    if len(A) > len(B):
        res = False
    elif not A:
        res = True
    else:
        adj = [[j for j in range(len(B)) if _81_contains(B[j], A[i])] for i in range(len(A))]
        match = [-1] * len(B)

        def aug(i, seen):
            for j in adj[i]:
                if j in seen:
                    continue
                seen.add(j)
                if match[j] == -1 or aug(match[j], seen):
                    match[j] = i
                    return True
            return False
        res = all(aug(i, set()) for i in range(len(A)))
    _81_cont_memo[key] = res
    return res


_81_G_memo = {}


def _81_G(n):
    """the Goldberg-Lifshitz tree: a root carrying G(floor((n-1)/k)), k = 1..n-1 (recurrence (10) of the paper)"""
    if n not in _81_G_memo:
        _81_G_memo[n] = () if n <= 1 else tuple(sorted((_81_G((n - 1) // k) for k in range(1, n)), reverse=True))
    return _81_G_memo[n]


def check_1981_04():
    print('--- 1981_04 trees containing all small trees')
    N = 200
    ub = _81_uniform_sizes(2, N)
    beta = [0] * (N + 1)
    beta[1] = 1
    for m in range(2, N + 1):
        beta[m] = beta[m - 1] + (beta[(m - 1) // 2] if m % 2 == 1 else 0)
    check('81_04 recurrence (5) counts the uniform binary trees with EXACTLY n vertices (enumeration, n<=200)',
          all(ub.get(m, 0) == beta[m] for m in range(1, N + 1)))
    check('81_04 these numbers: 1,1,2,2,3,3,5,5,7,7,10,10,13,13,18,18',
          beta[1:17] == [1, 1, 2, 2, 3, 3, 5, 5, 7, 7, 10, 10, 13, 13, 18, 18])
    cum = [0] * (N + 1)
    for m in range(1, N + 1):
        cum[m] = cum[m - 1] + beta[m]
    check('81_04 erratum Lemma 1: the number with AT MOST n vertices (1,2,4,6,9,12,17,22,...) does not satisfy b(2k)=b(2k-1)',
          cum[1:9] == [1, 2, 4, 6, 9, 12, 17, 22] and cum[2] != cum[1])
    # all uniform trees: U(1)=1, U(m+1)=sum_{d|m} U(d)
    N3 = 200000
    U = [0] * (N3 + 2)
    U[1] = 1
    acc = [0] * (N3 + 2)
    r = [0] * (N3 + 2)
    for d in range(1, N3 + 1):
        if d >= 2:
            U[d] = acc[d - 1]
        r[d] = r[d - 1] + U[d]
        u = U[d]
        for m in range(d, N3 + 1, d):
            acc[m] += u
    uu = _81_uniform_sizes(60, 60)
    check('81_04 uniform rooted trees with m vertices: U(m+1) = sum_{d|m} U(d) (enumeration, m<=60); 1,1,2,3,5,6,10,11,16,19,26,27,40',
          all(uu.get(m, 0) == U[m] for m in range(1, 61)) and U[1:14] == [1, 1, 2, 3, 5, 6, 10, 11, 16, 19, 26, 27, 40])
    rr = [0, 1]
    for n in range(1, 400):
        rr.append(1 + sum(rr[n // k] for k in range(1, n + 1)))
    check('81_04 Goldberg-Lifshitz recurrence r(n+1)=1+sum_k r([n/k]): 1,2,4,7,12,18,28,39,55,74,100,127,167',
          rr[1:14] == [1, 2, 4, 7, 12, 18, 28, 39, 55, 74, 100, 127, 167])
    check('81_04 [reader] r(n) = number of uniform rooted trees with at most n vertices (n<=400)',
          all(rr[n] == r[n] for n in range(1, 401)))
    check('81_04 the Lemma (p.266): #uniform subtrees at the root = #vertices, for all 484 rooted trees with <=9 vertices',
          [len(_81_rooted_trees(m)) for m in range(1, 10)] == [1, 1, 2, 4, 9, 20, 48, 115, 286]
          and all(len(_81_uniform_set(t)) == _81_size(t) for m in range(1, 10) for t in _81_rooted_trees(m)))
    check('81_04 the tree G(n) of (10) has r(n) vertices and contains every rooted tree with n vertices (n<=9)',
          [_81_size(_81_G(n)) for n in range(1, 14)] == rr[1:14]
          and all(_81_contains(_81_G(n), t) for n in range(1, 10) for t in _81_rooted_trees(n)))
    check('81_04 [reader] hence r(n) is exact: G(n) contains exactly v(G(n)) uniform trees, all of them needed (n<=13)',
          all(len(_81_uniform_set(_81_G(n))) == _81_size(_81_G(n)) for n in range(1, 14))
          and all(len([s for s in _81_uniform_set(_81_G(n)) if 1 + sum(_p for _p in itertools.accumulate(s, lambda x, y: x * y)) <= n]) == rr[n]
                  for n in range(1, 14)))
    # the triple identity (7) on random trees
    rnd = random.Random(7)
    okt = True
    for trial in range(30):
        n = rnd.randrange(4, 13)
        par = [None] + [rnd.randrange(i) for i in range(1, n)]
        adj = [[] for _ in range(n)]
        for i in range(1, n):
            adj[i].append(par[i])
            adj[par[i]].append(i)

        def side(z, y):
            seen = {z, y}
            stack = [y]
            while stack:
                x = stack.pop()
                for w in adj[x]:
                    if w not in seen:
                        seen.add(w)
                        stack.append(w)
            return len(seen) - 1
        lhs = 0
        for z in range(n):
            sizes = [side(z, y) for y in adj[z]]
            for i, j, k in itertools.permutations(range(len(sizes)), 3):
                lhs += sizes[i] * sizes[j] * sizes[k]
        dist = []
        for s in range(n):
            d = {s: 0}
            queue = [s]
            for x in queue:
                for w in adj[x]:
                    if w not in d:
                        d[w] = d[x] + 1
                        queue.append(w)
            dist.append(d)
        rhs = sum(1 for x, y, z in itertools.permutations(range(n), 3)
                  if dist[x][y] + dist[y][z] != dist[x][z] and dist[y][x] + dist[x][z] != dist[y][z]
                  and dist[x][z] + dist[z][y] != dist[x][y])
        if lhs != rhs or rhs > n ** 3:
            okt = False
    check('81_04 identity (7): sum over z and ordered triples of edges at z of v(T1)v(T2)v(T3) = #ordered noncollinear triples', okt)
    # sizes of the bounds
    Bc = [0] * (N3 + 1)
    be = [0] * (N3 + 1)
    be[1] = Bc[1] = 1
    for m in range(2, N3 + 1):
        be[m] = be[m - 1] + (be[(m - 1) // 2] if m & 1 else 0)
        Bc[m] = Bc[m - 1] + be[m]

    def cterm(X, n):
        return 2 * log(2) * log(X) / log(n) - log(n) + 2 * log(log(n))
    cs = [(cterm(be[n], n), cterm(Bc[n], n), cterm(r[n], n)) for n in (10 ** 2, 10 ** 3, 10 ** 4, 10 ** 5, 2 * 10 ** 5)]
    check('81_04 (4),(1): the "O(1)" in the exponent stays in [1.0,1.2] for b (exact), [1.9,2.3] for the cumulative count, [2.4,2.6] for r(n), n = 10^2..2*10^5',
          all(1.0 < a < 1.2 and 1.9 < b < 2.3 and 2.4 < c < 2.6 for a, b, c in cs))
    glue = [U[n] + r[n // 2] for n in range(2, 14)]
    check('81_04 [reader] the centroid gluing of 1976_02 has U(n)+r([n/2]) vertices: 2,3,5,7,10,14,18,23,31,38,45,58 (n=2..13; exact for n<=8 by batch 08)',
          glue == [2, 3, 5, 7, 10, 14, 18, 23, 31, 38, 45, 58])
    ex = []
    for n in (10 ** 3, 10 ** 4, 10 ** 5, 2 * 10 ** 5):
        lo = Bc[(n - 1) // 3] - 2
        up = U[n] + r[n // 2]
        ex.append(((log(r[n]) - log(lo)) / log(n), (log(r[n]) - log(up)) / log(n)))
    check('81_04 [reader] Theorem 1 gives u(n) >= r(n)/n^x with x = %s; the gluing gives u(n) <= r(n)/n^y with y = %s (announced truth: 3/2)'
          % (', '.join('%.2f' % a for a, b in ex), ', '.join('%.2f' % b for a, b in ex)),
          all(1.3 < a < 1.6 for a, b in ex) and all(0.55 < b < 1 for a, b in ex) and ex[-1][1] > ex[0][1])
    check('81_04 [reader] r(n)/B(n) = n^{o(1)}-like: log(r/B)/log n = %s at 10^3, 10^4, 10^5'
          % ', '.join('%.3f' % (log(r[n] / Bc[n]) / log(n)) for n in (10 ** 3, 10 ** 4, 10 ** 5)),
          log(r[10 ** 5] / Bc[10 ** 5]) / log(10 ** 5) < log(r[10 ** 3] / Bc[10 ** 3]) / log(10 ** 3) < 0.35)
    # reader's pair-counting lower bound: v(v-1) >= r(m)^2/m, m = [n/2]
    def host(n):
        """the centroid gluing: a centre carrying G([n/2]) and G([(n-1)/k]), k = 2..n-1; adjacency lists"""
        adj = [[]]

        def add(t, parent):
            v = len(adj)
            adj.append([parent])
            adj[parent].append(v)
            for c in t:
                add(c, v)
        add(_81_G(n // 2), 0)
        for k in range(2, n):
            add(_81_G((n - 1) // k), 0)
        return adj

    def canon(adj, v, parent):
        return tuple(sorted((canon(adj, w, v) for w in adj[v] if w != parent), reverse=True))

    def within(adj, v, parent, depth):
        return 1 + sum(within(adj, w, v, depth - 1) for w in adj[v] if w != parent) if depth >= 0 else 0

    def usize(seq):
        return 1 + sum(itertools.accumulate(seq, lambda x, y: x * y))
    okp = True
    for n in range(4, 12):
        adj = host(n)
        v = len(adj)
        m = n // 2
        pairs = set()
        sumR = sumW = 0
        for y1 in range(v):
            for y2 in adj[y1]:
                S1 = [q for q in _81_uniform_set(canon(adj, y1, y2)) if usize(q) <= m]
                S2 = [q for q in _81_uniform_set(canon(adj, y2, y1)) if usize(q) <= m]
                w1 = within(adj, y1, y2, m - 1)
                w2 = within(adj, y2, y1, m - 1)
                if len(S1) > w1 or len(S2) > w2:
                    okp = False
                sumR += len(S1) * len(S2)
                sumW += w1 * w2
                pairs.update((a, b) for a in S1 for b in S2)
        if not (v == U[n] + r[m] and len(pairs) == r[m] ** 2 and r[m] ** 2 <= sumR <= sumW <= m * v * (v - 1)):
            okp = False
    check('81_04 [reader] pair counting on the gluing hosts, n=4..11: all r(m)^2 ordered pairs of uniform trees (<=m vertices, m=[n/2]) sit across some edge, '
          'and r(m)^2 <= sum_e R R <= sum_e (vertices within m-1) <= m v(v-1)', okp)

    def pair_lower(n):
        m = n // 2
        need = -(-r[m] ** 2 // m)          # least v with v(v-1) >= need
        v = isqrt(need)
        while v * (v - 1) < need:
            v += 1
        return v
    check('81_04 [reader] the pair bound u(n) >= r([n/2])/sqrt([n/2]) against Theorem 1 and the gluing: 68 / 27 / 612 at n=30, 3483 / 1131 / 54772 at n=100; '
          'it exceeds the Theorem 1 bound for every 8 <= n <= 2000',
          (pair_lower(30), Bc[9] - 2, U[30] + r[15]) == (68, 27, 612) and (pair_lower(100), Bc[33] - 2, U[100] + r[50]) == (3483, 1131, 54772)
          and all(pair_lower(n) > Bc[(n - 1) // 3] - 2 for n in range(8, 2001)))
    px = [(log(r[n]) - log(pair_lower(n))) / log(n) for n in (10 ** 3, 10 ** 4, 10 ** 5, 2 * 10 ** 5)]
    gap = [(log(U[n] + r[n // 2]) - log(pair_lower(n))) / log(n) for n in (10 ** 3, 10 ** 4, 10 ** 5, 2 * 10 ** 5)]
    check('81_04 [reader] pair bound: u(n) >= r(n)/n^x with x = %s (-> 3/2); upper/lower = n^z with z = %s (-> 1/2)'
          % (', '.join('%.2f' % x for x in px), ', '.join('%.3f' % x for x in gap)),
          all(1.1 < x < 1.3 for x in px) and all(0.5 < z < 0.56 for z in gap) and gap[-1] < gap[0])
    check('81_04 [reader] U(n) ~ r([n/2]): U(n)/r([n/2]) = %s at 10^3, 10^4, 10^5 (so the gluing has about 2 r(n/2) vertices)'
          % ', '.join('%.4f' % (U[n] / r[n // 2]) for n in (10 ** 3, 10 ** 4, 10 ** 5)),
          1 < U[10 ** 5] / r[5 * 10 ** 4] < U[10 ** 4] / r[5 * 10 ** 3] < U[10 ** 3] / r[500] < 1.08)
    check('81_04 [reader] U(n) = 1 + sum_{d<=(n-1)/2} U(d)([(n-1)/d]-1) (n<=2000)',
          all(U[n] == 1 + sum(U[d] * ((n - 1) // d - 1) for d in range(1, (n - 1) // 2 + 1)) for n in range(2, 2001)))
    check('81_04 at n=100: Theorem 1 gives u >= 1131 (cumulative count of uniform binary trees with <=33 vertices, minus 2), the gluing gives u <= 54772, r(100) = %d' % r[100],
          Bc[33] - 2 == 1131 and U[100] + r[50] == 54772 and r[100] == 622969)


# ----------------------------------------------------------------------------------------------
CHECKS = [(k, v) for k, v in list(globals().items()) if k.startswith('check_') and callable(v)]

if __name__ == '__main__':
    t00 = time.time()
    for name, fn in CHECKS:
        if ONLY and not any(o in name for o in ONLY):
            continue
        t0 = time.time()
        try:
            fn()
        except Exception as e:      # a crash counts as a failure
            check(name + ': ran without exception', False, repr(e))
        print('     [%s: %.1f s]' % (name, time.time() - t0))
    bad = [n for n, c in _RESULTS if not c]
    print('\n%d checks, %d failed  (%.0f s)' % (len(_RESULTS), len(bad), time.time() - t00))
    for b in bad:
        print('   FAILED: ' + b)
    sys.exit(1 if bad else 0)
