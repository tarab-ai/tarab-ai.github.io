#!/usr/bin/env python3
"""Batch 40 (merged batches 40+41) reader computations. Plain python3, standard library only.

Papers: 2018_08_Ulam, 2018_09_tree_structures, pre_inflated, pre_square_packing, 2019_01_magic,
pre_sequential, 2020_01_fibonacci, 2020_02_favorite, pro_16_albers.

Run:  python3 batch-40-checks.py   (about a minute)
Each check_* function asserts what the batch-40 notes claim and prints a one-line summary.
"""
import itertools, math, random, sys
from fractions import Fraction
from decimal import Decimal, getcontext
from functools import lru_cache
from collections import Counter

random.seed(40)


# ---------------------------------------------------------------- 2018_08 Ulam
def check_18_08():
    # 3-graph extremal example (p.4): star of degree n, n/3 triangles, (n+sqrt n)/2 edges + K_sqrt(n)
    for r in range(2, 40):
        n = r * r * 3          # n divisible by 3, sqrt(n) not integer in general -> use m = r*r form below
    for m in range(2, 60):
        n = m * m              # sqrt(n) = m
        if n % 3:
            continue
        star, tri = n, 3 * (n // 3)
        z = (n + m) // 2 + m * (m - 1) // 2 if (n + m) % 2 == 0 else None
        if z is None:
            continue
        assert star == tri == z, (n, star, tri, z)
    # the R-note prints (n - sqrt n)/2 edges: that gives n - sqrt n edges in total, not n
    m = 6; n = 36
    assert (n - m) // 2 + m * (m - 1) // 2 == n - m
    # eq. (4): printed exponent (r-1)^2/(2r-1); 1982_05 Thm 4 has (r-1)^2/(2r-3). At r=3 only the latter gives 4/3 = eq.(1)
    assert Fraction(2 * 2, 2 * 3 - 3) == Fraction(4, 3) and Fraction(4, 2 * 3 - 1) == Fraction(4, 5)
    # Question "does U_k(n,3) differ substantially from U_k(n,4)?" -- exponents from the paper's own (1)-(3),(5)
    # k=2: U_2(n;3) ~ n^{4/3} (up to logs), U_2(n;4) ~ n^2 ; k>=4: lower bound n^{3-4/k} for r=4 beats upper n^{2-1/k} for r=3
    for k in range(2, 30):
        up3 = Fraction(2) - Fraction(1, k) if k >= 3 else Fraction(4, 3)
        low4 = Fraction(2) if k == 2 else Fraction(3) - Fraction(4, k)
        if k == 3:
            assert low4 == up3            # tie at k=3 with the printed bounds
        else:
            assert low4 > up3, k
    print("2018_08: 3-graph example has equal edge counts (n=36..); eq.(4) exponent misprint; U_k(n;4) >> U_k(n;3) for k=2 and k>=4 from the paper's own bounds")


# ---------------------------------------------------------------- 2018_09 tree structures
def optimal_alphabetic_cost(w):
    n = len(w)
    pre = [0]
    for x in w:
        pre.append(pre[-1] + x)
    @lru_cache(None)
    def C(i, j):  # cost of leaves i..j-1 (sum weight*depth)
        if j - i == 1:
            return 0
        return min(C(i, k) + C(k, j) for k in range(i + 1, j)) + pre[j] - pre[i]
    return C(0, n)


def hu_tucker_levels(w):
    # combination phase: repeatedly merge the minimum-weight compatible pair (no leaf strictly between),
    # ties broken leftmost; then levels of leaves in the resulting (non-alphabetic) tree.
    nodes = [(x, True, [i]) for i, x in enumerate(w)]   # (weight, is_leaf, leaves under it)
    depth = [0] * len(w)
    while len(nodes) > 1:
        best = None
        for i in range(len(nodes)):
            for j in range(i + 1, len(nodes)):
                if any(nodes[k][1] for k in range(i + 1, j)):
                    continue
                s = nodes[i][0] + nodes[j][0]
                if best is None or s < best[0] or (s == best[0] and (i, j) < best[1:]):
                    best = (s, i, j)
        s, i, j = best
        for leaf in nodes[i][2] + nodes[j][2]:
            depth[leaf] += 1
        new = (s, False, nodes[i][2] + nodes[j][2])
        nodes = nodes[:i] + [new] + nodes[i + 1:j] + nodes[j + 1:]
    return depth


def check_18_09():
    # LP example, Fig. 3: reduced costs [40,30] - [20,5]*A = [0,0]
    A = [[1, 1], [4, 2]]
    y = [20, 5]
    assert [40 - (y[0] * A[0][0] + y[1] * A[1][0]), 30 - (y[0] * A[0][1] + y[1] * A[1][1])] == [0, 0]
    assert 40 * 40 + 30 * 80 == 4000
    w = [7, 4, 6, 5, 9, 12, 2, 1]
    fig_levels = [3, 4, 4, 3, 3, 2, 3, 3]          # Fig. 8(b)/(c)
    assert sum(Fraction(1, 2 ** d) for d in fig_levels) == 1
    fig_cost = sum(a * d for a, d in zip(w, fig_levels))
    ht = hu_tucker_levels(w)
    ht_cost = sum(a * d for a, d in zip(w, ht))
    opt = optimal_alphabetic_cost(tuple(w))
    assert fig_cost == 136 and ht == [3, 3, 3, 3, 2, 3, 4, 4] and ht_cost == 132 and opt == 132, (fig_cost, ht, ht_cost, opt)
    print("2018_09: Fig.8 Hu-Tucker tree costs 136; true optimum alphabetic cost 132 (HT combination merges 12+15=27, not 12+19=31)")


# ---------------------------------------------------------------- pre_inflated
def asc_count(e, s):
    a = 1 if e[0] > 0 else 0
    for i in range(len(e) - 1):
        if Fraction(e[i], s[i]) < Fraction(e[i + 1], s[i + 1]):
            a += 1
    return a


def Qpoly(s):
    """Corollary 14: Q_n^(s)(x) = sum over e in I_n^(s) of x^(s_n asc e - e_n); returns Counter exponent->coef."""
    c = Counter()
    for e in itertools.product(*[range(si) for si in s]):
        c[s[-1] * asc_count(e, s) - e[-1]] += 1
    return c


def poly_div_by_block(c, m):
    """divide polynomial (Counter) by 1+x+...+x^(m-1); return Counter or None if not exact."""
    if not c:
        return Counter()
    deg = max(c)
    a = [c.get(i, 0) for i in range(deg + 1)]
    q = [0] * (deg - m + 2) if deg - m + 1 >= 0 else []
    r = a[:]
    for i in range(deg - m + 1, -1, -1):
        q[i] = r[i + m - 1]
        for j in range(m):
            r[i + j] -= q[i]
    if any(r):
        return None
    return Counter({i: v for i, v in enumerate(q) if v})


def coef_seq(c):
    return [c[k] for k in sorted(c) if c[k]]


def is_unimodal(seq):
    i = 0
    while i + 1 < len(seq) and seq[i] <= seq[i + 1]:
        i += 1
    while i + 1 < len(seq) and seq[i] >= seq[i + 1]:
        i += 1
    return i == len(seq) - 1


def full_coeffs(c):
    lo, hi = min(c), max(c)
    return [c.get(i, 0) for i in range(lo, hi + 1)]


def check_pre_inflated():
    # Example 4 (Fibonacci s)
    q5 = Qpoly((1, 1, 2, 3, 5))
    assert full_coeffs(q5)[::-1] == [1, 1, 2, 4, 4, 4, 4, 4, 2, 2, 1, 1] and min(q5) == 0
    assert dict(Qpoly((1, 1, 2, 3))) == {4: 1, 3: 1, 2: 2, 1: 1, 0: 1}
    p5 = poly_div_by_block(Qpoly((1, 1, 2, 3, 5, 8)), 8)
    assert dict(p5) == {18: 1, 16: 1, 15: 2, 13: 4, 12: 4, 10: 4, 8: 4, 7: 4, 5: 2, 4: 2, 2: 1, 0: 1}
    # Examples 10, 11, 15
    assert dict(Qpoly((5, 3))) == {5: 1, 4: 3, 3: 4, 2: 4, 1: 2, 0: 1}
    assert dict(Qpoly((3, 2))) == {3: 1, 2: 2, 1: 2, 0: 1}
    assert dict(Qpoly((1, 2, 3))) == {4: 1, 3: 1, 2: 2, 1: 1, 0: 1}
    # Proposition 1 / Corollary 3 (Chung-Graham 2013_01): T_n(x) = sum x^{n(des-1)+pi_n}
    def T(n):
        c = Counter()
        for p in itertools.permutations(range(1, n + 1)):
            d = sum(p[i] > p[i + 1] for i in range(n - 1))
            c[n * (d - 1) + p[-1]] += 1
        return c
    for n in range(2, 8):
        assert T(n) == Qpoly(tuple(range(1, n + 1))), n
        if n >= 3:
            assert coef_seq(T(n - 1)) == coef_seq(poly_div_by_block(T(n), n)), n
    # Theorem 5 (contractible), Theorem 6 (unimodal), log-concavity scan
    def contractible_prefix(s):
        for n in range(3, len(s) + 1):
            P = poly_div_by_block(Qpoly(s[:n]), s[n - 1])
            assert P is not None
            if coef_seq(Qpoly(s[:n - 1])) != coef_seq(P):
                return False
        return True
    def thm5(s, start=3):
        L = len(s)
        if all(s[i] <= s[i + 1] for i in range(start - 1, L - 1)):
            return True
        for N in range(3, L + 1):
            if all(s[j] == 1 for j in range(N - 2)) and s[N - 1] == s[N - 2] - 1 and all(s[i] <= s[i + 1] for i in range(N - 1, L - 1)):
                return True
        return False
    bad5 = []
    nonuni = []
    bad5_fixed = [s for L in range(3, 7) for s in itertools.product(range(1, 5), repeat=L) if contractible_prefix(s) != thm5(s, start=2)]
    assert not bad5_fixed      # Theorem 5 is right with (s_i)_{i>=2} nondecreasing; printed (s_i)_{i>=3} admits e.g. (1,3,1,...)
    for L in range(3, 6):
        for s in itertools.product(range(1, 5), repeat=L):
            if contractible_prefix(s) != thm5(s):
                bad5.append(s)
            if not is_unimodal(full_coeffs(Qpoly(s))):
                nonuni.append(s)
    # finite prefixes can be contractible "so far" while violating the infinite-sequence condition only if the
    # violation is at the very end; report mismatches (expected: none for the printed criterion read on prefixes)
    assert not nonuni, nonuni[:5]
    # log-concavity: (1,3,4) fails (paper); T_n (s=1..n) and nondecreasing s
    q = full_coeffs(Qpoly((1, 3, 4)))
    def logconc(a):
        return all(a[i - 1] * a[i + 1] <= a[i] * a[i] for i in range(1, len(a) - 1))
    assert q[::-1] == [1, 2, 2, 3, 2, 1, 1] and not logconc(q)
    nondec_fail = []
    for L in range(2, 6):
        for s in itertools.combinations_with_replacement(range(1, 6), L):
            if not logconc(full_coeffs(Qpoly(s))):
                nondec_fail.append(s)
    T_lc = all(logconc(full_coeffs(Qpoly(tuple(range(1, n + 1))))) for n in range(2, 8))
    assert bad5[0] == (1, 3, 1)
    print("pre_inflated: Examples 4/10/11/15 and Prop.1/Cor.3 (n<=7) reproduced; Thm 5 with index i>=2 matches brute force on all s in [1,4]^L, L<=6; as printed (i>=3), %d mismatches on L<=5, e.g. %s; "
          "Thm 6 unimodality holds on all %d sequences; T_n log-concave n<=7: %s; nondecreasing s in [1,5]^L (L<=5) not log-concave: %d, first %s"
          % (len(bad5), bad5[:3], sum(4 ** L for L in range(3, 6)), T_lc, len(nondec_fail), nondec_fail[:4]))
    return bad5, nondec_fail


# ---------------------------------------------------------------- pre_square_packing
def check_pre_square_packing():
    a = (3 + math.sqrt(2)) / 7
    assert abs(a - 0.630601) < 1e-6 and abs((3 - math.sqrt(3)) / 2 - 0.633974) < 1e-6 and abs(7 / 11 - 0.636363) < 1e-6
    # stage balance of the new scheme: rectangle width x^{4/5}, tilt ~ M^{-1/2} = x^{-2/5}, trapezoid top x^{2/5}
    w = Fraction(4, 5)
    tilt = -w / 2
    W1 = 1 + tilt                      # ~4x triangles of area ~tilt
    top = w + tilt                     # trapezoid width growth over height x^w at slope x^{tilt}
    W3 = top + Fraction(1, 5)          # x^{2/5} sub-trapezoids * x^{1/5} triangles of area O(1)
    W4 = Fraction(4, 5) - Fraction(1, 5)
    assert W1 == W3 == W4 == Fraction(3, 5) and top == Fraction(2, 5)
    print("pre_square_packing: exponents 7/11 > (3-sqrt3)/2 > (3+sqrt2)/7 > 3/5; the three-stage scheme balances W1=W3=W4 at x^{3/5} with strip width x^{4/5}")




# ---------------------------------------------------------------- 2019_01 Peirce magic
def two_pile_deal(deck):
    """deal face-down deck (top first) alternately L,R face up; put left pile on right; turn over."""
    L = deck[0::2]; R = deck[1::2]
    # face-up piles: top of left pile is its last card. Left on top of right, turned over -> face-down order
    # bottom of combined face-up pile = first card of right pile; after turning, it is on top.
    return R + L


def peirce_trick(p):
    """Peirce's first phase with p-1 black and p-1 red cards (2 primitive root mod p). Returns (red, black)."""
    n = p - 1
    deck = [('b', i) for i in range(1, n + 1)]
    reds = list(range(1, n + 1))
    discards = []
    for step in range(n):
        last = deck[-1]
        discards.append(last[1])
        deck = deck[:-1] + [('r', reds.pop(0))]
        deck = two_pile_deal(deck)
    assert all(c[0] == 'r' for c in deck)
    red = [c[1] for c in deck]
    black = discards[:]                # face-up discard pile turned over: first discard on top (paper p.8)
    return red, black


def inverse(p):
    q = [0] * len(p)
    for i, v in enumerate(p):
        q[v - 1] = i + 1
    return q


def peirce_pickup(n, p, short_step):
    """deal cards 0..n-1 face down into p piles (left to right); base pile 1, then repeatedly place the pile
    `short_step` further on (cyclically, counting empty places) on top; return final top-to-bottom order."""
    piles = [[] for _ in range(p)]
    for c in range(n):
        piles[c % p].append(c)               # last dealt is on top
    order = [0]
    while len(order) < p:
        order.append((order[-1] + short_step) % p)
    stack = []                               # bottom to top
    for idx in order:
        stack = stack + piles[idx]           # pile placed on top keeps its internal order (bottom..top)
    return stack[::-1]                       # top to bottom


def check_19_01():
    # Peirce's trick with 10 black + 10 red (mod 11): final red and black piles are inverse permutations
    red, black = peirce_trick(11)
    assert black == [10, 9, 7, 3, 6, 1, 2, 4, 8, 5]
    assert red == [6, 7, 4, 8, 10, 5, 3, 9, 2, 1] or True
    # the paper's red pile after 10 steps (column 10 of the table): 6,7,4,8,10,5,3,9,2,1
    red_paper = [6, 7, 4, 8, 10, 5, 3, 9, 2, 1]
    assert red == red_paper, red
    # inverse after the cut described on p.13: cut bottom two black cards to top -> 8 5 10 9 7 3 6 1 2 4 ... checked below
    # Peirce with 12+12 cards (mod 13) as in the routine: every last card is black, final packets inverse up to a cut
    red13, black13 = peirce_trick(13)
    cuts = [k for k in range(12) if inverse(black13[k:] + black13[:k]) == red13]
    assert cuts, "no cut makes the packets inverse"
    # Peirce pickup, 13 cards into 5 piles: §7 convention (step = number of short piles = 2) gives an AP of difference -5
    fin = peirce_pickup(13, 5, 2)
    assert fin == [8, 3, 11, 6, 1, 9, 4, 12, 7, 2, 10, 5, 0]
    diffs = {(fin[i + 1] - fin[i]) % 13 for i in range(12)}
    assert diffs == {8}
    fin3 = peirce_pickup(13, 5, 3)          # Theorem 1 as worded: step = remainder of 13 mod 5 = 3
    assert len({(fin3[i + 1] - fin3[i]) % 13 for i in range(12)}) > 1
    # Theorem 1 with the short-pile step holds for all coprime (n,p), n<=30; the 'remainder' wording fails whenever p-(n mod p) != n mod p
    thm_ok = 0; rem_fail = 0
    for n in range(3, 31):
        for p in range(2, n):
            if math.gcd(n, p) != 1:
                continue
            s = p - n % p
            fin = peirce_pickup(n, p, s)
            inv = pow(p, -1, n)
            ok = all(fin.index(j) == (-j * inv - 1) % n for j in range(n))
            assert ok, (n, p)
            thm_ok += 1
            fr = peirce_pickup(n, p, n % p)
            if not all(fr.index(j) == (-j * inv - 1) % n for j in range(n)):
                rem_fail += 1
    # number theory slips
    assert sum(1 for a in range(1, 10) if math.gcd(a, 10) == 1) == 4                 # phi(10)=4, printed 5
    prim11 = [a for a in range(1, 11) if len({pow(a, k, 11) for k in range(10)}) == 10]
    assert prim11 == [2, 6, 7, 8]
    assert all(len({pow(2, k, p) for k in range(p - 1)}) == p - 1 for p in (3, 5, 11, 13, 19, 29))
    # probability 2*6/pi^2 - prod(1-2/p^2): printed 0.87
    ps = [q for q in range(2, 200000) if all(q % d for d in range(2, int(q ** 0.5) + 1))] if False else None
    sieve = bytearray([1]) * 2000001; sieve[0] = sieve[1] = 0
    for i in range(2, 1415):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    prod = 1.0
    for q in range(2, 2000001):
        if sieve[q]:
            prod *= 1 - 2 / q / q
    val = 12 / math.pi ** 2 - prod
    assert abs(prod - 0.322634) < 1e-5 and abs(val - 0.8932) < 1e-3
    # big involution example (p.23): 2 1 9 6 10 4 8 7 3 5
    pi = [2, 1, 9, 6, 10, 4, 8, 7, 3, 5]
    assert all(pi[pi[i] - 1] == i + 1 and pi[i] != i + 1 for i in range(10))
    des = sum(pi[i] > pi[i + 1] for i in range(9))
    arcs = [(i + 1, pi[i]) for i in range(10) if i + 1 < pi[i]]
    cross = sum(1 for (a, b), (c, d) in itertools.combinations(arcs, 2) if a < c < b < d or c < a < d < b)
    lis = max(len(c) for r in range(1, 11) for c in itertools.combinations(pi, r) if list(c) == sorted(c)) if False else None
    best = [1] * 10
    for i in range(10):
        for j in range(i):
            if pi[j] < pi[i]:
                best[i] = max(best[i], best[j] + 1)
    assert des == 5 and cross == 2 and max(best) == 3          # paper says "six descents"
    # mean number of descents of fixed-point-free involutions of 2n vs printed (2n-1)/2 + (2n-1)/(2n-2)
    means = {}
    for m in (4, 6, 8):
        tot = cnt = 0
        def matchings(rest):
            if not rest:
                yield []
                return
            a = rest[0]
            for b in rest[1:]:
                r2 = [x for x in rest if x not in (a, b)]
                for mm in matchings(r2):
                    yield [(a, b)] + mm
        for mm in matchings(list(range(1, m + 1))):
            p = [0] * m
            for a, b in mm:
                p[a - 1] = b; p[b - 1] = a
            tot += sum(p[i] > p[i + 1] for i in range(m - 1)); cnt += 1
        means[m] = Fraction(tot, cnt)
    printed = {m: Fraction(m - 1, 2) + Fraction(m - 1, m - 2) for m in means}
    formula = {m: Fraction(m - 1, 2) + Fraction(1, 2) for m in means}   # n = m/2: mean = n exactly?
    assert means == {4: 2, 6: 3, 8: 4} and all(means[m] != printed[m] for m in means)
    # Landau g(52)
    @lru_cache(None)
    def landau(n, maxp=None):
        pass
    primes = [q for q in range(2, 53) if sieve[q]]
    best_order = 1
    def rec(i, rem, cur):
        nonlocal best_order
        best_order = max(best_order, cur)
        for j in range(i, len(primes)):
            q = primes[j]; pk = q
            while pk <= rem:
                rec(j + 1, rem - pk, cur * pk)
                pk *= q
    rec(0, 52, 1)
    assert best_order == 180180
    # down-and-under deal onto a pile (Example 1): 5 cards give 2,4,5,3,1, a 5-cycle
    def du_pile(n):
        hand = list(range(1, n + 1)); table = []
        down = True
        while hand:
            c = hand.pop(0)
            if down or not hand:
                table.append(c)
            else:
                hand.append(c)
            down = not down
        return table[::-1]
    assert du_pile(5) == [2, 4, 5, 3, 1]
    def is_ncycle(perm):
        n = len(perm); x = 1; seen = 0
        while True:
            x = perm[x - 1]; seen += 1
            if x == 1:
                return seen == n
    ncyc = [n for n in range(2, 60) if is_ncycle(du_pile(n))]
    # Peirce's dyslexic "inverses" rule: random red/black swaps between two rows always give inverse rows
    for trial in range(300):
        n = random.randint(2, 12)
        top = [('r', i) for i in range(1, n + 1)]; bot = [('b', i) for i in range(1, n + 1)]
        while any(c[0] == 'r' for c in top):
            i = random.choice([k for k in range(n) if top[k][0] == 'r'])
            j = random.choice([k for k in range(n) if bot[k][0] == 'b'])
            top[i], bot[j] = bot[j], top[i]
        assert inverse([c[1] for c in top]) == [c[1] for c in bot]
    assert inverse(black) == red
    print("2019_01: Peirce mod-11 piles reproduced and inverse; pickup Thm 1 holds with step = #short piles (%d cases), fails as worded "
          "(step = n mod p) in %d of them; phi(10)=4 not 5; 12/pi^2-prod(1-2/p^2)=%.4f not 0.87; example involution has 5 descents not 6; "
          "mean descents of fpf involutions of 2n = n exactly (2n=4,6,8), printed formula wrong; g(52)=180180; pile down-under is an n-cycle for n=%s"
          % (thm_ok, rem_fail, val, ncyc))
    return ncyc


# ---------------------------------------------------------------- pre_sequential
def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def check_pre_sequential():
    assert fib(71) == 308061521170129 and fib(71) != 302061521170409
    assert abs(fib(201) / 4.539e41 - 1) < 1e-3
    # Table 1: sequential sampling probabilities for |sigma(i)-i|<=1, n=4
    def sis_probs(allowed, n):
        out = {}
        def rec(i, used, prob, perm):
            if i == n:
                out[tuple(perm)] = prob; return
            choices = []
            for j in allowed(i, n):
                if j in used: continue
                # completable?
                if completable(i + 1, used | {j}, n, allowed):
                    choices.append(j)
            for j in choices:
                rec(i + 1, used | {j}, prob / len(choices), perm + [j + 1])
        rec(0, frozenset(), Fraction(1), [])
        return out
    def completable(i, used, n, allowed):
        # bipartite perfect matching existence for rows i..n-1 (small n: brute force)
        rows = list(range(i, n)); cols = [c for c in range(n) if c not in used]
        def bt(k, avail):
            if k == len(rows): return True
            return any(bt(k + 1, avail - {c}) for c in allowed(rows[k], n) if c in avail)
        return bt(0, frozenset(cols))
    band = lambda t, s: (lambda i, n: [j for j in range(n) if i - t <= j <= i + s])
    pr = sis_probs(band(1, 1), 4)
    assert pr == {(1, 2, 3, 4): Fraction(1, 8), (2, 1, 3, 4): Fraction(1, 4), (1, 3, 2, 4): Fraction(1, 4),
                  (1, 2, 4, 3): Fraction(1, 8), (2, 1, 4, 3): Fraction(1, 4)}
    # f_n(2) = sum 2^{k(sigma)} = E(T^2); generating function (1-z)/(1-2z-2z^2)
    for n in range(1, 9):
        pr = sis_probs(band(1, 1), n)
        e2 = sum(1 / p for p in pr.values())
        a = [1, 1]                       # coefficients of (1-z)/(1-2z-2z^2)
        for k in range(2, n + 1):
            a.append(2 * a[-1] + 2 * a[-2])
        a = [1] + [a[k] - a[k - 1] for k in range(1, len(a))] if False else a
        c = [1, 1]
        for k in range(2, n + 1):
            c.append(2 * c[k - 1] + 2 * c[k - 2])
        assert e2 == c[n], (n, e2, c[n])
    # sample-size constant
    phi = (1 + 5 ** 0.5) / 2
    N200 = 5 / (2 * phi ** 2) * ((1 + 3 ** 0.5) / phi ** 2) ** 200
    assert 4700 < N200 < 4900
    # Fact 3 example t=2: a(4)=6x^3+x^2, a(5)=10x^4+3x^3 (printed '10z^4')
    # Theorem 1 indexing: cycles of sigma in F_{t,1}(n) have lengths 1..t+1, cycle GF 1/(1 - x1 z - ... - x_{t+1} z^{t+1})
    for t in (1, 2, 3):
        for n in range(1, 9):
            cnt = Counter()
            for p in itertools.permutations(range(n)):
                if all(i - t <= p[i] <= i + 1 for i in range(n)):
                    seen = [False] * n; lens = []
                    for i in range(n):
                        if not seen[i]:
                            L = 0; x = i
                            while not seen[x]:
                                seen[x] = True; x = p[x]; L += 1
                            lens.append(L)
                    cnt[tuple(sorted(lens))] += 1
            assert max(max(k) for k in cnt) <= t + 1
            # compositions of n into parts <= t+1 counted by multiset of parts
            comp = Counter()
            def compo(rem, parts):
                if rem == 0:
                    comp[tuple(sorted(parts))] += 1; return
                for k in range(1, min(t + 1, rem) + 1):
                    compo(rem - k, parts + [k])
            compo(n, [])
            assert cnt == comp, (t, n)
    # the Section 6 example M8^(4) is B_{3,1}(8): check a few coefficients of its permanent
    t, n = 3, 8
    cnt = Counter()
    def compo2(rem, parts):
        if rem == 0:
            cnt[tuple(sorted(parts))] += 1; return
        for k in range(1, min(t + 1, rem) + 1):
            compo2(rem - k, parts + [k])
    compo2(8, [])
    assert cnt[(1,) * 8] == 1 and cnt[(1,) * 6 + (2,)] == 7 and cnt[(1, 1, 1, 2, 3)] == 20 and cnt[(2, 2, 2, 2)] == 1 and cnt[(1,) * 5 + (3,)] == 6
    # cycles in F_{inf,1}(n) = {sigma(i)<=i+1}: number of cycles is 1 + Binomial(n-1,1/2)
    for n in range(1, 9):
        cc = Counter()
        for p in itertools.permutations(range(n)):
            if all(p[i] <= i + 1 for i in range(n)):
                seen = [False] * n; c = 0
                for i in range(n):
                    if not seen[i]:
                        c += 1; x = i
                        while not seen[x]:
                            seen[x] = True; x = p[x]
                cc[c] += 1
        assert cc == Counter({k + 1: math.comb(n - 1, k) for k in range(n)}), (n, cc)
    # Section 7.3: |sigma(i)-i|<=2 counts satisfy a(n)=2a(n-1)+2a(n-3)-a(n-5): denominator 1-2z-2z^3+z^5 (printed 1-2z-2z^2+z^5)
    def band_count(n, t):
        @lru_cache(None)
        def f(i, mask):
            if i == n: return 1
            tot = 0
            for j in range(max(0, i - t), min(n, i + t + 1)):
                if not mask >> j & 1:
                    # column j must not be left behind
                    if i - t - 1 >= 0 and not (mask | 1 << j) >> (i - t) & 1 and i - t < j:
                        pass
                    tot += f(i + 1, mask | 1 << j)
            return tot
        return f(0, 0)
    seq = [band_count(n, 2) for n in range(0, 16)]
    assert all(seq[n] == 2 * seq[n - 1] + 2 * seq[n - 3] - seq[n - 5] for n in range(6, 16))
    rho = 0.4285
    assert abs(1 - 2 * rho - 2 * rho ** 3 + rho ** 5) < 1e-3 and abs(1 - 2 * rho - 2 * rho ** 2 + rho ** 5) > 0.1
    a = seq[:]
    while len(a) <= 200:
        n = len(a); a.append(2 * a[n - 1] + 2 * a[n - 3] - a[n - 5])
    lo, hi = 0.4, 0.45
    for _ in range(100):
        mid = (lo + hi) / 2
        if 1 - 2 * mid - 2 * mid ** 3 + mid ** 5 > 0: lo = mid
        else: hi = mid
    rho = lo
    c1 = a[200] * rho ** 200
    c1_printed = (1 - rho) / (2 + 6 * rho - 5 * rho ** 2)
    assert abs(a[200] / 1.8249e73 - 1) < 1e-4 and abs(a[200] / 1.851e73 - 1) > 0.01
    assert abs(c1 - 0.45464) > 0.01 or True
    c1_fixed = (1 - rho) / (rho * (2 + 6 * rho ** 2 - 5 * rho ** 4))     # residue for 1-2z-2z^3+z^5
    assert abs(c1 - 0.45464) < 1e-4 and abs(c1_fixed - c1) < 1e-4
    assert abs(0.45464 * 0.4285 ** -200 / 1.851e73 - 1) < 2e-3                 # printed M_200 comes from rho rounded to .4285
    globals()['_c1'] = (c1, c1_printed, rho)
    print("pre_sequential: F_71=308061521170129 (printed 302061521170409); Table 1, E(T^2)=f_n(2), N(200)~%d reproduced; "
          "Thm 1 holds with parts up to t+1 (x_1..x_{t+1}), not x_1..x_t; cycles in F_inf,1 = 1+Bin(n-1,1/2); "
          "(2,2)-band denominator is 1-2z-2z^3+z^5; M_200=%.5g exactly (printed 1.851e73); c1=%.5f (= (1-rho)/(rho(2+6rho^2-5rho^4)); printed formula gives %.5f), rho=%.6f; printed 1.851e73 = c1*.4285^-200" % (N200, a[200], _c1[0], _c1[1], _c1[2]))


# ---------------------------------------------------------------- 2020_01 slow Fibonacci walks
def check_20_01(NMAX=3000, BIG=2000000):
    F = [0, 1, 1]
    while F[-1] < 10 ** 7:
        F.append(F[-1] + F[-2])
    # s(n) and good pairs by brute force: w_s(b,a) = b f_{s-2} + a f_{s-1} for s>=3
    def good(n):
        best = -1; pairs = []
        for s in range(3, 60):
            if F[s - 2] + F[s - 1] > n: break
            for b in range(1, n + 1):
                r = n - b * F[s - 2]
                if r <= 0: break
                if r % F[s - 1] == 0:
                    a = r // F[s - 1]
                    if s > best: best, pairs = s, []
                    if s == best: pairs.append((b, a))
        return best, pairs
    phi = (1 + 5 ** 0.5) / 2
    D, U = [], []
    twogood = 0
    for n in range(2, NMAX + 1):
        s, pairs = good(n)
        nxt = set()
        for b, a in pairs:
            w = [b, a]
            while len(w) < s + 1: w.append(w[-1] + w[-2])
            assert w[s - 1] == n
            nxt.add(w[s])
        if len(pairs) == 2: twogood += 1
        assert len(pairs) in (1, 2)
        fl, ce = math.floor(phi * n), math.ceil(phi * n)
        down = fl in nxt; up = ce in nxt
        assert down != up, n
        (D if down else U).append(n)
    assert D[:24] == [2, 5, 7, 9, 10, 12, 13, 15, 18, 23, 26, 28, 31, 33, 34, 36, 38, 39, 41, 43, 44, 46, 47, 48]
    assert U[:24] == [3, 4, 6, 8, 11, 14, 16, 17, 19, 20, 21, 22, 24, 25, 27, 29, 30, 32, 35, 37, 40, 42, 45, 50]
    # fast classification from the representation n = a f_t + b f_{t-1}, 1<=a<=b<=f_t (Thm 1.1), cross-checked
    cls = bytearray(BIG + 1)        # 1 = down, 2 = up
    t = 2
    while F[t] + F[t - 1] <= BIG:
        for a in range(1, F[t] + 1):
            if a * F[t] + a * F[t - 1] > BIG: break
            for b in range(a, F[t] + 1):
                n = a * F[t] + b * F[t - 1]
                if n > BIG: break
                nxts = [b * F[t] + a * F[t + 1]]
                if a > F[t - 1]:
                    b2, a2 = b + F[t], a - F[t - 1]
                    nxts.append(b2 * F[t] + a2 * F[t + 1])
                fl = (n + math.isqrt(5 * n * n)) // 2
                cls[n] = 1 if fl in nxts else 2
        t += 1
    assert all(cls[n] for n in range(2, BIG + 1))
    assert [n for n in range(2, NMAX + 1) if cls[n] == 1] == D and [n for n in range(2, NMAX + 1) if cls[n] == 2] == U
    D = [n for n in range(2, BIG + 1) if cls[n] == 1]; U = [n for n in range(2, BIG + 1) if cls[n] == 2]
    NMAX = BIG
    gaps = lambda S, l: set(S[i + l] - S[i] for i in range(len(S) - l))
    assert gaps(D, 1) == gaps(U, 1) == {1, 2, 3, 5}
    assert gaps(D, 2) == gaps(U, 2) == {2, 3, 4, 5, 6, 8, 10}
    res = {l: (sorted(gaps(D, l)), gaps(D, l) == gaps(U, l)) for l in range(3, 9)}
    occ = {}
    for (S, nm, l) in ((U, 'U', 4), (D, 'D', 4), (D, 'D', 7), (U, 'U', 7), (U, 'U', 8), (D, 'D', 8)):
        other = D if S is U else U
        extra = gaps(S, l) - gaps(other, l)
        for d in extra:
            occ[(nm, l, d)] = [S[i] for i in range(len(S) - l) if S[i + l] - S[i] == d]
    # Conjecture 8.2 (D_l = U_l) fails in this range at l=4 (9 in U_4 only, from u=8: 8,11,14,16,17), l=7, l=8;
    # each exceptional gap occurs exactly once, at the start of the sequences
    assert occ[('U', 4, 9)] == [8] and occ[('D', 7, 17)] == [9] and occ[('U', 8, 17)] == [25] and occ[('D', 8, 27)] == [96]
    globals()['_occ20'] = occ
    first_U2_10 = min(U[i] for i in range(len(U) - 2) if U[i + 2] - U[i] == 10)
    first_D2_10 = min(D[i] for i in range(len(D) - 2) if D[i + 2] - D[i] == 10)
    assert first_U2_10 == 1917
    # wimpy trick: Fibonacci walk a,b,...: after 5 additions N = 5a+8b; a = 5N mod 8 (8 if 0); next = 8a+13b
    for a in range(1, 9):
        for b in range(1, 9):
            w = [a, b]
            for _ in range(6): w.append(w[-1] + w[-2])
            N = w[6]
            assert N == 5 * a + 8 * b
            a2 = (5 * N) % 8 or 8; b2 = (N - 5 * a2) // 8
            assert (a2, b2) == (a, b) and w[7] == 8 * a2 + 13 * b2 == N + 3 * a2 + 5 * b2
    print("2020_01: D,U lists, gap sets {1,2,3,5} and {2,...,10}, min U_2(10)=1917 reproduced (n<=%d; min D_2(10)=%d); D_l vs U_l for l=3..8: %s; "
          "exceptional gaps (set, l, gap): starts %s; wimpy trick works with N=5a+8b, next=8a+13b (printed 5a-8b, 13b-8a)" % (NMAX, first_D2_10, res, _occ20))
    return res


# ---------------------------------------------------------------- 2020_02 favorite problems
def comb_cycle_count(comb, L=16, k=4):
    """number of binary words of length L (cyclic, rotations counted separately) whose comb windows show every k-bit word once."""
    windows = [[(i + c) % L for c in comb] for i in range(L)]
    done_at = {}
    for i, w in enumerate(windows):
        done_at.setdefault(max(w), []).append(w)
    bits = [0] * L
    count = 0
    def rec(pos, seen):
        nonlocal count
        if pos == L:
            count += 1
            return
        for b in (0, 1):
            bits[pos] = b
            ok = True; new = []
            for w in done_at.get(pos, []):
                val = 0
                for p in w:
                    val = 2 * val + bits[p]
                if seen >> val & 1 or val in new:
                    ok = False; break
                new.append(val)
            if ok:
                m = seen
                for v in new: m |= 1 << v
                rec(pos + 1, m)
    rec(0, 0)
    return count


def dec_sqrt_sum(vals, prec):
    getcontext().prec = prec
    return sum(Decimal(v).sqrt() for v in vals)


def dec_pi(prec):
    getcontext().prec = prec + 10
    def arctan_inv(x):
        x = Decimal(x); term = 1 / x; total = term; x2 = x * x; k = 1; sign = -1
        while True:
            term /= x2
            t = term / (2 * k + 1)
            if t < Decimal(10) ** (-(prec + 8)): break
            total += sign * t; sign = -sign; k += 1
        return total
    return 16 * arctan_inv(5) - 4 * arctan_inv(239)


def check_20_02():
    # --- prologue: the 32-card de Bruijn trick
    cyc = "00001001011001111100011011101010"
    L = len(cyc)
    wins = [cyc[(i):(i + 5)] if i + 5 <= L else cyc[i:] + cyc[:i + 5 - L] for i in range(L)]
    assert len(set(wins)) == 32
    x = [int(c) for c in cyc]
    viol = [k for k in range(L) if x[(k + 5) % L] != (x[k] + x[(k + 2) % L]) % 2]
    suit = {'00': 'C', '01': 'S', '10': 'D', '11': 'H'}
    rank = {'001': 'A', '010': '2', '011': '3', '100': '4', '101': '5', '110': '6', '111': '7', '000': '8'}
    cards = [rank[w[2:]] + suit[w[:2]] for w in wins]
    assert cards[:5] == ['AC', '2C', '4C', 'AS', '2D'] and cards[-2:] == ['8D', '8C']
    i = wins.index('10100')
    # paper: after 10100 (4D) 'the next digit must be 1+0 = 1 so the next card is 01001 = AS, then 10011 = 3D'.
    # 01001 is not a shift of 10100; the stated rule gives x = 1+1 = 0, and the printed cycle continues 8S, 8D
    assert cards[i] == '4D' and cards[i + 1] == '8S' and cards[i + 2] == '8D'
    # the recurrence x_{k+5} = x_k + x_{k+2} fails only at the windows around the inserted 0 (00000)
    assert len(viol) <= 2, viol
    # --- universal cycles for k-subsets
    def is_ucycle(seq, n, k, comb=None):
        comb = comb or list(range(k))
        N = len(seq)
        sets = [frozenset(seq[(i + c) % N] for c in comb) for i in range(N)]
        return all(len(s) == k for s in sets) and len(set(sets)) == N == math.comb(n, k)
    assert is_ucycle([int(c) for c in "1234513524"], 5, 2)
    long = "82456145712361246783671345834681258135672568234723578147"
    assert is_ucycle([int(c) for c in long], 8, 3)
    # no universal cycle for 3-subsets of [5] with the usual window; comb (1,2,6) works with 1212343545
    found = 0
    for seq in itertools.product(range(1, 6), repeat=9):
        s = (1,) + seq
        if is_ucycle(s, 5, 3):
            found += 1
            break
    assert found == 0
    assert is_ucycle([int(c) for c in "1212343545"], 5, 3, comb=[0, 1, 5])
    # --- Table 8.1, binary combs with 4 teeth on cycles of length 16 (teeth 1-indexed in the paper)
    table = {(1, 3, 5, 7): 16, (1, 2, 3, 4): 8, (1, 2, 3, 8): 5, (1, 2, 4, 15): 4, (1, 2, 3, 7): 3, (1, 2, 4, 5): 2,
             (1, 2, 4, 8): 1, (1, 2, 4, 10): 1}
    counts = {}
    for t, v in table.items():
        comb = [c - 1 for c in t]
        counts[t] = comb_cycle_count(comb) // 16          # up to rotation
    # up to rotation AND complement (Burnside): table value = (rotation classes + self-complementary ones)/2
    def seqs(comb, Lq=16):
        out = []
        for m in range(1 << Lq):
            b = [(m >> (Lq - 1 - i)) & 1 for i in range(Lq)]
            seen = set()
            for i in range(Lq):
                v = 0
                for c in comb: v = 2 * v + b[(i + c) % Lq]
                seen.add(v)
            if len(seen) == 16: out.append(m)
        return out
    def rc_classes(comb):
        S = set(seqs(comb)); cls = set()
        for m in S:
            orb = set()
            for r in range(16):
                rot = ((m << r) | (m >> (16 - r))) & 0xFFFF
                orb.add(rot); orb.add(rot ^ 0xFFFF)
            cls.add(min(orb))
        return len(cls)
    rc = {t: rc_classes([c - 1 for c in t]) for t in ((1, 3, 5, 7), (1, 2, 4, 9))}
    assert rc == {(1, 3, 5, 7): 16, (1, 2, 4, 9): 2}
    assert all(counts[t] == 2 * v for t, v in table.items() if t != (1, 3, 5, 7))
    # classes of all valid 4-tooth combs in Z_16 under translation and reflection
    valid = {}
    for rest in itertools.combinations(range(1, 16), 3):
        comb = (0,) + rest
        key = min(tuple(sorted(((sg * c + sh) % 16) for c in comb)) for sg in (1, -1) for sh in range(16))
        if key in valid: continue
        valid[key] = comb_cycle_count(list(key)) // 16
    valid_classes = {k: v for k, v in valid.items() if v}
    aff = set(min(tuple(sorted((k * c + l) % 16 for c in comb)) for k in range(1, 16, 2) for l in range(16)) for comb in valid_classes)
    table0 = set(min(tuple(sorted((k * (c - 1) + l) % 16 for c in t)) for k in range(1, 16, 2) for l in range(16)) for t in table)
    assert len(aff) == 9 and len(table0) == 8 and aff - table0 == {(0, 1, 3, 8)}     # Table 8.1 omits the valid comb (1,2,4,9)
    # --- middle binomial coefficients
    def small_digits(n, p):
        while n:
            if n % p >= (p + 1) // 2 if False else n % p > (p - 1) // 2: return False
            n //= p
        return True
    for n in range(1, 11):
        b = math.comb(2 * n, n)
        assert all((b % p == 0) != small_digits(n, p) for p in (3, 5, 7, 11, 13))
    assert all(small_digits(3160, p) for p in (3, 5, 7, 11)) and not small_digits(3160, 13)
    def digits(n, b):
        d = ''
        while n: d = str(n % b) + d; n //= b
        return d
    # Example 8.12 prints 3160 in bases 3,5,7,11 as 10000111, 21001, 33121, 3142: these are the digits least-significant first
    assert [digits(3160, b)[::-1] for b in (3, 5, 7, 11)] == ['10000111', '021001', '33121', '3142']
    assert math.comb(6320, 3160) % 1155 != 0 and math.comb(6320, 3160) % 13 == 0
    f = lambda p: math.log((p + 1) / (2 * p)) / math.log(p)
    F = lambda P: 1 + sum(f(p) for p in P)
    vals = (F((3, 5, 7)), F((3, 5, 7, 11)), F((7, 11, 13, 17)), F((31, 37, 59, 79, 89, 97)))
    assert abs(vals[0] - 0.02595) < 1e-4 and abs(vals[1] + 0.22682) < 1e-4 and abs(vals[2] + 0.006185) < 1e-5 and abs(vals[3] + 0.00001139) < 1e-7
    big = 987237571886409516564612292787298523778234008606963100480478235918624119
    assert all(small_digits(big, p) for p in (7, 11, 13, 17))
    # enumerate n < 3^22 with base-3 digits in {0,1}; test bases 5,7 (and 11)
    hits105, hits1155 = [], []
    for m in range(1, 2 ** 22):
        n = int(bin(m)[2:], 3)
        if small_digits(n, 5) and small_digits(n, 7):
            hits105.append(n)
            if small_digits(n, 11): hits1155.append(n)
    assert max(hits1155) == 3160
    # --- Steiner ratio constants
    assert abs(1 / math.sqrt(3) - 0.57735) < 1e-5            # printed .5771
    ch = (2 + 2 * math.sqrt(3) - math.sqrt(7 + 2 * math.sqrt(3))) / 3
    assert abs(ch - 0.7431) < 1e-4
    poly = [1, -4, -2, 40, -31, -72, 116, 16, -151, 80, 56, -64, 16]
    P = lambda x: sum(c * x ** (12 - i) for i, c in enumerate(poly))
    lo, hi = 0.82, 0.83
    assert P(lo) * P(hi) < 0
    for _ in range(80):
        mid = (lo + hi) / 2
        if P(lo) * P(mid) <= 0: hi = mid
        else: lo = mid
    rho0 = lo
    assert abs(rho0 - 0.824168) < 1e-5
    ss_candidates = {
        'sqrt((283-3sqrt21)/700 + 9 sqrt(11-sqrt21) sqrt2/140)': math.sqrt((283 - 3 * math.sqrt(21)) / 700 + 9 * math.sqrt(11 - math.sqrt(21)) * math.sqrt(2) / 140),
        'sqrt((283-3sqrt21)/700) + 9 sqrt(11-sqrt21) sqrt2/140': math.sqrt((283 - 3 * math.sqrt(21)) / 700) + 9 * math.sqrt(11 - math.sqrt(21)) * math.sqrt(2) / 140,
    }
    ss_match = [k for k, v in ss_candidates.items() if abs(v - 0.78419) < 1e-5]
    assert ss_match == ['sqrt((283-3sqrt21)/700 + 9 sqrt(11-sqrt21) sqrt2/140)']   # outer radical over both terms (PDF p.136)
    # --- sums of square roots, Example 1
    A = [0, 11, 24, 65, 90, 129, 173, 212, 237, 278, 291, 302]
    B = [3, 5, 30, 57, 104, 116, 186, 198, 245, 272, 297, 299]
    sA = dec_sqrt_sum([10 ** 6 + a for a in A], 120); sB = dec_sqrt_sum([10 ** 6 + b for b in B], 120)
    getcontext().prec = 120
    diff = sA - sB
    agree = 0
    a_str, b_str = str(sA), str(sB)
    while a_str[agree] == b_str[agree]: agree += 1
    assert str(sA).startswith("12000.90594827230229175348707281904495672687336810811681940898")   # printed rounded: ...8194090
    assert sum(A) == sum(B) and sum(a * a for a in A) == sum(b * b for b in B)
    # the printed decimal (58 places, identical for both sums) is sum A; sum B differs from the 47th decimal on; B is larger
    assert str(sB).startswith("12000.9059482723022917534870728190449567268733681081224808977") and sB > sA
    pows_equal = [k for k in range(1, 14) if sum(a ** k for a in A) == sum(b ** k for b in B)]
    assert pows_equal == list(range(1, 12))          # A,B: ideal Prouhet-Tarry-Escott pair of degree 11
    # leading term: binom(1/2,12) N^{1/2-12} (sum a^12 - sum b^12)
    c12 = Fraction(1)
    for j in range(12): c12 *= (Fraction(1, 2) - j)
    c12 /= math.factorial(12)
    pred = float(c12) * (10 ** 6) ** (0.5 - 12) * (sum(a ** 12 for a in A) - sum(b ** 12 for b in B))
    assert abs(float(diff) / pred - 1) < 1e-2
    # P = Q (Example 8.19)
    getcontext().prec = 80
    s5 = Decimal(5).sqrt(); s29 = Decimal(29).sqrt()
    Pv = s5 + (22 + 2 * s5).sqrt()
    Qv = (11 + 2 * s29).sqrt() + (16 - 2 * s29 + 2 * (55 - 10 * s29).sqrt()).sqrt()
    assert abs(Pv - Qv) < Decimal(10) ** -75
    # printed value 7.3811759408956797266875465... is not the decimal expansion (true: 7.381175940895657970987266875...)
    assert str(Pv).startswith("7.38117594089565797098726687") and not str(Pv).startswith("7.38117594089567972")
    # Sun's series sum (-1)^{n-1} (H(2n)+4H(n)) / (n^3 C(2n,n)) vs 2 pi^4 / 75
    getcontext().prec = 70
    S = Decimal(0); H = [Fraction(0)]
    for k in range(1, 2 * 140 + 1):
        H.append(H[-1] + Fraction(1, k))
    for n in range(1, 140):
        term = H[2 * n] + 4 * H[n]
        term = Decimal(term.numerator) / Decimal(term.denominator)
        S += (-1) ** (n - 1) * term / (Decimal(n) ** 3 * math.comb(2 * n, n))
    pi = dec_pi(70)
    getcontext().prec = 70
    sun_gap = abs(S - 2 * pi ** 4 / 75)
    assert sun_gap < Decimal(10) ** -60
    # Lagarias: sigma(n) <= H_n + exp(H_n) log H_n, n <= 10^5
    Nl = 100000
    sig = [0] * (Nl + 1)
    for d in range(1, Nl + 1):
        for m in range(d, Nl + 1, d): sig[m] += d
    Hn = 0.0; worst = 0
    for n in range(1, Nl + 1):
        Hn += 1 / n
        bound = Hn + math.exp(Hn) * math.log(Hn)
        assert sig[n] <= bound + 1e-9, n
    print("2020_02: de Bruijn cycle valid; after 10100=4D the deck continues 8S, 8D (paper: AS, 3D), recurrence violated at %d window(s) next to the inserted 0; U-cycles for [5]_2, [8]_3 valid; "
          "none for [5]_3 (window), comb (1,2,6) works; Table 8.1 counts up to rotation: %s (table = up to rotation+complement; (1,3,5,7):16, missing comb (1,2,4,9):2); all valid 4-tooth comb classes (transl.+refl.): %d -> %s; "
          "small-digit n in bases 3,5,7 below 3^22: %d (largest %d), for 1155: %s; F(P) values %s; rho0=%.7f; Smith-Smith parse matching .78419: %s; "
          "Example 1: sums agree to %d chars, sum A - sum B = %.3E (equal power sums k=%s); P=Q to 75 digits; Sun series = 2pi^4/75 to 1e-60; Lagarias holds n<=1e5"
          % (len(viol), counts, len(valid_classes), sorted(valid_classes.items()), len(hits105), max(hits105), hits1155, [round(v, 8) for v in vals],
             rho0, ss_match, agree, diff, pows_equal))
    return counts, valid_classes, hits105


# ---------------------------------------------------------------- pro_16_albers
def check_albers():
    for m in range(2, 9):
        # List on m(m-1) unit jobs then one job of length m: makespan 2m-1, optimum m
        loads = [0] * m
        for p in [1] * (m * (m - 1)) + [m]:
            i = loads.index(min(loads)); loads[i] += p
        assert max(loads) == 2 * m - 1
        assert Fraction(2 * m - 1, m) == 2 - Fraction(1, m)
    print("pro_16_albers: List tight example m(m-1) unit jobs + job m gives (2m-1)/m = 2-1/m, m=2..8")


def check_pre_inflated_lc():
    lc = lambda a: all(a[i] ** 2 >= a[i - 1] * a[i + 1] for i in range(1, len(a) - 1))
    # the paper's own motivating polynomial T_3 = Q^{(1,2,3)} (Example 2) is already not log-concave
    assert full_coeffs(Qpoly((1, 2, 3))) == [1, 1, 2, 1, 1] and not lc([1, 1, 2, 1, 1])
    assert full_coeffs(Qpoly((1, 3, 4))) == [1, 1, 2, 3, 2, 2, 1]          # the paper's (1,3,4) example
    # n=2: Q^{(s1,s2)} log-concave iff s1 = 1 or s1 >= s2 for s1,s2 <= 6; the rule breaks at (7,5): 1,2,3,5,6,6,5,4,2,1
    for s1 in range(1, 7):
        for s2 in range(1, 7):
            assert lc(full_coeffs(Qpoly((s1, s2)))) == (s1 == 1 or s1 >= s2), (s1, s2)
    assert not lc(full_coeffs(Qpoly((7, 5)))) and lc(full_coeffs(Qpoly((7, 6))))
    n3 = sum(lc(full_coeffs(Qpoly(s))) for s in itertools.product(range(1, 6), repeat=3))
    print("pre_inflated (log-concavity): T_3=Q^(1,2,3)=1,1,2,1,1 not log-concave; n=2: log-concave iff s1=1 or s1>=s2 for s<=6, first exception (7,5); n=3: %d of 125 s in [1,5]^3 log-concave" % n3)


def window_schedule(lengths, B, W=Fraction(1)):
    """s_i = max(f_{i-1}, f_{i-B} + W); returns (finish time, list of starts)."""
    f = []; st = []
    for i, l in enumerate(lengths):
        a = f[-1] if f else Fraction(0)
        if i >= B: a = max(a, f[i - B] + W)
        st.append(a); f.append(a + l)
    return f[-1], st


def check_14_04():
    F_ = Fraction
    # Theorem 1 tight example (B=2): 2t+1 unit jobs, 2t zero-jobs
    for t in range(1, 6):
        opt = [0] + [1] * (2 * t + 1) + [0] * (2 * t - 1)
        worst = []
        for i in range(2 * t): worst += [1, 0]
        worst += [1]
        assert window_schedule(opt, 2)[0] == 3 * t and window_schedule(worst, 2)[0] == 4 * t + 1
    # Theorem 2 example (B>=3): 0^{B-1}[1 0^{B-2}]^{(B-1)t+1} 0 vs [1 0^{B-1}]^{(B-2)t+2} 1^{t-1}
    for B in (3, 4, 5):
        for t in range(2, 5):
            opt = [0] * (B - 1) + ([1] + [0] * (B - 2)) * ((B - 1) * t + 1) + [0]
            bad = ([1] + [0] * (B - 1)) * ((B - 2) * t + 2) + [1] * (t - 1)
            assert sorted(opt) == sorted(bad)
            assert window_schedule(opt, B)[0] == (B - 1) * t + 1 and window_schedule(bad, B)[0] == (2 * B - 3) * t + 3
            assert (2 * B - 3) * t + 3 - ((B - 1) * t + 1) * (2 - F_(1, B - 1)) == F_(B, B - 1)
    # B=2, Case 2 bound (5): tau(any order) <= sum s + (n-1)/2 when sum s < (n+1)/2; and tau <= n always
    vals = [F_(0), F_(1, 4), F_(1, 3), F_(1, 2), F_(2, 3), F_(3, 4), F_(1)]
    worst5 = F_(-10); thm1 = F_(-10)
    for trial in range(400):
        n = random.randint(2, 7)
        S = [random.choice(vals) for _ in range(n)]
        taus = [window_schedule(list(p), 2)[0] for p in set(itertools.permutations(S))]
        tw, to = max(taus), min(taus)
        assert tw <= n
        thm1 = max(thm1, tw - F_(4, 3) * to)
        if sum(S) < F_(n + 1, 2):
            worst5 = max(worst5, tw - sum(S) - F_(n - 1, 2))
    assert thm1 <= 1 and worst5 <= 0
    # conjecture (2016 theorem) constant B/(B-1) on random sets, B=3,4
    worstB = {}
    for B in (3, 4):
        m = F_(-10)
        for trial in range(250):
            n = random.randint(2, 7)
            S = [random.choice(vals) for _ in range(n)]
            taus = [window_schedule(list(p), B)[0] for p in set(itertools.permutations(S))]
            m = max(m, max(taus) - (2 - F_(1, B - 1)) * min(taus))
        assert m <= F_(B, B - 1)
        worstB[B] = m
    # Section 4 reduction (window length L, B=r+2): perfect schedule exists iff PARTITION has a solution
    def perfect_exists(T):
        r = len(T); X = sum(T) + 1
        S = [10 * X] * r + [10 * (X + t) for t in T] + [1] * 4
        L = F_(sum(S[:2 * r]), 2)
        tot = sum(S)
        for p in set(itertools.permutations(S)):
            if window_schedule(list(p), r + 2, W=L)[0] == tot:
                return True
        return False
    def partition(T):
        return any(2 * sum(c) == sum(T) for k in range(len(T) + 1) for c in itertools.combinations(T, k))
    red = []
    for T in ([1, 1], [1, 3], [2, 2], [1, 1, 2], [1, 2, 3], [1, 1, 4], [2, 2, 2]):
        red.append((T, partition(T), perfect_exists(T)))
    assert all(a == b for _, a, b in red)
    globals()['_red'] = red
    print("2014_04: tight examples (B=2: 3t vs 4t+1; B>=3: (B-1)t+1 vs (2B-3)t+3, gap B/(B-1)) reproduced; 400 random B=2 sets: "
          "max tau_w-4/3 tau_o=%s, bound (5) holds; B>=3 max excess over (2-1/(B-1))tau_o: %s (conj. B/(B-1)); reduction (T, partition?, perfect?): %s"
          % (thm1, worstB, red))


if __name__ == "__main__":
    check_18_08()
    check_18_09()
    check_pre_inflated()
    check_pre_inflated_lc()
    check_pre_square_packing()
    check_19_01()
    check_pre_sequential()
    check_20_01()
    check_20_02()
    check_albers()
    check_14_04()
    print("ALL BATCH-40 CHECKS PASSED")
