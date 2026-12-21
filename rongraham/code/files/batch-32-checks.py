#!/usr/bin/env python3
"""Batch 32 reader computations (2006_09 .. 2008_01).

Plain python3, standard library only.  Run all blocks:   python3 batch-32-checks.py
Run one block:                                            python3 batch-32-checks.py 07_01
"""
import sys, itertools, math, random
from fractions import Fraction
from functools import lru_cache
from collections import deque, defaultdict

def ok(cond, msg):
    if not cond:
        raise AssertionError(msg)

# ---------------------------------------------------------------- 2006_09
def check_06_09():
    """Biclique-star replacement (Zhou-Zhu-Hu-Graham-Hutton-Cheng, ICCAD 2006).
    (a) Fig.5 example: rows {2,3,4},{3,4,5},{4,5,6} share a pattern; star reproduces all 9 delays with 6 edges.
    (b) With unit (all-equal) delays every biclique has a pattern, and replacing a decomposition of the
        edge set into bicliques K_{r_i,s_i} by stars costs sum(r_i+s_i) edges: the Chung-Erdos-Spencer
        quantity alpha(G).  Brute force: minimum over biclique *partitions* of the edge set of a small
        bipartite graph, compared with the edge count."""
    M = [[2, 3, 4], [3, 4, 5], [4, 5, 6]]
    d_s = M[0][:]                       # d_{s,j}
    d_i = [M[i][0] - M[0][0] for i in range(3)]
    ok(all(d_i[i] + d_s[j] == M[i][j] for i in range(3) for j in range(3)), "Fig.5 star")
    ok(len(d_s) + len(d_i) == 6, "6 edges")
    # (b) min sum (r+s) over partitions of E(K_{3,3} minus a perfect matching) into bicliques, or keep edge (cost 1)
    def min_star_cost(edges):
        edges = frozenset(edges)
        @lru_cache(None)
        def best(E):
            if not E:
                return 0
            e = min(E)
            res = 1 + best(E - {e})
            A = sorted({a for a, b in E}); B = sorted({b for a, b in E})
            for ra in range(1, len(A) + 1):
                for SA in itertools.combinations(A, ra):
                    if e[0] not in SA: continue
                    for rb in range(1, len(B) + 1):
                        for SB in itertools.combinations(B, rb):
                            if e[1] not in SB: continue
                            blk = {(a, b) for a in SA for b in SB}
                            if blk <= E and len(blk) > 1:
                                res = min(res, ra + rb + best(E - blk))
            return res
        return best(edges)
    K33 = [(a, b) for a in range(3) for b in range(3)]
    ok(min_star_cost(K33) == 6, "K33 -> star of 6 edges")
    C6 = [(a, b) for a in range(3) for b in range(3) if a != b]   # K33 minus matching = 6-cycle
    ok(min_star_cost(C6) == 6, "6-cycle: no saving")
    K44 = [(a, b) for a in range(4) for b in range(4)]
    ok(min_star_cost(K44) == 8, "K44 -> 8")
    print("06_09 ok: Fig.5 star; unit-delay reduction = biclique decomposition cost sum(r+s): K33 6, C6 6, K44 8")

# ---------------------------------------------------------------- 2006_10
def fib(k):
    a, b = 1, 1
    for _ in range(k - 1):
        a, b = b, a + b
    return a

def check_06_10():
    """Zero-deficiency prefix circuits Z(d) (Zhu-Cheng-Graham 2006)."""
    C = math.comb
    # extended N(k,t) with N(0,t)=N(k,0)=1 and Pascal-type recurrence
    N = {}
    for t in range(0, 30):
        for k in range(0, 30):
            if k == 0 or t == 0:
                N[(k, t)] = 1
            else:
                N[(k, t)] = N[(k, t - 1)] + N[(k - 1, t - 1)]
    for t in range(1, 29):
        for k in range(1, t + 1):
            ok(N[(k, t)] == sum(C(t, i) for i in range(k + 1)), "eq (6)/(17)")
    # boundary (10) as printed: N(1,t)=t.  The extension gives t+1.
    ok(all(N[(1, t)] == t + 1 for t in range(1, 20)), "N(1,t)=t+1")
    ok(all(N[(k, k)] == 2 ** k for k in range(1, 20)), "N(k,k)=2^k")
    # NZ(d) from (18): 2 + sum_{i<=d/2} N(i,i) + sum_{d/2<i<=d-1} N(d-i,i)
    def NZ(d):
        if d == 1:
            return 2
        s = 2 + sum(N[(i, i)] for i in range(1, d // 2 + 1)) + sum(N[(d - i, i)] for i in range(d // 2 + 1, d))
        return s
    for d in range(2, 26):
        ok(NZ(d) == fib(d + 3) - 1, f"NZ({d})")
    table = {3: 7, 4: 12, 5: 20, 6: 33, 7: 54, 8: 88, 9: 143, 10: 232, 11: 376, 12: 609, 13: 986, 14: 1596,
             15: 2583, 16: 4180, 17: 6764, 18: 10945, 19: 17710, 20: 28656, 21: 46367, 22: 75024}
    ok(all(fib(d + 3) - 1 == w for d, w in table.items()), "Table I, W_Z column")
    for d in range(1, 15):
        ok(sum(C(2 * d - i, i) for i in range(d + 1)) == fib(2 * d + 1), "(24)")
        ok(sum(C(2 * d + 1 - i, i) for i in range(d + 1)) == fib(2 * d + 2), "(25)")
    dmin = lambda n: min(t for t in range(1, 200) if fib(t) >= n + 1) - 3
    ok(dmin(64) == 8 and fib(11) - 1 - 64 == 24, "64 inputs at depth 8, drop 24 columns")
    ok(dmin(54) == 7, "width 54 depth 7 example")
    # size of Z(d): 2 NZ - d - 2 ; zero deficiency s+d = 2n-2
    ok(all((2 * (fib(d + 3) - 1) - d - 2) + d == 2 * (fib(d + 3) - 1) - 2 for d in range(2, 20)), "Thm 3.4")
    # Brute-force sanity for Snir's bound and d_min on tiny widths: max width of a zero-deficiency circuit of depth d
    # is computed by exhaustive search over prefix circuits for d<=3 (widths 2,4,7 expected: F(d+3)-1).
    def max_zero_def_width(d, nmax=9):
        best = 0
        for n in range(2, nmax + 1):
            if min_size_given_depth(n, d) == 2 * n - 2 - d:
                best = n
        return best
    @lru_cache(None)
    def min_size_given_depth(n, d):
        # exhaustive search over circuits: state = for each column i, the set of available (lo, level) intervals [lo..i]
        # BFS by levels: at each level choose a set of new nodes combining y[i:k] (avail) with y[k-1:j] (avail).
        start = tuple(frozenset({(i, 0)}) for i in range(n))   # column i has interval [i..i] at level 0
        best = [10 ** 9]
        def done(state):
            return all(any(lo == 0 for lo, lv in state[i]) for i in range(n))
        def rec(state, level, size):
            if size >= best[0]:
                return
            if done(state):
                best[0] = size; return
            if level == d:
                return
            # candidate nodes at this level
            cands = []
            for i in range(n):
                for (lo1, lv1) in state[i]:
                    if lo1 == 0: continue
                    for (lo2, lv2) in state[lo1 - 1]:
                        if lv1 <= level and lv2 <= level:
                            cands.append((i, lo2))
            cands = sorted(set(cands))
            # useful: only intervals not already present in column
            cands = [c for c in cands if all(lo != c[1] for lo, lv in state[c[0]])]
            for r in range(0, len(cands) + 1):
                if size + r >= best[0]: break
                for sub in itertools.combinations(cands, r):
                    st = [set(s) for s in state]
                    for (i, lo) in sub:
                        st[i].add((lo, level + 1))
                    rec(tuple(frozenset(s) for s in st), level + 1, size + r)
        rec(start, 0, 0)
        return best[0]
    widths = [max_zero_def_width(d, nmax=6) for d in (1, 2)]
    ok(widths == [2, 4], f"brute-force max zero-deficiency widths {widths}")
    print("06_10 ok: N(k,t)=sum binom (boundary N(1,t)=t+1, printed t); NZ(d)=F(d+3)-1 for d<=25; Table I; "
          "Fibonacci diagonal sums; d_min; brute force widths 2,4 for d=1,2")

# ---------------------------------------------------------------- 2007_01
def shuffles(N):
    n = N // 2
    O = [(2 * i) % (N - 1) if i < N - 1 else N - 1 for i in range(N)]
    I = [(2 * i + 1) % (N + 1) for i in range(N)]
    return O, I

def elmsley_word(N, p, use_ceil=False):
    r = 0
    while 2 ** r < N:
        r += 1
    if use_ceil:
        t = -((-p * 2 ** r) // N)
    else:
        if p == 0: t = 0
        elif p == N - 1: t = 2 ** r - 1
        else: t = ((p + 1) * 2 ** r) // N
    s = N * t - 2 ** r * p
    u = t ^ s
    bits = [(u >> (r - 1 - k)) & 1 for k in range(r)]   # u_{r-1} first
    return bits, t, s, r

def apply_word(N, pos, bits):
    O, I = shuffles(N)
    for b in bits:
        pos = I[pos] if b else O[pos]
    return pos

def check_07_01():
    """Elmsley's problem (Diaconis-Graham 2007)."""
    # Table 1: ord_{2n-1}(2)
    def order2(m):
        if m == 1: return 1
        k, x = 1, 2 % m
        while x != 1:
            x = 2 * x % m; k += 1
        return k
    tab = {2: 1, 4: 2, 6: 4, 8: 3, 10: 6, 12: 10, 14: 12, 16: 4, 18: 8, 20: 18, 22: 6, 24: 11, 26: 20,
           28: 18, 30: 28, 32: 5, 34: 10, 36: 12, 38: 36, 40: 12, 42: 20, 44: 14, 46: 12, 48: 23, 50: 21,
           52: 8, 54: 52}
    ok(all(order2(N - 1) == v for N, v in tab.items()), "Table 1")
    # algorithm as printed (floor) vs erratum (ceil)
    fails_floor = []
    for N in range(2, 130, 2):
        for p in range(N):
            for use_ceil in (False, True):
                bits, t, s, r = elmsley_word(N, p, use_ceil)
                if use_ceil: ok(0 <= s < 2 ** r, "s in range")
                good = apply_word(N, p, bits) == 0
                if use_ceil:
                    ok(good, f"ceil version fails N={N} p={p}")
                elif not good:
                    fails_floor.append((N, p))
    ok(fails_floor and all((((p + 1) * 2 ** (math.ceil(math.log2(N)))) % N == 0) for N, p in fails_floor),
       "floor version fails exactly when (p+1)2^r/2n is an integer")
    print(f"   floor-version failures for 2n<130: {len(fails_floor)}, e.g. {fails_floor[:4]}")
    # examples
    b, t, s, r = elmsley_word(52, 35)
    ok((t, s) == (44, 48) and b == [0, 1, 1, 1, 0, 0], "example p=35")
    b, t, s, r = elmsley_word(52, 36)
    ok((t, s) == (45, 36) and b == [0, 0, 1, 0, 0, 1], "remark (ii)")
    # p=30: t=37 or 38
    for t, word in ((37, "IOOOOI"), (38, "OIIIIO")):
        s = 52 * t - 64 * 30
        u = t ^ s
        w = "".join("I" if (u >> (5 - k)) & 1 else "O" for k in range(6))
        ok(w == word, f"p=30 t={t} {w}")
        ok(apply_word(52, 30, [c == "I" for c in w]) == 0, "p=30 word works")
    # shortest distance to top by BFS on positions (positive words)
    for N in (10, 20, 52, 54, 64, 100):
        O, I = shuffles(N)
        # distance from p to 0: BFS backwards
        inv = defaultdict(list)
        for x in range(N):
            inv[O[x]].append(x); inv[I[x]].append(x)
        dist = {0: 0}; dq = deque([0])
        while dq:
            y = dq.popleft()
            for x in inv[y]:
                if x not in dist:
                    dist[x] = dist[y] + 1; dq.append(x)
        r = math.ceil(math.log2(N))
        for p in range(N):
            # shortest among the (at most two) t-values, with trailing O's deleted
            lens = []
            lo = -((-p * 2 ** r) // N); hi = ((p + 1) * 2 ** r - 1) // N
            for t in range(lo, hi + 1):
                s = N * t - 2 ** r * p
                u = t ^ s
                bits = [(u >> (r - 1 - k)) & 1 for k in range(r)]
                ok(apply_word(N, p, bits) == 0, "both t work")
                while bits and bits[-1] == 0 and True:
                    bits = bits[:-1]
                ok(apply_word(N, p, bits) == 0, "truncated works")
                lens.append(len(bits))
            ok(min(lens) == dist[p], f"shortest N={N} p={p}: {lens} vs BFS {dist[p]}")
            ok(dist[p] <= r, "at most r")
    # move p to q example: 2n=52, p=51, q=1 -> IIOOIO
    t = 63; s = 52 * t + 1 - 64 * 51
    ok(s == 13, "s=13")
    u = t ^ s
    w = [(u >> (5 - k)) & 1 for k in range(6)]
    ok("".join("I" if b else "O" for b in w) == "IIOOIO" and apply_word(52, 51, w) == 1, "p->q example")
    # 5-cycles for 52 cards: positions q fixed by some word of length 5
    O, I = shuffles(52)
    fixed = sorted(q for q in range(52) if any(apply_word(52, q, w) == q for w in itertools.product((0, 1), repeat=5)))
    printed = [0, 1, 3, 5, 6, 8, 10, 11, 13, 15, 16, 18, 20, 21, 23, 25, 26, 28, 30, 31, 33, 35, 36, 38, 40, 41,
               43, 45, 46, 48, 50, 51]
    ok(fixed == printed, f"5-cycle positions {fixed}")
    # remark (iv): the 2^{r-1} words of length r-1 leave distinct cards on top
    for N in (10, 12, 20, 52, 54):
        r = math.ceil(math.log2(N))
        tops = set()
        for w in itertools.product((0, 1), repeat=r - 1):
            # card that ends on top: the p with apply_word(N,p,w)=0
            p = [x for x in range(N) if apply_word(N, x, w) == 0][0]
            tops.add(p)
        ok(len(tops) == 2 ** (r - 1), "remark (iv)")
    # "We believe the group is doubly transitive on the pairs": action of <I,O> on the n pairs {x, 2n-1-x}
    two_trans = {}
    for N in range(4, 66, 2):
        n = N // 2
        O, I = shuffles(N)
        pr = lambda x: min(x, N - 1 - x)
        Ob = [pr(O[x]) for x in range(n)]; Ib = [pr(I[x]) for x in range(n)]
        start = (0, 1)
        seen = {start}; dq = deque([start])
        while dq:
            a, b = dq.popleft()
            for g in (Ob, Ib):
                nb = (g[a], g[b])
                if nb not in seen:
                    seen.add(nb); dq.append(nb)
        two_trans[N] = (len(seen) == n * (n - 1))
    fails = [N for N, v in two_trans.items() if not v]
    ok(fails == [16, 32, 64], f"2-transitivity fails exactly at 2n=16,32,64: {fails}")
    print("   action on pairs is 2-transitive for every 2n in [4,64] except 2n=16,32,64")
    # diameter of the shuffle group as a Cayley digraph on positive words, small decks
    diam = {}
    for N in (4, 6, 8, 10, 12):
        O, I = shuffles(N)
        start = tuple(range(N))
        seen = {start: 0}; dq = deque([start])
        while dq:
            g = dq.popleft()
            for h in (O, I):
                ng = tuple(h[x] for x in g)
                if ng not in seen:
                    seen[ng] = seen[g] + 1; dq.append(ng)
        diam[N] = (len(seen), max(seen.values()))
    print(f"   |<I,O>| and positive-word diameter: {diam}")
    print("07_01 ok: Table 1; algorithm correct with ceil (errata), floor fails at integer (p+1)2^r/2n; "
          "shortest = BFS for 2n in {10,20,52,54,64,100}; examples; 5-cycle list; remark (iv)")

# ---------------------------------------------------------------- 2007_02
def v_p(x, p):
    x = Fraction(x)
    if x == 0: return None
    v = 0; a, b = x.numerator, x.denominator
    while a % p == 0: a //= p; v += 1
    while b % p == 0: b //= p; v -= 1
    return v

def check_07_02():
    """Minimal colourings for E(q,n) (Alexeev-Fox-Graham 2007)."""
    rnd = random.Random(32)
    # c_{2,n} free of monochromatic solutions of E(2,n): x0+2x1+...+2^{n-2}x_{n-2}=2^{n-1}x_{n-1}
    for n in (3, 4, 5, 6):
        for _ in range(3000):
            xs = [Fraction(rnd.randint(-60, 60) or 1, rnd.randint(1, 12)) for _ in range(n - 1)]
            last = sum(Fraction(2) ** i * xs[i] for i in range(n - 1)) / Fraction(2) ** (n - 1)
            if last == 0: continue
            cols = {v_p(x, 2) % n for x in xs + [last]}
            ok(len(cols) > 1, f"c_2,{n} monochromatic solution {xs}")
    # Lemma 16 for q=2: ratios 3/4 and 2 forbidden: x + 2x = 4(3/4 x); 2x + 2x = 4x
    ok(1 + 2 == 4 * Fraction(3, 4) and 2 + 2 == 4 * 1, "Lemma 16 identities")
    # Proposition 18 (positive integers, E(2,3): x0 + 2 x1 = 4 x2): all 3-colourings of [1..Nmax] with no
    # monochromatic solution, restricted to [1..M], up to permutation of colours.
    Nmax, M = 64, 24
    sols = defaultdict(list)       # for each largest element, the triples ending there
    for x2 in range(1, Nmax + 1):
        for x1 in range(1, 2 * x2):
            x0 = 4 * x2 - 2 * x1
            if 1 <= x0 <= Nmax:
                trip = (x0, x1, x2)
                sols[max(trip)].append(trip)
    col = [None] * (Nmax + 1)
    found = set()
    def bt(k, used):
        if k > Nmax:
            found.add(tuple(col[1:M + 1])); return
        for c in range(min(used + 1, 3)):
            col[k] = c
            if all(not (col[a] == col[b] == col[d]) for (a, b, d) in sols[k]):
                bt(k + 1, max(used, c + 1))
        col[k] = None
    bt(1, 0)
    def canon(seq):
        mp = {}; out = []
        for c in seq:
            if c not in mp: mp[c] = len(mp)
            out.append(mp[c])
        return tuple(out)
    c23 = canon([v_p(x, 2) % 3 for x in range(1, M + 1)])
    c23p = canon([2 if x == 1 else ((v_p(x, 2) % 3) if False else None) for x in range(1, M + 1)]) if False else None
    base = [v_p(x, 2) % 3 for x in range(1, M + 1)]
    alt = base[:]; alt[0] = 2 if base[0] != 2 and 2 not in (base[1], base[3]) else alt[0]
    # c'_{2,3}: colour of 1 differs from c_{2,3}(1)=0; 2 and 4 carry colours 1 and 2, so 1 must get a colour
    # different from both 2 and 4 -> impossible unless... the paper: c'(1)=2 and c'(n)=c(n) for n>1.
    alt = base[:]; alt[0] = 2
    found_c = {canon(f) for f in found}
    ok(c23 in found_c, "c_{2,3} on [1..M] survives")
    print(f"   3-colourings of [1..{Nmax}] free of x0+2x1=4x2, restricted to [1..{M}]: {len(found_c)} classes;"
          f" c_23 present; c'_23 (1 recoloured 2) present: {canon(alt) in found_c}")
    ok(len(found_c) == 2 and canon(alt) in found_c, "Prop. 18: exactly two minimal colourings of the positive integers")
    # E(2,3) is not 2-colourable: least N with no 2-colouring of [1..N] free of solutions
    def two_col(N):
        trips = [(4 * x2 - 2 * x1, x1, x2) for x2 in range(1, N + 1) for x1 in range(1, 2 * x2)
                 if 1 <= 4 * x2 - 2 * x1 <= N]
        bym = defaultdict(list)
        for t in trips: bym[max(t)].append(t)
        c = [None] * (N + 1)
        def go(k):
            if k > N: return True
            for v in ((0,) if k == 1 else (0, 1)):
                c[k] = v
                if all(not (c[a] == c[b] == c[d]) for a, b, d in bym[k]) and go(k + 1):
                    return True
            c[k] = None
            return False
        return go(1)
    Nmin = next(N for N in range(1, 60) if not two_col(N))
    print(f"   E(2,3): every 2-colouring of [1..{Nmin}] has a monochromatic solution; [1..{Nmin-1}] has a free one")
    # C_5 colouring (w_5) free of x1+x2+x3=4x4
    for _ in range(4000):
        xs = [Fraction(rnd.randint(-80, 80) or 1, rnd.randint(1, 9)) for _ in range(3)]
        x4 = sum(xs) / 4
        if x4 == 0: continue
        def w5(x):
            x = Fraction(x); v = v_p(x, 5)
            a = x / Fraction(5) ** v
            return (a.numerator * pow(a.denominator, -1, 5)) % 5
        ok(len({w5(x) for x in xs + [x4]}) > 1, "C5 monochromatic")
    print("07_02 ok: c_{2,n} free (n=3..6, random); Prop.18 on [1..64]; C_5 free for x1+x2+x3=4x4")

# ---------------------------------------------------------------- 2007_03
def check_07_03():
    """Universal juggling cycles (Chung-Graham 2007)."""
    def g(n):
        tot = 0
        for dl in range(1, n + 1):
            if n % dl == 0:
                m = n // dl
                phi = sum(1 for k in range(1, m + 1) if math.gcd(k, m) == 1)
                tot += math.factorial(dl) * m ** dl * phi
        return Fraction(tot, n)
    vals = [g(n) for n in range(1, 9)]
    ok(vals[3] == 10 and vals[4] == 28, "g(4)=10, g(5)=28")
    ok(all(g(p) == math.factorial(p - 1) + p - 1 for p in (2, 3, 5, 7, 11)), "Cor. 1")
    print(f"   g(n), n=1..8: {[int(v) for v in vals]}")
    def juggling(n, b):
        out = []
        for t in itertools.product(range(n * b + 1), repeat=n):
            if sum(t) <= n * b and len({(i + t[i]) % n for i in range(n)}) == n:
                out.append(t)
        return out
    for n, b in ((3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (4, 3), (2, 4)):
        J = juggling(n, b)
        ok(len(J) == (b + 1) ** n, f"(b+1)^n for n={n},b={b}")
        # graph: edge from t[:-1] to t[1:]; count weakly connected components (by edges)
        parent = {}
        def find(x):
            while parent.setdefault(x, x) != x:
                parent[x] = parent[parent[x]]; x = parent[x]
            return x
        for t in J:
            a, c = find(t[:-1]), find(t[1:])
            parent[a] = c
        comps = defaultdict(list)
        for t in J:
            comps[find(t[:-1])].append(t)
        # Theorem 1/2: number of UJCs = number of rotation classes of basic sequences with <= b balls
        basics = set()
        for perm in itertools.permutations(range(n)):
            t = tuple((perm[i] - i) % n for i in range(n))
            if sum(t) // n <= b:
                basics.add(min(t[k:] + t[:k] for k in range(n)))
        ok(len(comps) == len(basics), f"components n={n} b={b}: {len(comps)} vs {len(basics)}")
        if b >= n - 1:
            ok(len(comps) == g(n), "g(n)")
        # Theorem 3: |component| = |C| * binom(n+b-d, n)
        for comp in comps.values():
            bas = [t for t in comp if t in {tuple((p[i] - i) % n for i in range(n)) for p in itertools.permutations(range(n))}]
            d = sum(bas[0]) // n
            ok(len(comp) == len(bas) * math.comb(n + b - d, n), "Theorem 3 length")
            # in-degree = out-degree (Claim 3)
        if (n, b) == (3, 2):
            sizes = sorted(len(c) for c in comps.values())
            ok(sizes == [1, 4, 10, 12], "n=3 b=2 sizes 1,4,10,12")
    # the printed cycles for n=3,b=2
    cyc = ["0003033006", "012312042015", "1114", "2"]
    wins = []
    for s in cyc:
        L = len(s)
        wins += [tuple(int(s[(i + k) % L]) for k in range(3)) for i in range(L)]
    ok(sorted(wins) == sorted(juggling(3, 2)), "printed UJCs cover all 27 exactly once")
    # Concluding remark 1: can each component be traversed by an Euler circuit in which the number of balls
    # changes by at most one from one window to the next?  (change = (s_{i+n}-s_i)/n)
    def euler_ok(comp, n, maxstep):
        E = list(comp)
        out = defaultdict(list)
        for t in E: out[t[:-1]].append(t)
        m = len(E)
        start = E[0]
        used = set([start]); path = [start]
        def ext():
            if len(path) == m:
                a, b2 = path[-1], path[0]
                return a[1:] == b2[:-1] and abs(sum(b2) - sum(a)) // n <= maxstep if True else False
            last = path[-1]
            for nx in out[last[1:]]:
                if nx in used: continue
                if abs(sum(nx) - sum(last)) > maxstep * n: continue
                used.add(nx); path.append(nx)
                if ext(): return True
                used.discard(nx); path.pop()
            return False
        return ext()
    res = {}
    for n, b in ((3, 1), (2, 2), (3, 2), (3, 3), (4, 2), (2, 3), (2, 4)):
        J = juggling(n, b)
        parent.clear()
        for t in J:
            a, c = find(t[:-1]), find(t[1:]); parent[a] = c
        comps = defaultdict(list)
        for t in J: comps[find(t[:-1])].append(t)
        res[(n, b)] = all(euler_ok(c, n, 1) for c in comps.values())
    print(f"   remark 1 (ball count changes by <=1 between consecutive windows) achievable: {res}")
    ok(res[(3, 1)] and not res[(2, 2)] and not res[(3, 2)], "remark 1: fails already for n=2, b=2")
    print("07_03 ok: g(n) formula, Cor.1, components = rotation classes, Theorem 3 lengths, printed cycles")

# ---------------------------------------------------------------- 2007_04
def check_07_04():
    """Favorite problems (Graham 2007): reader's shell colouring for collinear (a,b,a+b) with rational a/b."""
    rnd = random.Random(7)
    # Points v0, v1=v0+a u, v2=v0+(a+b)u (|u|=1).  With lam=a/(a+b):
    #   (1-lam)|v0|^2 + lam|v2|^2 - |v1|^2 = lam(1-lam)(a+b)^2 = a b   (constant)
    # For a/b = p/r in lowest terms, q=p+r, multiply by q:  r y0 + p y2 - q y1 = q*a*b/(a+b)*(...)
    # Colour y=|v|^2 by floor(y/h) mod 2q with h = (q*c)/q where c = ab: target T = q*c? we take h so that
    # the constant r*y0+p*y2-q*y1 = K equals q*h.
    tested = 0
    for (p, r) in ((1, 1), (1, 2), (1, 3), (2, 3), (1, 4), (1, 5), (3, 4), (2, 5), (1, 6)):
        q = p + r
        a, b = p, r                         # segment lengths in ratio p:r (scale irrelevant)
        K = r * 0  # placeholder
        # exact constant: r*|v0|^2 + p*|v2|^2 - q*|v1|^2 with v1 = v0 + a u, v2 = v0 + (a+b) u
        # = r x + p (x + 2(a+b)s + (a+b)^2) - q (x + 2 a s + a^2) = p(a+b)^2 - q a^2 + s(2p(a+b) - 2qa)
        ok(2 * p * (a + b) - 2 * q * a == 0, "linear term vanishes")
        K = p * (a + b) ** 2 - q * a ** 2
        ok(K > 0, "K>0")
        h = Fraction(K, q)
        m = 2 * q
        def colour(y):
            return math.floor(y / h) % m
        for _ in range(4000):
            # random line in E^3: v0 random, u random unit (use rational approximations via floats)
            v0 = [rnd.uniform(-50, 50) for _ in range(3)]
            u = [rnd.gauss(0, 1) for _ in range(3)]
            nu = math.sqrt(sum(x * x for x in u)); u = [x / nu for x in u]
            pts = [[v0[k] + t * u[k] for k in range(3)] for t in (0, a, a + b)]
            ys = [sum(x * x for x in P) for P in pts]
            cols = [colour(Fraction(y).limit_denominator(10 ** 12)) for y in ys]
            ok(len(set(cols)) > 1, f"monochromatic (a,b,a+b)=({a},{b},{a+b})")
            tested += 1
        # adversarial: choose y0,y1 near cell boundaries, y2 forced by the relation
        for _ in range(4000):
            k0 = rnd.randint(0, 50); y0 = h * k0 + h * Fraction(rnd.randint(0, 999), 1000)
            k1 = k0 + m * rnd.randint(-3, 3) + 0
            y1 = h * k1 + h * Fraction(rnd.randint(0, 999), 1000)
            y2 = (K + q * y1 - r * y0) / p
            if colour(y0) == colour(y1):
                ok(colour(y2) != colour(y0), "adversarial monochromatic")
    print(f"   2q colours avoid every collinear (a,b,a+b) with a:b = p:r, q=p+r (tested {tested} random lines);"
          f" fewer than 16 colours whenever p+r <= 7")
    # Sperner: N(eps,2) ~ 2/(pi eps^2)
    for eps in (0.1, 0.05, 0.02):
        e = Fraction(eps).limit_denominator(1000)
        N = next(N for N in range(1, 100000) if math.comb(N, N // 2) * e.denominator < e.numerator * 2 ** N)
        ok(abs(N - 2 / (math.pi * eps * eps)) < 0.05 * N + 3, "Sperner N(eps,2)")
    # Berlekamp W(n+1) >= n 2^n versus conjectured 2^{n^2}: just the numbers for n=2..6 next to known W
    known = {3: 9, 4: 35, 5: 178, 6: 1132}
    for k, w in known.items():
        n = k - 1
        ok(w >= n * 2 ** n and w < 2 ** (k * k), "Berlekamp / 2^{n^2} sandwich")
    print("07_04 ok: collinear shell colourings; Sperner N(eps,2)~2/(pi eps^2); W(3..6) within [n2^n, 2^{n^2}]")

# ---------------------------------------------------------------- 2007_07
def check_07_07():
    """Optimal key trees (Graham-Li-Yao 2007)."""
    # (1) exact optimum for small n and several q by DP over root degree and sizes of subtrees
    def opt_costs(n, q):
        S = [0.0] * (n + 1)          # S[i]: min cost of a subtree with i leaves (cost of edges below its root)
        choice = [None] * (n + 1)
        for i in range(2, n + 1):
            w = 1 - q ** i
            # best[r][j]: min sum of S over r parts summing to j
            best = {1: {j: S[j] for j in range(1, i)}}
            val = float("inf")
            for r in range(2, i + 1):
                prev = best[r - 1]; cur = {}
                for j in range(r, i + 1):
                    m = min(prev[j - k] + S[k] for k in range(1, j - (r - 1) + 1) if (j - k) in prev)
                    cur[j] = m
                best[r] = cur
                if i in cur:
                    c = r * w + cur[i]
                    if c < val - 1e-15:
                        val = c; choice[i] = r
            S[i] = val
        return S, choice
    thr = 3 ** (-1 / 3)
    for q in (0.3, 0.5, 0.69, thr - 1e-9):
        S, ch = opt_costs(30, q)
        ok(all(abs(S[n] - n * (1 - q ** n)) < 1e-9 for n in range(2, 31)), f"star optimal q={q}")
    starfail = {}
    for q in (thr + 1e-3, 0.75, 0.9, 0.99):
        S, ch = opt_costs(40, q)
        starfail[q] = next((n for n in range(2, 41) if S[n] < n * (1 - q ** n) - 1e-12), None)
    print(f"   first n where the star is beaten, q just above 3^(-1/3) and larger: {starfail}")
    for q in (0.8, 0.95, 0.999):
        S, ch = opt_costs(4, q)
        ok(all(abs(S[n] - n * (1 - q ** n)) < 1e-12 for n in (2, 3, 4)), "n<=4 star for all p")
    # (2) p -> 0: lambda*(n) and, among lambda-optimal trees, mu*(n) maximal; integer DP with tuples
    NMAX = 1260
    INF = (10 ** 18, 0)
    lam = [0] * (NMAX + 1); mu = [0] * (NMAX + 1); root = [0] * (NMAX + 1); parts = [None] * (NMAX + 1)
    # A[r][n] = best (sum lam, -sum mu) over r parts; store argument
    RMAX = 5
    A = [[None] * (NMAX + 1) for _ in range(RMAX + 1)]
    Aarg = [[None] * (NMAX + 1) for _ in range(RMAX + 1)]
    lam[1] = 0; mu[1] = 0
    A[1][1] = (0, 0)
    for n in range(2, NMAX + 1):
        # update A[r][n-?]: we need A[r][n] for r>=2 using values < n
        for r in range(2, RMAX + 1):
            best = None; arg = None
            for k in range(1, n - r + 2):          # last part size k <= n-(r-1)
                pr = A[r - 1][n - k]
                if pr is None: continue
                if k > n - k and r == 2: pass
                cand = (pr[0] + lam[k], pr[1] - mu[k])
                if best is None or cand < best:
                    best, arg = cand, k
            A[r][n] = best; Aarg[r][n] = arg
        bestv = None
        for r in range(2, RMAX + 1):
            if A[r][n] is None: continue
            v = (r * n + A[r][n][0], -(r * math.comb(n, 2)) + A[r][n][1])
            if bestv is None or v < bestv:
                bestv, root[n] = v, r
        lam[n], mu[n] = bestv[0], -bestv[1]
        A[1][n] = (lam[n], -mu[n])
    # printed table (p.12) has 44 for n=8; formula (6.2) and the DP both give 46 -> misprint
    ok([lam[n] for n in range(1, 10)] == [0, 4, 9, 16, 23, 30, 38, 46, 54], "lambda* table (n=8 corrected)")
    for t in range(0, 6):
        for n in range(3 ** t, 2 * 3 ** t + 1):
            ok(lam[n] == (3 * t + 4) * n - 4 * 3 ** t,
               f"Lemma 6 I_t n={n}")
        for n in range(2 * 3 ** t, min(3 ** (t + 1), NMAX) + 1):
            ok(lam[n] == (3 * t + 5) * n - 6 * 3 ** t, f"Lemma 6 J_t n={n}")
    for t in range(1, 6):
        ok(lam[3 ** t] == t * 3 ** (t + 1), "(6.3a)")
        ok(lam[2 * 3 ** t] == (6 * t + 4) * 3 ** t, "(6.3b)")
        if 4 * 3 ** t <= NMAX:
            ok(lam[4 * 3 ** t] == (12 * t + 16) * 3 ** t, "(6.3c)")
    # mu formulas
    for t in range(1, 6):
        ok(4 * mu[3 ** t] == 3 ** (2 * t + 2) - (2 * t + 3) * 3 ** (t + 1), f"mu*(3^{t})")
        ok(mu[2 * 3 ** t] == 3 ** (2 * t + 2) - (3 * t + 7) * 3 ** t, f"mu*(2*3^{t})")
        if 4 * 3 ** t <= NMAX:
            ok(mu[4 * 3 ** t] == 41 * 3 ** (2 * t) - (6 * t + 17) * 3 ** t, f"mu*(4*3^{t})")
    ok((mu[323], mu[324], mu[325]) == (240997, 265680, 244014), f"mu* 323..325 {(mu[323], mu[324], mu[325])}")
    # root degrees: 3 except n=4*3^t (4) and n=2 (2)
    exc = [n for n in range(3, NMAX + 1) if root[n] != 3]
    ok(all(n == 4 * 3 ** round(math.log(n / 4, 3)) for n in exc) and root[2] == 2, f"root degree exceptions {exc}")
    def subtree_sizes(n):
        r = root[n]; out = []; m = n
        while r >= 2:
            k = Aarg[r][m]; out.append(k); m -= k; r -= 1
        out.append(m)
        return sorted(out)
    ok(subtree_sizes(39) == [9, 12, 18], f"T*(39) {subtree_sizes(39)}")
    ok(subtree_sizes(11) == [3, 4, 4], f"T*(11) {subtree_sizes(11)}")
    s1252, s1253 = subtree_sizes(1252), subtree_sizes(1253)
    print(f"   T*(1252) root subtrees {s1252}, T*(1253) {s1253}; root-degree-4 cases n<={NMAX}: {exc}")
    ok(s1252 == [280, 486, 486] and s1253 == [324, 443, 486], "1252/1253 examples")
    print("07_07 ok: star optimal iff q<=3^(-1/3) (n<=30); lambda* (Lemma 6, 6.3); mu* formulas and 323-325; "
          "root degrees; T*(11), T*(39), T*(1252), T*(1253)")

# ---------------------------------------------------------------- 2007_09
def check_07_09():
    """Majority / plurality (Chung-Graham-Mao-Yao 2007)."""
    # Claim thresholds: (1/4)(1+sqrt(1-32p/(p-1)^2)) > 1/3 and (p+1)^2-8p >= 32p  <=>  p^2-38p+1 > 0
    root = 19 + math.sqrt(360)
    ok(37 < root < 38, "p >= 38 threshold")
    for p in (38, 41, 53):
        ok(0.25 * (1 + math.sqrt(1 - 32 * p / (p - 1) ** 2)) > 1 / 3, "subcase (a)")
        ok((p + 1) ** 2 - 8 * p >= 32 * p, "final contradiction")
    ok(0.25 * (1 + math.sqrt(1 - 32 * 37 / 36 ** 2)) < 1 / 3, "p=37 fails")
    isprime = lambda m: m > 1 and all(m % d for d in range(2, int(m ** 0.5) + 1))
    p0 = next(p for p in range(38, 200) if isprime(p) and p % 4 == 1)
    ok(p0 == 41 and (p0 + 1) / 2 == 21, "X^{41,q}: 21n edges")
    # conference version: 'constant 27 reduced to 1.386295' = 2 ln 2 (giant component 1/2) -- below n-3
    ok(abs(2 * math.log(2) - 1.386295) < 1e-6, "1.386295 = 2 ln 2")
    ok(2 * math.log(2) / 2 < 1, "average degree 2ln2 gives 0.69 n edges < n-3: contradicts g(n) >= n-3")
    # Erdos-Renyi giant component fraction at d = 2 ln 2 is 1/2: beta = 1 - exp(-d beta)
    beta = 0.9
    for _ in range(200): beta = 1 - math.exp(-2 * math.log(2) * beta)
    ok(abs(beta - 0.5) < 1e-6, "giant component 1/2")
    # Theorem 2 adversary on random sparse query graphs (n=30, <= n^2/6-3n/2 edges)
    rnd = random.Random(9)
    n = 30; E = n * n // 6 - 3 * n // 2
    for _ in range(50):
        pairs = list(itertools.combinations(range(n), 2)); rnd.shuffle(pairs)
        G = pairs[:E]
        adj = defaultdict(set)
        for a, b in G: adj[a].add(b); adj[b].add(a)
        v = min(range(n), key=lambda x: len(adj[x]))
        rest = [x for x in range(n) if x != v and x not in adj[v]]
        h2 = (len(rest) - 1) // 2; H2 = rest[:h2]; H1 = rest[h2:h2 + h2 + 1]; X = rest[2 * h2 + 1:]
        base = {x: 3 for x in range(n)}
        for x in H1: base[x] = 1
        for x in H2: base[x] = 2
        ans = []
        for cv in (1, 2):
            c = dict(base); c[v] = cv
            ans.append(tuple(c[a] == c[b] for a, b in G))
            cnt = [list(c.values()).count(k) for k in (1, 2, 3)]
            if cv == 1: ok(cnt[0] > max(cnt[1], cnt[2]), "colour 1 dominant")
            else: ok(cnt[0] == cnt[1] > cnt[2], "tie")
        ok(ans[0] == ans[1], "answers identical")
    print("07_09 ok: p>=38 thresholds, X^{41,q} -> 21n; conference 1.386295=2ln2 contradicts n-3; Theorem 2 adversary")

# ---------------------------------------------------------------- 2008_01
def check_08_01():
    """Quasi-random graphs with given degrees (Chung-Graham 2008)."""
    # semicircle fraction below x=1/2
    frac = 2 / 3 + math.sqrt(3) / (4 * math.pi)
    ok(abs(frac - 0.8045) < 1e-4 and abs(2 * (1 - frac) - 0.391) < 1e-3, "0.8045 / 0.391")
    # DISC does not imply EIG without extra hypotheses: random d-regular H plus a disjoint K_{d+1}.
    rnd = random.Random(1)
    n, d = 600, 24
    # random d-regular multigraph: union of d/2 random permutations (edges v -- sigma(v)); spectra as for simple graphs
    edges = []
    for _ in range(d // 2):
        sig = list(range(n)); rnd.shuffle(sig)
        edges += [(v, sig[v]) for v in range(n)]
    adj = [[] for _ in range(n)]
    for a, b in edges: adj[a].append(b); adj[b].append(a)
    # largest |rho_i|, i>=1, of M = A/d on H: power iteration on M^2 orthogonal to the all-ones vector
    x = [rnd.gauss(0, 1) for _ in range(n)]
    def proj(x):
        m = sum(x) / n; return [t - m for t in x]
    def Mv(x): return [sum(x[w] for w in adj[v]) / d for v in range(n)]
    x = proj(x)
    for _ in range(60):
        y = proj(Mv(Mv(x)))
        nr = math.sqrt(sum(t * t for t in y)); x = [t / nr for t in y]
    rho1 = math.sqrt(math.sqrt(sum(t * t for t in proj(Mv(Mv(x))))))
    volH = n * d; volK = (d + 1) * d; volG = volH + volK
    eps = rho1 + 4 * volK / volG
    print(f"   H random {d}-regular on {n}: max|rho_i|={rho1:.3f} (2/sqrt(d)={2/math.sqrt(d):.3f}); "
          f"H+K_{d+1} has DISC(eps) with eps<={eps:.3f} but rho_1 = 1")
    ok(rho1 < 0.45 and eps < 0.6, "disc bound")
    print("08_01 ok: semicircle constants; DISC-without-EIG example (disjoint union) quantified")

BLOCKS = {"06_09": check_06_09, "06_10": check_06_10, "07_01": check_07_01, "07_02": check_07_02,
          "07_03": check_07_03, "07_04": check_07_04, "07_07": check_07_07, "07_09": check_07_09,
          "08_01": check_08_01}

if __name__ == "__main__":
    which = sys.argv[1:] or list(BLOCKS)
    for k in which:
        BLOCKS[k]()
    print("all requested blocks passed")
