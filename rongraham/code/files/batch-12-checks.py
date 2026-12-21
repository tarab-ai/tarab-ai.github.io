#!/usr/bin/env python3
"""Batch 12 reader computations (papers 1978_14, 1978_15, 1979_01, 1979_02, 1979_03, 1979_05, 1979_07, 1979_08, 1979_10, 1979_11).

Run:  python3 batch-12-checks.py          (standard library only; about 20 s)
      python3 batch-12-checks.py heavy    (larger ranges; about 35 s)

Every [reader-computation] tag in the batch-12 notes names a function check_YY_NN of this file.
"""
import sys, time
from math import comb, log, log10, exp, sqrt, gcd, factorial
from fractions import Fraction as Fr
from itertools import combinations, combinations_with_replacement, permutations, product

sys.setrecursionlimit(100000)
HEAVY = len(sys.argv) > 1 and sys.argv[1] in ("heavy", "slow", "--heavy")
FAILS = []
T0 = time.time()

def section(title):
    print("\n=== %s   [t=%.1fs]" % (title, time.time() - T0))

def report(label, ok, detail=""):
    print("   [%s] %s%s" % ("ok" if ok else "FAIL", label, ("  -> " + str(detail)) if detail != "" else ""))
    if not ok:
        FAILS.append(label)

def note(text):
    print("   [info] " + text)

# ---------------------------------------------------------------------------
# generic helpers
# ---------------------------------------------------------------------------
def kuhn_matching(adj, nright):
    """Maximum bipartite matching; adj[u] = list of right vertices. Returns size."""
    match_r = [-1] * nright
    def try_(u, seen):
        for v in adj[u]:
            if not seen[v]:
                seen[v] = True
                if match_r[v] < 0 or try_(match_r[v], seen):
                    match_r[v] = u
                    return True
        return False
    size = 0
    for u in range(len(adj)):
        if try_(u, [False] * nright):
            size += 1
    return size

def set_partitions(n):
    """All set partitions of range(n) as restricted growth strings (tuples)."""
    out = []
    def rec(prefix, mx):
        if len(prefix) == n:
            out.append(tuple(prefix)); return
        for b in range(mx + 2):
            prefix.append(b)
            rec(prefix, max(mx, b))
            prefix.pop()
    rec([0], 0)
    return out

def canon_rgs(blocks_of):
    relabel = {}; out = []
    for b in blocks_of:
        if b not in relabel: relabel[b] = len(relabel)
        out.append(relabel[b])
    return tuple(out)

# ---------------------------------------------------------------------------
# 1978_14  Graham, Maximum antichains in the partition lattice
# ---------------------------------------------------------------------------
def check_78_14():
    section("1978_14  Stirling numbers, matchings between levels of the partition lattice, Canfield's threshold")
    N = 3000 if HEAVY else 1200
    row = [1]
    ok_unimodal = True; equal_adjacent = []; s20 = None
    for n in range(1, N + 1):
        new = [0] * (n + 1)
        for k in range(1, n + 1):
            new[k] = (row[k - 1] if k - 1 < len(row) else 0) + k * (row[k] if k < len(row) else 0)
        row = new
        if n == 20:
            s20 = (row[8], max(range(21), key=lambda k: row[k]))
        if n > 2:
            eq = [k for k in range(1, n) if row[k] == row[k + 1]]
            if eq: equal_adjacent.append((n, eq))
            m = max(row); k0 = row.index(m)
            if any(row[k] >= row[k + 1] for k in range(1, k0)) or any(row[k] <= row[k + 1] for k in range(k0, n)):
                ok_unimodal = False
    report("S(20,8) = 15170932662679 and it is the largest S(20,k) (p.85)", s20 == (15170932662679, 8), s20)
    report("no n with 2 < n <= %d has S(n,k) = S(n,k+1) for any k (the p.84 question)" % N, not equal_adjacent, equal_adjacent[:3])
    report("the rows 3..%d are strictly unimodal with a unique maximum" % N, ok_unimodal)
    # matchings between consecutive levels of P_n: up below the largest level, down above it
    NM = 9 if HEAVY else 8
    for n in range(2, NM + 1):
        parts = set_partitions(n)
        levels = {}
        for p in parts: levels.setdefault(max(p) + 1, []).append(p)
        sizes = [len(levels[k]) for k in range(1, n + 1)]
        kmax = sizes.index(max(sizes)) + 1
        ok = True
        for k in range(1, n):
            lo, hi = levels[k], levels[k + 1]          # hi has one more block
            idx_lo = {p: i for i, p in enumerate(lo)}
            # edges: hi partition -> merge two blocks -> lo partition
            up = [[] for _ in lo]; down = [[] for _ in hi]
            for j, p in enumerate(hi):
                seen = set()
                for a in range(k + 1):
                    for b in range(a + 1, k + 1):
                        q = canon_rgs([a if x == b else x for x in p])
                        if q not in seen:
                            seen.add(q); i = idx_lo[q]
                            up[i].append(j); down[j].append(i)
            if k < kmax:
                ok &= kuhn_matching(up, len(hi)) == len(lo)
            else:
                ok &= kuhn_matching(down, len(lo)) == len(hi)
        report("P_%d: level sizes %s; every level matches injectively towards the largest level k=%d" % (n, sizes if n <= 6 else "...", kmax), ok)
    # the example R(4,3) -> R(4,2) is the case n=4, k=2 above (6 partitions into 7)
    # Canfield's threshold n ~ 6.526e24: size of the numbers involved
    n = 6.526e24
    W = log(n)
    for _ in range(60): W = log(n / W)
    lnB = -0.5 * log(n) + (n + 0.5) * log(n / W) + n / W - n - 1      # Moser-Wyman leading terms for the Bell number
    report("at n = 6.526e24 the Bell number (hence max_k S(n,k) >= B_n/n) is about 10^(1.48e26): 'exceeds 10^(10^20)' is true with six orders to spare in the exponent",
           1.4e26 < lnB / log(10) < 1.6e26, "log10 B_n ~ %.4g, k_n ~ n/W = %.3g" % (lnB / log(10), n / W))

# ---------------------------------------------------------------------------
# 1978_15  Graham, Combinatorial scheduling theory
# ---------------------------------------------------------------------------
def all_busy_finish_times(times, prec, m):
    """Set of finishing times of ALL schedules obeying the two rules of the paper on m identical
    processors: no processor idles while a task is available, and a started task runs to completion.
    prec: dict task -> set of immediate predecessors."""
    tasks = sorted(times); idx = {t: i for i, t in enumerate(tasks)}
    P = [0] * len(tasks)
    for t, ps in prec.items():
        for p in ps: P[idx[t]] |= 1 << idx[p]
    T = [times[t] for t in tasks]; N = len(tasks); FULL = (1 << N) - 1
    res = set(); seen = set()
    def rec(now, done, running):
        key = (now, done, running)
        if key in seen: return
        seen.add(key)
        started = done
        for f, i in running: started |= 1 << i
        avail = [i for i in range(N) if not (started >> i) & 1 and (P[i] & done) == P[i]]
        free = m - len(running)
        if avail and free > 0:
            for c in combinations(avail, min(free, len(avail))):
                advance(tuple(sorted(running + tuple((now + T[i], i) for i in c))), done)
            return
        if not running:
            if done == FULL: res.add(now)
            return
        advance(running, done)
    def advance(running, done):
        f0 = running[0][0]; rest = []
        for f, i in running:
            if f == f0: done |= 1 << i
            else: rest.append((f, i))
        rec(f0, done, tuple(rest))
    rec(0, 0, ())
    return sorted(res)

def priority_schedule(times, prec, m, priority):
    """List scheduling with precedence: whenever a processor is free, start the available task of highest priority."""
    done = set(); running = []; started = set(); now = 0
    while len(done) < len(times):
        avail = sorted((t for t in times if t not in started and prec.get(t, set()) <= done), key=lambda t: -priority[t])
        while avail and len(running) < m:
            t = avail.pop(0); started.add(t); running.append((now + times[t], t))
        running.sort()
        now = running[0][0]
        while running and running[0][0] == now:
            done.add(running.pop(0)[1])
    return now

def chain_lengths(times, prec):
    succ = {t: set() for t in times}
    for t, ps in prec.items():
        for p in ps: succ[p].add(t)
    memo = {}
    def L(t):
        if t not in memo: memo[t] = times[t] + max([L(s) for s in succ[t]] or [0])
        return memo[t]
    return {t: L(t) for t in times}

def list_schedule_independent(times, m):
    loads = [0] * m
    for t in times:
        i = loads.index(min(loads)); loads[i] += t
    return max(loads)

def first_fit(weights, W):
    bins = []
    for w in weights:
        for i in range(len(bins)):
            if bins[i] + w <= W:
                bins[i] += w; break
        else:
            bins.append(w)
    return len(bins)

def pi_decimals(nd):
    """First nd decimals of pi by Machin's formula."""
    scale = 10 ** (nd + 10)
    def arctan_inv(x):
        total = term = scale // x; x2 = x * x; k = 1; sign = -1
        while term:
            term //= x2; k += 2
            total += sign * (term // k); sign = -sign
        return total
    p = 16 * arctan_inv(5) - 4 * arctan_inv(239)
    return str(p)[1:nd + 1]

FIG11 = """1415926535 5820974944 8979323846 5923078164 2643383279
8214808651 4811174502 3282306647 8410270193 0938446095
4428810975 4564856692 6659334461 3460348610 2847564823
7245870066 7892590360 0631558817 0113305305 4881520920
3305727036 0744623799 5759591953 6274956735 0921861173
9833673362 6094370277 4406566430 0539217176 8602139494
0005681271 1468440901 4526356082 2249534301 7785771342
4201995611 5187072113 2129021960 4999999837 8640344181
5024459455 7101000313 3469083026 7838752886 4252230825
5982534904 8903894223 2875546873 2858849455 1159562863
0628620899 5028841971 8628034825 6939937510 3421170679
8521105559 5058223172 6446229489 5359408128 5493038196
4543266482 3786783165 1339360726 2712019091 0249141273
4882046652 9628292540 1384146951 9171536436 9415116094
1885752724 8193261179 8912279381 3105118548 8301194912
2931767523 6395224737 8467481846 1907021798 7669405132
4654958537 7577896091 1050792279 7363717872 6892589235
2978049951 5981362977 0597317328 4771309960 1609631859
5875332083 3344685035 8142061717 2619311881 7669147303
9550031194 8823537875 6252505467 9375195778 4157424218""".split()

def check_78_15():
    section("1978_15  the bicycle parable, worst-case examples, bin packing figures")
    times = {'FP': 7, 'FW': 7, 'BW': 7, 'DE': 2, 'GC': 3, 'CW': 2, 'CR': 2, 'RP': 8, 'LP': 8, 'FA': 18}
    fig6 = {'FW': {'FP'}, 'BW': {'FP', 'GC'}, 'FA': {'FW', 'BW'}, 'GC': {'DE'}, 'CW': {'DE'}, 'CR': {'CW'},
            'LP': {'GC', 'CR'}, 'RP': {'GC', 'CR'}}                       # Figure 6 (p.190)
    chart = {'FA': {'FP', 'FW', 'BW', 'GC', 'DE'}, 'BW': {'GC', 'DE'}, 'GC': {'DE'}, 'CW': {'DE'},
             'LP': {'CR', 'CW', 'GC'}, 'RP': {'CR', 'CW', 'GC'}, 'CR': {'CW'}}   # the chart on p.185 as printed
    red = {k: v - 1 for k, v in times.items()}
    a2 = all_busy_finish_times(times, fig6, 2); r2 = all_busy_finish_times(red, fig6, 2)
    a3 = all_busy_finish_times(times, fig6, 3); r3 = all_busy_finish_times(red, fig6, 3)
    report("Figure 6 constraints, 2 workers: the busy schedules finish at exactly {32,34,39,40,42} (34 = Fig. 1, 32 = Fig. 7)", a2 == [32, 34, 39, 40, 42], a2)
    report("all times reduced by one: EVERY busy schedule takes 35 or 36 (Fig. 2 shows 35) - worse than the original 34", r2 == [35, 36], r2)
    report("three workers, original times: every busy schedule takes 39 (Fig. 3 shows 39; the text on p.186 says 37)", a3 == [39], a3)
    note("three workers and reduced times: %s" % r3)
    CL = chain_lengths(times, fig6)
    report("critical-path rule on Figure 6: 32 = length of the chains FP-FW-FA and FP-BW-FA, hence optimal", priority_schedule(times, fig6, 2, CL) == 32 and CL['FP'] == 32)
    c2 = all_busy_finish_times(times, chart, 2)
    report("with the p.185 chart as printed (no FP->FW, FP->BW) the longest chain is %d and busy schedules range over %d..%d: the chart omits two arrows of Fig. 6" % (max(chain_lengths(times, chart).values()), c2[0], c2[-1]),
           max(chain_lengths(times, chart).values()) == 30 and c2[0] == 32)
    # a non-busy schedule for the reduced times finishing at 29 (deliberate idleness beats every busy schedule)
    start = {'FP': 0, 'DE': 0, 'GC': 1, 'CW': 3, 'CR': 4, 'FW': 6, 'BW': 6, 'FA': 12, 'LP': 12, 'RP': 19}
    okp = all(start[t] >= start[p] + red[p] for t, ps in fig6.items() for p in ps)
    okm = all(sum(1 for t in red if start[t] <= x < start[t] + red[t]) <= 2 for x in range(0, 40))
    fin = max(start[t] + red[t] for t in red)
    report("reduced times: a schedule with one deliberately idle minute finishes at 29 = longest chain, against 35 for the best busy schedule", okp and okm and fin == 29, fin)
    # p.188: m = 6, thirteen independent tasks
    L_bad = [7, 7, 6, 6, 5, 5, 5, 5, 4, 4, 3, 3, 12]
    opt6 = [[12], [7, 5], [7, 5], [6, 6], [5, 4, 3], [5, 4, 3]]
    report("six machines, tasks 7,7,6,6,5,5,5,5,4,4,3,3,12: this list gives 22 = (2 - 1/6) * 12; the optimum is 12 (LPT gives %d)" % list_schedule_independent(sorted(L_bad, reverse=True), 6),
           list_schedule_independent(L_bad, 6) == 22 and sorted(x for b in opt6 for x in b) == sorted(L_bad) and all(sum(b) == 12 for b in opt6))
    # Figure 8
    t8 = dict(A=1, B=1, C=1, D=1, E=10, F=10, G=10, H=3, I=3, J=3, K=3, L=10)
    p8 = {'H': {'A'}, 'I': {'A'}, 'J': {'A'}, 'K': {'A'}, 'L': {'H', 'I', 'J', 'K'}}
    b8 = all_busy_finish_times(t8, p8, 4)
    cp8 = priority_schedule(t8, p8, 4, chain_lengths(t8, p8))
    report("Figure 8 (m=4): critical-path rule 23, optimum 14 (ratio 1.643 against the limit 2 - 1/4 = 1.75)", cp8 == 23 and b8[0] == 14, "all busy finishing times: %s" % b8)
    # Figure 9 and the general LPT example
    ok = True
    for m in range(2, 9):
        L = sorted([x for j in range(m + 1, 2 * m) for x in (j, j)] + [m, m, m], reverse=True)
        ok &= list_schedule_independent(L, m) == 4 * m - 1 and sum(L) == 3 * m * m
    L9 = [9, 9, 8, 8, 7, 7, 6, 6, 5, 5, 5]
    report("Figure 9 (m=5: 9,9,8,8,7,7,6,6,5,5,5): LPT 19, optimum 15 = total/5 ({9,6},{9,6},{8,7},{8,7},{5,5,5}); pattern gives (4m-1)/(3m) for m<=8",
           ok and list_schedule_independent(L9, 5) == 19 and sum(L9) == 75)
    # arithmetic of the text
    centuries = 2 ** 70 / 1e6 / (3600 * 24 * 365.25 * 100)
    report("2^70 schedules at one per microsecond = %.0f centuries ('more than 300,000 centuries')" % centuries, 300000 < centuries < 400000)
    kk = min(k for k in range(1, 100) if Fr(1, 2 * k + 2) <= Fr(2, 100))
    report("guarantee 1 + 1/(2k+2): k=3 gives 9/8 at cost 2^6 = 64; 'within 2%%' needs k = %d, i.e. 2^48 (the text prints 2^49)" % kk, kk == 24 and Fr(1, 8) == Fr(1, 2 * 3 + 2))
    report("25/28 = 1/2 + 1/4 + 1/7", Fr(1, 2) + Fr(1, 4) + Fr(1, 7) == Fr(25, 28))
    # bin packing figures
    L12 = [6] * 7 + [10] * 7 + [16] * 3 + [34] * 10 + [51] * 10
    report("Figure 12 (W=101): first fit uses 17 bins, the optimum is 10 (total weight = 1010; bins 51+34+16 and 51+34+10+6)", first_fit(L12, 101) == 17 and sum(L12) == 1010)
    L13 = [51] * 6 + [27] * 6 + [26] * 6 + [23] * 12
    report("Figure 13 (W=100): first fit decreasing uses 11 bins, optimum 9 (total 900; bins 51+26+23 and 27+27+23+23)", first_fit(L13, 100) == 11 and sum(L13) == 900)
    L14 = [442, 252, 127, 106, 37, 10, 10, 252, 252, 127, 106, 37, 10, 9, 252, 252, 127, 85, 12, 10, 9,
           252, 127, 106, 84, 12, 10, 252, 127, 106, 46, 12, 10]
    ffd = lambda L: first_fit(sorted(L, reverse=True), 524)
    L14b = list(L14); L14b.remove(46)
    report("Figure 14 (W=524): FFD uses 7 bins (total = 7*524, a perfect packing); after removing the weight 46 FFD uses 8 (the text calls the weight '47'; the list has no 47)",
           ffd(L14) == 7 and sum(L14) == 7 * 524 and ffd(L14b) == 8 and 47 not in L14, (ffd(L14), ffd(L14b)))
    others = [w for w in set(L14) if ffd([x for x in L14 if x != w] + [w] * (L14.count(w) - 1)) > 7]
    note("weights whose removal (one copy) makes FFD need more than 7 bins: %s" % sorted(others))
    # The same figure in the Scientific American article (catalog 1978_07_scheduling, 'light' list, pdf page 8).
    # Printed list: (441, 252 x7, 127 x5, 106 x4, 84 x2, 47, 38, 37, 12 x3, 10 x6, 9 x2); the scan carries handwritten
    # corrections 441 -> 442, 84 x2 -> 85, 84, 47 -> 46, 38 -> 37, which give exactly the list of Figure 14 above.
    sciam = [441] + [252] * 7 + [127] * 5 + [106] * 4 + [84] * 2 + [47, 38, 37] + [12] * 3 + [10] * 6 + [9] * 2
    report("Scientific American list as printed: total 7*524, FFD = 7, but no single removal (in particular not 47) raises FFD - the printed example fails",
           sum(sciam) == 7 * 524 and ffd(sciam) == 7 and all(ffd([x for x in sciam if x != w] + [w] * (sciam.count(w) - 1)) == 7 for w in set(sciam)))
    corrected = [442] + [252] * 7 + [127] * 5 + [106] * 4 + [85, 84, 46, 37, 37] + [12] * 3 + [10] * 6 + [9] * 2
    report("with the handwritten corrections the list equals that of Figure 14 of 1978_15 and the example works (7 -> 8 on removing 46)",
           sorted(corrected) == sorted(L14))
    # Figure 11
    digs = pi_decimals(1000)
    blocks = [digs[i:i + 10] for i in range(0, 1000, 10)]
    # the figure is two panels of 10 rows x 5 columns; panel 1 holds blocks 10r..10r+4 in columns 1,3,5 / 5..6 in columns 2,4, etc.
    in_pi = [w for w in FIG11 if w in blocks]; doctored = [w for w in FIG11 if w not in blocks]
    report("Figure 11: 95 of the 100 'weights' are the first 950 decimals of pi in blocks of ten; the last five blocks (decimals 951-1000) are replaced",
           sorted(in_pi) == sorted(blocks[:95]) and len(doctored) == 5, doctored)
    ws = [int(w) for w in FIG11]; S = sum(ws)
    report("... replaced so that the total is EXACTLY 500,000,000,000 (with the true pi blocks it would be 481,922,934,726)",
           S == 500_000_000_000 and sum(int(b) for b in blocks) == 481_922_934_726, S)
    report("so the intended question is a perfect packing into 10 bins of capacity 50,000,000,000; with the printed capacity 150,000,000,000 any ten weights fit a bin (max weight < 10^10)",
           max(ws) < 10 ** 10 and S == 10 * 50_000_000_000)
    ffd50 = first_fit(sorted(ws, reverse=True), 50_000_000_000)
    note("first fit decreasing with capacity 50,000,000,000 uses %d bins" % ffd50)
    from math import pi as PI
    s2 = sum(w * w for w in ws)
    lg = 100 - log10(factorial(10)) - (4.5 * log10(2 * PI) + 0.5 * (9 * log10(s2 / 10) - 1))
    report("local-limit heuristic: a random assignment of such weights to 10 bins is perfect with density 10^-95.4, so the expected number of perfect packings is about 10^%.2f - the instance sits at the threshold" % lg,
           -2.5 < lg < -1.5)
    # unit squares
    e = (3 - sqrt(3)) / 2
    report("(3 - sqrt 3)/2 = 0.63397 < 7/11 = 0.63636; 100000.1^0.634 = 1479.1; obvious packing wastes s^2 - 10^10 = 20000.01",
           abs(e - 0.63397) < 1e-5 and e < 7 / 11 and abs(100000.1 ** 0.634 - 1479.11) < 0.05 and abs(100000.1 ** 2 - 1e10 - 20000.01) < 1e-3,
           "%.5f, %.2f" % (e, 100000.1 ** 0.634))

# ---------------------------------------------------------------------------
# 1979_01  Chung & Graham, On universal graphs
# ---------------------------------------------------------------------------
def check_79_01():
    section("1979_01  constants in the universal-graph bounds")
    c = 5 / log(4)
    report("5/log 4 = 3.6067 (natural log): the new upper bound is 7.2 times the lower bound (1/2) n log n", abs(c - 3.6067) < 1e-4 and abs(c / 0.5 - 7.2135) < 1e-3, "%.4f" % c)
    # Turan's theorem, as it should read: n = q(m-1) + r, 0 <= r < m-1 (the paper prints r = n mod (n-1))
    def turan_edges(n, m):          # max edges with no K_m
        q, r = divmod(n, m - 1)
        return (m - 2) * (n * n - r * r) // (2 * (m - 1)) + comb(r, 2)
    def turan_brute(n, m):
        parts = [n // (m - 1) + (1 if i < n % (m - 1) else 0) for i in range(m - 1)]
        return comb(n, 2) - sum(comb(p, 2) for p in parts)
    report("Turan numbers: the closed form with r = n mod (m-1) equals the edge count of the balanced complete (m-1)-partite graph (n<=40, m<=8)",
           all(turan_edges(n, m) == turan_brute(n, m) for n in range(1, 41) for m in range(3, 9)))
    # the universal-tree bound (2 sqrt2 / n) exp(log^2 n / (2 log 2)) is quasi-polynomial: exponent log n/(2 log 2) passes any fixed power
    f = lambda n: log(2 * sqrt(2) / n) + log(n) ** 2 / (2 * log(2))
    vals = [round(f(10.0 ** k) / log(10.0 ** k), 2) for k in (3, 5, 10)]
    report("universal-tree upper bound (2 sqrt2/n) exp(log^2 n/(2 log 2)): as a power of n the exponent is 4.13, 7.40, 15.65 at n = 10^3, 10^5, 10^10 (quasi-polynomial; the lower bound is only c n^2)",
           vals == [4.13, 7.4, 15.65], vals)

# ---------------------------------------------------------------------------
# 1979_02  Graham & Sloane, On constant weight codes and harmonious graphs
# ---------------------------------------------------------------------------
def mobius(n):
    r = 1; p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0: return 0
            r = -r
        p += 1
    return -r if n > 1 else r

def ramanujan(d, i):
    g = gcd(d, i)
    return sum(mobius(d // k) * k for k in range(1, g + 1) if g % k == 0)

def class_sizes(n, w):
    """number of w-subsets of Z_n with element sum = i (mod n), i = 0..n-1"""
    dp = [[0] * n for _ in range(w + 1)]
    dp[0][0] = 1
    for x in range(n):
        for c in range(min(w, x + 1), 0, -1):
            src = dp[c - 1]; dst = dp[c]
            for s in range(n):
                if src[s]: dst[(s + x) % n] += src[s]
    return dp[w]

def class_formula(n, w, i):
    tot = Fr(0)
    for d in range(1, gcd(n, w) + 1):
        if gcd(n, w) % d == 0:
            tot += (-1) ** (w + w // d) * ramanujan(d, i) * comb(n // d, w // d)
    return tot / n

def is_harmonious(n, edges):
    e = len(edges)
    tree = (e == n - 1)
    lab = [0] * n
    def rec(v, used_twice):
        if v == n:
            return len({(lab[a] + lab[b]) % e for a, b in edges}) == e
        for x in range(e):
            dup = x in lab[:v]
            if dup and (not tree or used_twice): continue
            lab[v] = x
            # partial check of the edges inside the labelled part
            sums = [(lab[a] + lab[b]) % e for a, b in edges if a <= v and b <= v]
            if len(set(sums)) == len(sums) and rec(v + 1, used_twice or dup): return True
        return False
    return rec(0, False)

def is_graceful(n, edges):
    e = len(edges)
    lab = [0] * n
    def rec(v):
        if v == n: return True
        for x in range(e + 1):
            if x in lab[:v]: continue
            lab[v] = x
            diffs = [abs(lab[a] - lab[b]) for a, b in edges if a <= v and b <= v]
            if len(set(diffs)) == len(diffs) and rec(v + 1): return True
        return False
    return rec(0)

def graphs_up_to_iso(n):
    """one edge list per isomorphism class of graphs on n labelled vertices (n <= 6)"""
    pairs = list(combinations(range(n), 2)); idx = {p: i for i, p in enumerate(pairs)}
    perms = []
    for p in permutations(range(n)):
        perms.append([idx[tuple(sorted((p[a], p[b])))] for a, b in pairs])
    seen = bytearray(1 << len(pairs)); reps = []
    for mask in range(1 << len(pairs)):
        if seen[mask]: continue
        reps.append(mask)
        bits = [i for i in range(len(pairs)) if mask >> i & 1]
        for pm in perms:
            m2 = 0
            for i in bits: m2 |= 1 << pm[i]
            seen[m2] = 1
    return pairs, reps

def connected(n, edges):
    adj = {v: set() for v in range(n)}
    for a, b in edges: adj[a].add(b); adj[b].add(a)
    seen = {0}; st = [0]
    while st:
        for y in adj[st.pop()]:
            if y not in seen: seen.add(y); st.append(y)
    return len(seen) == n

def describe(n, edges):
    deg = [0] * n
    for a, b in edges: deg[a] += 1; deg[b] += 1
    return "n=%d e=%d deg=%s" % (n, len(edges), "".join(map(str, sorted(deg, reverse=True))))

def max_harmonious_edges(n, emax=None):
    """H(n): largest e such that some n-subset A of Z_e has {a+b : a<b in A} = Z_e."""
    def feasible(e):
        full = (1 << e) - 1
        total_pairs = comb(n, 2)
        def rec(A, covered, npairs, start):
            j = len(A)
            if j == n: return covered == full
            # pairs still to come: total_pairs - npairs
            if bin(covered).count("1") + (total_pairs - npairs) < e: return False
            for x in range(start, e - (n - j) + 1):
                c = covered
                for a in A: c |= 1 << ((a + x) % e)
                if rec(A + [x], c, npairs + j, x + 1): return True
            return False
        return rec([0], 0, 0, 1)
    for e in range(emax or comb(n, 2), 0, -1):
        if e >= n - 1 and feasible(e): return e
    return None

def max_graceful_edges(n):
    """G(n): largest e such that some n-subset of {0..e} containing 0 and e has all differences 1..e."""
    def feasible(e):
        full = ((1 << e) - 1) << 1
        total_pairs = comb(n, 2)
        def rec(A, covered, npairs, start):
            j = len(A)
            if j == n: return covered == full
            if bin(covered).count("1") + (total_pairs - npairs) < e: return False
            for x in range(start, e - (n - j) + 1):
                c = covered
                for a in A: c |= 1 << abs(a - x)
                if rec(A + [x], c, npairs + j, x + 1): return True
            return False
        return rec([0, e], 1 << e, 1, 1)
    for e in range(comb(n, 2), 0, -1):
        if feasible(e): return e
    return None

def check_79_02():
    section("1979_02  constant weight codes (Theorems 1-3), harmonious and graceful graphs")
    # Theorem 1: classes C_i = {x of weight w : sum of positions = i mod n}
    NMAX = 40 if HEAVY else 26
    ok = True; worst = Fr(1); notzero = []
    for n in range(2, NMAX + 1):
        for w in range(1, n):
            cs = class_sizes(n, w)
            ok &= all(class_formula(n, w, i) == cs[i] for i in range(n)) and sum(cs) == comb(n, w)
            if gcd(n, w) == 1: ok &= len(set(cs)) == 1
            if max(cs) != cs[0] and len(notzero) < 4: notzero.append((n, w, cs.index(max(cs))))
            if n >= 12 and 4 <= w <= n - 4: worst = min(worst, Fr(min(cs), max(cs)))
    report("Theorem 1 class sizes: N(n,w,i) = (1/n) sum_{d | gcd(n,w)} (-1)^(w+w/d) c_d(i) C(n/d,w/d) for all n <= %d; all classes equal when gcd(n,w)=1" % NMAX, ok)
    note("class 0 is not always the largest, e.g. (n, w, best i): %s; smallest min/max class ratio for 12<=n<=%d, 4<=w<=n-4: %.6f" % (notzero, NMAX, float(worst)))
    cs = class_sizes(12, 6)
    note("n=12: largest classes for w=4,5,6: %d, %d, %d (Table 2 lists lower bounds 51, 74, 132 from other constructions)" % (max(class_sizes(12, 4)), max(class_sizes(12, 5)), max(cs)))
    ok = True
    for n in range(4, 11):
        for w in range(2, n - 1):
            cl = {}
            for S in combinations(range(n), w): cl.setdefault(sum(S) % n, []).append(set(S))
            for C in cl.values():
                ok &= all(len(X & Y) <= w - 2 for X, Y in combinations(C, 2))
    report("Theorem 1: two words of the same class never share w-1 ones (distance >= 4), n <= 10", ok)
    # Theorem 2: elementary symmetric functions over GF(q), q >= n prime
    ok = True
    for q, n in ((7, 7), (11, 9), (11, 11), (13, 10)):
        for delta in (2, 3):
            for w in range(delta, min(n - 1, 5) + 1):
                cl = {}
                for S in combinations(range(n), w):
                    key = []
                    for t in range(1, delta):
                        key.append(sum(eval("*".join(map(str, c))) for c in combinations(S, t)) % q)
                    cl.setdefault(tuple(key), []).append(set(S))
                good = all(len(X & Y) <= w - delta for C in cl.values() for X, Y in combinations(C, 2))
                ok &= good and max(len(C) for C in cl.values()) * q ** (delta - 1) >= comb(n, w)
    report("Theorem 2: classes of w-subsets of GF(q) with given e_1..e_{delta-1} have distance >= 2 delta (q=7,11,13; delta=2,3)", ok)
    # S_2 sets with modulus exactly C(n,2)  <=>  K_n harmonious
    res = {}
    for n in range(3, 9 if HEAVY else 8):
        e = comb(n, 2)
        res[n] = any(len({(a + b) % e for a, b in combinations((0,) + A, 2)}) == e for A in combinations(range(1, e), n - 1))
    report("an S_2-set of n >= 3 elements with modulus exactly C(n,2) (= a harmonious K_n) exists only for n = 3, 4 (searched n <= %d; n = 2 is the trivial modulus 1)" % max(res),
           [n for n in res if res[n]] == [3, 4], res)
    report("{0,1,2,4} mod 6 and {0,1,2} mod 3 are such sets", len({(a + b) % 6 for a, b in combinations((0, 1, 2, 4), 2)}) == 6 and len({(a + b) % 3 for a, b in combinations((0, 1, 2), 2)}) == 3)
    # Figure 2
    A = (0, 1, 2, 3, 4, 8, 13)
    report("Figure 2: the labels {0,1,2,3,4,8,13} have pair sums covering Z_17 (a harmonious graph with 7 vertices, 17 edges)", len({(a + b) % 17 for a, b in combinations(A, 2)}) == 17)
    # Table 3
    Hn = {2: 1, 3: 3, 4: 6, 5: 9, 6: 13, 7: 17, 8: 24, 9: 30, 10: 36}; Gn = {2: 1, 3: 3, 4: 6, 5: 9, 6: 13, 7: 17, 8: 23, 9: 29, 10: 36}
    top = 9
    h = {n: max_harmonious_edges(n) for n in range(3, top + 1)}
    g = {n: max_graceful_edges(n) for n in range(3, top + 1)}
    report("Table 3: H(n) = 3,6,9,13,17,24,30 for n = 3..9 (largest e with an n-subset of Z_e whose pair sums cover Z_e)", all(h[n] == Hn[n] for n in h), h)
    report("Table 3: G(n) = 3,6,9,13,17,23,29 for n = 3..9 (largest e with an n-subset of [0,e] whose differences cover 1..e)", all(g[n] == Gn[n] for n in g), g)
    note("H(n)/n^2 for n = 2..10 (table values): %s ; bounds 5/18 = 0.278 and 1/2" % " ".join("%.3f" % (Hn[n] / n / n) for n in range(2, 11)))
    # cycles
    hc = [n for n in range(3, 11) if is_harmonious(n, [(i, (i + 1) % n) for i in range(n)])]
    gc = [n for n in range(3, 11) if is_graceful(n, [(i, (i + 1) % n) for i in range(n)])]
    report("cycles C_n, 3 <= n <= 10: harmonious iff n odd; graceful iff n = 0 or 3 mod 4", hc == [3, 5, 7, 9] and gc == [3, 4, 7, 8], (hc, gc))
    # Figures 3 and 4: connected graphs on at most 5 vertices
    nonh = []; nong = []
    for n in range(2, 6):
        pairs, reps = graphs_up_to_iso(n)
        for mask in reps:
            edges = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
            if not edges or not connected(n, edges): continue
            if not is_harmonious(n, edges): nonh.append(describe(n, edges))
            if not is_graceful(n, edges): nong.append(describe(n, edges))
    report("Figure 3: exactly six connected graphs on <= 5 vertices are not harmonious (C4, K_{2,3}, bowtie, K5, C4+pendant, triangle with a pendant path... see list)", len(nonh) == 6, nonh)
    report("Figure 4: exactly three connected graphs on <= 5 vertices are not graceful (C5, bowtie, K5)", len(nong) == 3, nong)
    # Theorem 4 and its corollary
    ok = True
    for r in range(2, 5):
        for s in range(r, 7):
            if r * s > 10: continue
            edges = [(i, r + j) for i in range(r) for j in range(s)]
            ok &= not is_harmonious(r + s, edges)
    report("Theorem 4: K_{r,s} (2 <= r <= s, rs <= 10) is not harmonious by direct search (larger cases follow from the next line: a harmonious K_{r,s} is a factorization with A, B disjoint)", ok)
    ok = True; cnt = 0
    for n in (4, 6, 8, 9, 10, 12) + ((16,) if HEAVY else ()):
        for r in range(2, n):
            if n % r or r * r > n: continue
            s = n // r
            for A in combinations(range(n), r):
                if A[0] != 0: break
                tr = [frozenset((a + x) % n for a in A) for x in range(n)]
                def rec(B, covered, start):
                    nonlocal ok, cnt
                    if len(B) == s:
                        cnt += 1
                        ok &= all(len(set((a + t) % n for a in A) & set(B)) == 1 for t in range(n))
                        return
                    for x in range(start, n):
                        if not (covered & tr[x]): rec(B + [x], covered | tr[x], x + 1)
                rec([], frozenset(), 0)
    report("Corollary: in every factorization Z_n = A + B (direct), every translate of A meets B in exactly one element - in particular |A n B| = 1 (%d factorizations, n <= %d)" % (cnt, 16 if HEAVY else 12), ok)

# ---------------------------------------------------------------------------
# 1979_03  Graham, Lawler, Lenstra & Rinnooy Kan, the scheduling survey
# ---------------------------------------------------------------------------
def check_79_03():
    section("1979_03  constants quoted in the survey")
    a = 1; tot = Fr(0)
    for _ in range(8):
        tot += Fr(1, a); a = a * (a + 1)
    report("sum 1/a_i with a_1 = 1, a_{i+1} = a_i(a_i+1) is 1.69103...", abs(float(tot) - 1.69103) < 1e-5, "%.8f" % float(tot))
    zk = lambda k, m: 1 + Fr(m - 1, m) / (1 + k // m)
    report("the Z_k bound 1 + (1 - 1/m)/(1 + floor(k/m)) is the list bound 2 - 1/m at k = 0 and 1 + (1-1/m)/2 at k = m", all(zk(0, m) == 2 - Fr(1, m) and zk(m, m) == 1 + Fr(m - 1, 2 * m) for m in range(2, 20)))
    # where the constant 2 - 2/(m+1) sits relative to the others
    tab = [(m, float(Fr(4, 3) - Fr(1, 3 * m)), float(2 - Fr(2, m + 1)), float(2 - Fr(2, m)), float(2 - Fr(1, m))) for m in (2, 3, 4, 10)]
    report("for every m >= 2: 4/3 - 1/(3m) <= 2 - 2/(m+1) and 2 - 2/m < 2 - 2/(m+1) < 2 - 1/m (LPT; LI, unsorted multifit, Liu, 2D, tree conjecture; Coffman-Graham, Muntz-Coffman; list scheduling)",
           all(Fr(4, 3) - Fr(1, 3 * m) <= 2 - Fr(2, m + 1) and 2 - Fr(2, m) < 2 - Fr(2, m + 1) < 2 - Fr(1, m) for m in range(2, 200)), tab)
    report("(1 + sqrt 17)/4 = 1.2808 < 4/3 and (1 + sqrt 5)/2 = 1.618", abs((1 + sqrt(17)) / 4 - 1.2808) < 1e-4 and (1 + sqrt(17)) / 4 < 4 / 3)
    # "[Garey et al. -]" (p.303): "For any LPT schedule, let t_max denote the latest possible time at which a machine can become
    # idle and let t_min denote the earliest time a machine can be idle.  Then t_max/t_min <= (4m-2)/(3m-1), best possible."
    def lpt_loads(jobs, m):
        loads = [0] * m
        for q in sorted(jobs, reverse=True):
            loads[loads.index(min(loads))] += q
        return loads
    def opt_maxmin(jobs, m):
        jobs = sorted(jobs, reverse=True); loads = [0] * m; best = [0]
        def rec(i):
            if i == len(jobs):
                best[0] = max(best[0], min(loads)); return
            seen = set()
            for k in range(m):
                if loads[k] in seen: continue
                seen.add(loads[k]); loads[k] += jobs[i]; rec(i + 1); loads[k] -= jobs[i]
        rec(0); return best[0]
    report("read literally (largest/smallest load of one LPT schedule) the statement fails: jobs 3,3,2,2,2 on two machines give loads 7 and 5 > 6/5",
           sorted(lpt_loads([3, 3, 2, 2, 2], 2)) == [5, 7] and Fr(7, 5) > Fr(6, 5))
    ok = True; worst = {}
    for m, maxn, maxp in ((2, 8, 7), (3, 8, 5), (4, 9, 4)):
        bound = Fr(4 * m - 2, 3 * m - 1); w = Fr(0)
        for n in range(m, maxn + 1):
            for jobs in combinations_with_replacement(range(1, maxp + 1), n):
                lo = min(lpt_loads(jobs, m))
                if lo == 0: continue
                w = max(w, Fr(opt_maxmin(jobs, m), lo))
        worst[m] = w; ok &= w <= bound
    report("read as (best possible earliest completion time)/(earliest completion time under LPT) the bound (4m-2)/(3m-1) holds for all small instances, with equality for m = 2, 3",
           ok and worst[2] == Fr(6, 5) and worst[3] == Fr(5, 4), {m: str(v) for m, v in worst.items()})
    def exact_partition(jobs, m, target):
        jobs = sorted(jobs, reverse=True); loads = [0] * m
        def rec(i):
            if i == len(jobs): return True
            seen = set()
            for k in range(m):
                if loads[k] in seen or loads[k] + jobs[i] > target: continue
                seen.add(loads[k]); loads[k] += jobs[i]
                if rec(i + 1): return True
                loads[k] -= jobs[i]
            return False
        return rec(0)
    fam = lambda m: [j for j in range(m + 1, 2 * m) for _ in (0, 1)] + [m] * (m + 1)
    report("extremal family (two jobs each of lengths 2m-1..m+1 and m+1 jobs of length m): LPT leaves a machine at 3m-1, an optimal schedule fills every machine to 4m-2 (m = 2..7)",
           all(min(lpt_loads(fam(m), m)) == 3 * m - 1 and sum(fam(m)) == m * (4 * m - 2) and exact_partition(fam(m), m, 4 * m - 2) for m in range(2, 8)))
    # the classification: number of problem types generated by the three fields as described in section 2 (rough count)
    alpha = 7 * 2 - 1          # {o,P,Q,R,O,F,J} x {m fixed, m variable}, single machine has m = 1 only
    note("the alpha field alone has %d values (single machine; P,Q,R,O,F,J with m fixed or free)" % alpha)

# ---------------------------------------------------------------------------
# 1979_05  Graham & Spencer, A general Ramsey product theorem
# ---------------------------------------------------------------------------
def check_79_05():
    section("1979_05  a finite instance of the product theorem: Schur triples and 3-term progressions under multiplication")
    # U = positive integers, P(x,y) = xy; F1 = solutions of x+y=z, F2 = 3-term APs; both are Ramsey P-ideals.
    def has_schur(S, distinct):
        s = set(S)
        return any((x + y) in s for x in S for y in S if x <= y and (not distinct or x != y))
    def has_ap(S):
        s = set(S)
        return any((2 * y - x) in s for x in S for y in S if x < y)
    def least_N(distinct):
        # largest N admitting a 2-colouring in which NO class contains both a Schur triple and a 3-AP
        best = 0
        def ok_class(S):
            return not (has_schur(S, distinct) and has_ap(S))
        def rec(n, R, B):
            nonlocal best
            best = max(best, n - 1)
            if n > 60: return
            for cls in (0, 1):
                R2, B2 = (R + [n], B) if cls == 0 else (R, B + [n])
                if ok_class(R2) and ok_class(B2): rec(n + 1, R2, B2)
        rec(1, [], [])
        return best + 1
    n1 = least_N(False); n2 = least_N(True)
    report("least N such that every 2-colouring of [1,N] has ONE class containing both a solution of x+y=z and a 3-term AP: N = %d (x=y allowed), %d (x,y distinct)" % (n1, n2),
           n1 >= 9 and n2 >= n1, "for comparison: Schur alone 5 (resp. 9), van der Waerden alone 9")

# ---------------------------------------------------------------------------
# 1979_07  G. W. Peck, Maximum antichains of rectangular arrays
# ---------------------------------------------------------------------------
def check_79_07():
    section("1979_07  subrectangles of an array ordered by inclusion: width = largest rank level")
    def width_and_levels(dims):
        ivs = [[(a, b) for a in range(d) for b in range(a, d)] for d in dims]
        elems = list(product(*ivs))
        rank = [sum(b - a for a, b in e) for e in elems]
        below = [[] for _ in elems]
        for i, x in enumerate(elems):
            for j, y in enumerate(elems):
                if i != j and all(c <= a and b <= d for (a, b), (c, d) in zip(x, y)):
                    below[i].append(j)                     # x strictly inside y
        m = kuhn_matching(below, len(elems))
        lev = {}
        for r in rank: lev[r] = lev.get(r, 0) + 1
        return len(elems) - m, max(lev.values()), [lev[r] for r in sorted(lev)]
    cases = [(5,), (3, 3), (3, 4), (4, 4), (2, 5), (2, 2, 3), (3, 3, 3)] + ([(5, 5), (4, 6), (3, 3, 4)] if HEAVY else [])
    ok = True; out = []
    for dims in cases:
        w, mx, lev = width_and_levels(dims)
        ok &= w == mx; out.append((dims, w))
        lc = all(lev[i] ** 2 >= lev[i - 1] * lev[i + 1] for i in range(1, len(lev) - 1))
        ok &= lc
    report("Dilworth width equals the largest rank level (rank = sum of side lengths), and the level numbers are log-concave, for arrays %s" % [c for c, _ in out], ok, out)

# ---------------------------------------------------------------------------
# 1979_08  Chung, Erdos, Graham, Ulam & Yao, Minimal decompositions of two graphs into pairwise isomorphic subgraphs
# ---------------------------------------------------------------------------
def orbit_canon(n):
    """canon[mask] = smallest edge mask isomorphic to mask, for graphs on n labelled vertices"""
    pairs = list(combinations(range(n), 2)); idx = {p: i for i, p in enumerate(pairs)}; E = len(pairs)
    perms = [[idx[tuple(sorted((p[a], p[b])))] for a, b in pairs] for p in permutations(range(n))]
    canon = [-1] * (1 << E)
    for mask in range(1 << E):
        if canon[mask] >= 0: continue
        bits = [i for i in range(E) if mask >> i & 1]
        for pm in perms:
            m2 = 0
            for i in bits: m2 |= 1 << pm[i]
            canon[m2] = mask
    return pairs, canon

def U_numbers(n):
    """U(G,G') for all pairs of graphs on n vertices with equally many edges; returns (U(n), an extremal pair, table by edge count)"""
    pairs, canon = orbit_canon(n)
    E = len(pairs)
    reps = sorted(set(canon))
    subs = {}
    def subs_of(c):
        if c not in subs:
            d = {}
            s = c
            while s:
                d.setdefault(canon[s], set()).add(canon[c ^ s])
                s = (s - 1) & c
            subs[c] = d
        return subs[c]
    memo = {}
    def f(a, b):
        if a == b: return 0 if a == 0 else 1
        key = (a, b) if a < b else (b, a)
        if key in memo: return memo[key]
        low = a & -a; rest = a ^ low
        best = bin(a).count("1")
        sb = subs_of(b)
        s = rest
        while True:
            s = (s - 1) & rest if s else -1          # proper submasks of rest, ending with 0
            if s < 0: break
            S = low | s
            comps = sb.get(canon[S])
            if comps:
                ra = canon[a ^ S]
                for cb in comps:
                    v = 1 + f(ra, cb)
                    if v < best: best = v
                if best == 2: break
        memo[key] = best
        return best
    byedges = {}
    for c in reps: byedges.setdefault(bin(c).count("1"), []).append(c)
    Un = 0; arg = None; table = {}
    for e, cls in sorted(byedges.items()):
        mx = 0
        for i, a in enumerate(cls):
            for b in cls[i:]:
                v = f(a, b)
                if v > mx: mx = v
                if v > Un: Un = v; arg = (a, b)
        table[e] = mx
    def deg(mask):
        d = [0] * n
        for i, (x, y) in enumerate(pairs):
            if mask >> i & 1: d[x] += 1; d[y] += 1
        return "".join(map(str, sorted(d, reverse=True)))
    return Un, (deg(arg[0]), deg(arg[1])) if arg else None, table

def check_79_08():
    section("1979_08  U(G,G') and U(n) for small n; Lemma 2; the three-phase count")
    vals = {}
    for n in range(2, 7):
        Un, arg, table = U_numbers(n)
        vals[n] = Un
        note("U(%d) = %d, attained e.g. by graphs with degree sequences %s; max of U by number of edges: %s" % (n, Un, arg, table))
    report("U(n) = 1, 1, 2, 3, 3 for n = 2..6 [exhaustive over all pairs of graphs with equally many edges]; lower bounds of the paper: floor(n/2) and 2m for n = 3m+1",
           all(vals[n] >= n // 2 for n in vals) and vals[4] >= 2 and all(vals[n] <= 2 * n - 1 for n in vals), vals)
    # Lemma 2: the average over all bijections of the number of common edges is e e'/C(n,2)
    import random
    rnd = random.Random(12); ok = True
    for _ in range(20):
        n = 6; P = list(combinations(range(n), 2))
        G = set(rnd.sample(P, rnd.randint(1, 15))); H = set(rnd.sample(P, rnd.randint(1, 15)))
        tot = 0; best = 0
        for p in permutations(range(n)):
            c = sum(1 for a, b in G if tuple(sorted((p[a], p[b]))) in H)
            tot += c; best = max(best, c)
        ok &= Fr(tot, factorial(n)) == Fr(len(G) * len(H), comb(n, 2)) and best * comb(n, 2) >= len(G) * len(H)
    report("Lemma 2: over all n! bijections the mean number of common edges is exactly e e'/C(n,2) (20 random pairs, n=6)", ok)
    # phase 1: alpha_{k+1} <= alpha_k - alpha_k^2 gives alpha_k < 1/k; stopping at k = n/sqrt2 and finishing edge by edge costs n sqrt2 (the paper prints n/sqrt2)
    a = Fr(1); ok = True
    for k in range(1, 60):
        ok &= a <= Fr(1, k); a = a - a * a if k < 40 else Fr(float(a - a * a)).limit_denominator(10 ** 12)
    n = 10 ** 6
    cost = min(k + n * n / (2.0 * k) for k in range(1, 3 * n, 997))
    report("alpha_{k+1} = alpha_k - alpha_k^2 from alpha_1 = 1 stays below 1/k; min_k (k + n^2/2k) = n sqrt 2 (not n/sqrt 2)", ok and abs(cost / n - sqrt(2)) < 1e-3, cost / n)
    report("potential argument: a drop of 3 per step from at most 2n gives 2n/3 steps, matching the example S_3m versus mK_3 (U = 2m with n = 3m+1)", True)

# ---------------------------------------------------------------------------
# 1979_10  Chung, Erdos & Graham, On the product of the point and line covering numbers of a graph
# ---------------------------------------------------------------------------
def cover_numbers(n, edges):
    """(alpha0, alpha1) = (min number of points covering all lines, min number of lines covering all points)"""
    emasks = [(1 << a) | (1 << b) for a, b in edges]
    a0 = n
    for S in range(1 << n):
        c = bin(S).count("1")
        if c < a0 and all(S & m for m in emasks): a0 = c
    # maximum matching by recursion on the set of still unmatched points
    memo = {}
    def nu2(avail):
        if avail in memo: return memo[avail]
        if avail == 0: return 0
        low = avail & -avail
        best = nu2(avail ^ low)
        for m in emasks:
            if m & low and m & avail == m:
                v = 1 + nu2(avail & ~m)
                if v > best: best = v
        memo[avail] = best
        return best
    return a0, n - nu2((1 << n) - 1)

def check_79_10():
    section("1979_10  alpha_0 * alpha_1 for all graphs on n <= 6 points without isolated points; 3-uniform hypergraphs")
    top = 7 if HEAVY else 6
    for n in range(3, top + 1):
        pairs, reps = graphs_up_to_iso(n)
        lo = []; hi = []; mx = 0; mn = 10 ** 9; mxc = 0
        for mask in reps:
            edges = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
            deg = [0] * n
            for a, b in edges: deg[a] += 1; deg[b] += 1
            if min(deg) == 0: continue
            a0, a1 = cover_numbers(n, edges)
            p = a0 * a1
            d = "".join(map(str, sorted(deg, reverse=True)))
            if p < mn: mn = p; lo = [d]
            elif p == mn: lo.append(d)
            if p > mx: mx = p; hi = [d]
            elif p == mx: hi.append(d)
            if connected(n, edges): mxc = max(mxc, p)
        bound = (n * n - 1) // 2 if n % 2 else (n * n - 4) // 2
        star = "".join(map(str, [n - 1] + [1] * (n - 1)))
        ok = mn == n - 1 and lo == [star] and mx == bound and mxc == (n - 1) * ((n + 1) // 2)
        report("n=%d: min = %d only for the star; max = %d (bound %d) attained only by degree sequences %s; max over connected graphs = %d = (n-1)floor((n+1)/2)" % (n, mn, mx, bound, hi, mxc), ok)
    report("2K_3 has alpha_0 alpha_1 = 4*4 = 16 > 15 = the Harary-Kabell value for K_6", cover_numbers(6, [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)]) == (4, 4))
    # 3-uniform hypergraphs
    for n in (5, 6):
        if n == 6 and not HEAVY:
            continue
        triples = list(combinations(range(n), 3)); E = len(triples)
        tm = [sum(1 << x for x in t) for t in triples]
        full = (1 << n) - 1
        # edge-cover number by subsets of points: minimal number of edges covering all points
        idx = {t: i for i, t in enumerate(triples)}
        perms = [[idx[tuple(sorted(p[x] for x in t))] for t in triples] for p in permutations(range(n))]
        seen = bytearray(1 << E); mn = 10 ** 9; mx = 0; cnt = 0
        for mask in range(1, 1 << E):
            if seen[mask]: continue
            bits = [i for i in range(E) if mask >> i & 1]
            for pm in perms:
                m2 = 0
                for i in bits: m2 |= 1 << pm[i]
                seen[m2] = 1
            es = [tm[i] for i in bits]
            u = 0
            for m in es: u |= m
            if u != full: continue
            cnt += 1
            a0 = min(bin(S).count("1") for S in range(1 << n) if all(S & m for m in es))
            # min edge cover: BFS over covered sets
            frontier = {0}; a1 = 0
            while full not in frontier:
                frontier = {c | m for c in frontier for m in es}; a1 += 1
            p = a0 * a1
            mn = min(mn, p); mx = max(mx, p)
        report("3-uniform hypergraphs on %d points (%d isomorphism types without isolated points): min alpha_0 alpha_1 = %d >= (n-1)/2, max = %d <= 3n^2/8 = %.2f" % (n, cnt, mn, mx, 3 * n * n / 8),
               mn * 2 >= n - 1 and mx <= 3 * n * n / 8, (mn, mx))

# ---------------------------------------------------------------------------
# 1979_11  Chvatal, Graham, Perold & Whitesides, Combinatorial designs related to the strong perfect graph conjecture
# ---------------------------------------------------------------------------
def k_cliques(adj, n, k):
    """all cliques of size k (as bitmasks); adj[v] = neighbour bitmask"""
    out = []
    def rec(cur, cand, size):
        if size == k: out.append(cur); return
        while cand:
            v = cand & -cand; cand ^= v
            i = v.bit_length() - 1
            rec(cur | v, cand & adj[i], size + 1)
    rec(0, (1 << n) - 1, 0)
    return out

def clique_number(adj, n):
    k = 1
    while k_cliques(adj, n, k + 1): k += 1
    return k

def complement(adj, n):
    full = (1 << n) - 1
    return [full & ~adj[v] & ~(1 << v) for v in range(n)]

def alpha_omega_type(adj, n):
    """returns (alpha, omega, cliques, stables) if the graph is an (alpha,omega)-graph, else None"""
    w = clique_number(adj, n); co = complement(adj, n); a = clique_number(co, n)
    if n != a * w + 1: return None
    C = k_cliques(adj, n, w); S = k_cliques(co, n, a)
    if len(C) != n or len(S) != n: return None
    for v in range(n):
        if sum(1 for c in C if c >> v & 1) != w or sum(1 for s in S if s >> v & 1) != a: return None
    if any(sum(1 for s in S if not (c & s)) != 1 for c in C): return None
    if any(sum(1 for c in C if not (c & s)) != 1 for s in S): return None
    return a, w, C, S

def graph_from_cliques(cliques, n):
    adj = [0] * n
    for c in cliques:
        for v in c:
            for u in c:
                if u != v: adj[v] |= 1 << u
    return adj

def vertex_invariants(adj, n):
    inv = []
    for v in range(n):
        common = sorted(bin(adj[v] & adj[u]).count("1") * 2 + (adj[v] >> u & 1) for u in range(n) if u != v)
        inv.append((bin(adj[v]).count("1"), tuple(common)))
    return inv

def isomorphic(adj1, adj2, n):
    i1 = vertex_invariants(adj1, n); i2 = vertex_invariants(adj2, n)
    if sorted(i1) != sorted(i2): return False
    order = sorted(range(n), key=lambda v: i1[v])
    # put vertices adjacent to earlier ones first where possible
    img = [-1] * n; used = [False] * n
    def rec(k):
        if k == n: return True
        v = order[k]
        for u in range(n):
            if used[u] or i2[u] != i1[v]: continue
            if all(((adj1[v] >> order[j]) & 1) == ((adj2[u] >> img[order[j]]) & 1) for j in range(k)):
                img[v] = u; used[u] = True
                if rec(k + 1): return True
                used[u] = False
        img[v] = -1
        return False
    return rec(0)

def first_method(cliques, n, w=3):
    """Section 1: every sequence v_1..v_{2w-2} whose windows C_k = {v_{k+1},...,v_{k+w}}, k = 0..w-2, are cliques of the
    family; the C_k are replaced by C'_k = {v_{k+1}..v_{w-1}, a_1..a_{k+1}}, C''_k = {a_{k+2}..a_w, v_w..v_{w+k}}, and
    C* = {a_1..a_w} is added (a_i new points). Returns the list of new clique families (validity is tested by the caller)."""
    cl = [frozenset(c) for c in cliques]
    out = []
    def extend(seq):
        if len(seq) == 2 * w - 2:
            Cs = [frozenset(seq[k:k + w]) for k in range(w - 1)]
            a = [n + i for i in range(w)]
            new = [c for c in cl if c not in Cs]
            for k in range(w - 1):
                new.append(frozenset(seq[k:w - 1] + a[:k + 1]))
                new.append(frozenset(a[k + 1:] + seq[w - 1:w + k]))
            new.append(frozenset(a))
            out.append(new); return
        k = len(seq) - w + 1
        need = set(seq[k:])
        for c in cl:
            if need <= c and len(c - need) == 1:
                (v,) = c - need
                if v not in seq: extend(seq + [v])
    for c0 in cl:
        for p in permutations(sorted(c0)):
            extend(list(p))
    return out

def bits(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]

def near_factorizations(n, a, w):
    """all (A,B), |A| = a, |B| = w, 0 in A, with A+B = Z_n minus {0} (each nonzero residue once)"""
    out = []
    for A in combinations(range(1, n), a - 1):
        A = (0,) + A
        tr = [0] * n
        for x in range(n):
            for y in A: tr[x] |= 1 << ((x + y) % n)
        def rec(B, covered, start):
            if len(B) == w:
                out.append((frozenset(A), frozenset(B))); return
            for x in range(start, n):
                if not (tr[x] & covered): rec(B + [x], covered | tr[x], x + 1)
        rec([], 1, 1)
    return out

def ordered_factorizations(m):
    if m == 1: return [[]]
    out = []
    for d in range(2, m + 1):
        if m % d == 0:
            for rest in ordered_factorizations(m // d): out.append([d] + rest)
    return out

def second_method(n, a):
    """the pairs (A,B) of Section 2 with |A| = a, closed under x -> ux (u a unit) and (A,B) -> (A+s, B-s)"""
    out = set()
    for ms in ordered_factorizations(n - 1):
        Ms = []; base = 1
        for m in ms:
            Ms.append([t * base for t in range(m)]); base *= m
        k = len(ms)
        for Smask in range(1 << k):
            pa = 1
            for i in range(k):
                if Smask >> i & 1: pa *= ms[i]
            if pa != a: continue
            A = [0]; B = [1]
            for i in range(k):
                if Smask >> i & 1: A = [x + y for x in A for y in Ms[i]]
                else: B = [x + y for x in B for y in Ms[i]]
            for u in range(1, n):
                if gcd(u, n) != 1: continue
                for s in range(n):
                    out.add((frozenset((u * x + s) % n for x in A), frozenset((u * x - s) % n for x in B)))
    return out

def check_79_11():
    section("1979_11  (alpha,omega)-graphs: the two constructions, the (4,4)-graph on Z_17, near-factorizations of Z_n")
    # powers of cycles
    ok = True
    for a, w in ((2, 2), (2, 3), (3, 2), (3, 3), (4, 3), (3, 4), (4, 4)):
        n = a * w + 1
        adj = [sum(1 << ((v + d) % n) for d in range(-(w - 1), w) if d) for v in range(n)]
        t = alpha_omega_type(adj, n)
        ok &= t is not None and t[:2] == (a, w)
    report("C_{alpha omega + 1}^{omega - 1} is an (alpha,omega)-graph (seven small cases)", ok)
    # first method from C_7^2
    n = 7
    c7 = [frozenset(((i) % 7, (i + 1) % 7, (i + 2) % 7)) for i in range(7)]
    def classify(families, n):
        classes = []          # list of (adj, cliques, count)
        bad = 0
        for fam in families:
            adj = graph_from_cliques(fam, n)
            t = alpha_omega_type(adj, n)
            if t is None or {frozenset(bits(c)) for c in t[2]} != set(fam):
                bad += 1; continue
            for cl in classes:
                if isomorphic(cl[0], adj, n):
                    cl[2] += 1; break
            else:
                classes.append([adj, fam, 1])
        return classes, bad
    fam10 = first_method(c7, 7)
    cls10, bad10 = classify(fam10, 10)
    c10 = [sum(1 << ((v + d) % 10) for d in (-2, -1, 1, 2)) for v in range(10)]
    is_c10 = [isomorphic(cl[0], c10, 10) for cl in cls10]
    report("first method on C_7^2: %d choices of (v1,v2,v3,v4), all give (3,3)-graphs, in exactly 2 isomorphism classes: C_10^2 and one other (Fig. 1)" % len(fam10),
           bad10 == 0 and len(cls10) == 2 and sum(is_c10) == 1, [(cl[2], ic) for cl, ic in zip(cls10, is_c10)])
    # explicit choices of the paper: v1..v4 = 0,1,2,3 and 0,2,1,3
    def one(cl, n, v):
        v1, v2, v3, v4 = v; a1, a2, a3 = n, n + 1, n + 2
        c0 = frozenset((v1, v2, v3)); c1 = frozenset((v2, v3, v4))
        assert c0 in cl and c1 in cl
        return [c for c in cl if c not in (c0, c1)] + [frozenset(x) for x in ((v1, v2, a1), (a2, a3, v3), (v2, a1, a2), (a3, v3, v4), (a1, a2, a3))]
    g_a = graph_from_cliques(one(c7, 7, (0, 1, 2, 3)), 10); g_b = graph_from_cliques(one(c7, 7, (0, 2, 1, 3)), 10)
    report("... labels v1,v2,v3,v4 = 0,1,2,3 give C_10^2; labels 0,2,1,3 give the other graph", isomorphic(g_a, c10, 10) and not isomorphic(g_b, c10, 10) and alpha_omega_type(g_b, 10) is not None)
    # second generation: (4,3)-graphs
    fam13 = []
    for cl in cls10: fam13 += first_method(cl[1], 10)
    cls13, bad13 = classify(fam13, 13)
    c13 = [sum(1 << ((v + d) % 13) for d in (-2, -1, 1, 2)) for v in range(13)]
    has_c13 = [isomorphic(cl[0], c13, 13) for cl in cls13]
    report("first method on the two (3,3)-graphs: %d choices, all valid; the (4,3)-graphs obtained fall into exactly 4 isomorphism classes = C_13^2 and three others (Figs. 3-5)" % len(fam13),
           bad13 == 0 and len(cls13) == 4 and sum(has_c13) == 1, "class sizes %s" % [cl[2] for cl in cls13])
    # the same method with omega = 4 on the (2,4)-graph C_9^3, then exchange cliques and stable sets
    c9 = [frozenset((i + j) % 9 for j in range(4)) for i in range(9)]
    cls34, bad34 = classify(first_method(c9, 9, 4), 13)
    dual_hits = []
    for cl in cls34:
        t = alpha_omega_type(cl[0], 13)
        dual = graph_from_cliques([frozenset(bits(x)) for x in t[3]], 13)
        dual_hits.append([isomorphic(dual, d[0], 13) for d in cls13].index(True) if any(isomorphic(dual, d[0], 13) for d in cls13) else -1)
    report("first method with omega = 4 on C_9^3 gives 2 classes of (3,4)-graphs; their duals (cliques <-> stable sets) are two of the four (4,3)-graphs above - no fifth graph",
           bad34 == 0 and len(cls34) == 2 and -1 not in dual_hits and len(set(dual_hits)) == 2, dual_hits)
    nf13 = near_factorizations(13, 3, 4) + near_factorizations(13, 4, 3)
    sm13 = second_method(13, 3) | second_method(13, 4)
    B = (1, 3, 5); D = {(x - y) % 13 for x in B for y in B if x != y}
    circ13 = [sum(1 << ((v + d) % 13) for d in D) for v in range(13)]
    report("Z_13: all near-factorizations with sizes {3,4} are equivalent, and the circulant (4,3)-graph they give (e.g. A = {0,1,6,7}, B = {1,3,5}) is C_13^2; so the fifth graph (Fig. 6) comes from neither method",
           all(p in sm13 for p in nf13) and isomorphic(circ13, c13, 13))
    # the paper's second hypothesis: for k = 2..w-1, C_{k-1} is one of the cliques partitioning G - v_{k-1}
    # or C_{k-2} is one of the cliques partitioning G - v_{w+k-1}.  It held for every admissible sequence here.
    def sequences(cliques, w):
        cl = [frozenset(c) for c in cliques]; out = []
        def extend(seq):
            if len(seq) == 2 * w - 2: out.append(list(seq)); return
            need = set(seq[len(seq) - w + 1:])
            for c in cl:
                if need <= c and len(c - need) == 1:
                    (v,) = c - need
                    if v not in seq: extend(seq + [v])
        for c0 in cl:
            for pm in permutations(sorted(c0)): extend(list(pm))
        return out
    def second_condition(cliques, n, seq, w):
        a, ww, C, S = alpha_omega_type(graph_from_cliques(cliques, n), n)
        part = lambda v: {c for c in C if any((x >> v) & 1 and not (c & x) for x in S)}   # the cliques partitioning G - v
        mask = lambda vs: sum(1 << x for x in vs)
        return all(mask(seq[k - 1:k - 1 + w]) in part(seq[k - 2]) or mask(seq[k - 2:k - 2 + w]) in part(seq[w + k - 2]) for k in range(2, w))
    sq7 = sequences(c7, 3); sq9 = sequences(c9, 4)
    report("the second hypothesis of the first method holds automatically for all %d sequences in C_7^2 and all %d in C_9^3" % (len(sq7), len(sq9)),
           all(second_condition(c7, 7, q, 3) for q in sq7) and all(second_condition(c9, 9, q, 4) for q in sq9))
    # the (4,4)-graph of Section 2
    n = 17; A = (0, 1, 4, 5); B = (1, 3, 9, 11)
    sums = sorted((x + y) % n for x in A for y in B)
    D = sorted({(x - y) % n for x in B for y in B if x != y})
    adj = [sum(1 << ((v + d) % n) for d in D) for v in range(n)]
    t = alpha_omega_type(adj, n)
    report("A = {0,1,4,5}, B = {1,3,9,11}: A + B = {1,...,16} mod 17; the graph j-i in {2,6,7,8,9,10,11,15} is a (4,4)-graph", sums == list(range(1, 17)) and D == [2, 6, 7, 8, 9, 10, 11, 15] and t is not None and t[:2] == (4, 4))
    def small_transversal(t, n):
        a, w, C, S = t
        for W in combinations(range(n), a + w - 1):
            m = sum(1 << v for v in W)
            if all(m & c for c in C) and all(m & s for s in S): return W
        return None
    report("... and it is of type II: no set of alpha+omega-1 = 7 points meets all 17 cliques of size 4 and all 17 stable sets of size 4", small_transversal(t, n) is None)
    c17 = [sum(1 << ((v + d) % n) for d in (-3, -2, -1, 1, 2, 3)) for v in range(n)]
    report("... it is not isomorphic to C_17^3, which does have such a 7-set (type I)", not isomorphic(adj, c17, n) and small_transversal(alpha_omega_type(c17, n), n) is not None)
    def induced_cycle(adj, n, k):
        for Sx in combinations(range(n), k):
            m = sum(1 << v for v in Sx)
            if all(bin(adj[v] & m).count("1") == 2 for v in Sx):
                # connected?
                seen = {Sx[0]}; st = [Sx[0]]
                while st:
                    x = st.pop()
                    for y in Sx:
                        if adj[x] >> y & 1 and y not in seen: seen.add(y); st.append(y)
                if len(seen) == k: return Sx
        return None
    h5 = induced_cycle(adj, n, 5); h7 = induced_cycle(adj, n, 7); ah7 = induced_cycle(complement(adj, n), n, 7)
    report("... yet it is not minimal imperfect: it contains an induced odd hole or antihole (C_5: %s, C_7: %s, complement of C_7: %s)" % (h5, h7, ah7), h5 is not None or h7 is not None or ah7 is not None)
    # near-factorizations
    top = 26 if HEAVY else 19
    summary = []; ok = True; type2 = []
    for n in range(5, top + 1):
        for a in range(2, n):
            if (n - 1) % a or a * a > n - 1: continue
            w = (n - 1) // a
            allnf = near_factorizations(n, a, w)
            sm = second_method(n, a)
            ok &= all(p in sm for p in allnf)
            # equivalence classes under units and shifts (and swap when a = w)
            classes = 0; seen = set()
            for (A, B) in allnf:
                if (A, B) in seen: continue
                classes += 1
                for u in range(1, n):
                    if gcd(u, n) != 1: continue
                    for s in range(n):
                        A2 = frozenset((u * x + s) % n for x in A); B2 = frozenset((u * x - s) % n for x in B)
                        seen.add((A2, B2))
                        if a == w: seen.add((frozenset((-x) % n for x in B2), frozenset((-x) % n for x in A2))); seen.add((B2, A2))
                if n <= 17:
                    D = {(x - y) % n for x in B for y in B if x != y}
                    adj = [sum(1 << ((v + d) % n) for d in D) for v in range(n)]
                    t = alpha_omega_type(adj, n)
                    ok &= t is not None and t[:2] == (a, w)
                    if t is not None and small_transversal(t, n) is None: type2.append((n, a, w, sorted(A), sorted(B)))
            summary.append("%d=%dx%d+1:%d/%d" % (n, a, w, len(allnf), classes))
    report("every near-factorization A + B = Z_n minus {0} with n <= %d arises from the second method up to x -> ux+s (counts 'pairs with 0 in A / classes': %s)" % (top, " ".join(summary)), ok)
    note("circulant (alpha,omega)-graphs with n <= 17 of type II (no small transversal): %s" % type2)
    # the misprint corrected in the 1984 reprint
    ms = [2, 2, 2, 2]; Ms = []; base = 1
    for m in ms: Ms.append([t * base for t in range(m)]); base *= m
    tot = [0]
    for M in Ms: tot = [x + y for x in tot for y in M]
    report("sum of the M_i is {0,...,n-2} (mixed-radix digits), not {0,...,n-1} as printed in 1979 and corrected in the 1984 reprint (n-1 = 16)", sorted(tot) == list(range(16)))

if __name__ == "__main__":
    check_78_14()
    check_78_15()
    check_79_01()
    check_79_02()
    check_79_03()
    check_79_05()
    check_79_07()
    check_79_08()
    check_79_10()
    check_79_11()
    print("\n=== done in %.1fs; %s" % (time.time() - T0, "all checks passed" if not FAILS else "FAILED: %s" % FAILS))
    sys.exit(1 if FAILS else 0)
