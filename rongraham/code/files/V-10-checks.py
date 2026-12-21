#!/usr/bin/env python3
"""V-10 independent checks (standard library only).

Claims (FINDINGS.md rows): #11 1967_02, #12 1966_01, #15 1972_05/1966_04/1969_02, #41 1976_05,
#44 1976_12, #55/#78 1978_15/1978_07 (pi table), #61 1980_10, #69 1982_04/1978_08/2003_03, #70 1982_08.

Default run < 2 min.  `--slow` adds: 1966_01 exceptional vectors for m = 18, 19 (~8 min),
tilings n = 9 (~2 min), 3-block square pairs to 10^6.
Every check is an assert; the script ends with a PASS line.
"""
import sys, itertools, random, math, functools
from fractions import Fraction as Fr

SLOW = "--slow" in sys.argv
sys.setrecursionlimit(10000)
try:
    sys.set_int_max_str_digits(0)
except AttributeError:
    pass


def hdr(s):
    print("\n== " + s, flush=True)


# ---------------------------------------------------------------- #11 1967_02
hdr("#11 1967_02 closing conjecture (p.195)")


def pair_projection(F, n, a, b):
    """Projection of P(F) (binary part of the clone) onto truth-table positions a, b:
    closure of the projections p, q restricted to {a, b} under F applied pointwise."""
    S = {(a // n, b // n), (a % n, b % n)}
    ch = True
    while ch:
        ch = False
        for x in list(S):
            for y in list(S):
                z = (F[x[0] * n + y[0]], F[x[1] * n + y[1]])
                if z not in S:
                    S.add(z); ch = True
    return S


def conj_hyp(F, n):
    for a, b in itertools.combinations(range(n * n), 2):
        S = pair_projection(F, n, a, b)
        if any((u, v) not in S for u in range(n) for v in range(n) if u != v):
            return False
    return True


def full_closure_size(F, n):
    N = n * n
    S = {tuple(i // n for i in range(N)), tuple(i % n for i in range(N))}
    ch = True
    while ch:
        ch = False
        for x in list(S):
            for y in list(S):
                z = tuple(F[x[i] * n + y[i]] for i in range(N))
                if z not in S:
                    S.add(z); ch = True
    return len(S)


def sheffer_slupecki(F, n):
    """n >= 3: F complete iff it generates all n^n unary functions and depends on both variables
    (Slupecki's criterion)."""
    S = {tuple(range(n))}
    ch = True
    while ch:
        ch = False
        for g in list(S):
            for h in list(S):
                z = tuple(F[g[i] * n + h[i]] for i in range(n))
                if z not in S:
                    S.add(z); ch = True
    dp = any(F[a * n + c] != F[b * n + c] for a in range(n) for b in range(n) for c in range(n))
    dq = any(F[c * n + a] != F[c * n + b] for a in range(n) for b in range(n) for c in range(n))
    return len(S) == n ** n and dp and dq


hyp2 = [F for F in itertools.product(range(2), repeat=4) if conj_hyp(F, 2)]
comp2 = [F for F in itertools.product(range(2), repeat=4) if full_closure_size(F, 2) == 16]
print("n=2: functions satisfying the hypothesis:", hyp2, " complete:", comp2)
assert set(comp2) == {(1, 0, 0, 0), (1, 1, 1, 0)}
assert (1, 1, 0, 0) in hyp2 and (1, 1, 0, 0) not in comp2   # not-p: hypothesis holds, not complete
H3 = {F for F in itertools.product(range(3), repeat=9) if conj_hyp(F, 3)}
S3 = {F for F in itertools.product(range(3), repeat=9) if sheffer_slupecki(F, 3)}
print("n=3: hypothesis set %d, Sheffer set %d, equal: %s" % (len(H3), len(S3), H3 == S3))
assert len(S3) == 3774 and H3 == S3

# ---------------------------------------------------------------- #12 1966_01
hdr("#12 1966_01 admissible partitions (p.222-223)")


def gr_feasible(r, c):
    """0/1 matrix with row sums r, column sums c?  (conjugate form: top-s of r <= sum min(c_k, s))"""
    if sum(r) != sum(c):
        return False
    rs = sorted(r, reverse=True); acc = 0
    for s in range(1, len(rs) + 1):
        acc += rs[s - 1]
        if acc > sum(min(x, s) for x in c):
            return False
    return True


def exists_c(r, m):
    """DFS over column sums c_k = k*n'_k (1 <= n'_k <= m//k), additive pruning on sum_k min(c_k, s)."""
    n = sum(r); rs = sorted(r, reverse=True)
    Rtop = [0] * (m + 1)
    for s in range(1, m + 1):
        Rtop[s] = Rtop[s - 1] + rs[s - 1]
    opts = [[k * a for a in range(1, m // k + 1)] for k in range(1, m + 1)]
    sufmax = [[0] * (m + 1) for _ in range(m + 2)]
    sufmin = [0] * (m + 2); sufmx = [0] * (m + 2)
    for k in range(m - 1, -1, -1):
        sufmin[k] = sufmin[k + 1] + opts[k][0]; sufmx[k] = sufmx[k + 1] + opts[k][-1]
        for s in range(1, m + 1):
            sufmax[k][s] = sufmax[k + 1][s] + min(opts[k][-1], s)
    C = [0] * (m + 1)

    def dfs(k, tot):
        if k == m:
            return tot == n and all(C[s] >= Rtop[s] for s in range(1, m + 1))
        if tot + sufmin[k] > n or tot + sufmx[k] < n:
            return False
        for s in range(1, m + 1):
            if C[s] + sufmax[k][s] < Rtop[s]:
                return False
        for v in reversed(opts[k]):
            for s in range(1, m + 1):
                C[s] += min(v, s)
            ok = dfs(k + 1, tot + v)
            for s in range(1, m + 1):
                C[s] -= min(v, s)
            if ok:
                return True
        return False
    return dfs(0, 0)


def bad_vectors(m):
    bad = []
    for nv in itertools.product(*[range(1, m // j + 1) for j in range(1, m + 1)]):
        r = [(j + 1) * a for j, a in enumerate(nv)]
        if gr_feasible(r, r):
            continue
        if not exists_c(r, m):
            bad.append((sum(r), nv))
    return bad


def realize_partitions(r, c):
    """Ryser greedy -> 0/1 matrix -> explicit pair of partitions; check the definition directly."""
    m = len(r)
    rows = sorted(range(m), key=lambda i: -r[i])
    rem = list(c); M = [[0] * m for _ in range(m)]
    for i in rows:
        cols = sorted(range(m), key=lambda j: -rem[j])[:r[i]]
        for j in cols:
            M[i][j] = 1; rem[j] -= 1
    assert all(x == 0 for x in rem)
    elems = [(i + 1, j + 1) for i in range(m) for j in range(m) if M[i][j]]
    # P: elements with f = i grouped into blocks of size i; P': elements with f' = j into blocks of size j
    P = []; Pp = []
    for i in range(1, m + 1):
        es = [e for e in elems if e[0] == i]
        assert len(es) % i == 0
        P += [es[k:k + i] for k in range(0, len(es), i)]
        es2 = [e for e in elems if e[1] == i]
        assert len(es2) % i == 0
        Pp += [es2[k:k + i] for k in range(0, len(es2), i)]
    f = {e: len(b) for b in P for e in b}; fp = {e: len(b) for b in Pp for e in b}
    pairs = [(f[e], fp[e]) for e in elems]
    assert len(set(pairs)) == len(elems)          # conjugate: (f, f') injective
    return len(elems), max(len(b) for b in P)


expect_bad = {6: 1, 12: 5, 18: 3}
for m in range(1, (20 if SLOW else 18)):
    b = bad_vectors(m)
    assert len(b) == expect_bad.get(m, 0), (m, b)
    if b:
        print("  m=%2d: %d non-admissible vectors satisfying 1<=n_j<=[m/j]: %s" % (m, len(b), b))
assert bad_vectors(6) == [(28, (1, 3, 2, 1, 1, 1))]       # the paper's n = 28 example
print("  m<=%d: exceptional vectors only at m=6 (1), 12 (5)%s" % (19 if SLOW else 17, ", 18 (3), none at 19" if SLOW else ""))
# existence for every n in [A(m), J(m)], m <= 40, by symmetric witnesses r = c, then explicit partitions
rng = random.Random(12345)
for m in range(1, 41):
    A = m * (m + 1) // 2; J = sum(j * (m // j) for j in range(1, m + 1))
    caps = [m // j for j in range(1, m + 1)]; got = {}
    for trial in range(3000):
        if len(got) == J - A + 1:
            break
        nv = [1] * m
        slots = [j for j in range(m) for _ in range(caps[j] - 1)]
        rng.shuffle(slots)
        if trial % 3 == 1:
            slots.sort(key=lambda j: (-j, rng.random()))
        for j in [None] + slots:
            if j is not None:
                nv[j] += 1
            r = [(i + 1) * a for i, a in enumerate(nv)]
            if sum(r) not in got and gr_feasible(r, r):
                got[sum(r)] = r
    assert set(got) == set(range(A, J + 1)), m
    if m in (6, 12, 20, 40):
        for n_, r in got.items():
            nn, mx = realize_partitions(r, r)
            assert nn == n_ and mx == m
print("  every n in [A(m), J(m)] has an admissible partition with largest block m, for all m <= 40;"
      " explicit partitions built and checked for m = 6, 12, 20, 40")

# ---------------------------------------------------------------- #15 critical path
hdr("#15 1972_05 Fig. 26 vs '2-2/(n+1) best possible' (1966_04 p.1581, 1969_02 p.421)")


def fig26(n, eps):
    t = {'X': eps}; pred = {'X': []}
    for i in range(n):
        t['M%d' % i] = Fr(1); pred['M%d' % i] = ['X']
    t['Z'] = n - 1 - eps; pred['Z'] = ['M%d' % i for i in range(n)]
    for i in range(n - 1):
        t['S%d' % i] = eps; pred['S%d' % i] = []
        t['L%d' % i] = n - 1 - eps; pred['L%d' % i] = []
    return t, pred


def levels(t, pred):
    succ = {k: [] for k in t}
    for k, ps in pred.items():
        for p in ps:
            succ[p].append(k)
    lv = {}

    def L(k):
        if k not in lv:
            lv[k] = t[k] + max([L(s) for s in succ[k]], default=0)
        return lv[k]
    for k in t:
        L(k)
    return lv


def list_schedule(t, pred, lst, n):
    done = {}; running = []; time = Fr(0); rem = list(lst); free = n
    while rem or running:
        ready = [k for k in rem if all(p in done and done[p] <= time for p in pred[k])]
        while free > 0 and ready:
            k = ready.pop(0); rem.remove(k); running.append((time + t[k], k)); free -= 1
        running.sort(); nt = running[0][0]
        while running and running[0][0] == nt:
            e, k = running.pop(0); done[k] = e; free += 1
        time = nt
    return max(done.values())


def cp_finishes(t, pred, n, weights):
    lv = levels(weights, pred); groups = {}
    for k in t:
        groups.setdefault(lv[k], []).append(k)
    gl = [groups[l] for l in sorted(groups, reverse=True)]

    def perms(g):
        for pt in itertools.permutations(sorted(set(k[0] for k in g))):
            yield [k for ty in pt for k in g if k[0] == ty]
    return {list_schedule(t, pred, [k for g in combo for k in g], n)
            for combo in itertools.product(*[list(perms(g)) for g in gl])}


eps = Fr(1, 100)
for n in range(2, 8):
    t, pred = fig26(n, eps)
    cp = cp_finishes(t, pred, n, t)                      # chain length = sum of times (1969_02, 1972_05)
    cpc = cp_finishes(t, pred, n, {k: Fr(1) for k in t})  # chain length = number of tasks
    opt = list_schedule(t, pred, ['X'] + ['S%d' % i for i in range(n - 1)] + ['M%d' % i for i in range(n)]
                        + ['Z'] + ['L%d' % i for i in range(n - 1)], n)
    assert opt == n == sum(t.values()) / n
    assert cp == {2 * n - 1 - 2 * eps} and max(cpc) == 2 * n - 1 - 2 * eps
    assert (2 * n - 1 - 2 * eps) / n > 2 - Fr(2, n + 1)
    print("  n=%d: CP finish %s (forced), optimum %d, ratio %.3f > 2-2/(n+1) = %.3f" %
          (n, 2 * n - 1 - 2 * eps, n, (2 * n - 1 - 2 * eps) / n, 2 - 2 / (n + 1)))

# ---------------------------------------------------------------- #41 1976_05
hdr("#41 1976_05: 3k-2 points with 3k-3 distinct gaps on the line")


def line_construction(k):
    """long progression 0..k-2; two-point progressions {i-2+f_i, i-1+f_i} (i=1..k-2);
    three-point {k-3+g, k-2+g, k-1+g}; 0<f_1<...<f_{k-2}<g<1 generic."""
    fs = [Fr(i, k) + Fr(1, (7 ** i) * k * 11) for i in range(1, k - 1)]
    g = Fr(k - 1, k) + Fr(1, (7 ** k) * k * 11)
    return [(Fr(0), k - 2)] + [(i - 2 + fs[i - 1], 1) for i in range(1, k - 1)] + [(k - 3 + g, 2)]


for k in range(2, 151):
    pr = line_construction(k)
    assert len(pr) == k and all(isinstance(nn, int) and nn >= 0 for _, nn in pr)
    pts = sorted(a + x for a, nn in pr for x in range(nn + 1))
    assert len(set(pts)) == len(pts) == 3 * k - 2
    gaps = [pts[i + 1] - pts[i] for i in range(len(pts) - 1)]
    assert len(set(gaps)) == 3 * k - 3
print("  k = 2..150: k unit-step progressions, 3k-2 points, all 3k-3 consecutive gaps distinct")

# ---------------------------------------------------------------- #44 1976_12
hdr("#44 1976_12 opening conjecture (p.337)")


def bprod(a, L):
    p = 1
    for x in range(a, a + L):
        p *= x
    return p


P = bprod(73, 3) * bprod(146, 3)
assert math.isqrt(P) == 1134420 and 1134420 ** 2 == P
avals = []
x, mm = 9, 3
for _ in range(14):        # x^2 - 8 m^2 = 9, x = 4a+1
    for (xx, yy) in ((x, mm),):
        if (xx - 1) % 4 == 0 and xx > 9:
            avals.append((xx - 1) // 4)
    x, mm = 3 * x + 8 * mm, x + 3 * mm
x, mm = 51, 18
for _ in range(14):
    if (x - 1) % 4 == 0:
        avals.append((x - 1) // 4)
    x, mm = 3 * x + 8 * mm, x + 3 * mm
avals = sorted(set(avals))[:8]
for a in avals:
    Q = bprod(a - 1, 3) * bprod(2 * a - 2, 3)
    assert math.isqrt(Q) ** 2 == Q and a + 1 < 2 * a - 2
print("  Pell family a =", avals[:5], "...: (a-1)a(a+1)(2a-2)(2a-1)2a is a square, blocks disjoint")
for nn in range(2, 10):    # Pomerance's 4-block family quoted in 1980_11 p.67
    Q = bprod(2 ** (nn - 1) - 1, 3) * bprod(2 ** nn - 1, 3) * bprod(2 ** (2 * nn - 1) - 2, 3) * bprod(2 ** (2 * nn) - 2, 3)
    assert Q == (2 ** (3 * nn) * (2 ** (2 * nn - 2) - 1) * (2 ** (2 * nn - 1) - 1) * (2 ** (2 * nn) - 1)) ** 2
print("  Pomerance's four-blocks-of-three family (1980_11 p.67) verified for n=2..9")
NB = 10 ** 6 if SLOW else 2 * 10 ** 5
spf = list(range(NB + 3))
for i in range(2, math.isqrt(NB + 2) + 1):
    if spf[i] == i:
        for j in range(i * i, NB + 3, i):
            if spf[j] == j:
                spf[j] = i


def kernel3(n):
    d = {}
    for tt in (n, n + 1, n + 2):
        while tt > 1:
            p = spf[tt]; d[p] = d.get(p, 0) ^ 1; tt //= p
    k = 1
    for p, e in d.items():
        if e:
            k *= p
    return k


grp = {}
for n in range(1, NB + 1):
    grp.setdefault(kernel3(n), []).append(n)
pairs = sorted((a, b) for g in grp.values() for i, a in enumerate(g) for b in g[i + 1:] if b >= a + 3)
assert (73, 146) in pairs and (2521, 5042) in pairs
print("  disjoint 3-block pairs with square product, both starts <= %d: %d, e.g. %s" % (NB, len(pairs), pairs[:8]))

# ---------------------------------------------------------------- #55/#78 pi table
hdr("#55/#78 1978_15 Fig. 11 = 1978_07 (Sci. Am. p.129) table")


def pi_digits(n):
    prec = n + 20; one = 10 ** prec

    def atan_inv(x):
        s = 0; tt = one // x; k = 1; sign = 1; x2 = x * x
        while tt:
            s += sign * (tt // k); tt //= x2; k += 2; sign = -sign
        return s
    return str(16 * atan_inv(5) - 4 * atan_inv(239))[1:1 + n]


# transcribed row by row from the page images (1978_15 pdf p.22 at 300 dpi; identical in 1978_07 pdf p.6)
TABLE = """
1415926535 5820974944 8979323846 5923078164 2643383279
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
9550031194 8823537875 6252505467 9375195778 4157424218
""".split()
assert len(TABLE) == 100
d = pi_digits(1000)
blocks = [d[10 * i:10 * i + 10] for i in range(100)]


def layout_pos(i):
    """observed layout: block i (1-based) of pi; group g = (i-1)//10 gives rows g and g+10;
    within the group blocks 1..5 -> row g cols 0,2,4 then row g+10 cols 1,3; blocks 6..10 -> row g cols 1,3,
    row g+10 cols 0,2,4."""
    g, w = divmod(i - 1, 10)
    slots = [(g, 0), (g, 2), (g, 4), (g + 10, 1), (g + 10, 3), (g, 1), (g, 3), (g + 10, 0), (g + 10, 2), (g + 10, 4)]
    return slots[w]


altered = []
for i in range(1, 101):
    r, c = layout_pos(i)
    printed = TABLE[5 * r + c]
    if printed != blocks[i - 1]:
        altered.append((i, (r + 1, c + 1), blocks[i - 1], printed))
assert [a[0] for a in altered] == [96, 97, 98, 99, 100]
W = [int(x) for x in TABLE]
assert sum(W) == 5 * 10 ** 11
true = [int(b) for b in blocks]
print("  blocks 1..95 (decimals 1-950) printed exactly, in a fixed interleaved layout; replaced blocks:")
for a in altered:
    print("    pi block %d at (row %d, col %d): pi digits %s, printed %s" % (a[0], a[1][0], a[1][1], a[2], a[3]))
d60 = pi_digits(60000)
assert all(d60.find(a[3]) < 0 for a in altered)


def ffd(ws, C):
    bins = []
    for w in sorted(ws, reverse=True):
        for i, b in enumerate(bins):
            if b + w <= C:
                bins[i] += w; break
        else:
            bins.append(w)
    return len(bins)


print("  printed total %d; true-pi total %d; replacements sum %d vs true blocks 96-100 sum %d" %
      (sum(W), sum(true), sum(int(a[3]) for a in altered), sum(true[95:])))
assert ffd(true, 5 * 10 ** 10) == 10 and ffd(W, 5 * 10 ** 10) == 11 and ffd(W, 15 * 10 ** 10) == 4
print("  FFD, capacity 5e10: true pi digits -> 10 bins (question trivially YES); printed table -> 11 bins;"
      " capacity 1.5e11 (book caption) -> 4 bins")
q = sum(w * w for w in W)
logE = 100 - 4.5 * math.log10(2 * math.pi) - 4.5 * math.log10(q) + 5 - math.log10(math.factorial(10))
print("  Gaussian heuristic for the expected number of perfect 10-way partitions: 10^%.2f" % logE)

# ---------------------------------------------------------------- #61 1980_10
hdr("#61 1980_10 two-residue sets {b, b+1} mod n")


def ordr(n, b, cap=None):
    cov = bytearray(n); cnt = 0; k = 0
    while cnt < n:
        k += 1
        if cap and k > cap:
            return None
        s = (k * b) % n
        for j in range(k + 1):
            y = (s + j) % n
            if not cov[y]:
                cov[y] = 1; cnt += 1
    return k


R = 24; best = {}
for n in range(2, R * (R + 3) // 2 + 2):      # sum_{k<=r}(k+1) >= n is necessary
    for b in range(n):
        r = ordr(n, b, cap=R)
        if r is not None and n - 1 > best.get(r, 0):
            best[r] = n - 1
for r in range(2, R + 1):
    assert best[r] == r * (r + 4) // 3, (r, best[r])
print("  exhaustive over {b,b+1} mod n: max ord* = floor(r(r+4)/3) for r = 2..%d" % R)
for r in range(2, 450):
    n = r * (r + 4) // 3 + 1
    b = 2 if r in (2, 4) else {0: r + 2, 1: r, 2: r + 1}[r % 3]
    assert ordr(n, b) == r
print("  explicit families (n = floor(r(r+4)/3)+1, b = r+2 / r / r+1 by r mod 3) have ord = r for r = 2..449;"
      " ord* = n-1 always")

# ---------------------------------------------------------------- #69 tilings / Baxter
hdr("#69 1982_04 simple tilings vs Baxter permutations (corner-removal map)")


def tilings(Wd, Ht, n):
    grid = [[None] * Wd for _ in range(Ht)]; rects = []

    def first_empty():
        for y in range(Ht):
            for x in range(Wd):
                if grid[y][x] is None:
                    return x, y
        return None

    def rec():
        fe = first_empty()
        if fe is None:
            if len(rects) == n:
                yield list(rects)
            return
        if len(rects) >= n:
            return
        x0, y0 = fe; maxw = 0
        while x0 + maxw < Wd and grid[y0][x0 + maxw] is None:
            maxw += 1
        for w in range(1, maxw + 1):
            for h in range(1, Ht - y0 + 1):
                if any(grid[y0 + h - 1][x] is not None for x in range(x0, x0 + w)):
                    break
                if w == Wd and h == Ht:
                    continue
                for yy in range(y0, y0 + h):
                    for xx in range(x0, x0 + w):
                        grid[yy][xx] = len(rects)
                rects.append((x0, y0, x0 + w, y0 + h))
                yield from rec()
                rects.pop()
                for yy in range(y0, y0 + h):
                    for xx in range(x0, x0 + w):
                        grid[yy][xx] = None
    if n == 1:
        yield [(0, 0, Wd, Ht)]; return
    yield from rec()


def has_cross(rects):
    c = {}
    for (a, b, cc, dd) in rects:
        for p in ((a, b), (a, dd), (cc, b), (cc, dd)):
            c[p] = c.get(p, 0) + 1
    return any(v == 4 for v in c.values())


def remove_topleft(rects, Wd, Ht):
    rects = dict(rects)
    T = [k for k, r in rects.items() if r[0] == 0 and r[3] == Ht][0]
    a, b, c, dd = rects[T]
    vert = (c == Wd) or any(r[0] == c and r[1] < b < r[3] for r in rects.values())
    del rects[T]
    if b == 0 and c == Wd:
        return T, rects
    if vert and b > 0:
        for k, r in list(rects.items()):
            if r[3] == b and r[2] <= c:
                rects[k] = (r[0], r[1], r[2], Ht)
    else:
        for k, r in list(rects.items()):
            if r[0] == c and r[1] >= b:
                rects[k] = (0, r[1], r[2], r[3])
    return T, rects


def removal_order(rects, Wd, Ht, flip):
    Rr = {i: ((r[0], Ht - r[3], r[2], Ht - r[1]) if flip else r) for i, r in enumerate(rects)}
    out = []
    while Rr:
        tt, Rr = remove_topleft(Rr, Wd, Ht); out.append(tt)
    return out


def perm_of(rects, Wd, Ht):
    o1 = removal_order(rects, Wd, Ht, False); o2 = removal_order(rects, Wd, Ht, True)
    pos = {tt: k for k, tt in enumerate(o2)}
    return tuple(pos[tt] + 1 for tt in o1)


def is_baxter(p):
    n = len(p)
    for i in range(n - 1):
        a, b = p[i], p[i + 1]
        lo, hi = min(a, b), max(a, b)
        for k in range(i + 2, n):
            if lo < p[k] < hi:
                if a > b and any(b < p[j] < p[k] for j in range(i)):      # 2-41-3
                    return False
                if a < b and any(p[k] < p[j] < b for j in range(i)):      # 3-14-2
                    return False
    return True


def simple_perm(p):
    n = len(p)
    for i in range(n):
        lo = hi = p[i]
        for j in range(i + 1, n):
            lo = min(lo, p[j]); hi = max(hi, p[j])
            if hi - lo == j - i and 1 <= j - i <= n - 2:
                return False
    return True


def simple_tiling(rects, Wd, Ht):
    xs = sorted(set(v for r in rects for v in (r[0], r[2]))); ys = sorted(set(v for r in rects for v in (r[1], r[3])))
    for x1, x2 in itertools.combinations(xs, 2):
        for y1, y2 in itertools.combinations(ys, 2):
            if (x1, y1, x2, y2) == (0, 0, Wd, Ht):
                continue
            inside = 0; ok = True
            for (a, b, c, dd) in rects:
                if a >= x1 and c <= x2 and b >= y1 and dd <= y2:
                    inside += 1
                elif min(c, x2) > max(a, x1) and min(dd, y2) > max(b, y1):
                    ok = False; break
            if ok and inside >= 2:
                return False
    return True


BAX = [1, 2, 6, 22, 92, 422, 2074, 10754, 58202]
SIMPLE = {3: 0, 4: 0, 5: 2, 6: 0, 7: 12, 8: 24, 9: 116}
for n in range(1, (10 if SLOW else 9)):
    perms = {}
    for Wd in range(1, n + 1):
        for T in tilings(Wd, n + 1 - Wd, n):          # every generic class is drawable on such a grid
            if has_cross(T):
                continue
            p = perm_of(T, Wd, n + 1 - Wd); s = simple_tiling(T, Wd, n + 1 - Wd)
            assert perms.get(p, s) == s
            perms[p] = s
    assert len(perms) == BAX[n - 1] and all(is_baxter(p) for p in perms)
    if n >= 3:
        assert all(s == simple_perm(p) for p, s in perms.items())
        assert sum(perms.values()) == SIMPLE[n]
    print("  n=%d: %d classes = Baxter number, all images Baxter; simple tilings %d, simple <-> simple"
          % (n, len(perms), sum(perms.values())), flush=True)

# ---------------------------------------------------------------- #70 1982_08
hdr("#70 1982_08 dominating pair number")


def DPn(n, adj):
    N = [adj[v] | {v} for v in range(n)]
    return max(len(N[u] | N[v]) for u, v in itertools.combinations(range(n), 2))


E = set()


def add(a, b):
    E.add((min(a, b), max(a, b)))


for a in (1, 2):
    for b in range(3, 8):
        add(a, b)
for i in (1, 2, 3):
    vs = list(range(3 + 5 * i, 8 + 5 * i))
    for k in range(5):
        add(vs[k], vs[(k + 1) % 5])
seq = [8, 20, 17, 19, 11, 13, 10, 22, 9, 16, 18, 15, 12, 14, 21]
for k in range(15):
    add(seq[k], seq[(k + 1) % 15])
assert len(E) == 40                       # F as printed
for j in range(5):
    for off in (5, 10, 15):
        add(3 + j, 3 + j + off)
adj = {v: set() for v in range(22)}
for a, b in E:
    adj[a - 1].add(b - 1); adj[b - 1].add(a - 1)
assert len(E) == 55 and {len(s) for s in adj.values()} == {5} and DPn(22, adj) == 11
print("  F printed: 40 edges; completed (3+j ~ 8+j, 13+j, 18+j): 55 edges, 5-regular, DP = 11")


def lower(l):
    n = 2 * l; e = l * (l - 1) // 2
    return min(max(D, D + Fr(2 * e + n - D * D, n)) for D in range((l + 2) // 2, n + 1))


assert math.ceil(lower(11)) == 11
for l in range(2, 400):
    assert lower(l) >= Fr((l + 1) * (7 * l - 1), 8 * l)
print("  lower bound DP >= max(D, D + (2e+n-D^2)/n), D = max degree + 1: f(11) >= 11 (so f(11) = 11);"
      " >= (l+1)(7l-1)/(8l) for l < 400")


def quartic_dp(q):
    Q = {pow(x, 4, q) for x in range(1, q)}
    n = q + 1; nb = [0] * n
    for u in range(q):
        for s in Q:
            nb[u] |= 1 << ((u + s) % q)
    k = (q - 1) // 8
    for i in range(k):
        v = (i * q) // k; nb[q] |= 1 << v; nb[v] |= 1 << q
    Ecount = sum(bin(x).count('1') for x in nb) // 2
    N = [nb[v] | (1 << v) for v in range(n)]
    return n // 2, Ecount, max(bin(N[u] | N[v]).count('1') for u, v in itertools.combinations(range(n), 2))


for q in (137, 241):
    l, Ecount, dp = quartic_dp(q)
    assert Ecount == l * (l - 1) // 2 and dp / l < 0.9542
    print("  quartic-residue graph q=%d plus one vertex: 2l=%d, C(l,2) edges, DP=%d, DP/l=%.3f < .9542" % (q, 2 * l, dp, dp / l))

print("\nPASS: all V-10 checks passed%s" % (" (with --slow)" if SLOW else ""))
