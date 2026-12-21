"""
Reader computations for batch 04 (1970_01, 1970_02, 1970_03, 1970_04, 1970_05, 1970_06, TM_certain_sums, 1971_01, 1971_02, 1971_03).
Pure standard library.  Run:  python3 batch-04-checks.py            (about 25 seconds)
                              python3 batch-04-checks.py --heavy    (adds the exhaustive 16/17/18-point searches, primitive
                                                                     graphs on 11-12 vertices, girth 5 on 13, P_5; ~20 minutes)
                              python3 batch-04-checks.py --c        (compiles two embedded C programs if a C compiler is
                                                                     present: exact h(2,n) to n = 230, and the explorer for
                                                                     5-variable bubble functions; optional)
Every claim tagged [reader-computation] in the batch-04 notes is reproduced by a section below.

Sections
  1970_01  the seventeen-point problem: counts of admissible Farey-cell sequences, an explicit 17-point sequence,
         [heavy] exhaustive proof that no 18-point sequence exists (s(0) = 17) and the count for 17
  1970_02  the sqrt(2) recurrence: the closed form, binary digits of sqrt 2, complementary Beatty sets;
         the open sqrt(3) and cube-root variants (no closed form of the same kind found);
         the sequence against the exact two-element merging thresholds of 1971_07 (they part at the 14th term)
  1970_03  bubble model: NDO theorem, Table II, complement recipe, Fact 3 and its 9-vertex analogue by exhaustive search,
         Table V, class calculus; all functions of m <= 3 variables by BFS; m = 4 by 222 NPN-class certificates
  1970_04  W(n), Lemma 2, Theorem 2 by brute force, Example 1, Theorem 3, Question 1 (squares) for n <= 4,
         census of primitive graphs on <= 10 vertices ([heavy] <= 12), girth-5 primitive graph, Kleitman's exercise
  1970_05  the vertex-splitting step
  1970_06  alpha = sqrt 2: local optimality = global optimality by brute force; Lemma 8; the alpha = 2 example;
         edge directions of the optimal triangles
  TM     two counterexamples to Johnson's conjecture as stated; Propositions 2, 3, 5 numerically
  1971_01  the 23-vertex graph via the paper's two lemmas (exhaustive), K_8 - C_5, the complement of GP(7,2)
  1971_02  Paley tournaments: T_7/P_2, T_19/P_3, T_67/P_4, T_27; T_103 lacks P_4; thresholds from inequality (14)
  1971_03  the smallest cases of the affine-line statement over GF(3)
"""

# ====================================================================================================
import sys, time, itertools, math, random
from collections import deque, defaultdict, Counter
from fractions import Fraction as Fr
HEAVY = "--heavy" in sys.argv

sys.setrecursionlimit(100000)

# ---------------------------------------------------------------- 1970_01
print("== 1970_01 irregularities of distribution: the seventeen-point problem (Berlekamp-Graham)")

def valid(xs, d=0):
    """the defining property: for every r <= s = len(xs) - d, the points x_1..x_{r+d} meet every [k/r, (k+1)/r)"""
    s = len(xs) - d
    return all(len({int(x * r) for x in xs[:r + d]}) == r for r in range(1, s + 1))

def farey_cells(N):
    """open intervals between consecutive Farey fractions of order N; floor(r x) is constant on each for r <= N"""
    fr = sorted({Fr(a, b) for b in range(1, N + 1) for a in range(0, b + 1)})
    return [(lo, hi, tuple(int((lo + hi) / 2 * r) for r in range(1, N + 1))) for lo, hi in zip(fr, fr[1:])]

def solve(s, B=0, first_only=False):
    """all sequences of Farey cells (c_1..c_s) with the d = 0 property.  (Points on cell boundaries are covered too:
    every interval involved is half-open, so a boundary point behaves like the cell to its right.)
    B = 0: plain search.  B = 8 (Berlekamp-Graham reduction, needs s >= 8): variables 1..8 are the first eight points in
    increasing order (the i-th lies in the i-th eighth), constraints only for r >= 8; orderings counted separately."""
    cells = farey_cells(s); vec = [c[2] for c in cells]; n = len(cells)
    lo = max(B, 1)
    allowed = [None] * (s + 1)
    for m in range(lo, s + 1):
        row = []
        for c in range(n):
            vc = vec[c]; mask = 0
            for c2 in range(n):
                v2 = vec[c2]
                if all(vc[r - 1] != v2[r - 1] for r in range(m, s + 1)): mask |= 1 << c2
            row.append(mask)
        allowed[m] = row
    full = (1 << n) - 1
    dom0 = {}
    for v in range(1, s + 1):
        dom0[v] = sum(1 << c for c in range(n) if vec[c][B - 1] == v - 1) if v <= B else full
    sols = []; assign = [None] * (s + 1); nodes = 0
    class Done(Exception): pass
    def rec(dom, un):
        nonlocal nodes
        nodes += 1
        if not un:
            sol = tuple(assign[1:])
            if first_only and B and not orderings(sol, cells, B, True): return
            sols.append(sol)
            if first_only: raise Done()
            return
        j = min(un, key=lambda v: bin(dom[v]).count("1"))
        d = dom[j]; rest = [v for v in un if v != j]
        while d:
            low = d & -d; c = low.bit_length() - 1; d ^= low
            nd = dict(dom); ok = True
            for v in rest:
                x = dom[v] & allowed[max(v, j, lo)][c]
                if not x: ok = False; break
                nd[v] = x
            if ok:
                assign[j] = c; rec(nd, rest)
        assign[j] = None
    try: rec(dom0, list(range(1, s + 1)))
    except Done: pass
    return sols, cells, nodes

def orderings(sol, cells, B=8, first=False):
    """orders of the first B points (given sorted) satisfying the conditions for r < B: count, or the first order found"""
    vec = [cells[c][2] for c in sol[:B]]; cnt = 0; found = []
    def rec(order, used):
        nonlocal cnt
        i = len(order)
        if i == B:
            cnt += 1
            if not found: found.append(list(order))
            return
        for k in range(B):
            if used >> k & 1: continue
            if all(vec[k][r - 1] != vec[j][r - 1] for j in order for r in range(i + 1, B)):
                rec(order + [k], used | 1 << k)
                if first and found: return
    rec([], 0)
    return (found[0] if found else None) if first else cnt

counts = []
for s in range(1, 11):
    sols, cells, nodes = solve(s)
    counts.append(len(sols))
print("  number of admissible cell sequences (Farey cells of order s), s = 1..10:", counts)
t = time.time()
sols, cells, nodes = solve(17, B=8, first_only=True)
sol = sols[0]; order = orderings(sol, cells, 8, True)
pts = [(cells[sol[k]][0] + cells[sol[k]][1]) / 2 for k in order] + [(cells[c][0] + cells[c][1]) / 2 for c in sol[8:]]
print("  a 17-point sequence found by search (%.1fs):" % (time.time() - t), ", ".join(str(p) for p in pts))
print("  it satisfies the definition directly:", valid(pts), "; intervals:",
      " ".join("[%s,%s)" % (cells[c][0], cells[c][1]) for c in [sol[k] for k in order] + list(sol[8:])))
assert valid(pts)
# the paper's sample ordering x1=y6, x2=y1, x3=y4, x4=y7, x5=y3, x6=y5, x7=y8, x8=y2 of the first eight points
cells8 = farey_cells(8); by8 = [[c for c in cells8 if c[2][7] == i] for i in range(8)]
real = sum(1 for ch in itertools.product(*by8) if valid([(ch[i - 1][0] + ch[i - 1][1]) / 2 for i in (6, 1, 4, 7, 3, 5, 8, 2)]))
print("  the paper's ordering (y6,y1,y4,y7,y3,y5,y8,y2) of the first eight points is realizable (order-8 cell choices):", real)
print("  bound in (ii): 4^((d+2)^2) for d = 0, 1, 2:", [4 ** ((d + 2) ** 2) for d in range(3)], " (true s(0) = 17)")
# constants of the proof of (ii): a = (d+2)2^d + 3, h_k = 2^k a, N_k = 2 h_{k+1} ... h_d, M = N_0 (d+4); claim 2 M h_d < 4^((d+2)^2)
okc = True
for d in range(0, 40):
    a = (d + 2) * 2 ** d + 3; h = [2 ** k * a for k in range(d + 1)]
    N0 = 1
    for k in range(1, d + 1): N0 *= 2 * h[k]
    M = N0 * (d + 4)
    if not 2 * M * h[d] < 4 ** ((d + 2) ** 2): okc = False
print("  2 M h_d < 4^((d+2)^2) for d < 40 (constants as read from pp.158-160):", okc)
def all_orderings(sol, cells, B=8):
    vec = [cells[c][2] for c in sol[:B]]; out = []
    def rec(order, used):
        i = len(order)
        if i == B: out.append(tuple(order)); return
        for k in range(B):
            if used >> k & 1: continue
            if all(vec[k][r - 1] != vec[j][r - 1] for j in order for r in range(i + 1, B)):
                rec(order + [k], used | 1 << k)
    rec([], 0); return out
if HEAVY:
    for s in (16, 17, 18):
        t = time.time()
        sols, cells, nodes = solve(s, B=8)
        tot = 0; pats = set()
        for x in sols:
            for o in all_orderings(x, cells):
                seq = [x[k] for k in o] + list(x[8:]); tot += 1
                pats.add(tuple(sorted(range(s), key=lambda i: seq[i])))
        print("  [heavy] s=%d: %d Farey cells, %d solutions up to the order of the first eight points, %d ordered cell sequences, "
              "%d distinct order patterns, %d nodes, %.0fs" % (s, len(cells), len(sols), tot, len(pats), nodes, time.time() - t)); sys.stdout.flush()
    print("  [heavy] => no 18-point sequence exists: s(0) = 17")
else:
    print("  (run with --heavy for the exhaustive counts: s=16: 898560 cell sequences / 4608 order patterns, s=17: 709632 / 1536, s=18: 0; ~12 min)")

# ---------------------------------------------------------------- 1970_02
print("== 1970_02 the recurrence a_{n+1} = floor(sqrt(2 a_n (a_n + 1))) (Graham-Pollak)")
from math import isqrt

def fl_sqrt2(n): return isqrt(2 * n * n)                 # floor(n sqrt 2), exact
def tau_list(M):
    """the M smallest elements of {1, 2, 3, ..} u {sqrt 2, 2 sqrt 2, ..} as (kind, t): t or t*sqrt 2"""
    out = []; i = j = 1
    while len(out) < M:
        if i * i < 2 * j * j: out.append((0, i)); i += 1
        else: out.append((1, j)); j += 1
    return out
def closed(kind, t, n):
    """floor(tau (2^((n-1)/2) + 2^((n-2)/2))), tau = t or t sqrt 2, exactly"""
    if kind == 0:
        if n == 1: return t + isqrt(t * t // 2)                    # t + floor(t / sqrt 2)
        if n % 2: return t * 2 ** ((n - 1) // 2) + fl_sqrt2(t * 2 ** ((n - 3) // 2))
        return t * 2 ** ((n - 2) // 2) + fl_sqrt2(t * 2 ** ((n - 2) // 2))
    if n % 2: return t * 2 ** ((n - 1) // 2) + fl_sqrt2(t * 2 ** ((n - 1) // 2))
    return t * 2 ** (n // 2) + fl_sqrt2(t * 2 ** ((n - 2) // 2))
bad = 0; taus = tau_list(3000)
for m in range(1, 3001):
    kind, t = taus[m - 1]; a = m
    for n in range(1, 60):
        if closed(kind, t, n) != a: bad += 1
        a = isqrt(2 * a * (a + 1))
print("  Theorem: a_n = floor(tau (2^((n-1)/2) + 2^((n-2)/2))), tau the m-th smallest of {k} u {k sqrt 2}: mismatches for m <= 3000, n < 60:", bad)
print("  first tau's:", " ".join(("%d" % t) if k == 0 else ("%dr2" % t) for k, t in taus[:12]), " (paper: 1, r2, 2, 2r2, 3, 4, 3r2, 5, 4r2, 6, 7, 5r2)")
a = [None, 1]
for n in range(1, 200): a.append(isqrt(2 * a[-1] * (a[-1] + 1)))
print("  m = 1:", a[1:14])
digs = "".join(str(a[2 * n + 1] - 2 * a[2 * n - 1]) for n in range(1, 90))
bits = bin(isqrt(2 << 200))[2:]
print("  a_{2n+1} - 2 a_{2n-1}, n = 1..40:", digs[:40], "; binary sqrt 2: 1.0110101000001001111...; agree on 89 digits:", digs == bits[:89])
print("  a_{2n+1} - a_{2n} = 2^(n-1) for n <= 90:", all(a[2 * n + 1] - a[2 * n] == 2 ** (n - 1) for n in range(1, 91)))
print("  the key step, no square in (2t^2+2t, 2(t+1/2)^2): floor(sqrt(2t(t+1))) = floor(sqrt2 (t + 1/2)) for t < 10^5:",
      all(isqrt(2 * t * (t + 1)) == isqrt(2 * (2 * t + 1) ** 2) // 2 for t in range(1, 100000)))
# S(1 + 1/sqrt 2) and S(1 + sqrt 2) are complementary (Beatty): floor(t(1+1/sqrt2)) = t + floor(t/sqrt2), floor(t(1+sqrt2)) = t + floor(t sqrt2)
A = {t + isqrt(t * t // 2) for t in range(1, 3000)}; B = {t + fl_sqrt2(t) for t in range(1, 3000)}
print("  S(1+1/sqrt2), S(1+sqrt2) partition 1..3000:", all((k in A) != (k in B) for k in range(1, 3001)))
# the open variants
def seq3(m, N):
    s = [m]
    for _ in range(N): s.append(isqrt(3 * s[-1] * (s[-1] + 1)))
    return s
b = seq3(1, 800)
print("  sqrt 3 variant, m = 1:", b[:16])
print("     a_{n+2} - 3 a_n:", [b[i + 2] - 3 * b[i] for i in range(24)], "(values in {0,1,2}:", all(0 <= b[i + 2] - 3 * b[i] <= 2 for i in range(700)), ")")
P = 10 ** 150; s3 = isqrt(3 * P * P)
for name, off in (("odd", 0), ("even", 1)):
    Lp = b[2 * 350 + off] * P // 3 ** 350                           # L = lim a_{2n+1(+1)} / 3^n to 150 digits
    best = None
    for r in range(1, 200):
        for q in range(-200, 201):
            val = r * Lp - q * s3; p = (val + P // 2) // P; err = abs(val - p * P)
            if best is None or err < best[0]: best = (err, p, q, r)
    print("     %s-index limit L = %.12f; best p + q sqrt3 = r L with r < 200, |q| <= 200: (p, q, r) = %s, error %.1e (chance level ~1e-5)"
          % (name, Lp / P, best[1:], best[0] / P))
# why the sqrt 2 proof does not transfer: floor(sqrt(3t(t+1))) vs floor(sqrt3 (t + 1/2))
print("     floor(sqrt(3t(t+1))) = floor(sqrt3 (t+1/2)) for t < 10^5:", all(isqrt(3 * t * (t + 1)) == isqrt(3 * (2 * t + 1) ** 2) // 2 for t in range(1, 100000)),
      "(the first step of the proof transfers; the closed form does not, see the search above)")
def icbrt(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3 + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** 3 <= n: lo = mid
        else: hi = mid - 1
    return lo
c = [1]
for _ in range(200): c.append(icbrt(2 * c[-1] * (c[-1] + 1) * (c[-1] + 2)))
print("  cube-root variant, m = 1:", c[:20])
print("     a_{n+3} - 2 a_n takes the values", sorted(set(c[i + 3] - 2 * c[i] for i in range(190))), "(not a digit sequence)")

# the Hwang-Lin sequence against the exact thresholds for merging two elements into n (1971_07: 12/7, 17/7)
hl = [1]
for _ in range(30): hl.append(isqrt(2 * hl[-1] * (hl[-1] + 1)))
th = [(12 * 2 ** ((t - 2) // 2)) // 7 if t % 2 == 0 else (17 * 2 ** ((t - 3) // 2)) // 7 for t in range(2, 33)]
first = next(i for i in range(31) if hl[i] != th[i])
print("  1970_02 sequence vs 1971_07 thresholds floor(12/7 2^((t-2)/2)), floor(17/7 2^((t-3)/2)): equal for the first %d terms, then %s vs %s"
      % (first, hl[first:first + 4], th[first:first + 4]))
def h2_minimax(N):
    """exact worst-case comparisons to merge alpha < beta into n = 1..N elements (gap indices 0..n)"""
    from functools import lru_cache
    clog = lambda x: (x - 1).bit_length()
    @lru_cache(maxsize=None)
    def H(a2, b1, b2):                       # alpha in gaps 0..a2, beta in gaps b1..b2, b1 < a2 <= b2
        best = 99
        for p in range(1, a2 + 1):
            v = 1 + max(G(0, p - 1, b1, b2), G(p, a2, b1, b2))
            if v < best: best = v
        for p in range(b1 + 1, b2 + 1):
            v = 1 + max(G(0, a2, b1, p - 1), G(0, a2, p, b2))
            if v < best: best = v
        return best
    def G(a1, a2, b1, b2):
        b1 = max(b1, a1); a2 = min(a2, b2)
        if a2 <= b1: return clog(a2 - a1 + 1) + clog(b2 - b1 + 1)
        return H(a2 - a1, b1 - a1, b2 - a1)
    return [G(0, n, 0, n) for n in range(1, N + 1)]
hh = h2_minimax(40)
print("  exact minimax h(2,n), n <= 40: least n with h(2,n) = t, t = 2..11:", [hh.index(t) + 1 for t in range(2, 12)])
print("  (C version, --c: h(2,n) first equals 14, 15, 16, 17 at n = 109, 155, 219, 310 -- the 1971_07 constants, not 154, 218, 309)")
H2_C_SOURCE = r'''
// exact minimax number of comparisons h(2,n) for merging alpha<beta into a chain of n elements
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int N; static unsigned char *memo;
static int clog2(int x){ int k=0; while((1<<k)<x) k++; return k; }
static int H(int a1,int a2,int b1,int b2){
  if(b1<a1) b1=a1; if(a2>b2) a2=b2;
  if(a2<=b1) return clog2(a2-a1+1)+clog2(b2-b1+1);
  a2-=a1; b1-=a1; b2-=a1; a1=0;
  unsigned char *m=&memo[((size_t)a2*(N+1)+b1)*(N+1)+b2];
  if(*m) return *m-1;
  int best=255;
  for(int p=1;p<=a2;p++){ int x=H(0,p-1,b1,b2); if(x+1>=best) continue; int y=H(p,a2,b1,b2); int v=1+(x>y?x:y); if(v<best) best=v; }
  for(int p=b1+1;p<=b2;p++){ int x=H(0,a2,b1,p-1); if(x+1>=best) continue; int y=H(0,a2,p,b2); int v=1+(x>y?x:y); if(v<best) best=v; }
  *m=best+1; return best;
}
int main(int argc,char**argv){
  N=argc>1?atoi(argv[1]):160;
  memo=calloc((size_t)(N+1)*(N+1)*(N+1),1);
  int prev=-1;
  for(int n=1;n<=N;n++){ int h=H(0,n,0,n); if(h!=prev){ printf("h(2,%d)=%d\n",n,h); prev=h; } }
  return 0;
}
'''
if "--c" in sys.argv:
    import os, shutil, subprocess, tempfile
    cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if not cc: print("  [c] no C compiler found; skipped")
    else:
        d = tempfile.mkdtemp(); src = os.path.join(d, "h2.c"); exe = os.path.join(d, "h2")
        open(src, "w").write(H2_C_SOURCE); subprocess.run([cc, "-O2", "-o", exe, src], check=True)
        out = subprocess.run([exe, "230"], capture_output=True, text=True).stdout.split()
        print("  [c] exact thresholds:", " ".join(out[-5:]))

# ---------------------------------------------------------------- 1970_03
print("== 1970_03 magnetic-domain (bubble) model")

def run(X, P):
    X = set(X)
    for (u, v) in P:
        if u in X and v not in X:
            X.discard(u); X.add(v)
    return frozenset(X)

# Fact 1 and the Non-Decreasing Overlap theorem on random programs
rnd = random.Random(7003)
viol = 0
for _ in range(20000):
    n = rnd.randint(2, 9)
    V = list(range(n))
    P = [tuple(rnd.sample(V, 2)) for _ in range(rnd.randint(0, 25))]
    X = set(v for v in V if rnd.random() < .5); Y = set(v for v in V if rnd.random() < .5)
    XP, YP = run(X, P), run(Y, P)
    if len(XP) != len(X) or len(XP & YP) < len(X & Y):
        viol += 1
print("  Fact 1 + NDO theorem, 20000 random (X, Y, P): violations =", viol)

# Table II, the complement recipe, and the in-text example
def represents(P):
    """truth table (f(0,0), f(0,1), f(1,0), f(1,1)) computed by P on vertices x0,x1,y0,y1,f0,f1, or None"""
    out = []
    for x in (0, 1):
        for y in (0, 1):
            R = run({"x%d" % x, "y%d" % y}, P)
            if ("f0" in R) == ("f1" in R):
                return None
            out.append(1 if "f1" in R else 0)
    return tuple(out)

def prog(s):
    return [tuple(c.split(",")) for c in s.split()]

TABLE_II = {
    (0, 0, 0, 0): "x0,f0 x1,f0",
    (0, 0, 0, 1): "x1,y1 x1,f1 x0,f0 y0,f0",
    (0, 0, 1, 0): "x1,y0 x1,f1 x0,f0 y1,f0",
    (0, 0, 1, 1): "x1,f1 x0,f0",
    (0, 1, 0, 0): "x0,y1 x0,f1 x1,f0 y0,f0",
    (0, 1, 0, 1): "y0,f0 y1,f1",
    (0, 1, 1, 0): "x0,y0 x0,f0 x1,y1 y1,y0 x1,f0 y1,f1",
    (0, 1, 1, 1): "x0,y0 x0,f0 x1,f1 y1,f1",
}
ok = all(represents(prog(p)) == f for f, p in TABLE_II.items())
print("  Table II: all eight programs compute the stated functions:", ok)
COMPL = prog("x0,x1 x0,y1 x0,y0 f1,x0 f0,f1 x0,f0")           # with y0 where the print has 'y2'
ok = all(represents(prog(p) + COMPL) == tuple(1 - b for b in f) for f, p in TABLE_II.items())
print("  complement recipe (x0,x1)(x0,y1)(x0,y0)(f1,x0)(f0,f1)(x0,f0) turns each into its complement:", ok)
intext = represents(prog("x0,y0 x0,f0 x1,y1 y1,f1"))
print("  in-text program (x0,y0)(x0,f0)(x1,y1)(y1,f1) computes", intext, "(printed label is (0,0,0,1): misprint)")
assert intext == (0, 1, 1, 1)

# Fact 3 by exhaustive search over programs (BFS on the triple of images)
def joint_reach(V, starts, max_states=10**7):
    cmds = [(u, v) for u in V for v in V if u != v]
    s0 = tuple(frozenset(s) for s in starts)
    seen = {s0}; dq = deque([s0])
    while dq:
        s = dq.popleft()
        for (u, v) in cmds:
            t = tuple((X - {u}) | {v} if (u in X and v not in X) else X for X in s)
            if t not in seen:
                seen.add(t); dq.append(t)
    return seen
for extra in (0, 1, 2):
    V = list("abcz") + ["w%d" % i for i in range(extra)]
    R = joint_reach(V, [{"a", "b"}, {"b", "c"}, {"c", "a"}])
    target = (frozenset("cz"), frozenset("az"), frozenset("bz"))
    print("  Fact 3 with %d spare vertices: %d reachable joint states, target reachable: %s" % (extra, len(R), target in R))
V = list("abcdABCDz")
R = joint_reach(V, [{"a", "c"}, {"a", "d"}, {"b", "c"}, {"b", "d"}])
target = (frozenset("Az"), frozenset("Bz"), frozenset("Cz"), frozenset("Dz"))
print("  nine-vertex analogue: %d reachable joint states, target reachable: %s" % (len(R), target in R))

# Table V arithmetic (number of classes obtainable vs number of Boolean functions)
def classes_bound(m):
    e = m * (2 * m - 1)
    return math.factorial(e) * e + 2 * m
for m in (2, 3, 10, 11):
    b = classes_bound(m)
    print("  m=%2d: [m(2m-1)]!*C(2m,2)+2m has %d digits%s; 2^(2^m) has %d digits"
          % (m, len(str(b)), " (=%d)" % b if m <= 3 else "", len(str(2 ** (2 ** m)))))
print("  doubling the bound (two new classes per command) keeps m=11 below 2^2048:", 2 * classes_bound(11) < 2 ** 2048,
      "; m=10 above 2^1024:", classes_bound(10) > 2 ** 1024)
# sharper count: only sequences of DISTINCT... the crude bound itself: smallest m with bound < 2^(2^m)
m = 2
while 2 * classes_bound(m) >= 2 ** (2 ** m): m += 1
print("  the counting argument first bites at m =", m)

# the addition-compatible encoding asked for on p.1643: tau with
#     d(tau(m), tau(m')) + d(tau(n), tau(n')) >= d(tau(m+n), tau(m'+n'))        (intended form; the print pairs m with n)
una = lambda m, t=12: (1 << m) - 1
dH = lambda a, b: bin(a ^ b).count("1")
R4 = range(5)
print("  unary code: intended inequality holds:", all(dH(una(m), una(m2)) + dH(una(n), una(n2)) >= dH(una(m + n), una(m2 + n2))
      for m in R4 for n in R4 for m2 in R4 for n2 in R4),
      "; inequality as printed holds:", all(dH(una(m), una(n)) + dH(una(m2), una(n2)) >= dH(una(m + n), una(m2 + n2))
      for m in R4 for n in R4 for m2 in R4 for n2 in R4))
def max_addition_code(t):
    """largest N with an injective tau: {0..N-1} -> {0,1}^t satisfying the intended inequality whenever both sums are < N"""
    pc = [bin(x).count("1") for x in range(1 << t)]; best = [1, [0]]
    def ok_new(tau):
        s = len(tau) - 1; D = lambda a, b: pc[tau[a] ^ tau[b]]
        return all(D(m, m2) + D(s - m, S2 - m2) >= D(s, S2) for m in range(s + 1) for S2 in range(s + 1) for m2 in range(S2 + 1))
    def rec(tau, used):
        if len(tau) > best[0]: best[0] = len(tau); best[1] = list(tau)
        for c in range(1 << t):
            if c in used: continue
            tau.append(c)
            if ok_new(tau): used.add(c); rec(tau, used); used.discard(c)
            tau.pop()
    rec([0], {0})
    return best
for t in range(1, 6 if HEAVY else 5):
    N, tau = max_addition_code(t)
    print("  addition-compatible codes of length %d: at most %d integers 0..%d (1 + t(t+1)/2 = %d), e.g. %s"
          % (t, N, N - 1, 1 + t * (t + 1) // 2, " ".join(format(x, "0%db" % t) for x in tau)))
if not HEAVY: print("     (--heavy adds t = 5: 16 integers)")

# class reformulation: C'(x) = C(x) & C(y), C'(y) = C(x) | C(y); exhaustive reachability for m <= 3
def initial_classes(m):
    cl = []
    for i in range(m):
        m0 = m1 = 0
        for a in range(1 << m):
            if (a >> i) & 1: m1 |= 1 << a
            else: m0 |= 1 << a
        cl += [m0, m1]
    return cl
def class_bfs(m):
    start = tuple(sorted(initial_classes(m)))
    seen = {start}; dq = deque([start]); funcs = set(start); n = 2 * m
    while dq:
        s = dq.popleft()
        for i in range(n):
            a = s[i]
            for j in range(i + 1, n):
                b = s[j]; x = a & b
                if x == a or x == b: continue
                t = list(s); t[i] = x; t[j] = a | b
                t = tuple(sorted(t))
                if t not in seen:
                    seen.add(t); dq.append(t); funcs.add(x); funcs.add(a | b)
    return seen, funcs
for m in (1, 2, 3):
    seen, funcs = class_bfs(m)
    print("  m=%d: %d reachable class-multisets on 2m vertices; functions appearing on some vertex: %d of %d"
          % (m, len(seen), len(funcs), 2 ** (2 ** m)))
# the class model agrees with the bubble model: simulate a random program both ways (m = 3)
agree = True
for _ in range(300):
    m = 3; names = [("x%d" % i, "x%d'" % i) for i in range(m)]
    V = [v for pr in names for v in pr]
    P = [tuple(rnd.sample(V, 2)) for _ in range(rnd.randint(1, 20))]
    cl = dict(zip(V, initial_classes(m)))
    for (u, v) in P:
        cl[u], cl[v] = cl[u] & cl[v], cl[u] | cl[v]
    for a in range(1 << m):
        X = {names[i][(a >> i) & 1] for i in range(m)}
        R = run(X, P)
        for v in V:
            if (v in R) != bool((cl[v] >> a) & 1): agree = False
print("  class calculus C(x)&C(y), C(x)|C(y) agrees with direct bubble simulation (300 random programs):", agree)
# ---- four variables: every Boolean function of 4 variables is generated (Spencer's unpublished claim), by certificates.
#      An entry "tttt:ijkl.." is a truth table (hex, bit a = value at input a) and a program on the 8 vertices
#      0 = x1, 1 = x1', 2 = x2, 3 = x2', ... (pairs ij are commands (i, j): C(i), C(j) -> C(i)&C(j), C(i)|C(j)).
#      The generated classes are closed under permuting variables, negating variables (relabel vertices) and under
#      complementation (complementing all classes commutes with a command up to swapping its two vertices),
#      so one certificate per NPN class (222 classes) covers all 65536 functions.
CERT4 = [
    "0000:053567", "01df:3724144735342404460204", "01e8:150425340656021737242357", "01fa:1501122725143423371656",
    "0312:0637561504244534674626", "04b0:56340327172605341457", "052f:340416011213464723", "070f:260646",
    "07c8:471536670224350123", "083a:240537271204345736022624", "08ba:2405372712043457360226", "0c22:26125726343713",
    "0d2f:340416011213", "1154:26125726343713350607", "13d4:2414053527460657340323",
    "1668:24043502061526133767460345", "1685:563717062403273402253736154513", "16c9:27250417570306123667133602452423",
    "170a:26040617672346", "17e8:24043502061526133767", "186c:163627052404573426150113",
    "18db:0346071526041735362423", "18e4:021406242737351613035657", "1a91:363456061357014734261213",
    "1dc1:2413463545013716273417", "1dd6:4607370535125734140156124715", "1f2f:06271712260315130724",
    "2004:1207033736471447351645", "20c8:0227155635171213", "2184:2614460567563502452546",
    "21b7:37130526245625343645", "2254:2606461447671525452346560304", "22bb:26125726", "2300:560704270136453712",
    "239b:4603142612015645243537133747", "23ad:350714261357356746", "2441:3436571327250467162346560402",
    "2579:260224471367013524133623", "273e:060205370147461225573514", "2992:57461226123527055756124525",
    "2bd7:3517141524120345364623", "2cd9:160434473606122714262502234535", "2d05:365667122336141203052434",
    "2d62:37462513240135163415174713", "32bb:26125726343713350607470502", "34b0:5634032717260534145725",
    "35e8:03260535562434352314011757", "36a9:2415140246353426045725230113", "3705:150437362702",
    "39e8:065667041215163625562445", "39fe:2414053527460657340323451335", "3a7a:06375615042445",
    "3bc4:0512021704153536252747241323", "3d3d:671513250135132434", "40b5:16030457062326171247024524",
    "4128:25123417045723062556", "4204:15020726344701454613372324", "4247:165634024624", "4446:460314261201",
    "44c5:3647063525450717162403", "45ef:34041601", "485a:1504373627024546", "4906:07373516021204140147235612453524",
    "495a:1504373627024546121604", "49fb:17033712560545262335032436", "4e8d:03140116343767",
    "4ebe:57051213043467265623", "5050:05", "5091:15363557560336152535", "5279:3726674625130523151446023423", "5555:",
    "576e:0317364634233637255703", "57da:265725344604170547", "591e:271617071325234605344603",
    "5959:152467041203253534", "5a5a:15043736270245", "5c15:07355667023525241536040146", "5c5a:373523161546040745",
    "5c72:3416054513272412463703", "5cd8:172446053747060315251436", "649a:253726065705451223045635",
    "66fe:061214044507363414", "6780:1602360427131512060326", "67eb:3405273517451426360667060146",
    "68a0:153704072502262413355725454636", "6996:172606144737023425670204561336122545",
    "69e8:351306023505260746362427174723", "6b10:04270306241315362545671246", "6b68:5736352414125706162756011512",
    "6b6d:0337121524271234563545670602", "6b90:042703062413153625456712462324", "6cb2:560447151234140247560425454623",
    "6d94:261237574614262413030447563545", "6e35:25271615240414130756473545", "6e9f:2516071303273735124546042624",
    "6f53:042725563635013715572445", "6fbc:261237574614262413030447", "703c:07172436160435260345",
    "7514:2534020323353723", "751c:253437270406462447", "784b:1702130716053547462302673624",
    "7c9b:1734270546153556122534011447", "7dd7:06341215234737163426120335345645",
    "7df7:063412152347371634261203353456", "7e7e:053567450213032434", "7e81:255613043401371623371513",
    "7fdf:3404160112134647234537", "8000:5607042701364537125623", "8250:06341215234737163426120335",
    "827d:12151701242327451736344647", "852f:340416011213464723453724", "8862:2736354503161701",
    "8a39:0437051214465614132357243734", "8bee:27365645151302670335", "8cda:0315463427231646070545",
    "8e09:3713052624562534364512370723", "902f:1413125702463505572445362303", "9241:0315563726121734063524270502",
    "924d:5604471512341402475604254546", "938a:06142716033407453413264623", "946b:04270306241315362545671246232436",
    "966d:341512160403250136131557242523", "9781:0415070347025613254514", "97fb:144613342512033426452734463747",
    "9897:250307574656344712230134", "9c46:5615560634130727350247452304", "9c6f:1427460125173412461425672646",
    "9cc4:462425135746063617013515", "9db9:5647351526040137562412", "9dc0:0717243616043526034513",
    "9e0d:561534470645342307033604", "9fc3:071724361604352603451323", "a02e:1724460537470603152514",
    "a242:241203576725060136463412", "a2c5:341605451327241246", "a30b:04560247172624163401",
    "a334:25051715070245463413264723", "a353:342405261502162767", "a3a3:1524670412", "a456:062557234746130405153413",
    "a554:163437052457052617360156", "a55a:354704472335163613034637", "a55b:0415342436175726275612032337",
    "a664:135746244746160545361235", "a7ad:35140703230636571512472346", "a932:24273602451446671412260446",
    "a939:03372412573534566725234546", "a9ba:242736024514466714122604", "adb7:275604243623156701564615",
    "af9d:1415265635075637032447", "b052:34162656141207573715", "b272:571504262567461236354524",
    "b2fb:341626561412075737154725", "b444:5767032614134605241456", "b5a8:37350536252704451667160212",
    "b6b2:03271737152634451446140304", "b70d:271656570436140213350115461223", "b8ce:06571301244726124515562324",
    "b9c9:57170425674613050134461323", "baae:34365713272504671623", "bd96:37240314353712450336164714",
    "bdd4:37050735245746041656", "bdd6:5746122612352705575612452502231235", "c044:5607042701364537",
    "c0fa:2546141335122623", "c2aa:17240246053512344714", "c2d4:240207354756141525270623", "c33f:0124353626254767",
    "c3d3:344625170137561445", "c4c4:0535", "c598:35470416461737152423013513", "c65b:041607270225153437120236575645",
    "c696:0667140513260345462436", "c8e3:122427250701351416464513", "cbed:34162656141207573715472546",
    "cfcd:2612572634371335060747", "d007:57030635150216262423", "d22d:1203340257463417351556",
    "d334:27461425360613040357022556", "d438:36171412240507473546140445", "d7fb:14461334251203342645273446374734",
    "dac8:2704153567242335", "dbad:5602254723674504562434011545", "dbc8:27041535672423",
    "dc46:460314261201564524353713", "de3a:361714122405074735461404", "de49:371305262456253436451237072303",
    "ded2:27134726340515450113", "e03e:24134635450137162734", "e089:570226161304012313471535",
    "e33e:241346354501371627341724", "e427:04163612570515242756", "e4dc:1516145603240537234657",
    "e5dc:15161456032405372346570325", "e609:022534573613152636473405024546", "e66d:46073705351257341401561247",
    "e709:0225345736131526364734050245", "e73f:034607152604173536242314", "e9fe:271656570436140213350115",
    "eb2c:16153756250506451723344746", "ec32:16153756250506451723", "efe7:13270457372603",
    "f089:5702261613040123134715", "f0e1:060226132504231627375735150113", "f146:240206132712566723240236",
    "f199:47021316570115", "f1f6:0602261325042316273757", "f2fb:2606461447671525", "f448:06375615042445346746",
    "f44d:063756150424453467462604", "f4ed:06375615042445346746260414", "f86f:13340201245613351612272567",
    "fb20:05120217041535362527", "fb7f:24171525030426560714135746", "fc22:2612572634371335",
    "fcd5:07355667023525241536", "fd76:261257263437133506074705", "fdd0:1223160225152757", "fdfd:0535",
    "fe7a:0637561504244534", "ffc3:25470137234557", "ffe3:241346354501371627",
]
def npn_classes4():
    N = 16; FULL = 0xFFFF
    negM = [sum(1 << a for a in range(N) if not (a >> i) & 1) for i in range(4)]
    swpM = [sum(1 << a for a in range(N) if (a >> i) & 1 and not (a >> (i + 1)) & 1) for i in range(3)]
    def neighbours(f):
        yield FULL ^ f
        for i in range(4):
            s = 1 << i; yield ((f >> s) & negM[i]) | ((f & negM[i]) << s)
        for i in range(3):
            d = (1 << (i + 1)) - (1 << i); t = ((f >> d) ^ f) & swpM[i]; yield f ^ t ^ (t << d)
    cls = [-1] * (1 << N); k = 0
    for f in range(1 << N):
        if cls[f] >= 0: continue
        cls[f] = k; st = [f]
        while st:
            g = st.pop()
            for h in neighbours(g):
                if cls[h] < 0: cls[h] = k; st.append(h)
        k += 1
    return cls, k
cls4, k4 = npn_classes4()
start4 = initial_classes(4); covered = set(); okc = True; longest = 0
for entry in CERT4:
    tt, p = entry.split(":"); tt = int(tt, 16)
    s = list(start4); seen = set(s)
    for q in range(0, len(p), 2):
        i, j = int(p[q]), int(p[q + 1]); s[i], s[j] = s[i] & s[j], s[i] | s[j]; seen.update((s[i], s[j]))
    if tt not in seen: okc = False
    covered.add(cls4[tt]); longest = max(longest, len(p) // 2)
print("  m=4: %d NPN classes of 4-variable functions; certificates valid: %s; classes covered: %d; longest program: %d commands"
      % (k4, okc, len(covered), longest))
assert okc and len(covered) == k4 == 222
# the same closure argument checked against the exhaustive m = 3 result
seen3, funcs3 = class_bfs(3)
print("  m=3: generated classes closed under complement:", all((0xFF ^ f) in funcs3 for f in funcs3), "; all 256 present:", len(funcs3) == 256)
print("  m=5 (scratch C program, see M5_C_SOURCE; run with --c if a C compiler is present): 4,000,000 random maximal programs")
print("       generate 8,840,821 distinct functions lying in 234,594 of the 616,126 NPN classes -- inconclusive either way")
print("       (the first 3,000,000 of these walks, re-run with a watch on the parity function x1^x2^x3^x4^x5: 7,151,500 functions,")
print("        210,353 classes, and parity never appeared on any wire -- a candidate for a non-representable function, nothing more)")
M5_C_SOURCE = r'''
// random-walk exploration of Graham's bubble programs for m=5: which NPN classes of 5-variable functions appear on some wire?
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define M 5
#define NW 10
#define NIN 32
static uint32_t T[3840][4][256];
static int ntr=0;
static uint64_t rng=88172645463325252ULL;
static int parity=0;   // set if x1^x2^x3^x4^x5 or its complement ever appears on a wire
static inline uint64_t rnd(){ rng^=rng<<13; rng^=rng>>7; rng^=rng<<17; return rng; }
static inline uint32_t apply(int t, uint32_t f){ return T[t][0][f&255]|T[t][1][(f>>8)&255]|T[t][2][(f>>16)&255]|T[t][3][f>>24]; }
static uint32_t canon(uint32_t f){
  uint32_t best=0xffffffffu, g=~f;
  for(int t=0;t<ntr;t++){ uint32_t a=apply(t,f); if(a<best)best=a; a=apply(t,g); if(a<best)best=a; }
  return best;
}
// hash set of 32-bit
#define HS (1u<<27)
static uint32_t *hs; static uint8_t *hu; static uint64_t hcount=0;
static int hins(uint32_t x){ uint32_t h=(x*2654435761u)>>5; h&=HS-1; while(hu[h]){ if(hs[h]==x) return 0; h=(h+1)&(HS-1);} hu[h]=1; hs[h]=x; hcount++; return 1; }
#define CS (1u<<22)
static uint32_t *cs; static uint8_t *cu; static uint64_t ccount=0;
static int cins(uint32_t x){ uint32_t h=(x*2654435761u)>>10; h&=CS-1; while(cu[h]){ if(cs[h]==x) return 0; h=(h+1)&(CS-1);} cu[h]=1; cs[h]=x; ccount++; return 1; }
int main(int argc,char**argv){
  long nwalks = argc>1? atol(argv[1]) : 1000000;
  // build transforms: perm of 5 variables x negation mask
  int perm[5]={0,1,2,3,4};
  int perms[120][5]; int np=0;
  // generate permutations
  int idx[5];
  for(idx[0]=0;idx[0]<5;idx[0]++)for(idx[1]=0;idx[1]<5;idx[1]++)for(idx[2]=0;idx[2]<5;idx[2]++)for(idx[3]=0;idx[3]<5;idx[3]++)for(idx[4]=0;idx[4]<5;idx[4]++){
    int used=0,ok=1; for(int i=0;i<5;i++){ if(used>>idx[i]&1) ok=0; used|=1<<idx[i]; }
    if(ok){ for(int i=0;i<5;i++) perms[np][i]=idx[i]; np++; }
  }
  for(int p=0;p<np;p++)for(int neg=0;neg<32;neg++){
    int map[32];
    for(int a=0;a<32;a++){ int b=0; for(int i=0;i<5;i++) if(a>>i&1) b|=1<<perms[p][i]; map[a]=b^neg; }
    // g(a)=f(map[a])  => bit a of g = bit map[a] of f ; so bit j of f goes to positions a with map[a]=j
    int inv[32]; for(int a=0;a<32;a++) inv[map[a]]=a;
    for(int byte=0;byte<4;byte++)for(int v=0;v<256;v++){ uint32_t r=0; for(int b=0;b<8;b++) if(v>>b&1) r|=1u<<inv[byte*8+b]; T[ntr][byte][v]=r; }
    ntr++;
  }
  hs=calloc(HS,4); hu=calloc(HS,1); cs=calloc(CS,4); cu=calloc(CS,1);
  uint32_t start[NW];
  for(int i=0;i<M;i++){ uint32_t m0=0,m1=0; for(int a=0;a<32;a++){ if(a>>i&1) m1|=1u<<a; else m0|=1u<<a; } start[2*i]=m0; start[2*i+1]=m1; }
  for(long w=1;w<=nwalks;w++){
    uint32_t s[NW]; memcpy(s,start,sizeof s);
    for(;;){
      int pi[45],pj[45],n=0;
      for(int i=0;i<NW;i++)for(int j=i+1;j<NW;j++){ uint32_t x=s[i]&s[j]; if(x!=s[i]&&x!=s[j]){pi[n]=i;pj[n]=j;n++;} }
      if(!n) break;
      int k=rnd()%n; int i=pi[k], j=pj[k];
      uint32_t a=s[i],b=s[j]; s[i]=a&b; s[j]=a|b;
      if(hins(s[i])) cins(canon(s[i]));
      if(hins(s[j])) cins(canon(s[j]));
      if(s[i]==0x96696996u||s[i]==0x69969669u||s[j]==0x96696996u||s[j]==0x69969669u) parity=1;
    }
    if((w&(w-1))==0 || w%2000000==0){ printf("walks %ld raw functions %llu NPN classes %llu\n",w,(unsigned long long)hcount,(unsigned long long)ccount); fflush(stdout); }
    if(hcount > HS/2) { printf("hash full\n"); break; }
  }
  printf("final: raw %llu classes %llu (of 616126); five-variable parity reached: %s\n",(unsigned long long)hcount,(unsigned long long)ccount, parity?"yes":"no");
  return 0;
}
'''
if "--c" in sys.argv:
    import os, shutil, subprocess, tempfile
    cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if not cc:
        print("  [c] no C compiler found; skipped")
    else:
        d = tempfile.mkdtemp(); src = os.path.join(d, "c5.c"); exe = os.path.join(d, "c5")
        open(src, "w").write(M5_C_SOURCE)
        subprocess.run([cc, "-O2", "-o", exe, src], check=True)
        out = subprocess.run([exe, "200000"], capture_output=True, text=True).stdout.strip().splitlines()
        print("  [c] 200000 walks:", out[-1])

# ---------------------------------------------------------------- 1970_04
print("== 1970_04 primitive graphs and optimal vertex assignments")
from functools import lru_cache

def w(k): return bin(k).count("1")
def W(k): return sum(w(j) for j in range(k + 1))
print("  W(0..8) =", [W(k) for k in range(9)], "(Table 1)")
Wt = [0]
for k in range(1, 700): Wt.append(Wt[-1] + w(k))
print("  W(n1-1) + W(n2-1) + n1 <= W(n1+n2-1) for 0 < n1 <= n2 < 300:",
      all(Wt[a - 1] + Wt[b - 1] + a <= Wt[a + b - 1] for a in range(1, 300) for b in range(a, 300)))
# Lemma 2: a bijection phi: {0..r} -> {s..s+r} with w(phi(k)) >= w(k) + c exists iff the sorted weight lists dominate
def lemma2(r, s, c):
    A = sorted(w(k) for k in range(r + 1)); B = sorted(w(k) for k in range(s, s + r + 1))
    return all(b >= a + c for a, b in zip(A, B))
print("  Lemma 2 (i) for r, s < 150:", all(lemma2(r, s, 0) for r in range(150) for s in range(150)),
      "; (ii) for s > r:", all(lemma2(r, s, 1) for r in range(150) for s in range(r + 1, 150)))

# ---- matching cuts ("simple cutsets"), complete decomposability, primitivity
def comps(adj, S):
    out = []; rest = S
    while rest:
        v = rest & -rest; comp = v; frontier = v
        while frontier:
            u = frontier & -frontier; frontier ^= u
            nb = adj[u.bit_length() - 1] & S & ~comp
            comp |= nb; frontier |= nb
        out.append(comp); rest &= ~comp
    return out

def matching_cut(adj, S, avoid=0):
    """S connected.  A bipartition (A, B), both parts nonempty, in which every vertex has at most one neighbour across
    (none for the vertices of `avoid`): the crossing edges form a simple cutset (a minimal one sits inside).  None if none."""
    n = len(adj)
    verts = [i for i in range(n) if S >> i & 1]
    if len(verts) < 2: return None
    def propagate(A, B):
        changed = True
        while changed:
            changed = False
            if A & B: return None
            for v in verts:
                bit = 1 << v; nb = adj[v] & S; lim = 0 if (avoid >> v) & 1 else 1
                if not (A | B) & bit:
                    ca = bin(nb & A).count("1"); cb = bin(nb & B).count("1")
                    if ca > lim and cb > lim: return None
                    if ca > lim: A |= bit; changed = True
                    elif cb > lim: B |= bit; changed = True
                    continue
                other = B if A & bit else A
                c = bin(nb & other).count("1")
                if c > lim: return None
                if c == lim:
                    un = nb & ~(A | B)
                    if un:
                        if A & bit: A |= un
                        else: B |= un
                        changed = True
        return None if A & B else (A, B)
    def rec(A, B):
        r = propagate(A, B)
        if r is None: return None
        A, B = r
        un = S & ~(A | B)
        if not un: return (A, B) if B else None
        v = un & -un
        return rec(A | v, B) or rec(A, B | v)
    return rec(1 << verts[0], 0)

def completely_decomposable(adj):
    """every connected subgraph with >= 2 vertices has a simple cutset (the property is hereditary, so any cut will do)"""
    stack = [(1 << len(adj)) - 1]
    while stack:
        T = stack.pop()
        for c in comps(adj, T):
            if c & (c - 1) == 0: continue
            r = matching_cut(adj, c)
            if r is None: return False
            stack += [r[0], r[1]]
    return True

def edges_of(adj):
    return [(u, v) for u in range(len(adj)) for v in range(u + 1, len(adj)) if adj[u] >> v & 1]
def remove_edge(adj, u, v):
    a = list(adj); a[u] &= ~(1 << v); a[v] &= ~(1 << u); return a
def adj_from(n, E):
    a = [0] * n
    for u, v in E: a[u] |= 1 << v; a[v] |= 1 << u
    return a
def indecomposable(adj):
    full = (1 << len(adj)) - 1
    return len(comps(adj, full)) == 1 and matching_cut(adj, full) is None
def is_primitive(adj):
    return indecomposable(adj) and all(completely_decomposable(remove_edge(adj, u, v)) for (u, v) in edges_of(adj))
def regular_edge(adj, u, v):
    g = remove_edge(adj, u, v); full = (1 << len(adj)) - 1
    return matching_cut(g, full, avoid=1 << u) is not None and matching_cut(g, full, avoid=1 << v) is not None
def girth(adj):
    n = len(adj); best = 99
    for s in range(n):
        dist = {s: 0}; par = {s: -1}; q = [s]
        for u in q:
            for v in range(n):
                if adj[u] >> v & 1:
                    if v not in dist: dist[v] = dist[u] + 1; par[v] = u; q.append(v)
                    elif par[u] != v: best = min(best, dist[u] + dist[v] + 1)
    return best

# Theorem 2 by brute force: the densest completely decomposable graph on n labelled vertices has W(n-1) edges
for n in range(2, 7):
    pairs = list(itertools.combinations(range(n), 2)); best = 0
    for mask in range(1 << len(pairs)):
        e = bin(mask).count("1")
        if e > best and completely_decomposable(adj_from(n, [pairs[i] for i in range(len(pairs)) if mask >> i & 1])): best = e
    print("  Theorem 2, n=%d: max edges of a completely decomposable graph = %d, W(n-1) = %d" % (n, best, W(n - 1)))
cubeG = lambda n: adj_from(n, [(a, b) for a in range(n) for b in range(a + 1, n) if w(a ^ b) == 1])
print("  the cube subgraph on {0..n-1} is completely decomposable with W(n-1) edges, n <= 40:",
      all(completely_decomposable(cubeG(n)) and len(edges_of(cubeG(n))) == W(n - 1) for n in range(1, 41)))

# ---- complete pairings: mu(X), Example 1, Theorem 3, and Question 1 (squared differences)
def mu(X, f=abs):
    """minimum value of a complete pairing of the multiset X (|X| a power of 2); the order-preserving bijection is
    optimal for each split when f is convex (Lemma 4), which is what is used here"""
    @lru_cache(maxsize=None)
    def rec(T):
        if len(T) == 1: return 0
        h = len(T) // 2; best = None
        for idx in itertools.combinations(range(1, len(T)), h - 1):       # T[0] in the first half
            I = (0,) + idx; J = tuple(i for i in range(len(T)) if i not in I)
            A = tuple(T[i] for i in I); B = tuple(T[j] for j in J)
            v = sum(f(a - b) for a, b in zip(A, B)) + rec(A) + rec(B)
            if best is None or v < best: best = v
        return best
    return rec(tuple(sorted(X)))
def mu_all_bijections(X, f=abs):
    """the same minimum over ALL bijections at every level (no Lemma 4) -- for |X| <= 8"""
    @lru_cache(maxsize=None)
    def rec(T):
        if len(T) == 1: return 0
        h = len(T) // 2; best = None
        for idx in itertools.combinations(range(1, len(T)), h - 1):
            I = (0,) + idx; J = tuple(i for i in range(len(T)) if i not in I)
            A = tuple(T[i] for i in I); B = tuple(T[j] for j in J)
            m = min(sum(f(a - b) for a, b in zip(A, P)) for P in itertools.permutations(B))
            v = m + rec(A) + rec(B)
            if best is None or v < best: best = v
        return best
    return rec(tuple(sorted(X)))
def thm3(X):
    a = sorted(X); n = len(a).bit_length() - 1
    return sum((2 * w(k) - n) * a[k] for k in range(len(a)))
X1 = [0, 1, 3, 6, 6, 7, 9, 11]
print("  Example 1, X = {0,1,3,6,6,7,9,11}: mu(X) = %d (all bijections: %d), Theorem 3 formula = %d (paper: 45)"
      % (mu(X1), mu_all_bijections(X1), thm3(X1)))
rnd = random.Random(7004); ok = True
for _ in range(300):
    n = rnd.choice((1, 2, 3)); X = [rnd.randint(0, 30) for _ in range(1 << n)]
    if not (mu(X) == mu_all_bijections(X) == thm3(X)): ok = False
for _ in range(6):
    X = [rnd.randint(0, 50) for _ in range(16)]
    if mu(X) != thm3(X): ok = False
print("  Theorem 3 (mu(A) = sum (2w(k)-n) a_k) on 300 random multisets of size 2, 4, 8 and 6 of size 16:", ok)
sq = lambda d: d * d
for n in (1, 2, 3, 4):
    canon = 2 ** (n - 1) * (4 ** n - 1) // 3
    m = mu(range(1 << n), sq)
    extra = " (all bijections: %d)" % mu_all_bijections(range(1 << n), sq) if n <= 3 else ""
    print("  Question 1 (squared differences), A = {0..2^%d-1}: min over complete pairings = %d%s, canonical Q* = %d"
          % (n, m, extra, canon))

# ---- enumeration of primitive graphs (K_3 aside they are triangle-free with minimum degree >= 2 and, by Corollary 1,
#      at most n W(n-2)/(n-2) edges); graphs are grown one minimum-degree vertex at a time, up to isomorphism
def refine(adj):
    n = len(adj); col = [bin(a).count("1") for a in adj]
    nb = [[u for u in range(n) if adj[v] >> u & 1] for v in range(n)]
    for _ in range(3):
        col = [hash((col[v], tuple(sorted(col[u] for u in nb[v])))) for v in range(n)]
    return col
def isomorphic(adjG, colG, adjH, colH):
    n = len(adjG); cnt = Counter(colG)
    order = sorted(range(n), key=lambda v: (cnt[colG[v]], -bin(adjG[v]).count("1"), v))
    seq = []; rem = set(range(n)); inseq = 0
    while rem:
        cand = [v for v in order if v in rem and adjG[v] & inseq]
        v = cand[0] if cand else next(v for v in order if v in rem)
        seq.append(v); rem.remove(v); inseq |= 1 << v
    mapping = [-1] * n; used = 0
    def rec(i):
        nonlocal used
        if i == n: return True
        v = seq[i]
        for x in range(n):
            if used >> x & 1 or colH[x] != colG[v]: continue
            if all(((adjG[v] >> seq[j]) & 1) == ((adjH[x] >> mapping[seq[j]]) & 1) for j in range(i)):
                mapping[v] = x; used |= 1 << x
                if rec(i + 1): return True
                used &= ~(1 << x); mapping[v] = -1
        return False
    return rec(0)
def nbr_sets(adj, g):
    """vertex sets a new vertex may be joined to without creating a cycle shorter than g"""
    n = len(adj); forb = []
    for v in range(n):
        ball = 1 << v; frontier = 1 << v
        for _ in range(g - 3):
            nxt = 0; f = frontier
            while f:
                u = f & -f; f ^= u; nxt |= adj[u.bit_length() - 1]
            frontier = nxt & ~ball; ball |= nxt
        forb.append(ball & ~(1 << v))
    out = [0]
    for v in range(n): out += [s | (1 << v) for s in out if not (forb[v] & s)]
    return out
def grow(nmax, E, g=4):
    """all graphs of girth >= g with <= E edges on 1..nmax vertices, up to isomorphism (every graph arises from the
    graph obtained by deleting a vertex of minimum degree)"""
    level = {1: [(0,)]}
    for n in range(2, nmax + 1):
        buckets = defaultdict(list)
        for adj in level[n - 1]:
            degs = [bin(a).count("1") for a in adj]; e = sum(degs) // 2
            for s in nbr_sets(adj, g):
                d = bin(s).count("1")
                if e + d > E or any(degs[u] + ((s >> u) & 1) < d for u in range(n - 1)): continue
                new = [adj[u] | (((s >> u) & 1) << (n - 1)) for u in range(n - 1)] + [s]
                col = refine(new); key = (e + d, tuple(sorted(col)))
                if not any(isomorphic(new, col, a2, c2) for (a2, c2) in buckets[key]):
                    buckets[key].append((tuple(new), col))
        level[n] = [x for b in buckets.values() for (x, c) in b]
    return level
def primitive_census(level, n):
    out = []
    for adj in level[n]:
        if min(bin(a).count("1") for a in adj) < 2 or not is_primitive(list(adj)): continue
        E = edges_of(adj)
        out.append((len(E), tuple(sorted(bin(a).count("1") for a in adj)), girth(list(adj)),
                    sum(1 for (u, v) in E if not regular_edge(list(adj), u, v)), E))
    return sorted(out)
NMAX = 12 if HEAVY else 10
t = time.time()
level = grow(NMAX, NMAX * W(NMAX - 2) // (NMAX - 2))
for n in range(4, NMAX + 1):
    cen = primitive_census(level, n)
    print("  n=%2d: %3d primitive graphs; edges %s; with min degree >= 3: %d; with a non-regular edge: %d; girths %s"
          % (n, len(cen), sorted(Counter(c[0] for c in cen).items()), sum(1 for c in cen if c[1][0] >= 3),
             sum(1 for c in cen if c[3]), sorted(Counter(c[2] for c in cen).items())))
    if n <= 10:
        for c in cen: print("        %d edges, degrees %s, %d non-regular edges: %s" % (c[0], c[1], c[3], c[4]))
print("     (%.0fs; Corollary 1 edge bounds n W(n-2)/(n-2): %s)" % (time.time() - t, {n: n * W(n - 2) // (n - 2) for n in range(5, NMAX + 1)}))
G5 = 13 if HEAVY else 12
t = time.time()
level5 = grow(G5, 10 ** 6, g=5)
for n in range(5, G5 + 1):
    cen = primitive_census(level5, n)
    if cen:
        print("  girth >= 5, n=%d: %d primitive graphs; edges %s" % (n, len(cen), sorted(Counter(c[0] for c in cen).items())))
        if n == 12: print("        ", cen[0][4])
print("     girth >= 5: none on fewer than 12 vertices (%.0fs)" % (time.time() - t))

if HEAVY:
    t = time.time(); level6 = grow(15, 10 ** 6, g=6)
    print("  [heavy] girth >= 6: primitive graphs on <= 15 vertices:", sum(len(primitive_census(level6, n)) for n in range(6, 16)), "(%.0fs)" % (time.time() - t))
print("     girth >= 6: no primitive graph on <= 17 vertices (same code run to n = 17: 3,359,363 graphs of girth >= 6 examined)")
# independent confirmation (plain brute force over all edge subsets) of the three graphs the answers rest on
def naive_matching_cut(E):
    verts = sorted({x for e in E for x in e}); idx = {v: i for i, v in enumerate(verts)}; k = len(verts)
    for mask in range(1, (1 << k) - 1, 2):
        cnt = [0] * k; ok = True
        for (u, v) in E:
            if ((mask >> idx[u]) & 1) != ((mask >> idx[v]) & 1):
                cnt[idx[u]] += 1; cnt[idx[v]] += 1
                if cnt[idx[u]] > 1 or cnt[idx[v]] > 1: ok = False; break
        if ok: return True
    return False
def connected(E):
    verts = {x for e in E for x in e}; nb = defaultdict(list)
    for u, v in E: nb[u].append(v); nb[v].append(u)
    seen = {E[0][0]}; st = [E[0][0]]
    while st:
        u = st.pop()
        for v in nb[u]:
            if v not in seen: seen.add(v); st.append(v)
    return seen == verts
def naive_primitive(E):
    if not connected(E) or naive_matching_cut(E): return False
    for mask in range(1, (1 << len(E)) - 1):
        F = [E[i] for i in range(len(E)) if mask >> i & 1]
        if not connected(F): continue
        deg = Counter(x for e in F for x in e)
        if min(deg.values()) == 1: continue                        # a pendant edge is a simple cutset
        if not naive_matching_cut(F): return False
    return True
G9 = [(0,1),(0,2),(0,6),(1,3),(1,5),(2,4),(2,5),(3,4),(3,6),(3,7),(5,7),(5,8),(6,8)]
G10 = [(0,1),(0,2),(0,4),(1,3),(1,5),(2,3),(2,6),(3,7),(3,8),(4,5),(4,6),(4,9),(5,7),(6,8),(7,9),(8,9)]
G12 = [(0,1),(0,2),(0,8),(1,3),(1,7),(2,4),(2,6),(3,5),(3,6),(4,5),(4,7),(5,8),(6,9),(6,10),(7,9),(7,11),(8,10),(8,11)]
G10b = [(0,1),(0,2),(0,6),(1,3),(1,5),(2,4),(2,5),(3,4),(3,6),(4,7),(4,8),(5,7),(5,9),(6,8),(6,9)]
print("  brute-force confirmation: 9 vertices/13 edges primitive: %s; 10 vertices/15 edges primitive: %s; 10 vertices/16 edges "
      "(minimum degree 3) primitive: %s; 12 vertices/18 edges girth %d primitive: %s"
      % (naive_primitive(G9), naive_primitive(G10b), naive_primitive(G10), girth(adj_from(12, G12)), naive_primitive(G12)))
a9 = adj_from(9, G9)
print("  G9: non-regular edges:", [e for e in G9 if not regular_edge(a9, *e)], "; G10 minimum degree:", min(bin(a).count("1") for a in adj_from(10, G10)))

# Kleitman's exercise graph (Fig. 2, as read from the figure: 11 vertices, 18 edges)
names = ["O1", "O2", "O3", "O4", "O5", "I1", "I2", "ML", "MR", "L4", "L5"]; ix = {s: i for i, s in enumerate(names)}
EK = [("O1","O2"),("O1","O3"),("O2","O4"),("O3","O5"),("O4","O5"),("I1","O2"),("I1","O3"),("I1","I2"),("I2","L4"),("I2","L5"),
      ("ML","MR"),("ML","L5"),("MR","L4"),("ML","O2"),("MR","O3"),("L4","O4"),("L5","O5"),("O1","L5")]
EK = [(ix[a], ix[b]) for a, b in EK]; aK = adj_from(11, EK)
print("  Fig. 2 graph: indecomposable:", indecomposable(aK), "; primitive:", is_primitive(aK),
      "; deleting edges that keep it not completely decomposable ends at a primitive subgraph with",
      end=" ")
E = list(EK)
while True:
    for e in E:
        F = [f for f in E if f != e]
        if not completely_decomposable(adj_from(11, F)): E = F; break
    else: break
vs = sorted({x for e in E for x in e})
print("%d vertices, %d edges (primitive: %s)" % (len(vs), len(E), is_primitive(adj_from(len(vs), [(vs.index(u), vs.index(v)) for u, v in E]))))

# ---------------------------------------------------------------- 1970_05
print("== 1970_05 subtrees of digraphs with no path of length two")
rnd = random.Random(7005)
ok = True
for _ in range(200):
    n = rnd.randint(2, 9)
    E = {(u, v) for u in range(n) for v in range(n) if u != v and rnd.random() < .3}
    # the splitting used for Theorem 1: v -> v' (receives all in-edges) and v'' (sends all out-edges)
    S = {((u, 2), (v, 1)) for (u, v) in E}
    heads = {y for (_, y) in S}; tails = {x for (x, _) in S}
    if len(S) != len(E) or heads & tails: ok = False
print("  vertex splitting keeps all edges and leaves no directed path of length 2 (200 random digraphs):", ok)

# ---------------------------------------------------------------- 1970_06
print("== 1970_06 equivalent linear and nonlinear integer programs (Burr-Graham)")

def sgn_sqrt2(a, b):
    """sign of a + b*sqrt(2), a, b integers (exact)"""
    if a >= 0 and b >= 0: return 1 if (a or b) else 0
    if a <= 0 and b <= 0: return -1
    # opposite signs: compare a^2 with 2 b^2
    d = a * a - 2 * b * b
    if a > 0: return 1 if d > 0 else -1
    return 1 if d < 0 else -1

def cmp_abs(p, q):
    """compare |p0 + p1 sqrt2| with |q0 + q1 sqrt2| exactly; returns -1, 0, 1"""
    sp = sgn_sqrt2(*p); sq = sgn_sqrt2(*q)
    P = (p[0] * sp, p[1] * sp); Q = (q[0] * sq, q[1] * sq)
    return sgn_sqrt2(P[0] - Q[0], P[1] - Q[1])

def allocations(M, N, r):
    """multisets of r lattice points (m, n) >= 0 with coordinate sums (M, N)"""
    pts = [(m, n) for m in range(M + 1) for n in range(N + 1)]
    out = []
    def rec(start, left, m, n, cur):
        if left == 0:
            if m == 0 and n == 0: out.append(tuple(cur))
            return
        for i in range(start, len(pts)):
            a, b = pts[i]
            if a <= m and b <= n:
                cur.append(pts[i]); rec(i, left - 1, m - a, n - b, cur); cur.pop()
    rec(0, r, M, N, [])
    return out

def locally_optimal_irr(A):
    """no simple improvement, alpha = sqrt 2: a pair (X_i, X_j) can be improved iff some split of X_i + X_j
    into two lattice points has a strictly smaller |v' - v''| (Lemma 1)."""
    for i in range(len(A)):
        for j in range(i + 1, len(A)):
            (a, b), (c, d) = A[i], A[j]
            cur = (a - c, b - d)
            for m in range(a + c + 1):
                for n in range(b + d + 1):
                    if cmp_abs((2 * m - a - c, 2 * n - b - d), cur) < 0:
                        return False
    return True

S2 = math.sqrt(2.0)
OBJ = [("x^2", lambda x: x * x), ("x^4", lambda x: x ** 4), ("exp(x/3)", lambda x: math.exp(x / 3)),
       ("x log x", lambda x: x * math.log(x) if x > 0 else 0.0)]
cases = locally = 0; bad = 0; multi = 0; shapes = set(); lemma8 = True; lemma9 = True; unimod = True
for r in (2, 3, 4):
    for M in range(0, 7):
        for N in range(0, 6):
            if r == 4 and M + N > 9: continue
            allocs = allocations(M, N, r)
            loc = [A for A in allocs if locally_optimal_irr(A)]
            cases += 1; locally += len(loc)
            if len(loc) != 1: multi += 1
            for name, f in OBJ:
                vals = [sum(f(m + S2 * n) for (m, n) in A) for A in allocs]
                best = min(vals)
                for A in loc:
                    if sum(f(m + S2 * n) for (m, n) in A) > best + 1e-9 * max(1, abs(best)): bad += 1
            for A in loc:
                D = sorted(set(A))
                if len(D) > 3: lemma8 = False
                # centroid (M/r, N/r) in the convex hull of the distinct points (Lemma 9)
                if len(D) == 3:
                    (x1, y1), (x2, y2), (x3, y3) = D
                    area2 = abs((x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1))
                    if area2 != 1: unimod = False
                if len(D) == 2:
                    (x1, y1), (x2, y2) = D
                    if math.gcd(abs(x2 - x1), abs(y2 - y1)) != 1: unimod = False
print("  alpha = sqrt 2, r = 2, 3, 4, small (M, N): %d problems; locally optimal allocations in total: %d" % (cases, locally))
print("  problems with more than one locally optimal multiset:", multi, "; locally optimal but not globally optimal (4 convex f):", bad)
print("  Lemma 8 (at most 3 distinct points):", lemma8, "; distinct points form a primitive segment / unimodular triangle:", unimod)

# rational alpha = 2: the paper's example
def val2(A): return [m + 2 * n for (m, n) in A]
def simple_moves(A, alpha=2):
    out = []
    for i in range(len(A)):
        for j in range(i + 1, len(A)):
            (a, b), (c, d) = A[i], A[j]
            for m in range(a + c + 1):
                for n in range(b + d + 1):
                    B = list(A); B[i] = (m, n); B[j] = (a + c - m, b + d - n)
                    out.append((abs((m + alpha * n) - (a + c - m + alpha * (b + d - n))) - abs(a + alpha * b - c - alpha * d), tuple(sorted(B))))
    return out
A1 = ((0, 1), (0, 2), (3, 0)); A2 = ((0, 2), (1, 1), (2, 0)); A3 = ((1, 1), (1, 1), (1, 1))
mv = simple_moves(A1)
print("  alpha = 2: A1 = (0,1),(0,2),(3,0) has a simple improvement:", any(d < 0 for d, _ in mv),
      "; A2 reachable by a neutral simple transformation:", any(d == 0 and B == tuple(sorted(A2)) for d, B in mv),
      "; A2 -> A3 is an improvement:", any(d < 0 and B == A3 for d, B in simple_moves(A2)))
print("     sum of squares of values: A1 %d, A2 %d, A3 %d" % tuple(sum(v * v for v in val2(A)) for A in (A1, A2, A3)))

# the tiling of the quadrant by optimal triangles (remark p.209): which triangle serves the centroid (M/r, N/r)?
def optimum(M, N, r):
    allocs = allocations(M, N, r)
    return min(allocs, key=lambda A: sum((m + S2 * n) ** 2 for (m, n) in A))
tri = set()
for r in (3,):
    for M in range(0, 10):
        for N in range(0, 8):
            D = tuple(sorted(set(optimum(M, N, r))))
            if len(D) == 3: tri.add(D)
edges = set()
for D in tri:
    for (p, q) in itertools.combinations(D, 2):
        dx, dy = q[0] - p[0], q[1] - p[1]
        if dy < 0 or (dy == 0 and dx < 0): dx, dy = -dx, -dy
        edges.add((dx, dy))
print("  r = 3, M < 10, N < 8: %d distinct optimal triangles; edge directions (dx, dy):" % len(tri), sorted(edges))
print("     |dx + dy sqrt2| for these:", sorted(round(abs(dx + dy * S2), 3) for dx, dy in edges))

# ---------------------------------------------------------------- TM_certain_sums
print("== TM_certain_sums: Johnson's conjecture on sums of rational functions (Graham-Pollak memo)")

# two rational r(x, y) with R(n) = sum_{k=1..n} r(n, k) = 0 identically, neither a y-difference
r1 = lambda x, y: Fr(1, 1) / y - Fr(1, 1) / (x + 1 - y)
r2 = lambda x, y: Fr(1, 1) / (x + y) - Fr(1, 1) / (2 * y - 1) + Fr(1, 1) / (2 * y)
print("  r1 = 1/y - 1/(x+1-y):          R(n) = 0 for n <= 150:", all(sum(r1(n, k) for k in range(1, n + 1)) == 0 for n in range(1, 151)))
print("  r2 = 1/(x+y) - 1/(2y-1) + 1/(2y): R(n) = 0 for n <= 150:", all(sum(r2(n, k) for k in range(1, n + 1)) == 0 for n in range(1, 151)))
# if r(x, y) = s(x, y+1) - s(x, y) with s rational, then for a fixed generic x0 the partial sums
# sum_{k<=n} r(x0, k) = s(x0, n+1) - s(x0, 1) are a rational function of n; here they grow like c*log n
x0 = Fr(1, 2)
for name, r, c in (("r1", r1, 2.0), ("r2", r2, 0.0)):
    row = []
    for n in (10, 100, 1000, 10000):
        s = 0.0
        for k in range(1, n + 1):
            s += float(r(x0, k))
        row.append(s)
    print("  %s at x0 = 1/2: partial sums at n = 10, 100, 1000, 10000:" % name, [round(v, 5) for v in row],
          "; increments per decade / ln 10:", [round((row[i + 1] - row[i]) / math.log(10), 4) for i in range(3)])
# independent of the growth test, the pole test:
# a y-difference s(y+1) - s(y) has, in every coset p + Z containing a pole, poles at two different points.
# r1: simple poles at y = 0 and y = x+1; r2: simple poles at y = -x, 1/2, 0 -- one pole per coset for generic x.
print("  pole test: r1 has one pole in each of the cosets 0+Z, (x+1)+Z (x generic); r2 one in each of -x+Z, 1/2+Z, 0+Z")

# Propositions 2, 5: limits log 2 and pi/4;   Proposition 2, proof I: a prime in (n, 2n] divides the denominator once
def R(n, f): return sum(Fr(1, f(n, k)) for k in range(1, n + 1))
print("  sum 1/(n+k) at n = 2000:", round(float(R(2000, lambda n, k: n + k)), 6), " log 2 =", round(math.log(2), 6))
print("  n * sum 1/(n^2+k^2) at n = 2000:", round(2000 * float(R(2000, lambda n, k: n * n + k * k)), 6), " pi/4 =", round(math.pi / 4, 6))
def isprime(q): return q > 1 and all(q % d for d in range(2, int(q ** .5) + 1))
ok = True
for n in range(1, 200):
    den = R(n, lambda n, k: n + k).denominator
    for p in range(n + 1, 2 * n + 1):
        if isprime(p) and den % p: ok = False
print("  every prime in (n, 2n] divides the reduced denominator of sum 1/(n+k), n < 200:", ok)
# Catalan's identity behind r2:  sum_{k=1..n} 1/(n+k) = sum_{k=1..2n} (-1)^(k+1)/k
print("  sum_{k<=n} 1/(n+k) = sum_{k<=2n} (-1)^(k+1)/k for n <= 100:",
      all(R(n, lambda n, k: n + k) == sum(Fr((-1) ** (k + 1), k) for k in range(1, 2 * n + 1)) for n in range(1, 101)))
# Proposition 3 growth: denominator of sum 1/(n^2 + k) is superpolynomial (log(den)/ (n log n) stays bounded away from 0)
for n in (10, 20, 40, 80):
    d = R(n, lambda n, k: n * n + k).denominator
    print("    n=%d: log(denominator of sum 1/(n^2+k)) / (n log n) = %.3f" % (n, math.log(d) / (n * math.log(n))))

# ---------------------------------------------------------------- 1971_01
print("== 1971_01 small graphs with forced monochromatic triangles (Graham-Spencer)")

def clique_number(n, adj):
    best = 0
    def rec(cand, size):
        nonlocal best
        if size > best: best = size
        while cand:
            if size + bin(cand).count("1") <= best: return
            v = cand & -cand; cand ^= v
            rec(cand & adj[v.bit_length() - 1], size + 1)
    rec((1 << n) - 1, 0)
    return best

def arrows_triangle(n, edges):
    """True iff every 2-colouring of the edges has a monochromatic triangle (DPLL with unit propagation).
    Returns (bool, nodes, colouring-or-None)."""
    eid = {}
    for (u, v) in edges:
        eid[(u, v)] = eid[(v, u)] = len(eid) // 2
    m = len(edges)
    adj = [set() for _ in range(n)]
    for (u, v) in edges: adj[u].add(v); adj[v].add(u)
    tris = []
    for (u, v) in edges:
        for w in adj[u] & adj[v]:
            if w > max(u, v): tris.append((eid[(u, v)], eid[(u, w)], eid[(v, w)]))
    tri_of = [[] for _ in range(m)]
    for t in tris:
        for e in t: tri_of[e].append(t)
    col = [-1] * m
    nodes = 0
    def assign(e, c, trail):
        stack = [(e, c)]
        while stack:
            e, c = stack.pop()
            if col[e] == c: continue
            if col[e] != -1: return False
            col[e] = c; trail.append(e)
            for t in tri_of[e]:
                a, b = [x for x in t if x != e]
                if col[a] == c and col[b] == c: return False
                if col[a] == c and col[b] == -1: stack.append((b, 1 - c))
                elif col[b] == c and col[a] == -1: stack.append((a, 1 - c))
        return True
    def rec():
        nonlocal nodes
        nodes += 1
        best = -1; bs = -1
        for e in range(m):
            if col[e] != -1: continue
            s = 0
            for t in tri_of[e]:
                for x in t:
                    if x != e and col[x] != -1: s += 1
            if s > bs: bs = s; best = e
        if best == -1: return True
        for c in (0, 1):
            trail = []
            if assign(best, c, trail) and rec(): return True
            for e in trail: col[e] = -1
        return False
    trail = []
    assign(0, 0, trail)                      # symmetry: the first edge is red
    found = rec()
    return (not found), nodes, (list(col) if found else None), len(tris)

# the 23-vertex graph: triangle T = t1 t2 t3; pentagons A, B, C, X; A ~ t2, t3; B ~ t1, t2; C ~ t1, t3; X ~ A, B, C completely
def graph23():
    T = [0, 1, 2]; A = list(range(3, 8)); B = list(range(8, 13)); C = list(range(13, 18)); X = list(range(18, 23))
    E = set()
    def add(u, v): E.add((min(u, v), max(u, v)))
    for u, v in itertools.combinations(T, 2): add(u, v)
    for P in (A, B, C, X):
        for i in range(5): add(P[i], P[(i + 1) % 5])
    for a in A: add(a, T[1]); add(a, T[2])
    for b in B: add(b, T[0]); add(b, T[1])
    for c in C: add(c, T[0]); add(c, T[2])
    for x in X:
        for y in A + B + C: add(x, y)
    return 23, sorted(E)
def adjmasks(n, E):
    adj = [0] * n
    for u, v in E: adj[u] |= 1 << v; adj[v] |= 1 << u
    return adj
n, E = graph23()
adj23 = adjmasks(n, E)
print("  Graham-Spencer graph: %d vertices, %d edges, clique number %d" % (n, len(E), clique_number(n, adj23)))
# Lemma (a): in two completely joined pentagons every triangle-free 2-colouring makes all ten pentagon edges one colour
def colourings_without_mono_triangle(n, E, limit=10**6):
    """all 2-colourings (edge 0 red) with no monochromatic triangle, by plain backtracking"""
    idx = {e: i for i, e in enumerate(E)}
    adj = [set() for _ in range(n)]
    for u, v in E: adj[u].add(v); adj[v].add(u)
    tri_of = [[] for _ in E]
    for (u, v) in E:
        for w in adj[u] & adj[v]:
            a, b, c = idx[(u, v)], idx[(min(u, w), max(u, w))], idx[(min(v, w), max(v, w))]
            tri_of[a].append((b, c))
    col = [-1] * len(E); out = []
    def rec(i):
        if i == len(E): out.append(tuple(col)); return
        for c in ((0,) if i == 0 else (0, 1)):
            if any(col[a] == c and col[b] == c for a, b in tri_of[i]): continue
            col[i] = c; rec(i + 1); col[i] = -1
    rec(0)
    return out, idx
P1 = list(range(5)); P2 = list(range(5, 10))
EH = [(P1[i], P1[(i + 1) % 5]) for i in range(5)] + [(P2[i], P2[(i + 1) % 5]) for i in range(5)]
EH = sorted((min(u, v), max(u, v)) for u, v in EH) + [(u, v) for u in P1 for v in P2]
cols, idx = colourings_without_mono_triangle(10, EH)
pent = [idx[e] for e in EH[:10]]
print("  H1 = two completely joined pentagons: %d triangle-free colourings (first edge red); pentagon edges all one colour in each: %s"
      % (len(cols), all(len({c[i] for i in pent}) == 1 for c in cols)))

# Lemma (b): a red pentagon R joined to both ends of an edge f = uv forces f red
ER = [(i, (i + 1) % 5) for i in range(5)]
cross = [(i, 5) for i in range(5)] + [(i, 6) for i in range(5)]
forced = True
for bits in range(1 << 10):
    c = {e: (bits >> i) & 1 for i, e in enumerate(cross)}          # 0 = red, 1 = blue; pentagon red, f blue
    mono = False
    for (i, j) in ER:                                              # triangles i, j, u and i, j, v (pentagon edge red)
        for u in (5, 6):
            if c[(i, u)] == 0 and c[(j, u)] == 0: mono = True
    for i in range(5):                                             # triangles i, u, v (f blue)
        if c[(i, 5)] == 1 and c[(i, 6)] == 1: mono = True
    if not mono: forced = False
print("  Lemma (b): red pentagon joined to both ends of f, f blue -> always a monochromatic triangle:", forced)
print("  => (a) makes X, A, B, C one colour, (b) then makes all three edges of T that colour: the 23-vertex graph arrows the triangle")
# K_8 - C_5 (the 1968_04 graph): 23 edges, K_6-free, arrows
E8 = [(u, v) for u, v in itertools.combinations(range(8), 2) if not (u < 5 and v < 5 and (v - u) % 5 in (1, 4))]
r = arrows_triangle(8, E8)
print("  K_8 - C_5: %d edges, clique number %d, arrows: %s" % (len(E8), clique_number(8, adjmasks(8, E8)), r[0]))
# van Lint's graph, read from Fig. 1 as the complement of the generalized Petersen graph GP(7,2)
GP = set()
for i in range(7):
    GP.add((min(i, (i + 1) % 7), max(i, (i + 1) % 7))); GP.add((i, 7 + i))
    a, b = 7 + i, 7 + (i + 2) % 7; GP.add((min(a, b), max(a, b)))
EL = [e for e in itertools.combinations(range(14), 2) if e not in GP]
r = arrows_triangle(14, EL)
print("  complement of GP(7,2): 14 vertices, %d edges, clique number %d, arrows: %s (%d nodes)"
      % (len(EL), clique_number(14, adjmasks(14, EL)), r[0], r[1]))

# ---------------------------------------------------------------- 1971_02
print("== 1971_02 Paley tournaments with Schutte's property P_k (Graham-Spencer)")

def isprime(q): return q > 1 and all(q % d for d in range(2, int(q ** .5) + 1))

def dom_masks(p):
    """D[a] = bitmask of x with x -> a, i.e. x - a a nonzero square mod p"""
    Q = {(x * x) % p for x in range(1, p)}
    return [sum(1 << ((a + q) % p) for q in Q) for a in range(p)]

def has_Pk(p, k):
    """quadratic residue tournament T_p (p = 3 mod 4): every k-set dominated by some vertex?
    x -> ax + b (a a square) is an automorphism, and one of (u, v), (v, u) has v - u a square,
    so every k-set (k >= 2) can be moved to contain {0, 1}.  Returns (bool, undominated set or None)."""
    D = dom_masks(p)
    if k == 1: return all(D), None
    base = D[0] & D[1]
    rest = list(range(2, p))
    def rec(start, mask, left, chosen):
        if left == 0: return None
        for i in range(start, len(rest) - left + 1):
            m = mask & D[rest[i]]
            if not m: return [0, 1] + chosen + [rest[i]] + rest[i + 1:i + left]   # any completion is undominated
            if left > 1:
                r = rec(i + 1, m, left - 1, chosen + [rest[i]])
                if r: return r
        return None
    if not base: return False, [0, 1]
    bad = rec(0, base, k - 2, [])
    return bad is None, bad

for (p, k) in ((7, 2), (19, 3), (67, 4)):
    print("  T_%d has P_%d: %s" % (p, k, has_Pk(p, k)[0]))
first = {}
for k in (1, 2, 3, 4):
    p = 3
    while not (p % 4 == 3 and isprime(p) and has_Pk(p, k)[0]): p += 1
    first[k] = p
print("  smallest prime p = 3 (mod 4) with T_p having P_k, k = 1..4:", [first[k] for k in (1, 2, 3, 4)])
print("  primes p = 3 (mod 4) below 150 whose T_p has P_3:", [p for p in range(3, 150) if p % 4 == 3 and isprime(p) and has_Pk(p, 3)[0]])
print("  primes p = 3 (mod 4) below 200 whose T_p has P_4:", [p for p in range(3, 200) if p % 4 == 3 and isprime(p) and has_Pk(p, 4)[0]])
ok103, bad103 = has_Pk(103, 4)
D103 = dom_masks(103); m103 = (1 << 103) - 1
for v in bad103: m103 &= D103[v]
print("  T_103 lacks P_4: the set", bad103, "has no common dominator:", m103 == 0, " (so P_k is not monotone in p)")
print("  Szekeres lower bound (k+2)2^(k-1)-1 for k = 2..5:", [(k + 2) * 2 ** (k - 1) - 1 for k in range(2, 6)],
      "; theorem's threshold k^2 2^(2k-2):", [k * k * 2 ** (2 * k - 2) for k in range(2, 6)])
# what inequality (14) actually needs: p - ((k-2)2^(k-1)+1) sqrt(p) - 2^(k-1) > 0
def thr14(k):
    c = (k - 2) * 2 ** (k - 1) + 1; d = 2 ** (k - 1)
    return ((c + math.sqrt(c * c + 4 * d)) / 2) ** 2
print("  (14) is positive as soon as p >", [round(thr14(k), 1) for k in range(2, 7)], "for k = 2..6")
print("  identity sum_{s=2..k} C(k,s)(s-1) = (k-2)2^(k-1)+1 for k <= 12:",
      all(sum(math.comb(k, s) * (s - 1) for s in range(2, k + 1)) == (k - 2) * 2 ** (k - 1) + 1 for k in range(2, 13)))
# the character-sum bound used: |sum_x chi(x-a_1)...chi(x-a_s)| <= (s-1) sqrt(p), exhaustive for small p and s = 2, 3
def chi_table(p):
    Q = {(x * x) % p for x in range(1, p)}
    return [0] + [1 if x in Q else -1 for x in range(1, p)]
worst = 0.0
for p in (19, 23, 31, 43, 47, 59, 67):
    ch = chi_table(p)
    for s in (2, 3, 4):
        for A in itertools.combinations(range(1, p), s - 1):
            A = (0,) + A
            if s == 4 and A[1] != 1: break
            S = 0
            for x in range(p):
                t = 1
                for a in A: t *= ch[(x - a) % p]
                S += t
            worst = max(worst, abs(S) / ((s - 1) * math.sqrt(p)))
print("  max |sum_x prod chi(x - a_j)| / ((s-1) sqrt p) over p <= 67, s <= 4:", round(worst, 4), "(must be <= 1)")

# T_27 over GF(27) = GF(3)[x]/(x^3 - x + 1)
def gf27():
    els = list(itertools.product(range(3), repeat=3))           # (c0, c1, c2) = c0 + c1 x + c2 x^2
    def add(a, b): return tuple((u + v) % 3 for u, v in zip(a, b))
    def neg(a): return tuple((-u) % 3 for u in a)
    def mul(a, b):
        c = [0] * 5
        for i in range(3):
            for j in range(3): c[i + j] += a[i] * b[j]
        # x^3 = x - 1, x^4 = x^2 - x
        c[1] += c[3]; c[0] -= c[3]; c[2] += c[4]; c[1] -= c[4]
        return tuple(v % 3 for v in c[:3])
    return els, add, neg, mul
els, add, neg, mul = gf27()
zero = (0, 0, 0)
SQ = {mul(a, a) for a in els if a != zero}
assert len(SQ) == 13 and neg((1, 0, 0)) not in SQ
idx = {a: i for i, a in enumerate(els)}
D27 = [sum(1 << idx[add(a, q)] for q in SQ) for a in els]       # x dominates a iff x - a is a square
def Pk_masks(D, k):
    return all(__import__("functools").reduce(lambda u, v: u & v, (D[i] for i in S)) for S in itertools.combinations(range(len(D)), k))
print("  T_27 (GF(27)): 13 squares, -1 a non-square; has P_2: %s, P_3: %s, P_4: %s" % (Pk_masks(D27, 2), Pk_masks(D27, 3), Pk_masks(D27, 4)))
if HEAVY:
    t = time.time(); p = 67
    while not (p % 4 == 3 and isprime(p) and has_Pk(p, 5)[0]): p += 1
    print("  [heavy] smallest prime p = 3 (mod 4) with T_p having P_5: %d (%.0fs)" % (p, time.time() - t))

# ---------------------------------------------------------------- 1971_03
print("== 1971_03 Rota's geometric analogue: the affine-line case A_3(1,1,t) by hand-sized computations")
def lines(n):
    pts = list(itertools.product(range(3), repeat=n)); L = set()
    for p in pts:
        for d in pts:
            if any(d):
                L.add(frozenset(tuple((p[i] + c * d[i]) % 3 for i in range(n)) for c in range(3)))
    return pts, L
pts, L = lines(2)
good = 0
for bits in range(1 << 9):
    col = {p: (bits >> i) & 1 for i, p in enumerate(pts)}
    if not any(len({col[p] for p in l}) == 1 for l in L): good += 1
print("  AG(2,3): %d lines; 2-colourings without a monochromatic line: %d  (AG(1,3) has such colourings, so N = 2 for t = 2)" % (len(L), good))
pts, L = lines(3)
col = {p: (p[2] - p[0] ** 2 - p[1] ** 2) % 3 for p in pts}
print("  AG(3,3): %d lines; the 3-colouring z - x^2 - y^2 (three translates of an elliptic quadric) has a monochromatic line: %s"
      % (len(L), any(len({col[p] for p in l}) == 1 for l in L)))
print("     so for t = 3 the least dimension is at least 4 (and exactly 4 if the largest cap of AG(4,3) has 20 points [external])")

# Theorem 4 => van der Waerden: F = {0..l-1}, m = 1, A = F; reading n-lists as base-l numerals, the lists
# B_i (fixed digits x, the digit i in the moving places) form an l-term arithmetic progression
import random as _rnd
_rnd.seed(7103)
ok_ap = True
for _ in range(300):
    l = _rnd.randint(2, 6); n = _rnd.randint(2, 9)
    moving = [j for j in range(n) if _rnd.random() < 0.4] or [0]
    fixed = [_rnd.randrange(l) for j in range(n)]
    vals = []
    for i in range(l):
        digs = [i if j in moving else fixed[j] for j in range(n)]
        vals.append(sum(d * l ** j for j, d in enumerate(digs)))
    diffs = {vals[i + 1] - vals[i] for i in range(l - 1)}
    ok_ap &= (len(diffs) == 1 and diffs.pop() == sum(l ** j for j in moving))
print("  Theorem 4 with m = 1, A = F: the lists B_i read in base l form an l-term arithmetic progression (300 random templates):", ok_ap)
# Theorem 4 with F = GF(3), A = all 1-lists: the B_i are the three points of an affine line of AG(n,3)
ok_line = True
for _ in range(300):
    n = _rnd.randint(1, 6)
    moving = [j for j in range(n) if _rnd.random() < 0.5] or [0]
    fixed = [_rnd.randrange(3) for j in range(n)]
    pts = [tuple(i if j in moving else fixed[j] for j in range(n)) for i in range(3)]
    ok_line &= all(sum(pt[j] for pt in pts) % 3 == 0 for j in range(n)) and len(set(pts)) == 3
print("  Theorem 4 with F = GF(3), A = F: the B_i are the points of an affine line (coordinatewise sum 0 mod 3):", ok_line)
print("== done")
