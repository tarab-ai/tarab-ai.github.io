"""
Reader computations for batch 03 (1968_03, 1968_04, 1969_01, 1969_02, 1969_03, 1969_04, 1969_05, 1969_06, 1969_07, 1969_08).
Pure standard library.  Run:  python3 batch-03-checks.py      (about 40 seconds)
Every claim tagged [reader-computation] in the batch-03 notes is reproduced by a section below.

Sections
  1968_03  Plotkin-type bound: S for the Lee metric, positive semidefiniteness of (q_ij) for l^alpha,
         critical exponents alpha_k, identities (22), (24), small exhaustive d*(M, n)
  1968_04  K_8 - C_5: clique number, arrowing (3,3), minimality (7 vertices; all 8-vertex K_6-free graphs)
  1969_01  maximal transitive relations (Cor. 3), staircase form of maximal nilpotent subsemigroups (Thm 1'),
         maximal subsemigroups of small Rees matrix semigroups against Theorem 4, the 1 x 1 case
  1969_02  the anomaly example (12, 14, 16, 13, 15), LPT extremal family, Theorem 3 family, random tests,
         critical-path rule against the unproved bound 2 - 2/(n+1)
  1969_03  Corollary 3's hypothesis versus Rado's columns condition (one example)
  1969_04  the worked example, R_1 and R_2, fat polynomials in a coefficient box, sharpness of Corollary 2
  1969_05  n = 5, 6 exact values, Lemma 2 / Theorem 2 recursions, Theorem 3, FAILURE of the Theorem 4
         construction and a four-projection repair, Tables I-III arithmetic, Theorem 5 constant,
         complement codes (6 states / 5 variables; T*)
  1969_06  appendix: chord coverings (Theorem 1), partitions of GF(p)* (Theorem 2), perfect codes, MDS check
  1969_07  Stirling numbers, Tables 1 and 2, max-flow on the quotient graph, all levels for s <= 34
  1969_08  Lemmas 1, 2, Oler's inequality on random packings, D_4 points in a regular 4-simplex
"""

# ====================================================================================================
import itertools, math, random
from fractions import Fraction as Fr

# ---------------------------------------------------------------- 1968_03
print("== 1968_03 Plotkin-type bound for k-ary codes (Wyner-Graham)")

def lee(k, i, j):
    d = abs(i - j) % k
    return min(d, k - d)

def jacobi_min_eig(A):
    """smallest eigenvalue of a real symmetric matrix (cyclic Jacobi)."""
    n = len(A)
    A = [row[:] for row in A]
    for _ in range(100):
        off = sum(A[i][j] ** 2 for i in range(n) for j in range(n) if i != j)
        if off < 1e-22:
            break
        for p in range(n):
            for q in range(p + 1, n):
                if abs(A[p][q]) < 1e-300:
                    continue
                theta = (A[q][q] - A[p][p]) / (2 * A[p][q])
                t = (1 if theta >= 0 else -1) / (abs(theta) + math.sqrt(theta * theta + 1))
                c = 1 / math.sqrt(t * t + 1); s = t * c
                for r in range(n):
                    arp, arq = A[r][p], A[r][q]
                    A[r][p] = c * arp - s * arq; A[r][q] = s * arp + c * arq
                for r in range(n):
                    apr, aqr = A[p][r], A[q][r]
                    A[p][r] = c * apr - s * aqr; A[q][r] = s * apr + c * aqr
    return min(A[i][i] for i in range(n))

def qmatrix(k, alpha):
    d = lambda i, j: float(lee(k, i, j)) ** alpha if i != j else 0.0
    return [[d(0, i) + d(0, j) - d(i, j) for j in range(1, k)] for i in range(1, k)]

# row sums S of the Lee distance
print("  S(k) = row sum of Lee distance:", [(k, sum(lee(k, 0, j) for j in range(k))) for k in range(2, 11)])
print("  formula k^2/4 (even), (k^2-1)/4 (odd):", all(sum(lee(k, 0, j) for j in range(k)) == (k * k // 4) for k in range(2, 60)))
# Theorem 2: Q is nonnegative definite for 0 < alpha <= 1
worst = min(jacobi_min_eig(qmatrix(k, a)) for k in range(3, 14) for a in (0.1, 0.25, 0.5, 0.75, 0.9, 1.0))
print("  min eigenvalue of (q_ij) over k=3..13, alpha in {.1,...,1}: %.2e (>= 0 up to rounding)" % worst)
# critical exponent: largest alpha with Q >= 0
def crit(k):
    lo, hi = 1.0, 64.0
    if jacobi_min_eig(qmatrix(k, hi)) > -1e-9:
        return float('inf')
    for _ in range(50):
        mid = (lo + hi) / 2
        if jacobi_min_eig(qmatrix(k, mid)) >= -1e-10:
            lo = mid
        else:
            hi = mid
    return lo
print("  critical exponent alpha_k (Q psd iff alpha <= alpha_k):")
for k in range(3, 16):
    print("     k=%2d  alpha_k = %s" % (k, "inf" if crit(k) == float('inf') else "%.6f" % crit(k)))
# Fourier series (24): phi(t) = k/4 - sum_{n odd} 2k/(pi^2 n^2) cos(2 pi n t / k)
k = 7
for t in (0.0, 1.3, 3.5, 5.2):
    s = k / 4 - sum(2 * k / (math.pi ** 2 * n * n) * math.cos(2 * math.pi * n * t / k) for n in range(1, 200001, 2))
    phi = min(t % k, k - t % k)
    print("  (24) k=7 t=%.1f: series %.5f  phi(t) %.5f" % (t, s, phi))
# identity (22)
A_, B_ = 0.7, 2.1
print("  (22):", abs(math.sin(A_) ** 2 + math.sin(B_) ** 2 - math.sin(A_ - B_) ** 2
                    - (2 * math.sin(A_) ** 2 * math.sin(B_) ** 2 + 0.5 * math.sin(2 * A_) * math.sin(2 * B_))) < 1e-12)
# bound (4) attained: k=4, M=4, n=3
code = [(0, 0, 0), (2, 2, 0), (2, 0, 2), (0, 2, 2)]
dmin = min(sum(lee(4, a, b) for a, b in zip(u, v)) for u, v in itertools.combinations(code, 2))
print("  k=4,M=4,n=3: code", code, "min Lee distance", dmin, " bound kMn/4(M-1) =", Fr(4 * 4 * 3, 4 * 3))
# exhaustive d*(M,n) for tiny cases against the bound
def dstar(k, M, n):
    words = list(itertools.product(range(k), repeat=n))
    best = 0
    for c in itertools.combinations(words[1:], M - 1):   # may assume the zero word is in the code (translation)
        c = (words[0],) + c
        d = min(sum(lee(k, a, b) for a, b in zip(u, v)) for u, v in itertools.combinations(c, 2))
        best = max(best, d)
    return best
for (k, M, n) in [(4, 3, 2), (4, 4, 2), (5, 3, 2), (5, 5, 2), (5, 4, 2), (6, 3, 2), (3, 3, 3), (5, 5, 1)]:
    S = k * k // 4
    print("  d*(M=%d,n=%d) for k=%d: %d   bound SMn/k(M-1) = %s" % (M, n, k, dstar(k, M, n), Fr(S * M * n, k * (M - 1))))


# ====================================================================================================
import itertools, sys
sys.setrecursionlimit(10000)
print("== 1968_04 K_8 - C_5 arrows (3,3) and has no K_6")

def arrows33(n, edges):
    """True iff every 2-colouring of the edges has a monochromatic triangle."""
    edges = sorted(edges)
    col = {}
    adj = {v: set() for v in range(n)}
    for u, v in edges:
        adj[u].add(v); adj[v].add(u)
    def ok(u, v, c):
        for w in adj[u] & adj[v]:
            if col.get((min(u, w), max(u, w))) == c and col.get((min(v, w), max(v, w))) == c:
                return False
        return True
    def rec(i):
        if i == len(edges):
            return True          # found a colouring without monochromatic triangle
        u, v = edges[i]
        for c in ((0,) if i == 0 else (0, 1)):
            if ok(u, v, c):
                col[(u, v)] = c
                if rec(i + 1):
                    return True
                del col[(u, v)]
        return False
    return not rec(0)

def clique_number(n, edges):
    E = set(edges)
    best = 1
    for r in range(2, n + 1):
        if any(all((a, b) in E for a, b in itertools.combinations(S, 2)) for S in itertools.combinations(range(n), r)):
            best = r
        else:
            break
    return best

K = lambda n: [(i, j) for i in range(n) for j in range(i + 1, n)]
C5 = [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]
G = [e for e in K(8) if e not in C5]
print("  G = K8 - C5: edges", len(G), " clique number", clique_number(8, G), " arrows (3,3):", arrows33(8, G))
# 7 vertices: the maximal K6-free graphs are K7 - 2K2 and K7 - K3
for name, H in (("K7 - 2K2", [(0, 1), (2, 3)]), ("K7 - K3", [(0, 1), (1, 2), (0, 2)])):
    g = [e for e in K(7) if e not in H]
    print("  %s: clique number %d, arrows (3,3): %s" % (name, clique_number(7, g), arrows33(7, g)))
# 8 vertices: minimal edge sets H (containing edge 01 w.l.o.g.) meeting every 6-set, i.e. with vertex cover number >= 3
E8 = K(8)
inc = [sum(1 << i for i, e in enumerate(E8) if v in e) for v in range(8)]
def tau_ge3(mask):
    for u in range(8):
        r = mask & ~inc[u]
        if r == 0:
            return False
        for v in range(u + 1, 8):
            if r & ~inc[v] == 0:
                return False
    return True
minimal = {}
for size in range(1, 7):
    for rest in itertools.combinations(range(1, 28), size - 1):
        mask = 1
        for i in rest:
            mask |= 1 << i
        if tau_ge3(mask) and all(not tau_ge3(mask & ~(1 << i)) for i in (0,) + rest):
            H = [E8[i] for i in (0,) + rest]
            deg = tuple(sorted(sum(1 for e in H if v in e) for v in range(8)))
            minimal.setdefault((size, deg), H)
print("  minimal complements with vertex-cover number >= 3 (edges, degree sequence):", sorted(minimal))
for key, H in sorted(minimal.items()):
    g = [e for e in E8 if e not in H]
    print("    K8 - H, H =", H, ": clique number", clique_number(8, g), " arrows (3,3):", arrows33(8, g))
# minimality of K8 - C5: delete one edge from each of the three edge orbits
for name, e in (("edge inside the triangle {5,6,7}", (5, 6)), ("edge triangle-pentagon", (0, 5)), ("pentagram edge", (0, 2))):
    g = [x for x in G if x != e]
    print("    K8 - C5 minus one %s: arrows (3,3): %s" % (name, arrows33(8, g)))


# ====================================================================================================
import itertools, random
print("== 1969_01 0-simple semigroups and graphs")

# ---- Corollary 3: maximal (proper) transitive relations on U
def transitive(R, n):
    for a in range(n):
        for b in range(n):
            if R >> (a * n + b) & 1:
                for c in range(n):
                    if R >> (b * n + c) & 1 and not R >> (a * n + c) & 1:
                        return False
    return True
for n in range(2, 5):
    full = (1 << (n * n)) - 1
    trans = [R for R in range(full) if transitive(R, n)]          # proper transitive relations
    tset = sorted(trans, key=lambda R: -bin(R).count("1"))
    maximal = []
    for R in tset:
        if not any(M & R == R for M in maximal):
            maximal.append(R)
    pred = set()
    for V in range(1, (1 << n) - 1):
        R = full
        for v in range(n):
            for w in range(n):
                if V >> v & 1 and not V >> w & 1:
                    R &= ~(1 << (v * n + w))
        pred.add(R)
    print("  |U|=%d: %d proper transitive relations, %d maximal; equal to {UxU - Vx(U-V)}: %s (2^n-2 = %d)"
          % (n, len(trans), len(maximal), set(maximal) == pred, 2 ** n - 2))

# ---- Rees matrix semigroups M^0(A,B,G,C) with G = Z_g (g = 1 or 2); C is a |B| x |A| matrix, entries None or group elements
def make(C, g):
    nB, nA = len(C), len(C[0])
    els = [(x, a, b) for a in range(nA) for b in range(nB) for x in range(g)]
    idx = {e: i for i, e in enumerate(els)}
    prod = [[-1] * len(els) for _ in els]
    for i, (x, a, b) in enumerate(els):
        for j, (y, a2, b2) in enumerate(els):
            c = C[b][a2]
            if c is not None:
                prod[i][j] = idx[((x + c + y) % g, a, b2)]
    return els, idx, prod

def regular(C):
    return all(any(c is not None for c in row) for row in C) and all(any(row[a] is not None for row in C) for a in range(len(C[0])))

def subsemigroups(els, prod):
    """all subsemigroups as (mask of nonzero elements, contains_zero)."""
    m = len(els)
    out = []
    for X in range(1 << m):
        mem = [i for i in range(m) if X >> i & 1]
        hits_zero = False; closed = True
        for i in mem:
            pi = prod[i]
            for j in mem:
                p = pi[j]
                if p < 0:
                    hits_zero = True
                elif not X >> p & 1:
                    closed = False; break
            if not closed:
                break
        if closed:
            out.append((X, True))
            if not hits_zero and X:
                out.append((X, False))
    return out

# ---- Theorem 1': maximal nilpotent subsemigroups (trivial group: X is a set of H-classes (a,b))
def nilpotent(X, els, prod):
    cur = {i for i in range(len(els)) if X >> i & 1}
    base = set(cur)
    for _ in range(len(els) + 2):
        cur = {prod[i][j] for i in cur for j in base if prod[i][j] >= 0}
        if not cur:
            return True
    return False

def staircase(X, els, C):
    nB, nA = len(C), len(C[0])
    row = {a: frozenset(b for b in range(nB) if any(els[i] == (0, a, b) and X >> i & 1 for i in range(len(els)))) for a in range(nA)}
    vals = sorted(set(row.values()), key=len, reverse=True)
    if any(not (vals[i] > vals[i + 1]) for i in range(len(vals) - 1)) or vals[-1]:
        return False
    Ablocks = [[a for a in range(nA) if row[a] == v] for v in vals]
    Bblocks = [set(range(nB)) - vals[0]] + [vals[i - 1] - vals[i] for i in range(1, len(vals))]
    if any(not Bk for Bk in Bblocks):
        return False
    return all(C[b][a] is not None for Ak, Bk in zip(Ablocks, Bblocks) for a in Ak for b in Bk)

def chain_rows(C):
    sup = [frozenset(a for a, c in enumerate(row) if c is not None) for row in C]
    return all(s <= t or t <= s for s in sup for t in sup)

tested = bad = cor1 = 0
for nB, nA in ((1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 2), (3, 3)):
    for bits in itertools.product((None, 0), repeat=nA * nB):
        C = [list(bits[r * nA:(r + 1) * nA]) for r in range(nB)]
        if not regular(C):
            continue
        els, idx, prod = make(C, 1)
        subs = [X for X, z in subsemigroups(els, prod) if z and nilpotent(X, els, prod)]
        subs.sort(key=lambda X: -bin(X).count("1"))
        mx = []
        for X in subs:
            if not any(M & X == X for M in mx):
                mx.append(X)
        tested += 1
        if not all(staircase(X, els, C) for X in mx):
            bad += 1
        if (len(mx) == 1) != chain_rows(C):
            cor1 += 1
print("  Theorem 1' (staircase form of every maximal nilpotent subsemigroup): %d regular C up to 3x3 tested, %d failures" % (tested, bad))
print("  Corollary 1 (unique maximal nilpotent iff row supports of C form a chain): %d failures" % cor1)
# Brandt semigroup (C = identity): n! maximal nilpotent subsemigroups
for n in (2, 3):
    C = [[0 if i == j else None for j in range(n)] for i in range(n)]
    els, idx, prod = make(C, 1)
    subs = sorted((X for X, z in subsemigroups(els, prod) if z and nilpotent(X, els, prod)), key=lambda X: -bin(X).count("1"))
    mx = []
    for X in subs:
        if not any(M & X == X for M in mx):
            mx.append(X)
    print("  C = identity %dx%d: %d maximal nilpotent subsemigroups (n! = %d)" % (n, n, len(mx), [1, 1, 2, 6][n]))

# ---- Theorem 4: maximal subsemigroups
def predicted_unions(C, els, g):
    """types (ii), (iii), (iv) as masks of nonzero elements (all contain 0)."""
    nB, nA = len(C), len(C[0])
    m = len(els)
    out = set()
    for a0 in range(nA):
        if nA > 1 and regular([[row[a] for a in range(nA) if a != a0] for row in C]):
            out.add(sum(1 << i for i in range(m) if els[i][1] != a0))
    for b0 in range(nB):
        if nB > 1 and regular([C[b] for b in range(nB) if b != b0]):
            out.add(sum(1 << i for i in range(m) if els[i][2] != b0))
    rects = []
    for Xs in range(1, 1 << nB):
        Y = [a for a in range(nA) if all(C[b][a] is None for b in range(nB) if Xs >> b & 1)]
        if Y:
            rects.append((frozenset(b for b in range(nB) if Xs >> b & 1), frozenset(Y)))
    for X, Y in rects:
        if not any((X <= X2 and Y <= Y2) and (X, Y) != (X2, Y2) for X2, Y2 in rects):
            out.add(sum(1 << i for i in range(m) if not (els[i][1] not in Y and els[i][2] not in X)))
    return out

def normalizable(C, g):
    """can C be normalised to entries in {0, identity}?  (G = Z_2)"""
    nB, nA = len(C), len(C[0])
    for ga in itertools.product(range(g), repeat=nA):
        for gb in itertools.product(range(g), repeat=nB):
            if all(C[b][a] is None or (gb[b] + C[b][a] + ga[a]) % g == 0 for a in range(nA) for b in range(nB)):
                return True
    return False

def check_thm4(C, g):
    els, idx, prod = make(C, g)
    m = len(els); full = (1 << m) - 1
    subs = [(X, z) for X, z in subsemigroups(els, prod) if not (X == full and z)]
    maximal = [(X, z) for X, z in subs if not any((X2 & X == X) and (z2 or not z) and (X2, z2) != (X, z) for X2, z2 in subs)]
    hcl = {}
    for i, (x, a, b) in enumerate(els):
        hcl.setdefault((a, b), []).append(i)
    unions = set(); meets = []; other = []
    for X, z in maximal:
        cnt = [sum(X >> i & 1 for i in h) for h in hcl.values()]
        if not z:
            other.append((X, z))
        elif all(c in (0, g) for c in cnt) and X != full:
            unions.add(X)
        elif all(c >= 1 for c in cnt):
            meets.append((X, cnt))
        else:
            other.append((X, z))
    ok = unions == predicted_unions(C, els, g)
    # maximal subsemigroups without zero: only M^0 - {0}, and only when C has no zero entry
    nozero = [X for X, z in other if not z]
    ok &= (nozero == [full]) if all(c is not None for row in C for c in row) else (nozero == [])
    rest = [X for X, z in other if z]
    # type (i): G' maximal subgroup; for G = Z_2 this is G' = {e}, one element per H-class, exists iff C normalisable
    if g == 1:
        ok &= not meets
    else:
        ok &= all(set(c) == {1} for X, c in meets) and (bool(meets) == normalizable(C, g))
    return ok, rest, len(meets)

fails = 0; cases = 0; odd = []
for g, shapes in ((1, ((1, 2), (2, 1), (2, 2), (2, 3), (3, 2), (3, 3))), (2, ((1, 2), (2, 1), (2, 2)))):
    for nB, nA in shapes:
        for bits in itertools.product([None] + list(range(g)), repeat=nA * nB):
            C = [list(bits[r * nA:(r + 1) * nA]) for r in range(nB)]
            if not regular(C):
                continue
            ok, rest, nm = check_thm4(C, g)
            cases += 1
            if not ok or rest:
                fails += 1; odd.append((g, C, rest))
random.seed(1)
for _ in range(25):
    C = [[random.choice([None, 0, 1]) for _ in range(3)] for _ in range(2)]
    if regular(C):
        ok, rest, nm = check_thm4(C, 2); cases += 1
        if not ok or rest:
            fails += 1; odd.append((2, C, rest))
print("  Theorem 4 (maximal subsemigroups; G trivial up to 3x3, G = Z_2 up to 2x2 + random 2x3): %d cases, %d disagreements" % (cases, fails))
for o in odd[:5]:
    print("     disagreement:", o)
# the 1x1 case
for g in (1, 2, 3, 4, 5):
    els, idx, prod = make([[0]], g)
    full = (1 << g) - 1
    subs = [(X, z) for X, z in subsemigroups(els, prod) if not (X == full and z)]
    maximal = [(X, z) for X, z in subs if not any((X2 & X == X) and (z2 or not z) and (X2, z2) != (X, z) for X2, z2 in subs)]
    nm = lambda i: "e" if i == 0 else "g" if i == 1 else "g^%d" % i
    desc = ["{" + ",".join([nm(i) for i in range(g) if X >> i & 1] + (["0"] if z else [])) + "}" for X, z in maximal]
    print("  M^0 = (Z_%d)^0 (g a generator, 0 the zero): maximal subsemigroups %s" % (g, desc))


# ====================================================================================================
import itertools, random
from fractions import Fraction as Fr
print("== 1969_02 multiprocessing timing anomalies")

def list_schedule(mu, prec, L, n):
    """Graham's model: mu[t] task times, prec = set of (i, j) meaning i before j, L priority list, n processors."""
    tasks = list(mu)
    preds = {t: {i for (i, j) in prec if j == t} for t in tasks}
    done = set(); started = set()
    running = []                      # (finish, task)
    time = 0; free = n
    while len(done) < len(tasks):
        progress = True
        while free and progress:
            progress = False
            for t in L:
                if t not in started and preds[t] <= done:
                    started.add(t); running.append((time + mu[t], t)); free -= 1; progress = True
                    break
        time = min(f for f, t in running)
        fin = [(f, t) for f, t in running if f == time]
        running = [(f, t) for f, t in running if f != time]
        for f, t in fin:
            done.add(t); free += 1
    return time

mu = {1: 3, 2: 2, 3: 2, 4: 2, 5: 4, 6: 4, 7: 4, 8: 4, 9: 9}
prec = {(1, 9), (4, 5), (4, 6), (4, 7), (4, 8)}
L = list(range(1, 10))
print("  example: omega =", list_schedule(mu, prec, L, 3), "(paper 12)")
print("  (i)  list L' :", list_schedule(mu, prec, [1, 2, 4, 5, 6, 3, 9, 7, 8], 3), "(paper 14)")
print("  (ii) relax < :", list_schedule(mu, prec - {(4, 5), (4, 6)}, L, 3), "(paper 16)")
print("  (iii) mu - 1 :", list_schedule({t: m - 1 for t, m in mu.items()}, prec, L, 3), "(paper 13)")
print("  (iv) n = 4   :", list_schedule(mu, prec, L, 4), "(paper 15)")
best = min(list_schedule(mu, prec, list(p), 3) for p in itertools.permutations(L))
print("  best list for the example, n = 3:", best)

def greedy(times, n):
    """independent tasks in list order; returns finishing time."""
    load = [0] * n
    for t in times:
        i = load.index(min(load)); load[i] += t
    return max(load)

def opt(times, n):
    times = sorted(times, reverse=True)
    best = [sum(times)]
    load = [0] * n
    def rec(i):
        if max(load) >= best[0]:
            return
        if i == len(times):
            best[0] = max(load); return
        seen = set()
        for j in range(n):
            if load[j] in seen:
                continue
            seen.add(load[j])
            load[j] += times[i]; rec(i + 1); load[j] -= times[i]
    rec(0)
    return best[0]

# Theorem 2 extremal example
print("  LPT extremal example (omega_L, omega_0) for n = 2..6:",
      [(greedy([2 * n - (k + 1) // 2 for k in range(1, 2 * n + 1)] + [n], n),
        opt([2 * n - (k + 1) // 2 for k in range(1, 2 * n + 1)] + [n], n)) for n in range(2, 7)], " expected (4n-1, 3n)")
# Theorem 3 extremal example, k = 0 mod n
ex = []
for n in (2, 3, 4):
    for k in (0, n, 2 * n):
        times = [n] * k + [1] * (n * (n - 1)) + [n]
        ex.append((n, k, greedy(times, n), opt(times, n)))
print("  Theorem 3 example (n, k, omega(k), omega_0):", ex, " expected (k+2n-1, k+n)")
# random tests of Theorems 2 and 3
random.seed(7)
worst2 = Fr(0); viol3 = 0; trials = 0
for _ in range(4000):
    n = random.randint(2, 4); r = random.randint(1, 9)
    times = [random.randint(1, 20) for _ in range(r)]
    w0 = opt(times, n)
    lpt = Fr(greedy(sorted(times, reverse=True), n), w0)
    worst2 = max(worst2, lpt - (Fr(4, 3) - Fr(1, 3 * n)))
    k = random.randint(0, r)
    s = sorted(times, reverse=True)
    head, tail = s[:k], s[k:]
    random.shuffle(tail)
    # optimal list for the k longest tasks: find an optimal assignment and list it processor-balanced via LPT order of an optimal partition
    wk = opt(head, n) if head else 0
    # any list that realises wk: try all permutations for small k, else skip
    if k <= 6:
        for p in itertools.permutations(head):
            if greedy(list(p), n) == wk:
                w = greedy(list(p) + tail, n)
                if Fr(w, w0) > 1 + Fr(n - 1, n) / (1 + k // n):
                    viol3 += 1
                break
        trials += 1
print("  random tests: max(LPT ratio - (4/3 - 1/3n)) =", worst2, "; Theorem 3 violations:", viol3, "in", trials, "trials")

# critical-path ("longest chain") rule of section 4: claimed best possible bound 2 - 2/(n+1), no proof in the paper
def levels(mu, prec):
    succ = {t: [j for (i, j) in prec if i == t] for t in mu}
    memo = {}
    def lev(t):
        if t not in memo:
            memo[t] = mu[t] + max([lev(s) for s in succ[t]], default=0)
        return memo[t]
    return {t: lev(t) for t in mu}
def best_all_lists(mu, prec, n):
    return min(list_schedule(mu, prec, list(p), n) for p in itertools.permutations(list(mu)))
def cp_worst(mu, prec, n, tries=6):
    lev = levels(mu, prec); w = 0
    for _ in range(tries):
        keys = {t: (-lev[t], random.random()) for t in mu}
        w = max(w, list_schedule(mu, prec, sorted(mu, key=lambda t: keys[t]), n))
    return w
def cp_search(seed, n, trials):
    random.seed(seed); best = Fr(0)
    for trial in range(trials):
        r = random.randint(4, 7)
        mu = {t: random.choice([1, 1, 1, 2, 2, 3, 4, 5]) for t in range(r)}
        p = random.choice([0.15, 0.3, 0.5])
        prec = {(i, j) for i in range(r) for j in range(i + 1, r) if random.random() < p}
        lev = levels(mu, prec); wcp = cp_worst(mu, prec, n)
        lb = max(max(lev.values()), -(-sum(mu.values()) // n))
        if Fr(wcp, lb) <= best:
            continue
        best = max(best, Fr(wcp, best_all_lists(mu, prec, n)))
    return best
random.seed(5)
mu = {0: 2, 1: 4, 2: 2, 3: 4}; prec = {(0, 2)}
print("  critical-path rule, n = 2, tasks 0(2) -> 2(2), 1(4), 3(4): worst CP schedule %d, optimum %d (ratio 4/3 = 2 - 2/(n+1))"
      % (cp_worst(mu, prec, 2, 30), best_all_lists(mu, prec, 2)))
for n_, trials in ((2, 4000), (3, 2500)):
    print("  critical-path rule, n = %d: largest ratio in %d random instances: %s   (claimed bound 2 - 2/(n+1) = %s)"
          % (n_, trials, cp_search(1, n_, trials), Fr(2) - Fr(2, n_ + 1)))

print("== 1969_03 Corollary 3 versus Rado's columns condition")
# x + y - z + 5w = 0: coefficients (1, 1, -1, 5).  Rado: partition-regular iff some nonempty subset of coefficients sums to 0.
coef = (1, 1, -1, 5)
zero_sets = [S for r in range(1, 5) for S in itertools.combinations(range(4), r) if sum(coef[i] for i in S) == 0]
print("  zero-sum subsets of (1,1,-1,5):", zero_sets, "-> Rado's condition holds; variable 3 (w) lies in none, so Corollary 3's hypothesis fails")


# ====================================================================================================
import itertools, math
print("== 1969_04 irreducibility criterion (Brown-Graham)")

def isprime(n):
    """deterministic Miller-Rabin for |n| < 3.3e24"""
    n = abs(n)
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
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

def ev(c, x):            # c[0] + c[1] x + ...
    r = 0
    for a in reversed(c):
        r = r * x + a
    return r

P = [-1, 1, -1, 2, -1, 1]     # x^5 - x^4 + 2x^3 - x^2 + x - 1
vals = {x: ev(P, x) for x in (0, 1, 2, 4, -1, -2, -4)}
print("  P values:", vals, " primes at:", [x for x, v in vals.items() if isprime(v)], " units at:", [x for x, v in vals.items() if abs(v) == 1])
print("  primes/units of P on [-60,60]: p =", sum(isprime(ev(P, x)) for x in range(-60, 61)), " u =", sum(abs(ev(P, x)) == 1 for x in range(-60, 61)))

def polymul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r
def shift(c, b):         # c(x + b)
    r = [c[-1]]
    for a in reversed(c[:-1]):
        r = polymul(r, [b, 1]); r[0] += a
    return r
def rem_golden(c):       # remainder modulo x^2 + x - 1, as (r0, r1)
    c = c[:]
    while len(c) > 2:
        lead = c.pop()                   # lead * x^k = lead * x^(k-2) * (1 - x)
        c[-1] -= lead; c[-2] += lead
    return c[0], c[1]
R1 = lambda b: b**5 - b**4 + 12*b**3 - 17*b**2 + 21*b - 9
R2 = lambda b: 5*b**4 - 14*b**3 + 32*b**2 - 31*b + 14
print("  remainder of P(x+b) mod x^2+x-1 equals R1(b) + x R2(b) for |b| <= 30:",
      all(rem_golden(shift(P, b)) == (R1(b), R2(b)) for b in range(-30, 31)))
print("  common integer roots of R1, R2 in [-1000,1000]:", [b for b in range(-1000, 1001) if R1(b) == 0 and R2(b) == 0],
      " (R2 > 0 always: min over range =", min(R2(b) for b in range(-1000, 1001)), ")")

# fat polynomials: brute force in a coefficient box
def units(c, B):
    return sum(abs(ev(c, x)) == 1 for x in range(-B, B + 1))
classes = {"x": [0, 1], "x^2+x-1": [-1, 1, 1], "x^3+2x^2-x-1": [-1, -1, 2, 1], "2x-1": [-1, 2], "2x^2-1": [-1, 0, 2]}
def in_class(c, base):
    for b in range(-40, 41):
        for sx in (1, -1):
            q = shift([a * (sx ** i) for i, a in enumerate(base)], b)     # base(sx * (x + b))
            if q == c or [-a for a in q] == c:
                return True
    return False
for name, base in classes.items():
    up = sum(ev(base, x) == 1 for x in range(-50, 51)); um = sum(ev(base, x) == -1 for x in range(-50, 51))
    print("    %-14s u+ = %d, u- = %d, d = %d, fatness = %d" % (name, up, um, len(base) - 1, up + um - (len(base) - 1)))
found = {}
maxfat = 0
for d, box in ((1, 12), (2, 9), (3, 6), (4, 4), (5, 2)):
    for c in itertools.product(range(-box, box + 1), repeat=d + 1):
        if c[-1] == 0:
            continue
        u = units(c, 14)
        if u > d:
            maxfat = max(maxfat, u - d)
            nm = [n for n, base in classes.items() if len(base) == d + 1 and in_class(list(c), base)]
            found.setdefault(nm[0] if nm else "UNCLASSIFIED", []).append(c)
print("  fat polynomials in the boxes (deg<=5): by class:", {k: len(v) for k, v in found.items()}, " max fatness:", maxfat)

# sharpness of Corollary 2: reducible P with p + 2u = d + 4
Q = [-1, 1, 1]
Pr = polymul(Q, shift(Q, -4))
xs = range(-80, 81)
p = sum(isprime(ev(Pr, x)) for x in xs); u = sum(abs(ev(Pr, x)) == 1 for x in xs)
print("  (x^2+x-1)(x^2-7x+11) =", Pr, ": p =", p, " u =", u, " d = 4, so p + 2u - d =", p + 2 * u - 4,
      "; prime values at", [(x, ev(Pr, x)) for x in xs if isprime(ev(Pr, x))])
sharp = []
for b in range(1, 2000):
    Pb = polymul(Q, shift(Q, -b))
    xs = list(range(-3, 3)) + list(range(b - 3, b + 3))          # all units of either factor lie here
    s = sum(isprime(ev(Pb, x)) for x in set(xs)) + 2 * sum(abs(ev(Pb, x)) == 1 for x in set(xs))
    if s == 8:
        sharp.append(b)
    assert s <= 8
print("  shifts b < 2000 for which Q(x)Q(x-b) has all eight unit-slots prime or unit (p + 2u >= d + 4):", sharp)
# roots of the fat polynomials
print("  roots: x^2+x-1 -> 2cos(2pi/5), 2cos(4pi/5):", [round(2 * math.cos(2 * math.pi * j / 5), 6) for j in (1, 2)],
      " values:", [round(ev([-1, 1, 1], 2 * math.cos(2 * math.pi * j / 5)), 9) for j in (1, 2)])
print("         x^3+2x^2-x-1 -> 1/(2cos(2pi j/7)):", [round(1 / (2 * math.cos(2 * math.pi * j / 7)), 6) for j in (1, 2, 3)],
      " values:", [round(ev([-1, -1, 2, 1], 1 / (2 * math.cos(2 * math.pi * j / 7))), 9) for j in (1, 2, 3)])


# ====================================================================================================
import itertools, math
print("== 1969_05 separating systems / universal STT assignments")

def is_sep(rows, r, s):
    """rows: list of 0/1 tuples (one per state).  (r,s)-separating: for disjoint P,Q with |P|<=r, |Q|<=s some column is constant c on P and 1-c on Q."""
    m = len(rows); ncol = len(rows[0])
    cols = [tuple(rows[i][c] for i in range(m)) for c in range(ncol)]
    for P in itertools.combinations(range(m), r):
        rest = [i for i in range(m) if i not in P]
        for Q in itertools.combinations(rest, s):
            if not any(len({col[i] for i in P}) == 1 and len({col[i] for i in Q}) == 1 and col[P[0]] != col[Q[0]] for col in cols):
                return False
    return True

# n = 5: printed minimal assignment, and minimality
A5 = [(0,0,0,0,0,0), (0,0,0,1,1,1), (1,1,0,0,1,1), (1,0,1,1,0,1), (0,1,1,1,1,0)]
print("  printed 5-state, 6-variable assignment is (2,2)-separating:", is_sep(A5, 2, 2))

def min_22(n, kmax):
    """least number of columns of a (2,2)-separating system on n points (exhaustive over useful columns)."""
    dich = {}
    for P in itertools.combinations(range(n), 2):
        for Q in itertools.combinations([i for i in range(n) if i > P[0] and i not in P], 2):
            dich[(P, Q)] = len(dich)
    cols = []
    for mask in range(1, 1 << (n - 1)):                    # point n-1 always on the 0 side
        ones = [i for i in range(n) if mask >> i & 1]; zeros = [i for i in range(n) if not mask >> i & 1]
        if len(ones) >= 2 and len(zeros) >= 2:
            cov = 0
            for P in itertools.combinations(ones, 2):
                for Q in itertools.combinations(zeros, 2):
                    key = (P, Q) if P[0] < Q[0] else (Q, P)
                    cov |= 1 << dich[key]
            cols.append(cov)
    full = (1 << len(dich)) - 1
    for k in range(1, kmax + 1):
        for comb in itertools.combinations(cols, k):
            u = 0
            for c in comb:
                u |= c
            if u == full:
                return k, len(dich)
    return None, len(dich)
for n in (4, 5, 6):
    print("  n=%d: minimum number of variables = %s (number of 2-pair dichotomies %d)" % ((n,) + min_22(n, 7)))
# 7 columns suffice for 8 states: Hadamard-type 8 x 7 matrix (Liu's bound 2^S0 - 1)
H8 = [tuple(bin(i & j).count("1") % 2 for j in range(1, 8)) for i in range(8)]
print("  8 x 7 matrix (i.j mod 2) is (2,2)-separating:", is_sep(H8, 2, 2), " -> m(2,2,n) = 7 for n = 6, 7, 8")

# recursions of Lemma 2 and Theorem 2
def comp(M): return [tuple(1 - x for x in r) for r in M]
def lemma2(T, S):   # (2,1)-SS on 2n states from (2,1)-SS T and (1,1)-SS S on n states
    return [t + s + (0,) for t, s in zip(T, S)] + [t + s + (1,) for t, s in zip(T, comp(S))]
def thm2(V, T):     # (2,2)-SS on 2n states from (2,2)-SS V and (2,1)-SS T on n states
    return [v + t + (0,) for v, t in zip(V, T)] + [v + t + (1,) for v, t in zip(V, comp(T))]
S11 = {1: [(0,), (1,)]}
for k in range(2, 5):
    S11[k] = [r + (0,) for r in S11[k - 1]] + [r + (1,) for r in S11[k - 1]]
T21 = {1: [(0,), (1,)]}; V22 = {1: [(0,), (1,)]}
for k in range(2, 5):
    T21[k] = lemma2(T21[k - 1], S11[k - 1])
    V22[k] = thm2(V22[k - 1], T21[k - 1])
print("  Lemma 2 recursion: (rows, cols, (2,1)-separating):", [(len(T21[k]), len(T21[k][0]), is_sep(T21[k], 2, 1)) for k in range(2, 5)],
      " bound S0(S0+1)/2:", [k * (k + 1) // 2 for k in range(2, 5)])
print("  Theorem 2 recursion: (rows, cols, (2,2)-separating):", [(len(V22[k]), len(V22[k][0]), is_sep(V22[k], 2, 2)) for k in range(2, 5)],
      " bound (S0^3+5S0)/6:", [(k ** 3 + 5 * k) // 6 for k in range(2, 5)])

# Theorems 3 and 4 (product constructions with cyclic shifts)
def theta(M, i):
    i %= len(M)
    return M[-i:] + M[:-i] if i else M[:]
def thm3(M1, M2):
    m1, m2 = len(M1), len(M2)
    return [M1[b] + M2[j] + theta(M2, b)[j] for b in range(m1) for j in range(m2)]
def thm4(M1, M2):
    m1, m2 = len(M1), len(M2)
    return [M1[b] + M2[j] + theta(M2, b)[j] + theta(M2, 2 * b)[j] for b in range(m1) for j in range(m2)]
M = [(0,0,0), (0,1,1), (1,0,1), (1,1,0)]
print("  M (4x3) is (2,1)- and (2,2)-separating:", is_sep(M, 2, 1), is_sep(M, 2, 2))
Mp = thm3(M, M)
printed = ["000000000","000011011","000101101","000110110","011000110","011011000","011101011","011110101",
           "101000101","101011110","101101000","101110011","110000011","110011101","110101110","110110000"]
print("  Theorem 3 with M1 = M2 = M: %d x %d, (2,1)-separating: %s, equals the printed M': %s"
      % (len(Mp), len(Mp[0]), is_sep(Mp, 2, 1), ["".join(map(str, r)) for r in Mp] == printed))
M3 = M[:3]
X = thm4(M3, M3)
print("  Theorem 4 with M1 = M2 = first three rows of M: %d x %d, (2,2)-separating: %s" % (len(X), len(X[0]), is_sep(X, 2, 2)))
for m1, m2 in ((3, 5), (4, 7), (5, 7), (8, 8)):
    print("  Theorem 3 with rows of the 8 x 7 system, m1 = %d, m2 = %d: (2,1)-separating: %s" % (m1, m2, is_sep(thm3(H8[:m1], H8[:m2]), 2, 1)))
# Theorem 4 as printed: block b = [M1 row b | M2 | theta^b M2 | theta^2b M2].  It FAILS for m1 >= 3, m2 >= 5 odd.
def shifted_product(M1, M2, mults):
    m1, m2 = len(M1), len(M2)
    return [M1[b] + tuple(x for c in mults for x in theta(M2, c * b)[j]) for b in range(m1) for j in range(m2)]
def uncovered(rows):
    m = len(rows); ncol = len(rows[0])
    cols = [tuple(rows[i][c] for i in range(m)) for c in range(ncol)]
    bad = []
    for P in itertools.combinations(range(m), 2):
        for Q in itertools.combinations([i for i in range(m) if i > P[0] and i not in P], 2):
            if not any(col[P[0]] == col[P[1]] != col[Q[0]] == col[Q[1]] for col in cols):
                bad.append((P, Q))
    return bad
assert thm4(H8[:5], H8[:5]) == shifted_product(H8[:5], H8[:5], (0, 1, 2))
for m1, m2 in ((2, 5), (3, 3), (3, 5), (4, 5), (5, 5), (5, 7), (7, 7)):
    M1, M2 = H8[:m1], H8[:m2]
    bad = uncovered(shifted_product(M1, M2, (0, 1, 2)))
    msg = ""
    if bad:
        (a, b), (c, d) = bad[0]
        msg = ", e.g. (block,row) %s,%s | %s,%s" % (divmod(a, m2), divmod(b, m2), divmod(c, m2), divmod(d, m2))
    Y = shifted_product(M1, M2, (0, 1, 2, 3))
    print("  Theorem 4 construction, m1 = %d, m2 = %d (%d x %d): %d uncovered dichotomies%s; with a fourth copy theta^3b M2 (%d columns): %d uncovered"
          % (m1, m2, m1 * m2, len(M1[0]) + 3 * len(M2[0]), len(bad), msg, len(Y[0]), len(uncovered(Y))))
# the failure is structural (independent of M1, M2): i = (0,0), k = (0,1) in block 0, j = (1,3), l = (3,0), m2 = 5:
# projections j - c*b for c = 0, 1, 2:  j ~ k under c = 2,  l ~ i under c = 0,  j ~ l under c = 1.
proj = lambda pt, c, m2: (pt[1] - c * pt[0]) % m2
i_, k_, j_, l_ = (0, 0), (0, 1), (1, 3), (3, 0)
print("  the gap in Case 6: projections of (j, k), (l, i), (j, l) coincide for c =",
      [[c for c in (0, 1, 2) if proj(u, c, 5) == proj(v, c, 5)] for u, v in ((j_, k_), (l_, i_), (j_, l_))], "-> every block of columns is blocked")
X = thm4(M, M)
print("  Theorem 4 with m2 = 4 even (hypothesis violated): 16 x 12 is (2,2)-separating: %s" % is_sep(X, 2, 2))
print("  growth exponents: n1 + 3 n2 -> log2(4) = 2;  repaired n1 + 4 n2 -> log2(5) = %.3f;  Theorem 2 -> 3" % math.log2(5))

# Tables I, II, III
f = {4: 3, 8: 7, 10: 11, 16: 14, 20: 20, 32: 24, 64: 39}
def cols(m):                     # columns of a system with m rows from Table I (odd m: delete a row of the m+1 system) or Table II
    return f.get(m) or f.get(m + 1)
table2 = [(49,7,7,28),(72,8,9,40),(81,9,9,44),(120,8,15,49),(150,10,15,53),(225,15,15,56),(304,16,19,74),(361,19,19,80),
          (496,16,31,86),(620,20,31,92),(961,31,31,96),(980,20,49,104),(1568,32,49,108),(2403,49,49,112),(3087,49,63,145),
          (3479,49,71,148),(3969,63,63,156),(4544,64,71,159)]
f2 = dict(f); f2[49] = 28; f2[72] = 40
bad = []
for rows, m1, m2, c in table2:
    c1 = f2.get(m1) or f2.get(m1 + 1); c2 = f2.get(m2) or f2.get(m2 + 1)
    if m1 * m2 != rows or c1 + 3 * c2 != c:
        bad.append((rows, m1, m2, c, m1 * m2, c1 + 3 * c2))
print("  Table II rows inconsistent with n1 + 3 n2 or m1 m2 (printed rows, m1, m2, cols, m1*m2, n1+3n2):", bad)
print("  Table III f(i)/(log2 i)^2:", [(i, fi, round(fi / math.log2(i) ** 2, 3)) for i, fi in ((3, 3), (7, 7), (15, 14), (31, 24), (63, 39))])
# Theorem 5
for n in (6, 16, 64, 1024, 10 ** 6):
    mmin = math.log2(3 * math.comb(n, 4)) / math.log2(16 / 14)
    print("  Theorem 5: n = %7d: log2(3 C(n,4))/log2(16/14) = %8.2f,  21 log2 n = %8.2f,  Theorem 2 bound = %s"
          % (n, mmin, 21 * math.log2(n), (math.ceil(math.log2(n)) ** 3 + 5 * math.ceil(math.log2(n))) // 6))
print("  4/log2(8/7) = %.4f (the constant behind '21'); (r,s) = (1,1): 2/log2(2) = 2" % (4 / math.log2(8 / 7)))

# complement codes
def comp1(w): return tuple(1 - x for x in w)
def dist(u, v): return sum(a != b for a, b in zip(u, v))
def subcube(u, v): return tuple(a if a == b else None for a, b in zip(u, v))
def disjoint(c1, c2): return any(a is not None and b is not None and a != b for a, b in zip(c1, c2))
def inside(w, c): return all(a is None or a == x for a, x in zip(c, w))
def complement_code_ok(code):
    n = len(code[0]); m = len(code)
    cubes = {}
    for i, j in itertools.combinations(range(m), 2):
        if 2 * dist(code[i], code[j]) < n:
            cubes[(i, j)] = [subcube(code[i], code[j]), subcube(comp1(code[i]), comp1(code[j]))]
        else:
            cubes[(i, j)] = [subcube(code[i], comp1(code[j])), subcube(comp1(code[i]), code[j])]
    four = all(disjoint(c1, c2) for (i, j), cs1 in cubes.items() for (k, l), cs2 in cubes.items()
               if not {i, j} & {k, l} for c1 in cs1 for c2 in cs2)
    three = all(not inside(w, c) for (i, j), cs in cubes.items() for k in range(m) if k not in (i, j)
                for w in (code[k], comp1(code[k])) for c in cs)
    return four, three, cubes
C6 = [(0,0,0,0,0), (0,1,1,0,0), (1,1,0,0,1), (0,0,0,1,1), (1,0,1,1,0), (0,1,1,1,1)]
four, three, cubes = complement_code_ok(C6)
show = lambda c: "".join("-" if x is None else str(x) for x in c)
print("  6-state complement code with 5 variables: 4-state condition %s, 3-state condition %s" % (four, three))
print("     subcubes 12:", [show(c) for c in cubes[(0, 1)]], " 16:", [show(c) for c in cubes[(0, 5)]], "(paper: 0--00, 1--11; -0000, -1111)")
T = [(0,0,0,0,0,0,0), (1,0,1,0,1,0,1), (0,1,1,0,0,1,1), (1,1,0,0,1,1,0), (0,0,0,1,1,1,1), (1,0,1,1,0,1,0), (0,1,1,1,1,0,0), (1,1,0,1,0,0,1)]
Tstar = [t + t[:4] for t in T] + [t + comp1(t[:4]) for t in T]
four, three, _ = complement_code_ok(Tstar)
print("  T* = [T | T/2 ; T | comp(T/2)] as a 16-state complement code with 11 variables: 4-state %s, 3-state %s" % (four, three))
best = 0; which = None
for k in (15, 14):
    for sub in itertools.combinations(range(16), k):
        f4, f3, _ = complement_code_ok([Tstar[i] for i in sub])
        if f4:
            best = k; which = sub; break
    if best:
        break
print("  largest subset of the 16 rows of T* passing the 4-state condition: %d rows, e.g. dropping rows %s"
      % (best, sorted(set(range(16)) - set(which)) if which else None))
alt = [t + t[:4] for t in T] + [comp1(t) + t[:4] for t in T]
print("  alternative reading [T | T/2 ; comp(T) | T/2]:", complement_code_ok(alt)[:2])
print("  T* as an ordinary one-coding assignment: (2,2)-separating:", is_sep(Tstar, 2, 2))
# the checker is not vacuous: random codes fail, and neither example can be extended by one more state
import random as _r
_r.seed(2)
rnd = sum(all(complement_code_ok([tuple(_r.randint(0, 1) for _ in range(11)) for _ in range(16)])[:2]) for _ in range(200))
ext6 = sum(all(complement_code_ok(C6 + [w])[:2]) for w in itertools.product((0, 1), repeat=5) if w not in C6 and comp1(w) not in C6)
ext16 = sum(all(complement_code_ok(Tstar + [w])[:2]) for w in itertools.product((0, 1), repeat=11) if w not in Tstar and comp1(w) not in Tstar)
print("  random 16 x 11 codes passing both conditions: %d / 200 ; one-state extensions of the 6-state code: %d ; of T*: %d" % (rnd, ext6, ext16))


# ====================================================================================================
import itertools, math
print("== 1969_06 appendix (Graham-Wolf): partitions of GF(p)* into {x, bx, -x, -bx}")

def isprime(n):
    return n > 1 and all(n % q for q in range(2, int(n ** 0.5) + 1))
def order(b, p):
    k, x = 1, b % p
    while x != 1:
        x = x * b % p; k += 1
    return k

def chord_cover(N, a):
    """can Z_N be partitioned into pairs {y, y+a}?  (exhaustive)"""
    used = [False] * N
    def rec():
        try:
            y = used.index(False)
        except ValueError:
            return True
        for z in ((y + a) % N, (y - a) % N):
            if z != y and not used[z]:
                used[y] = used[z] = True
                if rec():
                    return True
                used[y] = used[z] = False
        return False
    return rec()
bad = 0
for m in range(1, 16):
    N = 2 * m; tau = (N & -N).bit_length() - 1
    for a in range(1, N):
        if chord_cover(N, a) != (a % (1 << tau) != 0):
            bad += 1
print("  Theorem 1: [2m, a] covering exists iff 2^tau does not divide a (2m = 2^tau * odd): failures for 2m <= 30:", bad)
print("  m = 6: a = 5 ->", chord_cover(12, 5), "; a = 4 ->", chord_cover(12, 4))

def partition_exists(p, b):
    K = lambda x: frozenset((x % p, b * x % p, -x % p, -b * x % p))
    used = set()
    def rec():
        y = next((v for v in range(1, p) if v not in used), None)
        if y is None:
            return True
        for x in (y, y * pow(b, -1, p) % p):
            S = K(x)
            if len(S) == 4 and not (S & used):
                used.update(S)
                if rec():
                    return True
                used.difference_update(S)
        return False
    return rec()
bad = 0; cnt = 0
for p in [q for q in range(3, 100) if isprime(q)]:
    for b in range(2, p - 1):
        ex = partition_exists(p, b)
        crit = any(pow(b, 2 * t, p) == p - 1 for t in range(1, p))
        cnt += 1
        if ex != crit or ex != (order(b, p) % 4 == 0):
            bad += 1
print("  Theorem 2: partition exists iff b^(2t) = -1 for some t iff 4 | ord_p(b): %d pairs (p < 100, 1 < b < p-1), failures: %d" % (cnt, bad))
ps = [q for q in range(3, 400) if isprime(q)]
print("  primes p < 400 with a partition for b = 2 (4 | ord_p(2)):", [p for p in ps if order(2, p) % 4 == 0])
print("  of these, p = 1 mod 8 (not covered by Lemma 5):", [p for p in ps if order(2, p) % 4 == 0 and p % 8 == 1])
print("  p = 1 mod 8 without a partition for b = 2:", [p for p in ps if p % 8 == 1 and order(2, p) % 4 != 0])
print("  every p = 5 mod 8 works:", all(order(2, p) % 4 == 0 for p in ps if p % 8 == 5))

# Wolf's perfect codes built on it
def Hprime(p, alpha):
    return [(1, 0), (0, 1)] + [(1, pow(alpha, i, p)) for i in range(p - 1)]
def primitive_root(p):
    return next(g for g in range(2, p) if order(g, p) == p - 1)
def perfect(cols, errs, p):
    synd = [(e * c[0] % p, e * c[1] % p) for c in cols for e in errs]
    return len(set(synd)) == len(synd) == p * p - 1 and (0, 0) not in synd
p = 5
H2 = [tuple(k * x % p for x in c) for k in (1, 2) for c in Hprime(5, 2)]
print("  p = 5: H'' =", [c[0] for c in H2], [c[1] for c in H2], " perfect for +-1:", perfect(H2, (1, -1), 5))
for p in (13, 17, 29, 37, 41, 53, 61, 97):
    t = order(2, p) // 4            # 2^(2t) = -1
    reps = []; seen = set()
    for a in range(1, p):
        if a not in seen:
            reps.append(a)
            seen.update(a * pow(2, e, p) % p for e in range(4 * t))
    mult = [pow(2, 2 * l, p) * a % p for a in reps for l in range(t)]
    H3 = [tuple(k * x % p for x in c) for k in mult for c in Hprime(p, primitive_root(p))]
    print("  p = %d: t = %d, l = %d, multipliers %s, block length %d = (p^2-1)/4, perfect for +-1,+-2: %s"
          % (p, t, len(reps), mult if p < 30 else "...", len(H3), perfect(H3, (1, -1, 2, -2), p)))

# lengthened Reed-Solomon codes: any d-1 columns of H' independent (prime fields)
def rank_mod(M, p):
    M = [list(r) for r in M]; rk = 0
    for c in range(len(M[0])):
        piv = next((r for r in range(rk, len(M)) if M[r][c] % p), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][c], -1, p)
        M[rk] = [x * inv % p for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c] % p:
                fct = M[r][c]
                M[r] = [(x - fct * y) % p for x, y in zip(M[r], M[rk])]
        rk += 1
    return rk
res = []
for p in (5, 7, 11):
    a = primitive_root(p)
    for d in range(3, p + 1):
        rows = d - 1
        colsH = [tuple(1 if r == 0 else 0 for r in range(rows)), tuple(1 if r == rows - 1 else 0 for r in range(rows))] + \
                [tuple(pow(a, r * j, p) for r in range(rows)) for j in range(p - 1)]
        ok = all(rank_mod([[c[r] for c in S] for r in range(rows)], p) == rows for S in itertools.combinations(colsH, rows))
        res.append((p, d, ok))
print("  doubly lengthened RS codes over GF(p), length p+1, d-1 checks: every d-1 columns independent:", all(o for _, _, o in res), "(p = 5, 7, 11; all d)")


# ====================================================================================================
import itertools, math, sys
from fractions import Fraction as Fr
from collections import deque
print("== 1969_07 matching in bipartite graphs (Graham-Harper)")

def stirling2(n, k):
    return sum((-1) ** (k - j) * math.comb(k, j) * j ** n for j in range(k + 1)) // math.factorial(k)
print("  S(12,5) =", stirling2(12, 5), " S(12,6) =", stirling2(12, 6))

def partitions(n, k, maxpart=None):
    """partitions of n into exactly k parts, as non-decreasing tuples"""
    if maxpart is None:
        maxpart = n
    if k == 0:
        if n == 0:
            yield ()
        return
    for first in range(min(n - k + 1, maxpart), 0, -1):
        if first * k < n:
            break
        for rest in partitions(n - first, k - 1, first):
            yield tuple(sorted((first,) + rest))

def count_type(lam):
    n = sum(lam)
    r = math.factorial(n)
    for x in lam:
        r //= math.factorial(x)
    for x in set(lam):
        r //= math.factorial(lam.count(x))
    return r

def merges(lam):
    out = set()
    for i in range(len(lam)):
        for j in range(i + 1, len(lam)):
            rest = list(lam[:i] + lam[i + 1:j] + lam[j + 1:]) + [lam[i] + lam[j]]
            out.add(tuple(sorted(rest)))
    return out

s, k = 12, 5
A = sorted(set(partitions(s, k + 1))); B = sorted(set(partitions(s, k)))
print("  |A'| =", len(A), " |B'| =", len(B), " sum|A_i| =", sum(map(count_type, A)), " sum|B_j| =", sum(map(count_type, B)))
key = lambda lam: "".join(map(str, lam))
rowsA = ["111117","111126","111135","111144","111225","111234","111333","112224","112233","122223","222222"]
colsB = ["11118","11127","11136","11145","11226","11235","11244","11334","12225","12234","12333","22224","22233"]
Amap = {key(l): l for l in A}; Bmap = {key(l): l for l in B}
assert set(Amap) == set(rowsA) and set(Bmap) == set(colsB)
R = [[Fr(count_type(Bmap[c]), count_type(Amap[r])) if Bmap[c] in merges(Amap[r]) else Fr(0) for c in colsB] for r in rowsA]
F = Fr
Rprinted = [
 [F(5,8),10,0,0,0,0,0,0,0,0,0,0,0],
 [F(1,28),F(4,7),F(4,3),0,3,0,0,0,0,0,0,0,0],
 [F(1,56),0,F(2,3),1,0,6,0,0,0,0,0,0,0],
 [F(1,35),0,0,F(8,5),0,0,6,0,0,0,0,0,0],
 [0,F(2,21),0,F(1,3),F(1,2),2,0,0,1,0,0,0,0],
 [0,F(1,35),F(1,15),F(1,10),0,F(3,5),F(3,8),F(1,2),0,F(3,2),0,0,0],
 [0,0,F(3,10),0,0,0,0,F(9,4),0,0,3,0,0],
 [0,0,0,0,F(1,5),0,F(1,2),0,F(2,5),2,0,F(1,4),0],
 [0,0,0,0,F(1,10),F(2,5),0,F(1,3),0,1,F(4,9),0,F(1,3)],
 [0,0,0,0,0,0,0,0,F(2,5),2,0,F(1,4),F(2,3)],
 [0,0,0,0,0,0,0,0,0,0,0,5,0]]
diff = [(rowsA[i], colsB[j], str(R[i][j]), str(Fr(Rprinted[i][j]))) for i in range(11) for j in range(13) if R[i][j] != Rprinted[i][j]]
print("  Table 1 entries differing from |B_j|/|A_i| (row, col, computed, printed):", diff)
S = [[Fr(0)] * 13 for _ in range(11)]
for (i, j, v) in [(0,1,F(1,10)),(1,2,F(3,4)),(2,3,F(1)),(3,6,F(1,6)),(4,5,F(1,2)),(5,9,F(2,3)),(6,10,F(1,3)),
                  (7,4,F(1)),(7,6,F(5,6)),(7,9,F(22,135)),(7,11,F(4,5)),(8,5,F(1,2)),(8,7,F(1)),(8,9,F(23,135)),(8,10,F(2,3)),
                  (9,8,F(5,6)),(9,12,F(1)),(10,11,F(1,5))]:
    S[i][j] = v
for name, RR in (("computed R", R), ("printed R", [[Fr(x) for x in row] for row in Rprinted])):
    rows_ok = [sum(S[i][j] * RR[i][j] for j in range(13)) for i in range(11)]
    cols_ok = [sum(S[i][j] for i in range(11)) for j in range(13)]
    print("  Table 2 with %s: row sums sigma.rho = %s ; all >= 1: %s ; column sums %s ; all <= 1: %s"
          % (name, [str(x) for x in rows_ok], all(x >= 1 for x in rows_ok), [str(x) for x in cols_ok], all(x <= 1 for x in cols_ok)))

# max-flow (Dinic) on the quotient graph
def maxflow(nA, nB, capA, capB, adj):
    Nn = nA + nB + 2; s_, t_ = Nn - 2, Nn - 1
    graph = [[] for _ in range(Nn)]
    def add(u, v, c):
        graph[u].append([v, c, len(graph[v])]); graph[v].append([u, 0, len(graph[u]) - 1])
    INF = sum(capA) + 1
    for i in range(nA):
        add(s_, i, capA[i])
        for j in adj[i]:
            add(i, nA + j, INF)
    for j in range(nB):
        add(nA + j, t_, capB[j])
    flow = 0
    while True:
        level = [-1] * Nn; level[s_] = 0; dq = deque([s_])
        while dq:
            u = dq.popleft()
            for v, c, _ in graph[u]:
                if c > 0 and level[v] < 0:
                    level[v] = level[u] + 1; dq.append(v)
        if level[t_] < 0:
            return flow
        it = [0] * Nn
        def dfs(u, f):
            if u == t_:
                return f
            while it[u] < len(graph[u]):
                e = graph[u][it[u]]
                v, c, rev = e
                if c > 0 and level[v] == level[u] + 1:
                    d = dfs(v, min(f, c))
                    if d > 0:
                        e[1] -= d; graph[v][rev][1] += d
                        return d
                it[u] += 1
            return 0
        while True:
            f = dfs(s_, INF)
            if f == 0:
                break
            flow += f

def level_matching(s, k):
    """is there a matching of the smaller of the levels k, k+1 of the partition lattice of an s-set into the larger?
    (by the Corollary and Fact 2 this is equivalent to weighted Hall on the quotient by block-size type)"""
    fine = sorted(set(partitions(s, k + 1))); coarse = sorted(set(partitions(s, k)))
    cidx = {l: i for i, l in enumerate(coarse)}
    adj = [[cidx[m] for m in merges(l)] for l in fine]
    wf = [count_type(l) for l in fine]; wc = [count_type(l) for l in coarse]
    if sum(wf) <= sum(wc):
        return maxflow(len(fine), len(coarse), wf, wc, adj) == sum(wf)
    radj = [[] for _ in coarse]
    for i, js in enumerate(adj):
        for j in js:
            radj[j].append(i)
    return maxflow(len(coarse), len(fine), wc, wf, radj) == sum(wc)
sys.setrecursionlimit(100000)
print("  s = 12, k = 5: level 6 matches into level 5 (max-flow on the 11 x 13 quotient):", level_matching(12, 5))
SMAX = 34
fails = []
for s in range(2, SMAX + 1):
    for k in range(1, s):
        if not level_matching(s, k):
            fails.append((s, k))
print("  all adjacent levels of the partition lattice, s <= %d: pairs (s,k) with no matching of the smaller level into the larger: %s" % (SMAX, fails))


# ====================================================================================================
import itertools, math, random, sys
print("== 1969_08 packing inequality (Folkman-Graham)")
r3 = math.sqrt(3)
# Oler's bound is attained by the triangular array in T_n
print("  (2/sqrt3) A + P/2 + 1 for the triangle of side n equals C(n+2,2):",
      all(abs(2 / r3 * (r3 / 4 * n * n) + 3 * n / 2 + 1 - math.comb(n + 2, 2)) < 1e-9 for n in range(1, 200)))
random.seed(3)
# Lemma 1
worst = 1e9
for _ in range(200000):
    s3 = 1 + random.random() * random.choice([0.01, 1, 5]); s2 = s3 + random.random() * random.choice([0.01, 1, 5])
    s1 = s2 + random.random() * (s3 - 1e-9) * random.random()            # s1 < s2 + s3
    if s1 >= s2 + s3:
        continue
    sp = (s1 + s2 + s3) / 2
    area = math.sqrt(max(sp * (sp - s1) * (sp - s2) * (sp - s3), 0))
    worst = min(worst, 4 / r3 * area + s1 - s2 - s3)
print("  Lemma 1: min of (4/sqrt3)A + s1 - s2 - s3 over random triangles with s1>=s2>=s3>=1: %.6f (>= 0; equality for the unit equilateral triangle)" % worst)
# Lemma 2
def cross(o, a, b): return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
def dist(a, b): return math.hypot(a[0] - b[0], a[1] - b[1])
worst = 1e9; n2 = 0
while n2 < 50000:
    pts = [(random.uniform(0, 3), random.uniform(0, 3)) for _ in range(4)]
    c = (sum(p[0] for p in pts) / 4, sum(p[1] for p in pts) / 4)
    pts.sort(key=lambda p: math.atan2(p[1] - c[1], p[0] - c[0]))
    if not all(cross(pts[i], pts[(i + 1) % 4], pts[(i + 2) % 4]) > 0 for i in range(4)):
        continue
    sides = [dist(pts[i], pts[(i + 1) % 4]) for i in range(4)]
    diags = [dist(pts[0], pts[2]), dist(pts[1], pts[3])]
    if min(sides) < 1 or min(diags) < max(sides):
        continue
    area = abs(cross(pts[0], pts[1], pts[2]) + cross(pts[0], pts[2], pts[3])) / 2
    worst = min(worst, 4 / r3 * area - sum(sides) + 2); n2 += 1
print("  Lemma 2: min of (4/sqrt3)A - P + 2 over %d random admissible quadrilaterals: %.6f (>= 0; equality for the unit rhombus)" % (n2, worst))
# Oler's inequality on random packings (convex hull of the points)
def hull(P):
    P = sorted(set(P))
    lo = []
    for p in P:
        while len(lo) >= 2 and cross(lo[-2], lo[-1], p) <= 0: lo.pop()
        lo.append(p)
    up = []
    for p in reversed(P):
        while len(up) >= 2 and cross(up[-2], up[-1], p) <= 0: up.pop()
        up.append(p)
    return lo[:-1] + up[:-1]
worst = 1e9
for trial in range(400):
    side = random.uniform(1.5, 7)
    pts = []
    fails = 0
    while fails < 300:
        p = (random.uniform(0, side), random.uniform(0, side))
        if all(dist(p, q) >= 1 for q in pts):
            pts.append(p); fails = 0
        else:
            fails += 1
    if len(pts) < 3:
        continue
    h = hull(pts)
    A = abs(sum(h[i][0] * h[(i + 1) % len(h)][1] - h[(i + 1) % len(h)][0] * h[i][1] for i in range(len(h)))) / 2
    Pm = sum(dist(h[i], h[(i + 1) % len(h)]) for i in range(len(h)))
    worst = min(worst, 2 / r3 * A + Pm / 2 + 1 - len(pts))
print("  Oler's inequality on 400 random saturated packings: min slack (2/sqrt3)A + P/2 + 1 - N = %.4f (>= 0)" % worst)

# regular m-simplex of edge n: A_m gives C(n+m, m) points; in dimension 4 the lattice D_4 is denser
def simplex_vertices(m):
    """regular m-simplex with unit edge in R^m"""
    V = [[0.0] * m]
    for k in range(1, m + 1):
        cen = [sum(v[i] for v in V) / k for i in range(m)]
        h = math.sqrt(1 - sum((cen[i] - V[0][i]) ** 2 for i in range(m)))
        v = cen[:]; v[k - 1] = h
        V.append(v)
    return V
def solve(Mat, rhs):
    n = len(Mat); M = [row[:] + [r] for row, r in zip(Mat, rhs)]
    for c in range(n):
        piv = max(range(c, n), key=lambda r: abs(M[r][c])); M[c], M[piv] = M[piv], M[c]
        for r in range(n):
            if r != c:
                f = M[r][c] / M[c][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]
def count_D4(n, shift):
    """points of D4 = {x in Z^4 : sum even} (minimum distance sqrt2) in the closed regular 4-simplex of edge n*sqrt2, translated by shift"""
    L = n * math.sqrt(2)
    V = [[L * x + sh for x, sh in zip(v, shift)] for v in simplex_vertices(4)]
    # barycentric coordinate functions lam_i(x) = c_i . x + d_i
    A = [[V[j][i] for i in range(4)] + [1.0] for j in range(5)]
    lam = [solve(A, [1.0 if j == i else 0.0 for j in range(5)]) for i in range(5)]      # lam[i] = (c_i, d_i)
    eps = 1e-9
    lo_b = [math.floor(min(v[i] for v in V)) for i in range(4)]; hi_b = [math.ceil(max(v[i] for v in V)) for i in range(4)]
    total = 0
    for x1 in range(lo_b[0], hi_b[0] + 1):
        for x2 in range(lo_b[1], hi_b[1] + 1):
            base2 = [l[0] * x1 + l[1] * x2 + l[4] for l in lam]
            for x3 in range(lo_b[2], hi_b[2] + 1):
                lo, hi = -1e18, 1e18
                ok = True
                for l, b2 in zip(lam, base2):
                    b = b2 + l[2] * x3 - eps          # need b + l[3]*x4 >= 0
                    c = l[3]
                    if abs(c) < 1e-12:
                        if b < 0:
                            ok = False; break
                    elif c > 0:
                        lo = max(lo, -b / c)
                    else:
                        hi = min(hi, -b / c)
                if not ok or lo > hi:
                    continue
                a, bb = math.ceil(lo), math.floor(hi)
                if a > bb:
                    continue
                par = (x1 + x2 + x3) & 1               # x4 must have this parity
                if (a & 1) != par: a += 1
                if (bb & 1) != par: bb -= 1
                if a <= bb:
                    total += (bb - a) // 2 + 1
    return total
V4 = simplex_vertices(4)
print("  regular 4-simplex: edge lengths", sorted({round(math.dist(V4[a], V4[b]), 12) for a in range(5) for b in range(a)}),
      " A_4 vs D_4 bulk ratio sqrt5/2 = %.4f" % (math.sqrt(5) / 2))
def count_D4_brute(n, shift):
    L = n * math.sqrt(2)
    V = [[L * x + sh for x, sh in zip(v, shift)] for v in simplex_vertices(4)]
    A = [[V[j][i] for i in range(4)] + [1.0] for j in range(5)]
    lam = [solve(A, [1.0 if j == i else 0.0 for j in range(5)]) for i in range(5)]
    rng = [range(math.floor(min(v[i] for v in V)), math.ceil(max(v[i] for v in V)) + 1) for i in range(4)]
    return sum(1 for x in itertools.product(*rng) if sum(x) % 2 == 0
               and all(l[0] * x[0] + l[1] * x[1] + l[2] * x[2] + l[3] * x[3] + l[4] >= 1e-9 for l in lam))
sh = (0.31, 0.17, 0.43, 0.29)
print("  counting routine agrees with brute force for n = 4, 7:", all(count_D4(n, sh) == count_D4_brute(n, sh) for n in (4, 7)))
for n in (30, 90, 96, 100):
    c = count_D4(n, sh)
    print("  n = %3d: points of D_4 (rescaled to minimum distance 1) inside the regular 4-simplex of edge n: %d ;  C(n+4,4) = %d ;  difference %+d"
          % (n, c, math.comb(n + 4, 4), c - math.comb(n + 4, 4)))
