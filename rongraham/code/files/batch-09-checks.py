#!/usr/bin/env python3
"""Batch 09 reader computations (stdlib only).

    python3 batch-09-checks.py          # about 15 seconds
    python3 batch-09-checks.py slow     # adds the exhaustive searches (about 2 minutes)

Sections follow the papers of the batch:
  1976_03  scheduling/bin-packing survey: figure and example checks
  1976_04  distance matrix of a tree: every theorem, Table 5, the appendix table, questions (1) and (3)
  1976_05  unions of arithmetic progressions: 3k / 3k-3 gap theorems, extremal examples, minimum point counts
  1976_06  skeletons: the printed constructions of Theorems 1 and 2, repairs, Theorem 3, tree skeletons
  1976_07  permanent of Schur's matrix: Tables 1 and 2, Theorems 1-5
  1976_08  generalized bin packing: weighting function, the 1.691 sequence, the Theorem 4 example
Every claim tagged [reader-computation] in the batch-09 notes is asserted here.
"""
import sys, itertools, random, math, time
from fractions import Fraction as Fr
from math import comb, factorial

SLOW = len(sys.argv) > 1 and sys.argv[1] == 'slow'
T0 = time.time()
def section(s): print('\n== %s  [%.0fs]' % (s, time.time() - T0))

# =====================================================================================
section('1976_03  Bounds on the performance of scheduling algorithms (survey chapter)')
# =====================================================================================
def ffd(sizes, cap, best_fit=False):
    """first-fit (or best-fit) decreasing; returns the list of bins"""
    bins = []
    for x in sorted(sizes, reverse=True):
        cand = [b for b in bins if sum(b) + x <= cap]
        if not cand: bins.append([x])
        elif best_fit: max(cand, key=lambda b: sum(b)).append(x)     # fullest bin that still takes x
        else: cand[0].append(x)
    return bins

# Fig. 5.44 (p.223): 5n x (3/5+2e), 10n x 2/5, 5n x 1/5, 10n x (1/5-e).  Units: capacity 500, e = 5.
for n in (1, 2, 3):
    L = [310] * (5 * n) + [200] * (10 * n) + [100] * (5 * n) + [95] * (10 * n)
    assert len(ffd(L, 500)) == 11 * n and len(ffd(L, 500, True)) == 10 * n
# Fig. 5.45 (p.224): 3n x 2/3, 12n x (1/3+e), 6n x 1/6, 12n x (1/6-e).  Units: capacity 600, e = 4.
for n in (1, 2, 3):
    L = [400] * (3 * n) + [204] * (12 * n) + [100] * (6 * n) + [96] * (12 * n)
    assert len(ffd(L, 600)) == 9 * n and len(ffd(L, 600, True)) == 10 * n
print('Fig 5.44 list: FFD = 11n, BFD = 10n (FFD/BFD = 11/10);  Fig 5.45 list: FFD = 9n, BFD = 10n (BFD/FFD = 10/9)')
print('  -> the two captions (p.223: "BFD/FFD = 10/9", p.224: "FFD/BFD = 11/10") are interchanged')

# Example 17 (S. Halasz), p.224: deleting one piece makes FFD worse.
L = [285] + [188] * 6 + [126] * 18 + [115] * 3 + [112] * 3 + [75, 60, 51] + [12] * 3 + [10] * 6 + [9] * 12
L2 = list(L); L2.remove(75)
assert (len(ffd(L, 396)), len(ffd(L2, 396))) == (12, 13)
assert sum(L) == 12 * 396                      # the 12-bin FFD packing of L is perfect
print('Example 17: FFD(L) = 12 (all bins exactly full), FFD(L - {75}) = 13')

# Conjecture [J2] (p.221) as printed, 1 + (k-2)/(k(k-1)) with k = floor(1/alpha), against Theorem 5.11
k = 4                                           # alpha in (1/5, 1/4]
assert 1 + Fr(k - 2, k * (k - 1)) == Fr(7, 6) != Fr(23, 20)
k = 5
assert 1 + Fr(k - 2, k * (k - 1)) == Fr(23, 20)
print('Conjecture p.221: k = floor(1/alpha) gives 7/6 on (1/5,1/4]; k = floor(1/alpha)+1 gives the 23/20 of Thm 5.11')

# The three constants of the critical-path story
for m in range(2, 30):
    chen_liu = Fr(4, 3) if m == 2 else 2 - Fr(1, m - 1)
    old_conj = 2 - Fr(2, m + 1)
    assert (old_conj == chen_liu) == (m in (2, 3)) and old_conj <= chen_liu < 2 - Fr(1, m) + (m == 2)
print('2 - 2/(m+1) (1972_05 conjecture) equals the Chen-Liu value only for m = 2, 3 and is smaller for m >= 4')

# =====================================================================================
section('1976_04  On the distance matrix of a tree')
# =====================================================================================
def canon(adj):
    """canonical string of a free tree (AHU code rooted at the centre)"""
    n = len(adj)
    if n == 1: return '()'
    d = [len(a) for a in adj]; layer = [v for v in range(n) if d[v] <= 1]; rem = n
    while rem > 2:
        rem -= len(layer); nxt = []
        for v in layer:
            d[v] = 0
            for w in adj[v]:
                if d[w] > 0:
                    d[w] -= 1
                    if d[w] == 1: nxt.append(w)
        layer = nxt
    def enc(v, p): return '(' + ''.join(sorted(enc(w, v) for w in adj[v] if w != p)) + ')'
    return min(enc(c, -1) for c in layer)

def trees_with_D(N):
    """all free trees on 2..N vertices with their distance matrices (attach a leaf, keep new canonical forms)"""
    lev = [([[1], [0]], [[0, 1], [1, 0]])]; out = {2: lev}
    for n in range(3, N + 1):
        seen = set(); new = []
        for adj, D in lev:
            for v in range(n - 1):
                a = [x[:] for x in adj] + [[v]]; a[v].append(n - 1)
                c = canon(a)
                if c in seen: continue
                seen.add(c)
                row = [x + 1 for x in D[v]]
                new.append((a, [D[i] + [row[i]] for i in range(n - 1)] + [row + [0]]))
        out[n] = new; lev = new
    return out

def charpoly(M):
    """c[0..n] with det(xI - M) = sum c[k] x^(n-k); Faddeev-LeVerrier in exact integers"""
    n = len(M); c = [1]; B = [[int(i == j) for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        AB = [[sum(M[i][t] * B[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        tr = sum(AB[i][i] for i in range(n)); ck, r = divmod(-tr, k); assert r == 0
        c.append(ck)
        B = [[AB[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return c

def delta(D):
    """delta_k(T), k = 0..n, where det(D - xI) = sum delta_k x^k"""
    n = len(D); c = charpoly(D)
    return [(-1) ** n * c[n - k] for k in range(n + 1)]

NT = 11
TREES = trees_with_D(NT)
assert [len(TREES[n]) for n in range(2, NT + 1)] == [1, 1, 2, 3, 6, 11, 23, 47, 106, 235]

def degree_counts(adj, D):
    """the seven subtree counts of Table 2, by the paper's degree formulas"""
    n = len(adj); d = [len(a) for a in adj]
    E = [(i, j) for i in range(n) for j in adj[i] if i < j]
    return dict(S1=n - 1, S2=sum(comb(x, 2) for x in d), P3=sum((d[i] - 1) * (d[j] - 1) for i, j in E),
                S3=sum(comb(x, 3) for x in d),
                P4=sum((d[i] - 1) * (d[j] - 1) for i in range(n) for j in range(i + 1, n) if D[i][j] == 2),
                Y=sum((d[i] - 1) * comb(d[j] - 1, 2) + (d[j] - 1) * comb(d[i] - 1, 2) for i, j in E),
                S4=sum(comb(x, 4) for x in d))

def forest_type(edges):
    adj = {}
    for a, b in edges: adj.setdefault(a, []).append(b); adj.setdefault(b, []).append(a)
    seen = set(); comps = []
    for v in adj:
        if v in seen: continue
        comp = [v]; seen.add(v)
        for u in comp:
            for w in adj[u]:
                if w not in seen: seen.add(w); comp.append(w)
        idx = {u: i for i, u in enumerate(comp)}
        comps.append(canon([[idx[w] for w in adj[u]] for u in comp]))
    return tuple(sorted(comps))

def forest_counts(adj, maxe):
    """N_F(T) for every forest F (no isolated vertices) with at most maxe edges"""
    n = len(adj); E = [(i, j) for i in range(n) for j in adj[i] if i < j]; cnt = {}
    for r in range(1, maxe + 1):
        for sub in itertools.combinations(E, r):
            t = forest_type(sub); cnt[t] = cnt.get(t, 0) + 1
    return cnt

def tree_code(n, E):
    adj = [[] for _ in range(n)]
    for a, b in E: adj[a].append(b); adj[b].append(a)
    return canon(adj)
def star(k): return tree_code(k + 1, [(0, i) for i in range(1, k + 1)])
def path(k): return tree_code(k + 1, [(i, i + 1) for i in range(k)])
def spider(legs):
    E = []; n = 1
    for Lg in legs:
        prev = 0
        for _ in range(Lg): E.append((prev, n)); prev = n; n += 1
    return tree_code(n, E)
S1, S2, S3, S4, S5 = (star(k) for k in range(1, 6))
P3, P4, P5 = path(3), path(4), path(5)
Y = spider([2, 1, 1]); DS = tree_code(6, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)])   # double star
def F(*c): return tuple(sorted(c))
# Table 5 (p.34), A_F for delta_0..delta_4; the delta_4 column is the one the authors found by solving equations
TABLE5 = {
 0: {F(S1): 1},
 1: {F(S1): 4, F(S2): 2, F(S1, S1): 4},
 2: {F(S1): -4, F(S2): 8, F(S1, S1): 16, F(S3): 3, F(P3): 0, F(S1, S2): 7, F(S1, S1, S1): 12},
 3: {F(S1): 0, F(S2): -4, F(S1, S1): 0, F(S3): 12, F(P3): 8, F(S1, S2): 28, F(S1, S1, S1): 48,
     F(S4): 4, F(Y): -2, F(P4): -10, F(S3, S1): 10, F(S2, S2): 12, F(P3, S1): 4, F(S2, S1, S1): 20, F(S1, S1, S1, S1): 32},
 4: {F(S1): 0, F(S2): 0, F(S1, S1): 0, F(S3): -4, F(P3): -4, F(S1, S2): 4, F(S1, S1, S1): 16,
     F(S4): 16, F(Y): 8, F(P4): 0, F(S3, S1): 40, F(S2, S2): 48, F(P3, S1): 32, F(S2, S1, S1): 80, F(S1, S1, S1, S1): 128,
     F(S5): 5, F(DS): -7, F(spider([2, 1, 1, 1])): -4, F(spider([2, 2, 1])): -15, F(spider([3, 1, 1])): -20, F(P5): -35,
     F(S4, S1): 13, F(Y, S1): 1, F(P4, S1): -15, F(S3, S2): 17, F(P3, S2): 8, F(S3, S1, S1): 28, F(P3, S1, S1): 16,
     F(S2, S2, S1): 33, F(S2, S1, S1, S1): 52, F(S1, S1, S1, S1, S1): 80}}
CONST = {0: 0, 1: -4, 2: 0, 3: 0, 4: 0}

rows = []; alltypes = set(); ntrees = 0
for n in range(2, NT + 1):
    for adj, D in TREES[n]:
        ntrees += 1
        dl = delta(D); s = (-1) ** (n - 1); c = degree_counts(adj, D)
        fc = forest_counts(adj, 5); alltypes |= set(fc); rows.append((n, fc, dl))
        # Graham-Pollak determinant and (4a)-(4d)
        assert dl[0] == s * (n - 1) * 2 ** (n - 2) and dl[n] == (-1) ** n and dl[n - 1] == 0
        assert dl[n - 2] == s * sum(D[i][j] ** 2 for i in range(n) for j in range(i + 1, n))
        if n >= 3:
            assert dl[n - 3] == s * 2 * sum(D[i][j] * D[j][k] * D[i][k]
                                            for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n))
        # Theorem 2.3 (signs) and Theorem 3.2 (powers of two)
        assert all(dl[n - k] * s > 0 for k in range(2, n + 1))
        assert all(dl[k] % 2 ** (n - k - 2) == 0 for k in range(n - 1))
        # Theorems 4.1, 4.2, 4.3
        if n >= 3: assert dl[1] == s * Fr(2) ** (n - 3) * (2 * n * c['S1'] - 2 * c['S2'] - 4)
        if n >= 4: assert dl[2] == s * Fr(2) ** (n - 4) * (2 * (n * n - n - 4) * c['S1'] - (5 * n - 7) * c['S2'] + 6 * c['S3'] - 2 * c['P3'])
        if n >= 5: assert dl[3] == s * Fr(2) ** (n - 5) * (Fr(4, 3) * (n * n - 4) * (n - 3) * c['S1'] - 2 * (3 * n * n - 11 * n + 9) * c['S2']
                        + 2 * (7 * n - 22) * c['S3'] - 4 * (n - 3) * c['P3'] - 2 * c['P4'] - 24 * c['S4'] + 4 * c['Y'] + 2 * c['S2'] ** 2)
        # Table 2: the degree formulas really count subtrees
        assert (c['S2'], c['P3'], c['S3'], c['P4'], c['Y'], c['S4']) == tuple(fc.get(F(t), 0) for t in (S2, P3, S3, P4, Y, S4))
        # Table 5, all five columns
        for k in range(5):
            if k <= n - 2:
                assert dl[k] == s * Fr(2) ** (n - k - 2) * (sum(a * fc.get(f, 0) for f, a in TABLE5[k].items()) + CONST[k]), (n, k)
        # lambda_1 = sum of |other eigenvalues| is just trace = 0 with one positive eigenvalue (Thm 2.3 corollary) - not re-proved here
print('all %d trees on 2..%d vertices: det formula, (4a-d), Thm 2.3 signs, Thm 3.2 divisibility, Thms 4.1-4.3,' % (ntrees, NT))
print('  Table 2 degree formulas and all five columns of Table 5 (including the fitted delta_4 column) hold')
assert len(alltypes) == 31          # forests with 1..5 edges, no isolated vertices

# Question (3) for k <= 4: are the A_F unique?  Rank of the matrix (N_F(T))_T,F with a constant column.
def rank(M):
    M = [r[:] for r in M]; r = 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; pv = M[r][c]; M[r] = [x / pv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r
types = sorted(alltypes)
assert rank([[Fr(fc.get(t, 0)) for t in types] + [Fr(1)] for n, fc, dl in rows]) == 32
print('Question (3): the 31 counts N_F (F with <= 5 edges) and the constant 1 are linearly independent over trees')
print('  with <= %d vertices, so the expansions of delta_0..delta_4 in Table 5 are unique' % NT)

# Appendix table (pp.37-38): printed rows (-1)^(n-1) delta_k / 2^(n-k-2), k = 1..n-2, against computation
PRINTED = {
 6: ['48 162 224 105', '46 145 184 84', '46 143 178 77', '44 126 148 65', '42 117 136 60', '36 90 100 45'],
 7: ['70 308 630 588 196', '68 286 552 488 164', '68 284 540 464 148', '68 282 528 438 132', '64 248 438 366 122',
     '64 244 442 340 108', '58 200 324 208 86', '50 156 240 190 66', '66 264 476 402 134', '66 260 460 376 120',
     '50 156 240 190 66'],
 8: ['96 520 1408 1980 1344 336', '94 493 1280 1721 1134 291', '94 491 1264 1672 1068 264', '94 489 1246 1611 984 228',
     '94 491 1262 1662 1056 255', '90 445 1080 1365 875 227', '90 441 1052 1293 790 195', '90 437 1026 1227 720 172',
     '84 426 852 1011 624 164', '84 376 822 984 564 143', '76 310 636 715 432 116', '66 245 476 525 322 91',
     '92 466 1156 1483 952 248', '92 464 1138 1432 892 223', '92 460 1110 1356 808 191', '92 460 1112 1368 824 200',
     '92 462 1128 1411 872 216', '88 418 960 1159 720 188', '88 410 920 1075 640 160', '88 412 930 1096 660 167',
     '82 349 732 829 498 131', '84 362 764 867 520 136', '90 433 996 1185 714 179']}
for n in (6, 7, 8):
    comp = sorted(tuple((-1) ** (n - 1) * delta(D)[k] // 2 ** (n - k - 2) for k in range(1, n - 1)) for adj, D in TREES[n])
    assert len(set(comp)) == len(comp)                      # no two trees share a polynomial
    printed = [tuple(map(int, r.split())) for r in PRINTED[n]]
    unmatched_c = [r for r in comp if r not in printed]
    wrong = [(i + 1, r) for i, r in enumerate(printed) if r not in comp or printed.index(r) != i]
    fixes = []
    for i, r in wrong:
        near = [c for c in unmatched_c if sum(a != b for a, b in zip(c, r)) == 1]
        fixes.append((i, r, near[0] if near else None))
    left = [c for c in unmatched_c if c not in [f[2] for f in fixes]]
    print('appendix n=%d: %d of %d printed rows agree' % (n, len(printed) - len(wrong), len(printed)))
    for i, r, c in fixes:
        if c: print('    t%d printed %s, computed %s' % (i, r, c))
        else: print('    t%d printed %s duplicates an earlier row; the tree missing from the table has %s' % (i, r, left))
    assert len(wrong) == {6: 0, 7: 3, 8: 3}[n]

# The canonical form M(T) of section 3 as a congruence:  L (D - xI) L^t = D* - x L L^t
for n in range(2, 9):
    for adj, D in TREES[n]:
        for root in range(n):
            par = {root: None}; order = [root]
            for u in order:
                for w in adj[u]:
                    if w not in par: par[w] = u; order.append(w)
            Lm = []
            for v in order:
                r = [0] * n; r[v] = 1
                if par[v] is not None: r[par[v]] = -1
                Lm.append(r)
            mul = lambda A, B: [[sum(A[i][t] * B[t][j] for t in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
            Lt = [list(c) for c in zip(*Lm)]
            Dstar = mul(mul(Lm, D), Lt); G = mul(Lm, Lt)
            assert Dstar == [[0] + [1] * (n - 1)] + [[1] + [-2 * (i == j) for j in range(1, n)] for i in range(1, n)]
            for a in range(n):
                for b in range(n):
                    va, vb = order[a], order[b]
                    if a == b: want = 1 if a == 0 else 2
                    elif a == 0 or b == 0: want = -1 if D[va][vb] == 1 else 0           # root - child
                    elif par[va] == vb or par[vb] == va: want = -1                      # parent - child edges
                    elif par[va] == par[vb]: want = 1                                   # sibling edges
                    else: want = 0
                    assert G[a][b] == want        # Theorem 3.1: M = D* - xG has entries -x, 1+x, 1, -2(1+x), x, -x, 0
print('M(T) = L(D - xI)L^t = D* - x LL^t with D* = [[0,1],[1,-2I]] the same for every tree (all trees <= 8 vertices, all roots);')
print('  the lower block -2I is D on the hyperplane sum = 0 in the edge basis: sum d_ij x_i x_j = -2 sum_e (x(below e))^2')
# the 6-vertex example polynomial of section 3 occurs among the trees on 6 vertices
assert any(delta(D) == [-80, -368, -580, -368, -84, 0, 1] for adj, D in TREES[6])

# Question (1): does the distance polynomial determine the tree?
E1 = [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(3,7),(4,8),(6,9),(7,10),(8,11),(8,12),(9,13),(9,14),(13,15),(14,16)]
E2 = [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(3,7),(4,8),(8,9),(8,10),(9,11),(10,12),(11,13),(12,14),(13,15),(13,16)]
def from_edges(n, E):
    adj = [[] for _ in range(n)]
    for a, b in E: adj[a].append(b); adj[b].append(a)
    D = []
    for s in range(n):
        d = [-1] * n; d[s] = 0; q = [s]
        for u in q:
            for w in adj[u]:
                if d[w] < 0: d[w] = d[u] + 1; q.append(w)
        D.append(d)
    return adj, D
(a1, D1), (a2, D2) = from_edges(17, E1), from_edges(17, E2)
assert canon(a1) != canon(a2) and charpoly(D1) == charpoly(D2)
print('Question (1): two non-isomorphic trees on 17 vertices with the same distance polynomial (pair listed in this file)')
def cospectral_classes(n, level):
    groups = {}
    for adj, D in level:
        t2 = sum(x * x for r in D for x in r)
        t3 = sum(sum(a * b for a, b in zip(D[i], D[j])) * D[i][j] for i in range(n) for j in range(n))
        groups.setdefault((t2, t3), []).append(D)
    found = 0
    for g in groups.values():
        if len(g) > 1:
            cps = [tuple(charpoly(D)) for D in g]; found += len(cps) - len(set(cps))
    return found
NMAX = 17 if SLOW else 13
BIG = trees_with_D(NMAX)
for n in range(2, NMAX + 1):
    c = cospectral_classes(n, BIG[n])
    assert c == (1 if n == 17 else 0)
print('  exhaustive: no coincidence among trees on <= %d vertices%s' % (min(NMAX, 16), '; exactly one coincident pair at n = 17' if SLOW else ' (run with "slow" for 17)'))

# =====================================================================================
section('1976_05  Distances determined by a union of arithmetic progressions')
# =====================================================================================
def line_gaps(P):
    P = sorted(set(P)); return [b - a for a, b in zip(P, P[1:])]
def circle_gaps(P, C):
    P = sorted({x % C for x in P}); return [b - a for a, b in zip(P, P[1:] + [P[0] + C])]

rng = random.Random(1); worst = {}
for trial in range(6000):                        # Theorem 1: step 1 on the line, at most 3k-3 gap lengths (k >= 2)
    k = rng.randint(2, 5); P = set()
    for i in range(k):
        a = Fr(rng.randint(0, 60), rng.choice([1, 2, 3, 7, 12, 60]))
        P |= {a + x for x in range(rng.randint(1, 7))}
    P = sorted(P); gaps = line_gaps(P); d = len(set(gaps))
    assert d <= 3 * k - 3; worst[k] = max(worst.get(k, 0), d)
    # reader's proof: a gap (x,x') "propagates" if (x+1,x'+1) is again a gap; every length has a last, non-propagating
    # occurrence, and non-propagating gaps inject into 3 slots per maximal progression (2 fewer on the line)
    S = set(P); chains = sum(1 for x in P if x + 1 not in S)
    nxt = dict(zip(P, P[1:]))
    nonprop = sum(1 for x, y in nxt.items() if not (x + 1 in S and nxt.get(x + 1) == y + 1))
    assert d <= nonprop <= 3 * chains - 2 and (chains == 1 or d <= 3 * chains - 3)
print('line, 6000 random unions: gap lengths <= 3k-3; max seen', dict(sorted(worst.items())))
worst = {}
for trial in range(6000):                        # Theorem 2: on a circle, at most 3k gap lengths
    k = rng.randint(1, 4); q = rng.choice([97, 101, 211, 997]); th = Fr(rng.randint(1, q - 1), q); P = set()
    for i in range(k):
        a = Fr(rng.randint(0, 10 ** 6), 10 ** 6 + 3)
        P |= {(a + x * th) % 1 for x in range(rng.randint(1, 13))}
    g = circle_gaps(P, 1); d = len(set(g)); assert d <= 3 * k; worst[k] = max(worst.get(k, 0), d)
    Ps = sorted(P); S = set(Ps); nxt = dict(zip(Ps, Ps[1:] + [Ps[0]]))
    chains = sum(1 for x in Ps if (x + th) % 1 not in S)
    nonprop = sum(1 for x, y in nxt.items() if not ((x + th) % 1 in S and nxt[(x + th) % 1] == (y + th) % 1))
    assert d <= nonprop <= 3 * chains
print('circle, 6000 random unions: gap lengths <= 3k; max seen', dict(sorted(worst.items())))
print('  in every case  #lengths <= #non-propagating gaps <= 3*(number of maximal progressions) [-2 on the line]')

for k in range(2, 9):                            # the paper's extremal example on the line (p.74)
    P = list(range(0, k + 1))
    for i in range(1, k): P += [x + Fr(1, 3 ** i) for x in range(i, i + k + 1)]
    g = set(line_gaps(P))
    want = {Fr(1, 3 ** i) for i in range(k)} | {Fr(2, 3 ** i) for i in range(1, k)} | {1 + Fr(1, 3 ** (k - 1)) - Fr(1, 3 ** i) for i in range(1, k - 1)}
    assert g == want and len(g) == 3 * k - 3 and len(set(P)) == k * (k + 1)
def circle_example(k):                           # the paper's example on a circle of circumference 2k + 1/sqrt2
    val = lambda z: float(z[0]) + float(z[1]) * math.sqrt(2)          # numbers a + b*sqrt2, compared numerically, subtracted exactly
    C = (Fr(2 * k), Fr(1, 2))
    pts = [(Fr(x), Fr(0)) for x in range(-1, k + 1)]
    for i in range(1, k - 2): pts += [(x + Fr(1, 3 ** i), Fr(0)) for x in range(i, i + k + 1)]
    for j in (k - 2, k - 1): pts += [(x + Fr(1, 3 ** j), Fr(0)) for x in range(j, j + k + 2)]
    red = set()
    for a, b in pts:
        while val((a, b)) < 0: a, b = a + C[0], b + C[1]
        while val((a, b)) >= val(C): a, b = a - C[0], b - C[1]
        red.add((a, b))
    red = sorted(red, key=val)
    return len(red), len({(q[0] - p[0], q[1] - p[1]) for p, q in zip(red, red[1:] + [(red[0][0] + C[0], red[0][1] + C[1])])})
for k in range(3, 9): assert circle_example(k)[1] == 3 * k
print('the printed extremal examples give exactly 3k-3 (line, k(k+1) points) and 3k (circle) lengths for k up to 8')

# How many points are needed?  The paper guesses that O(k^2) may be the right order.  It is not:
for k in range(2, 41):
    r = random.Random(k); f = [Fr(x, 10 ** 6 + 3) for x in sorted(r.sample(range(1, 10 ** 6), k))]
    P = []
    for j in range(k - 1): P += [j + f[j], j + 1 + f[j]]            # k-1 progressions of two points ...
    P.append(k + f[k - 2])                                           # ... the last of them gets a third point
    P += [t + f[k - 1] for t in range(k - 1)]                        # one progression of k-1 points
    g = line_gaps(P)
    assert len(set(P)) == 3 * k - 2 and len(set(g)) == len(g) == 3 * k - 3
print('line: 3k-2 points in k progressions with all 3k-3 gaps different, k = 2..40 (3k-2 is trivially least possible)')
def circle_min(k, tries):
    r = random.Random(3)
    for t in range(tries):
        x = r.randint(2, k + 2); lens = [2] * (k - 2) + [x, k + 4 - x]
        C = Fr(r.randint(10 ** 5, (k + 3) * 10 ** 5), 10 ** 5 + 3)
        P = set()
        for l in lens:
            a = Fr(r.randint(0, 10 ** 7), 10 ** 6 + 33)
            P |= {(a + i) % C for i in range(l)}
        if len(P) == 3 * k and len(set(circle_gaps(P, C))) == 3 * k: return True
    return False
KS = (2, 3, 4, 5) if SLOW else (2, 3, 4)
assert all(circle_min(k, 400000) for k in KS)
print('circle: 3k points in k progressions with all 3k gaps different, found for k =', KS, '(3k is trivially least possible; k = 1 needs 4)')

# =====================================================================================
section('1976_06  Addressing graphs which have simple skeletons')
# =====================================================================================
def apsp(adj):
    n = len(adj); D = []
    for s in range(n):
        d = [-1] * n; d[s] = 0; q = [s]
        for u in q:
            for w in adj[u]:
                if d[w] < 0: d[w] = d[u] + 1; q.append(w)
        D.append(d)
    return D
def finish(D, n, N, prods):
    """Skeleton vertices are 0..n-1.  prods = the n-1 (or fewer) products A'(e)B'(e).  Complete them with one product
    y*C(y) per outside vertex if the deficiencies allow it; return the N-1 products or None."""
    cnt = [[0] * N for _ in range(N)]
    for A, B in prods:
        if A & B: return None
        for a in A:
            for b in B: cnt[a][b] += 1; cnt[b][a] += 1
    C = {y: set() for y in range(n, N)}
    for u in range(N):
        for v in range(u + 1, N):
            diff = D[u][v] - cnt[u][v]
            if v < n:
                if diff != 0: return None
            elif u < n:
                if diff not in (0, 1): return None
                if diff: C[v].add(u)
            else:
                if diff not in (0, 1, 2): return None
                if diff >= 1: C[u].add(v)
                if diff == 2: C[v].add(u)
    return prods + [({y}, C[y]) for y in range(n, N)]
def verify(D, N, prods):
    """the products are an addressing of length N-1: pair (u,v) is separated by exactly d(u,v) products"""
    assert len(prods) == N - 1
    for u in range(N):
        for v in range(u + 1, N):
            assert sum(1 for A, B in prods if (u in A and v in B) or (u in B and v in A)) == D[u][v]
def graph_from(Hadj, nbsets, oo_edges):
    n = len(Hadj); m = len(nbsets); adj = [set(a) for a in Hadj] + [set() for _ in range(m)]
    for y, S in zip(range(n, n + m), nbsets):
        for w in S: adj[y].add(w); adj[w].add(y)
    for u, v in oo_edges: adj[u].add(v); adj[v].add(u)
    return apsp([sorted(a) for a in adj])
def random_with_skeleton(Hadj, r, mmax=4, p=0.35):
    n = len(Hadj); DH = apsp(Hadj)
    while True:
        m = r.randint(1, mmax); N = n + m; nb = []
        for y in range(m):
            v = r.randrange(n); S = {v}
            for w in range(n):
                if w != v and all(DH[w][z] <= 2 for z in S) and r.random() < 0.3: S.add(w)
            nb.append(S)
        oo = [(n + i, n + j) for i in range(m) for j in range(i + 1, m) if r.random() < p]
        D = graph_from(Hadj, nb, oo)
        if all(D[u][v] == DH[u][v] for u in range(n) for v in range(n)): return N, D
def all_with_skeleton(Hadj, m):
    """every graph consisting of the skeleton plus m outside vertices (up to relabelling the outside vertices)"""
    n = len(Hadj); DH = apsp(Hadj)
    oo = [(n + i, n + j) for i in range(m) for j in range(i + 1, m)]
    nbsets = [S for r in range(1, n + 1) for S in itertools.combinations(range(n), r) if all(DH[u][v] <= 2 for u in S for v in S)]
    for choice in itertools.combinations_with_replacement(nbsets, m):
        for mask in range(1 << len(oo)):
            D = graph_from(Hadj, choice, [e for b, e in enumerate(oo) if mask >> b & 1])
            if all(D[u][v] == DH[u][v] for u in range(n) for v in range(n)): yield n + m, D

# --- Theorem 1: complete skeleton.  Rule (ii) as printed ("for each i, 1 <= i <= n-1") and corrected ("1 <= i < m")
def thm1(D, n, N, printed):
    A = [{i} for i in range(n - 1)]; B = [set(range(i + 1, n)) for i in range(n - 1)]
    for x in range(n, N):
        if D[x][n - 1] == 1:
            for i in range(n - 1):
                if D[x][i] == 2: B[i].add(x)
        else:
            m = max(i for i in range(n) if D[x][i] == 1); A[m].add(x)
            for i in range(n - 1 if printed else m):
                if D[x][i] == 2: B[i].add(x)
    return finish(D, n, N, list(zip(A, B)))
K3 = [[1, 2], [0, 2], [0, 1]]
D = graph_from(K3, [{0}, {1}], [(3, 4)])        # x ~ x1, x' ~ x2, x ~ x'; x3 adjacent to neither
assert thm1(D, 3, 5, True) is None and thm1(D, 3, 5, False) is not None
r = random.Random(5); bad_printed = 0; T = 4000
for t in range(T):
    n = r.randint(2, 5); N, D = random_with_skeleton([[j for j in range(n) if j != i] for i in range(n)], r)
    bad_printed += thm1(D, n, N, True) is None
    verify(D, N, thm1(D, n, N, False))
assert bad_printed > 0
print('Theorem 1 as printed fails on a 5-vertex graph and on %d of %d random graphs; with "1 <= i < m" it never fails' % (bad_printed, T))

# --- Tree skeletons, rooted at vertex 0 and labelled in preorder.  Outside y is anchored at its least neighbour h in H
# and copies the side of h at every skeleton edge, except that it is left out of some edges.  Walking away from h, put
# f(x) = d_H(h,x) - d_G(y,x) (nondecreasing, values -1,0,1).  Three local rules for leaving an edge (u,v) out:
#   'G': the first edge where f becomes >= 0;   'S': the first edge where f becomes 1;   'M': every edge where f increases.
# rule = (rule on edges towards the root, rule on downward edges into subtrees before h, ... after h).
def tree_rule(D, par, N, rule):
    n = len(par); Rup, Rbef, Raft = rule
    ch = [[] for _ in range(n)]
    for i in range(1, n): ch[par[i]].append(i)
    below = [None] * n
    def sub(v):
        s = {v}
        for c in ch[v]: s |= sub(c)
        below[v] = s; return s
    sub(0)
    A = {v: set(below[v]) for v in range(1, n)}; B = {v: set(range(n)) - below[v] for v in range(1, n)}
    for y in range(n, N):
        h = min(v for v in range(n) if D[y][v] == 1)
        st = [(h, -1, 0)]
        while st:
            u, frm, s = st.pop()
            for v in ch[u] + ([par[u]] if par[u] >= 0 else []):
                if v == frm: continue
                e, R = (u, Rup) if v == par[u] else (v, Raft if v > h else Rbef)
                fv = D[h][v] - D[y][v]
                om = (s == 0 and fv == 1) if R == 'S' else (s == 0 and fv >= 0) if R == 'G' else ((s == 0 and fv >= 0) or (s == 1 and fv == 1))
                if not om: (A[e] if h in below[e] else B[e]).add(y)
                st.append((v, u, s + om))
    return finish(D, n, N, [(A[v], B[v]) for v in range(1, n)])
def hadj(par):
    H = [[] for _ in par]
    for i in range(1, len(par)): H[i].append(par[i]); H[par[i]].append(i)
    return H
PRINTED2 = ('G', 'S', 'S')     # Theorem 2 as printed: a(y) on the left (first f >= 0), b(y) on the right (first f = 1)
REPAIR2 = ('M', 'S', 'S')      # leave out every left edge across which f increases
P4par = [-1, 0, 1, 2]
D = graph_from(hadj(P4par), [{0, 1, 2}, {3}], [(4, 5)])     # y' ~ x1,x2,x3;  y ~ x4;  y ~ y'
assert tree_rule(D, P4par, 6, PRINTED2) is None and tree_rule(D, P4par, 6, REPAIR2) is not None
tot = bad_p = bad_r = 0
for n, m in ((2, 3), (3, 3), (4, 3), (5, 2), (6, 2)) + (((5, 3), (3, 4)) if SLOW else ()):
    par = [-1] + list(range(n - 1))
    for N, D in all_with_skeleton(hadj(par), m):
        tot += 1; bad_p += tree_rule(D, par, N, PRINTED2) is None
        res = tree_rule(D, par, N, REPAIR2)
        if res is None: bad_r += 1
        else: verify(D, N, res)
assert bad_p > 0 and bad_r == 0
print('Theorem 2 (path skeleton) as printed: d\'(y,y\') = 2 > d(y,y\') = 1 on a 6-vertex graph; it fails on %d of %d small graphs' % (bad_p, tot))
print('  leaving out every left edge where the deficiency grows repairs all %d of these ...' % tot)
D8 = graph_from(hadj(P4par), [{0, 1, 2}, {2, 3}, {0, 1}, {3}], [(4, 7), (5, 6)])
assert tree_rule(D8, P4par, 8, REPAIR2) is None
def method_solvable(D, par, N):
    """Is there ANY way to extend the edge cuts (each outside vertex on side A, side B or neither, per edge)?"""
    n = len(par); ch = [[] for _ in range(n)]
    for i in range(1, n): ch[par[i]].append(i)
    below = [None] * n
    def sub(v):
        s = {v}
        for c in ch[v]: s |= sub(c)
        below[v] = s; return s
    sub(0)
    E = list(range(1, n)); side = lambda e, x: 1 if x in below[e] else -1
    opts = [[pat for pat in itertools.product((1, -1, 0), repeat=len(E))
             if all(D[y][x] - sum(1 for e, p in zip(E, pat) if p and p != side(e, x)) in (0, 1) for x in range(n))]
            for y in range(n, N)]
    ok = lambda i, p, j, q: D[n + i][n + j] - sum(1 for a, b in zip(p, q) if a and b and a != b) in (0, 1, 2)
    sol = []
    def bt(i):
        if i == N - n: return True
        for p in opts[i]:
            if all(ok(j, sol[j], i, p) for j in range(i)):
                sol.append(p)
                if bt(i + 1): return True
                sol.pop()
        return False
    return bt(0)
assert method_solvable(D8, P4par, 8)
print('  ... but that rule fails in turn on an 8-vertex graph, although suitable A\'(e), B\'(e) exist there')
r = random.Random(99); T = 1500 if SLOW else 400; unsolved = 0
for kind in ('path', 'tree'):
    for t in range(T):
        n = r.randint(2, 7)
        par = [-1] + (list(range(n - 1)) if kind == 'path' else [r.randrange(i) for i in range(1, n)])
        if kind == 'tree':                                   # relabel in preorder
            ch = [[] for _ in range(n)]
            for i in range(1, n): ch[par[i]].append(i)
            order = []; st = [0]
            while st:
                u = st.pop(); order.append(u); st.extend(reversed(ch[u]))
            lab = {u: i for i, u in enumerate(order)}; p2 = [-1] * n
            for i in range(1, n): p2[lab[i]] = lab[par[i]]
            par = p2
        N, D = random_with_skeleton(hadj(par), r, 5)
        unsolved += not method_solvable(D, par, N)
assert unsolved == 0
print('  the skeleton method itself (some choice of extended cuts) succeeded on all %d random path- and %d random tree-skeleton graphs' % (T, T))
tot = 0
for n, m in ((2, 3), (3, 3), (4, 3), (3, 4)) + (((5, 3), (4, 4)) if SLOW else ()):
    par = [-1] + list(range(n - 1))
    for N, D in all_with_skeleton(hadj(par), m):
        tot += 1; assert method_solvable(D, par, N)
print('  and on all %d graphs with a path skeleton of 2-%d vertices and 3-4 outside vertices (exhaustive)' % (tot, 5 if SLOW else 4))
def preorder_parents(n):
    """parent arrays of all rooted ordered trees on n vertices labelled in preorder"""
    def rec(par, stack):
        if len(par) == n: yield par[:]; return
        i = len(par)
        for d in range(len(stack)):
            yield from rec(par + [stack[len(stack) - 1 - d]], stack[:len(stack) - d] + [i])
    yield from rec([-1], [0])
tot = 0
for n, m in ((3, 3), (4, 3), (5, 2)) + (((5, 3), (6, 2)) if SLOW else ()):
    for par in preorder_parents(n):
        for N, D in all_with_skeleton(hadj(par), m):
            tot += 1; verify(D, N, tree_rule(D, par, N, ('M', 'M', 'S')))
print('tree skeletons: the rooted rule (M,M,S) works on all %d graphs with <= 3 outside vertices tried (all rooted ordered trees);' % tot)
print('  it is the rule that fails on the 8-vertex path example above, so it is not a proof for trees')
# --- Theorem 3 (star skeleton; proof "left to the reader"): centre 0, leaves 1..n.  Reader's rule = ('S','S','G'):
# y adjacent to the centre copies the centre, leaving out leaf edges e_i with d(y,l_i) = 1; otherwise y copies its least
# adjacent leaf l_h and is left out of e_i when d(y,l_i) = 1, or d(y,l_i) = 2 and i > h.
tot = 0
for n, m in ((3, 3), (4, 3), (5, 2), (6, 2)) + (((5, 3), (4, 4)) if SLOW else ()):
    par = [-1] + [0] * (n - 1)
    for N, D in all_with_skeleton(hadj(par), m):
        tot += 1; verify(D, N, tree_rule(D, par, N, ('S', 'S', 'G')))
print('Theorem 3 (star skeleton): the reader\'s explicit rule gives an addressing of length N-1 for all %d small graphs' % tot)

# =====================================================================================
section('1976_07  On the permanent of Schur\'s matrix')
# =====================================================================================
def spread_distribution(n):
    """u_n(r) = number of permutations pi of Z_n with sum k*pi(k) = r (mod n).  Subset DP; the residue distribution of
    each state is packed into one big integer and multiplied by x^(k*j) through a cyclic shift."""
    Bt = factorial(n).bit_length() + 1; full = (1 << (n * Bt)) - 1
    def rot(x, s):
        s %= n
        return x if s == 0 else ((x << (s * Bt)) | (x >> ((n - s) * Bt))) & full
    fix = n % 2 == 1                  # n odd: pi -> pi + c preserves the spread, so fix pi(0) = 0 and multiply by n
    cur = {1 if fix else 0: 1}
    for k in range(1 if fix else 0, n):
        nxt = {}
        for mask, vec in cur.items():
            for j in range(n):
                if not mask >> j & 1:
                    m2 = mask | 1 << j; nxt[m2] = nxt.get(m2, 0) + rot(vec, k * j)
        cur = nxt
    vec = cur[(1 << n) - 1]
    return [((vec >> (r * Bt)) & ((1 << Bt) - 1)) * (n if fix else 1) for r in range(n)]
def mobius(n):
    m = 1; p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0: return 0
            m = -m
        p += 1
    return -m if n > 1 else m
def P_from_u(u):
    n = len(u); return sum(u[d % n] * mobius(n // d) for d in range(1, n + 1) if n % d == 0)     # formula (3)
TABLE1 = {3: [0, 3, 3], 4: [4, 8, 4, 8], 5: [20, 25, 25, 25, 25], 6: [144, 108, 108, 144, 108, 108],
          7: [630] + [735] * 6, 8: [5696, 4608, 5248, 4608, 5696, 4608, 5248, 4608],
          9: [39366, 40824, 40824, 39285, 40824, 40824, 39285, 40824, 40824],
          10: [366400, 362000, 362000, 362000, 362000, 366400, 362000, 362000, 362000, 362000]}
TABLE2 = {1: 1, 3: -3, 5: -5, 7: -105, 9: 81, 11: 6765, 13: 175747, 15: 30375, 17: 25219857, 19: 142901109, 21: 4548104883}
U = {}
for n in list(range(1, 11)) + [11, 13, 15, 17] + ([19, 21] if SLOW else []):
    U[n] = u = spread_distribution(n)
    assert sum(u) == factorial(n)
    if n in TABLE1: assert u == TABLE1[n], (n, u)
    assert all(u[r] == u[math.gcd(r, n) % n] for r in range(n))                 # Fact 3
    P = P_from_u(u)
    if n > 1:                                                                    # (2): P_n = sum u_n(r) eps^r
        z = sum(u[r] * complex(math.cos(2 * math.pi * r / n), math.sin(2 * math.pi * r / n)) for r in range(n))
        assert abs(z - P) < 1e-6 * max(1, abs(P))
    if n % 2 == 0:
        assert P == 0 and all(u[r] == u[(r + n // 2) % n] for r in range(n))     # Theorem 1 and Fact 2
    else:
        assert P == TABLE2[n] and all(x % n == 0 for x in u) and P % 2 == 1      # Table 2, (5)-(6), Theorem 5
        assert abs(P) <= n ** (n / 2)                                            # Hadamard bound from (24)
ODD = sorted(n for n in U if n % 2)
for p in (5, 7, 11, 13, 17, 19):
    if p in U:
        assert (U[p][0] - factorial(p - 1)) * p == P_from_u(U[p]) * (p - 1)      # (3')
        assert (TABLE2[p] - factorial(p)) % p ** 3 == 0                          # Theorem 2
for p, q in ((7, 3), (11, 5), (19, 3)):                                          # Theorem 3: p = 2q^a + 1
    assert TABLE2[p] % q == 0
assert -31152650265 % 11 == 0 and (-31152650265 - factorial(23)) % 23 ** 3 == 0  # P_23 as printed: Thms 2 and 3
for n, p, a in ((9, 3, 1), (9, 3, 2), (15, 3, 1), (15, 5, 1), (21, 3, 1), (21, 7, 1)):   # Theorem 4
    e = (p ** a - 1) * n // ((p - 1) * p ** a); assert TABLE2[n] % p ** e == 0
assert 6765 == 3 * 5 * 11 * 41 and 175747 == 11 * 13 * 1229 and 30375 == 3 ** 5 * 5 ** 3 and 25219857 == 3 * 13 * 17 * 38039
assert 142901109 == 3 ** 2 * 13 * 19 * 64283 and 4548104883 == 3 ** 8 * 7 ** 3 * 43 * 47 and 31152650265 == 3 ** 2 * 5 * 11 * 23 * 733 * 3733
print('Table 1 (u_n(r), n <= 10) and P_n for odd n <=', ODD[-1], 'recomputed; Thms 1-5, (3\'), Facts 2-3, all printed factorizations hold')
print('  Theorem 3 also explains the factor 3 of P_19 (19 = 2*3^2 + 1), which the paper does not list among its instances')
print('  |P_n| / sqrt(n!):', ', '.join('%d: %.2f' % (n, abs(TABLE2[n]) / math.sqrt(factorial(n))) for n in sorted(TABLE2) if n >= 5),
      ', 23: %.2f' % (31152650265 / math.sqrt(factorial(23))))

# =====================================================================================
section('1976_08  Resource constrained scheduling as generalized bin packing')
# =====================================================================================
def W(a):          # the new weighting function, p.261
    if a <= Fr(1, 6): return Fr(6, 5) * a
    if a <= Fr(1, 3): return Fr(9, 5) * a - Fr(1, 10)
    if a <= Fr(1, 2): return Fr(6, 5) * a + Fr(1, 10)
    return Fr(6, 5) * a + Fr(4, 10)
def W_old(a):      # the 1972-74 function: the same up to 1/2, then 1
    return W(a) if a <= Fr(1, 2) else Fr(1)
for Wf, name in ((W, 'new'), (W_old, 'old')):
    M = 120
    best = [Fr(0)] * (M + 1); best_small = [Fr(0)] * (M + 1)
    for c in range(1, M + 1):
        best[c] = max([best[c - 1]] + [best[c - i] + Wf(Fr(i, M)) for i in range(1, c + 1)])
        best_small[c] = max([best_small[c - 1]] + [best_small[c - i] + Wf(Fr(i, M)) for i in range(1, min(c, M // 2) + 1)])
    # Lemma 1.  The new W attains 17/10 (61/120 + 41/120 + 18/120); the old one only approaches it.
    assert best_small[M] == Fr(3, 2) and (best[M] == Fr(17, 10) if name == 'new' else Fr(169, 100) <= best[M] < Fr(17, 10))
assert all(W(Fr(i, 600)) >= Fr(6, 5) * Fr(i, 600) for i in range(601))          # Lemma 2, first part
assert all(W(Fr(i, 600)) >= Fr(6, 5) * Fr(i, 600) + Fr(2, 5) for i in range(301, 601))
assert max(W(Fr(i, 600)) for i in range(601)) == Fr(8, 5)
print('weighting function: a legal bin weighs at most 17/10 (3/2 without a piece > 1/2), on the grid of multiples of 1/120;')
print('  W(a) >= 6a/5 everywhere and W(a) = 6a/5 + 2/5 above 1/2, which give Lemma 2')

a = [1]
for i in range(8): a.append(a[-1] * (a[-1] + 1))
assert a[:5] == [1, 2, 6, 42, 1806] and [x + 1 for x in a[:5]] == [2, 3, 7, 43, 1807]      # Sylvester's sequence minus one
for Bn in range(1, 8): assert sum(Fr(1, x + 1) for x in a[:Bn]) == 1 - Fr(1, a[Bn])
const = float(sum(Fr(1, x) for x in a))
assert abs(const - 1.6910302067) < 1e-9
print('a_1 = 1, a_{i+1} = a_i(a_i+1): 1, 2, 6, 42, 1806, ...; a_i + 1 is Sylvester\'s sequence; sum 1/a_i = %.10f' % const)
print('  (this is the 1963_02 splitting 1/x = 1/(x+1) + 1/(x(x+1)) iterated from x = 1)')

def first_fit(sizes):
    bins = []
    for x in sizes:
        for b in bins:
            if sum(b) + x <= 1: b.append(x); break
        else: bins.append([x])
    return len(bins)
def optimum(sizes):
    n = len(sizes); full = (1 << n) - 1
    fits = [m for m in range(1, full + 1) if sum(sizes[i] for i in range(n) if m >> i & 1) <= 1]
    best = {0: 0}; frontier = [0]; k = 0
    while full not in best:
        k += 1; new = []
        for s in frontier:
            low = (~s & full) & -(~s & full)
            for m in fits:
                if m & low and not m & s and (s | m) not in best: best[s | m] = k; new.append(s | m)
        frontier = new
    return best[full]
r = random.Random(8); worst = Fr(0)
for t in range(300):
    n = r.randint(3, 9)
    L = [r.choice([Fr(1, 2), Fr(1, 3), Fr(1, 6), Fr(1, 7), Fr(1, 4)]) + Fr(r.randint(-3, 3), 200) for _ in range(n)]
    ff, opt = first_fit(L), optimum(L)
    assert ff <= -(-17 * opt // 10); worst = max(worst, Fr(ff, opt))               # Theorem 1: FF <= ceil(17 L*/10)
print('Theorem 1 (FF(L) <= ceil(1.7 L*)): 300 random lists of <= 9 pieces, worst ratio seen', worst)

def generalized_ff(order, R, preds, s):
    """bins are filled one at a time; a task may enter the current bin if all its predecessors are in earlier bins"""
    binof = {}; left = list(order); b = 0
    while left:
        load = [Fr(0)] * s; rest = []
        for x in left:
            if all(binof.get(p, b) < b for p in preds.get(x, ())) and all(load[j] + R[x][j] <= 1 for j in range(s)):
                binof[x] = b; load = [load[j] + R[x][j] for j in range(s)]
            else: rest.append(x)
        left = rest; b += 1
    return b
def thm4_example(s, k):
    """the list of pp.284-286 with FF(L) = s(k^2+k-4)/2 + k and L* <= k"""
    eps = Fr(1, 4 * s * s * k * k); zero = [Fr(0)] * s
    order = []; R = {}; preds = {}
    for i in range(1, k + 1):
        order += [('w', i), ('wp', i)]; R[('w', i)] = zero; R[('wp', i)] = [s * eps] * s
        preds[('w', i)] = [('w', i - 1)] if i > 1 else []
        preds[('wp', i)] = [('w', j) for j in range(1, i)]
    for l in range(s):
        for i in range(1, k):
            x = ('x', l, i); order.append(x)
            R[x] = [Fr(1) if h == l else Fr(0) for h in range(s)] if i == k - 1 else [1 - (s - 1) * eps if h == l else eps for h in range(s)]
            preds[x] = []
            for j in range(1, i + 1):
                y, z = ('y', l, i, j), ('z', l, i, j); order += [y, z]
                R[y] = zero; R[z] = [s * eps] * s
                if (i, j) == (k - 2, k - 2): R[z] = [Fr(0) if h == l else s * eps for h in range(s)]
                preds[y] = [x] if j == 1 else [('y', l, i, j - 1)]
                preds[z] = [x] + ([('y', l, i, j - 1)] if j > 1 else [])
    for l in range(s):                       # x_l(k-1) precedes every task of the later regions except x_h(k-1)
        for t in order:
            if t[0] in 'xyz' and t[1] > l and t != ('x', t[1], k - 1): preds[t] = preds[t] + [('x', l, k - 1)]
    # the k-bin packing of p.286 (Bin 2 read with y_l(k-1,1), as the general formula for Bin i gives)
    binof = {}
    for i in range(1, k + 1): binof[('w', i)] = i; binof[('wp', i)] = k
    for l in range(s):
        for i in range(1, k):
            binof[('x', l, i)] = k - i
            for j in range(1, i + 1):
                binof[('z', l, i, j)] = k
                binof[('y', l, i, j)] = k if j == i else (k - i) + j
    for t in order:
        assert all(binof[p] < binof[t] for p in preds[t])
    for b in range(1, k + 1):
        assert all(sum(R[t][h] for t in order if binof[t] == b) <= 1 for h in range(s))
    return generalized_ff(order, R, preds, s)
for s in (1, 2, 3):
    for k in (3, 4, 5, 6):
        assert thm4_example(s, k) == s * (k * k + k - 4) // 2 + k
print('Theorem 4 lower-bound list: generalized FF uses exactly s(k^2+k-4)/2 + k bins and the k-bin packing is legal (s <= 3, k <= 6)')
# with the printed bound eps < 1/(2sk^2) the last bin of that packing can overflow when s >= 5:
load = lambda s, k: Fr(s, 2 * s * k * k) * (k + s * k * (k - 1) // 2 - 1)        # supremum of the load of Bin k in one resource
assert load(4, 1000) < 1 and load(5, 10) > 1
print('  (Bin k carries s*eps*(k + s*k(k-1)/2 - 1) of each resource: fine for eps < 1/(2sk^2) only when s <= 4)')

print('\nall batch-09 checks passed  [%.0fs]' % (time.time() - T0))
