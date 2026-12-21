#!/usr/bin/env python3
"""E4 -- Graham & Winkler, "On isometric embeddings of graphs", Trans. AMS 288 (1985), p.532.

Printed: "any tree T_n with n edges has exactly n blocks, each being a single edge K_2 having det(D(K_2)) = -1,
cof(K_2) = 2."  Here cof(H) is the sum of the cofactors of the distance matrix D(H).
Check: cof D(K_2) = -2.  With the [GHH] block formulas
    cof D(G) = prod_k cof D(G_k),   det D(G) = sum_k det D(G_k) prod_{i != k} cof D(G_i),
the value -2 gives det D(T_n) = n(-1)(-2)^(n-1) = (-1)^n n 2^(n-1) (Graham-Pollak, the paper's (2)) and
cof D(T_n) = (-2)^n; the printed +2 gives -n 2^(n-1), wrong in sign for every even n.
We verify on every tree with at most 8 vertices (Pruefer codes) in exact integer arithmetic.  --quick: <= 7 vertices.
"""
import sys, itertools, time
from fractions import Fraction

QUICK = '--quick' in sys.argv
T0 = time.time()

def ok(cond, msg):
    if not cond:
        print('FAIL:', msg); sys.exit(1)

def det(M):
    A = [[Fraction(x) for x in row] for row in M]; n = len(A); d = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None: return 0
        if p != c: A[c], A[p] = A[p], A[c]; d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            if f:
                for k in range(c, n): A[r][k] -= f * A[c][k]
    return int(d)

def cof(M):
    """sum of all cofactors = sum_{i,j} (-1)^{i+j} det(M minus row i, column j)"""
    n = len(M); s = 0
    for i in range(n):
        for j in range(n):
            minor = [row[:j] + row[j + 1:] for k, row in enumerate(M) if k != i]
            s += (-1) ** (i + j) * (det(minor) if minor else 1)
    return s

DK2 = [[0, 1], [1, 0]]
ok(det(DK2) == -1, 'det D(K2) = -1')
ok(cof(DK2) == -2, 'cof D(K2) = -2')
print('D(K2) = [[0,1],[1,0]]: det = %d, cofactors C11 = C22 = 0, C12 = C21 = -1, cof = %d (printed: 2)'
      % (det(DK2), cof(DK2)))

def prufer_trees(V):
    if V == 2:
        yield [(0, 1)]; return
    for seq in itertools.product(range(V), repeat=V - 2):
        deg = [1] * V
        for x in seq: deg[x] += 1
        edges = []; seq = list(seq)
        for x in seq:
            leaf = min(i for i in range(V) if deg[i] == 1)
            edges.append((leaf, x)); deg[leaf] -= 1; deg[x] -= 1
        u, v = [i for i in range(V) if deg[i] == 1]
        edges.append((u, v)); yield edges

def dist_matrix(V, edges):
    adj = [[] for _ in range(V)]
    for u, v in edges: adj[u].append(v); adj[v].append(u)
    D = []
    for s in range(V):
        d = [-1] * V; d[s] = 0; Q = [s]
        for x in Q:
            for y in adj[x]:
                if d[y] < 0: d[y] = d[x] + 1; Q.append(y)
        D.append(d)
    return D

Vmax = 7 if QUICK else 8
seen = 0
for V in range(2, Vmax + 1):
    n = V - 1
    shapes = set()
    for edges in prufer_trees(V):
        D = dist_matrix(V, edges)
        key = tuple(sorted(sum(row) for row in D))      # cheap dedup of isomorphic copies
        if key in shapes: continue
        shapes.add(key); seen += 1
        dD, cD = det(D), cof(D)
        ok(dD == (-1) ** n * n * 2 ** (n - 1), 'Graham-Pollak det formula')
        ok(cD == (-2) ** n, 'cof D(T) = (-2)^n')
        ok(dD == n * (-1) * (-2) ** (n - 1), 'GHH with cof(K2) = -2')
        if n % 2 == 0: ok(dD != n * (-1) * 2 ** (n - 1), 'GHH with +2 has the wrong sign for even n')
print('trees with <= %d vertices (%d checked): det D = (-1)^n n 2^(n-1) = n(-1)(-2)^(n-1), cof D = (-2)^n; '
      'with cof(K2) = +2 the block formula gives -n 2^(n-1)' % (Vmax, seen))
print('\nPASS  E4: cof D(K2) = -2, not 2 (%.1fs)' % (time.time() - T0))
