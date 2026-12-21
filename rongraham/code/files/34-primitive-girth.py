#!/usr/bin/env python3
"""#34 -- primitive graphs of large girth (Graham 1970, question 5).

A graph is *decomposable* if it has a simple cutset (= a matching cut: a bipartition (A,B), both sides
non-empty, every vertex with at most one neighbour on the other side), *primitive* if it is indecomposable
but every proper subgraph is decomposable, *completely decomposable* (CD) if every subgraph is decomposable.

Checks:
  1. a matching-cut solver with propagation, validated against brute force over all bipartitions;
  2. a primitivity test (connected + no matching cut + every G-e CD), validated against the literal
     definition (all subgraphs) on small graphs;
  3. PG(2,q) incidence graphs: girth 6, and more than W(n-1) edges for q >= 5 (so, by Graham 1970 Thm 2,
     not CD, hence containing a primitive subgraph of girth >= 6);
  4. the explicit graphs G24 (24 vertices, 40 edges, girth 6) and G76 (76 vertices, 135 edges, girth 8):
     primitive; G24 embeds in the PG(2,3) incidence graph, G76 in the incidence graph of the
     generalized quadrangle W(3);
  5. --census: compiles (cc) and runs the C enumerator of V-01 (copied verbatim) for girth >= 6 up to
     17 vertices (~5 min) or, with --census18, 18 vertices (~30 min).

    python3 34-primitive-girth.py --quick    (< 10 s)
    python3 34-primitive-girth.py            (same as --quick plus extra random validation)
    python3 34-primitive-girth.py --census   (adds the C census to 17 vertices)
"""
import sys, itertools, random, time, os, subprocess, tempfile

QUICK = "--quick" in sys.argv
sys.setrecursionlimit(10000)
T0 = time.time()
pc = lambda x: bin(x).count("1")
def W(k): return sum(pc(j) for j in range(k + 1))

# ---------------------------------------------------------------- matching cuts
def find_matching_cut(adj, verts):
    """adj: dict v -> set of neighbours; verts: vertex set inducing a connected graph.
    Returns (A, B) or None.  For each edge uv in turn, search for a matching cut with u in A, v in B
    (constraint propagation + branching); afterwards uv is known not to cross, which is recorded."""
    verts = sorted(verts); vs = set(verts)
    nb = {v: [w for w in adj[v] if w in vs] for v in verts}
    same = {v: [] for v in verts}
    def assign(side, w, s, stack):
        side[w] = s; stack.append(w); stack.extend(x for x in nb[w] if x in side)
    def propagate(side, stack):
        while stack:
            v = stack.pop(); s = side[v]
            for w in same[v]:
                if w in side:
                    if side[w] != s: return False
                else: assign(side, w, s, stack)
            across = [w for w in nb[v] if w in side and side[w] != s]
            if len(across) > 1: return False
            if across:                                   # v already has its one neighbour across
                for w in nb[v]:
                    if w not in side: assign(side, w, s, stack)
            for w in nb[v]:                              # two neighbours on one side force w there
                if w not in side:
                    cnt = [0, 0]
                    for x in nb[w]:
                        if x in side: cnt[side[x]] += 1
                    if cnt[0] >= 2 and cnt[1] >= 2: return False
                    if cnt[0] >= 2 or cnt[1] >= 2: assign(side, w, 0 if cnt[0] >= 2 else 1, stack)
        return True
    def search(side):
        if len(side) == len(verts): return side
        best = max((v for v in verts if v not in side), key=lambda v: sum(1 for w in nb[v] if w in side))
        for s in (0, 1):
            s2 = dict(side); s2[best] = s
            if propagate(s2, [best] + [w for w in nb[best] if w in s2]):
                r = search(s2)
                if r: return r
        return None
    for u in verts:
        for w in nb[u]:
            if u < w:
                side = {u: 0, w: 1}
                if propagate(side, [u, w]):
                    r = search(side)
                    if r:
                        A = {v for v in verts if r[v] == 0}
                        assert is_matching_cut(adj, vs, A)
                        return A, vs - A
                same[u].append(w); same[w].append(u)
    return None

def is_matching_cut(adj, vs, A):
    B = vs - A
    if not A or not B: return False
    return all(len([w for w in adj[v] if w in vs and ((w in A) != (v in A))]) <= 1 for v in vs)

def brute_has_matching_cut(adj, vs):
    vs = sorted(vs); first = vs[0]
    for r in range(0, len(vs) - 1):
        for rest in itertools.combinations(vs[1:], r):
            if is_matching_cut(adj, set(vs), {first, *rest}): return True
    return False

def components(adj, vs):
    vs = set(vs); out = []
    while vs:
        s = vs.pop(); c = {s}; st = [s]
        while st:
            v = st.pop()
            for w in adj[v]:
                if w in vs: vs.discard(w); c.add(w); st.append(w)
        out.append(c)
    return out

def completely_decomposable(adj, vs):
    """CD iff every component with >= 2 vertices has a matching cut (A,B) with G[A], G[B] CD.
    Any matching cut will do: a connected subgraph meeting both A and B is disconnected by the
    crossing edges it contains, which form a matching."""
    stack = [set(vs)]
    while stack:
        S = stack.pop()
        for c in components(adj, S):
            if len(c) < 2: continue
            r = find_matching_cut(adj, c)
            if r is None: return False
            stack += [r[0], r[1]]
    return True

def graph(n, E):
    adj = {v: set() for v in range(n)}
    for a, b in E: adj[a].add(b); adj[b].add(a)
    return adj

def is_primitive(n, E):
    """primitive <=> connected, no matching cut, and G-e CD for every edge e.  (Every proper subgraph
    of a connected graph with >= 2 vertices lies in some G-e; disconnected graphs count as decomposable
    via the empty cutset, as in Graham 1970 / Garey-Graham 1975.)"""
    adj = graph(n, E); V = set(range(n))
    if len(components(adj, V)) != 1 or find_matching_cut(adj, V) is not None: return False
    for (a, b) in E:
        adj[a].discard(b); adj[b].discard(a)
        ok = completely_decomposable(adj, V)
        adj[a].add(b); adj[b].add(a)
        if not ok: return False
    return True

def literal_primitive(n, E):
    """literal definition: G indecomposable, every proper subgraph (vertex subset x edge subset) decomposable"""
    def decomposable(vs, Es):
        if len(vs) < 2: return False          # K1: neither (convention of both papers)
        adj = {v: set() for v in vs}
        for a, b in Es: adj[a].add(b); adj[b].add(a)
        if len(components(adj, vs)) > 1: return True
        return brute_has_matching_cut(adj, set(vs))
    if decomposable(set(range(n)), E): return False
    for k in range(2, n + 1):
        for vs in itertools.combinations(range(n), k):
            Es = [e for e in E if e[0] in vs and e[1] in vs]
            for r in range(len(Es) + 1):
                for sub in itertools.combinations(Es, r):
                    if k == n and r == len(Es): continue
                    if not decomposable(set(vs), list(sub)): return False
    return True

def girth(n, E):
    adj = graph(n, E); best = 10 ** 9
    for s in range(n):
        d = {s: 0}; par = {s: -1}; q = [s]
        for u in q:
            for v in adj[u]:
                if v not in d: d[v] = d[u] + 1; par[v] = u; q.append(v)
                elif par[u] != v: best = min(best, d[u] + d[v] + 1)
    return best

print("== 1. matching-cut solver vs brute force")
rng = random.Random(34); tested = 0
for trial in range(300 if QUICK else 1500):
    n = rng.randint(3, 10); p = rng.choice([0.25, 0.35, 0.5, 0.7])
    E = [(a, b) for a in range(n) for b in range(a + 1, n) if rng.random() < p]
    adj = graph(n, E)
    for c in components(adj, set(range(n))):
        if len(c) < 2: continue
        f = find_matching_cut(adj, c) is not None
        assert f == brute_has_matching_cut(adj, c); tested += 1
print("   %d random connected graphs (3-10 vertices): solver agrees with brute force" % tested)

print("== 2. primitivity test vs the literal definition")
K3 = [(0, 1), (1, 2), (0, 2)]
K23 = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
C5c = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2)]
diamond = [(0, 1), (1, 2), (0, 2), (1, 3), (2, 3)]
theta = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (5, 6), (6, 2)]
for name, n, E in (("K3", 3, K3), ("K_{2,3}", 5, K23), ("C5+chord", 5, C5c), ("diamond", 4, diamond), ("theta7", 7, theta)):
    a, b = is_primitive(n, E), literal_primitive(n, E)
    assert a == b; print("   %-9s primitive = %s (both tests)" % (name, a))
assert is_primitive(3, K3) and not is_primitive(4, diamond)

print("== 3. the 1975 argument with explicit dense girth-6 graphs: PG(2,q) incidence graphs")
def pg2(q):
    pts = [(x, y, 1) for x in range(q) for y in range(q)] + [(x, 1, 0) for x in range(q)] + [(1, 0, 0)]
    n = len(pts)
    return 2 * n, [(i, n + j) for i, p in enumerate(pts) for j, l in enumerate(pts)
                   if (p[0] * l[0] + p[1] * l[1] + p[2] * l[2]) % q == 0]
for q in (2, 3, 5, 7, 11):
    n, E = pg2(q)
    print("   PG(2,%2d): n = %4d, e = %5d, W(n-1) = %5d, e > W(n-1): %s" % (q, n, len(E), W(n - 1), len(E) > W(n - 1)))
    if q >= 5: assert len(E) > W(n - 1)
n, E = pg2(5); assert girth(n, E) == 6
n, E = pg2(3); assert girth(n, E) == 6 and not completely_decomposable(graph(n, E), set(range(n)))
print("   PG(2,3) incidence graph (26 v, 52 e <= W(25) = 57) is not CD either (direct test)")

print("== 4. explicit primitive graphs")
G24 = [(0, 20), (0, 21), (0, 22), (0, 23), (1, 13), (1, 16), (1, 19), (1, 23), (2, 12), (2, 15), (2, 18), (2, 23),
       (3, 17), (3, 18), (3, 19), (3, 20), (4, 13), (4, 15), (4, 17), (4, 22), (5, 12), (5, 16), (5, 17), (5, 21),
       (6, 14), (6, 15), (6, 20), (7, 14), (7, 18), (7, 21), (8, 11), (8, 14), (8, 23), (9, 11), (9, 16), (9, 18),
       (9, 22), (10, 11), (10, 12), (10, 13)]
G76 = [(0, 38), (0, 39), (0, 40), (0, 41), (1, 42), (1, 43), (1, 44), (1, 45), (2, 46), (2, 48), (3, 49), (3, 50),
       (3, 51), (3, 52), (4, 38), (4, 42), (4, 46), (4, 49), (5, 38), (5, 53), (5, 54), (5, 55), (6, 38), (6, 56),
       (6, 57), (7, 42), (7, 58), (7, 59), (7, 60), (8, 46), (8, 61), (8, 62), (8, 63), (9, 49), (9, 64), (9, 65),
       (9, 66), (10, 42), (10, 67), (10, 68), (11, 49), (11, 70), (11, 71), (11, 72), (12, 46), (12, 73), (12, 74),
       (12, 75), (13, 39), (13, 43), (13, 47), (13, 50), (14, 39), (14, 58), (14, 61), (14, 64), (15, 39), (15, 67),
       (15, 70), (15, 73), (16, 43), (16, 56), (16, 65), (16, 74), (17, 47), (17, 57), (17, 59), (17, 71), (18, 50),
       (18, 62), (18, 68), (19, 63), (19, 72), (20, 50), (20, 54), (20, 60), (20, 75), (21, 55), (21, 66), (21, 69),
       (22, 40), (22, 44), (22, 51), (23, 40), (23, 60), (23, 63), (23, 66), (24, 40), (24, 68), (24, 71), (24, 74),
       (25, 44), (25, 57), (25, 64), (25, 75), (26, 58), (26, 72), (27, 51), (27, 61), (27, 69), (28, 44), (28, 55),
       (28, 62), (28, 70), (29, 54), (29, 65), (30, 41), (30, 45), (30, 48), (30, 52), (31, 59), (31, 62), (32, 69),
       (32, 72), (32, 75), (33, 48), (33, 56), (33, 60), (33, 70), (34, 52), (34, 57), (34, 63), (34, 67), (35, 45),
       (35, 54), (35, 61), (35, 71), (36, 52), (36, 55), (36, 58), (36, 74), (37, 48), (37, 53), (37, 64), (37, 68)]

def gq_w3():
    """incidence graph of W(3): points of PG(3,3), lines totally isotropic for x0y1-x1y0+x2y3-x3y2"""
    F = 3
    pts = []
    for v in itertools.product(range(F), repeat=4):
        if any(v):
            lead = next(x for x in v if x)
            if lead == 1: pts.append(v)
    def form(x, y): return (x[0] * y[1] - x[1] * y[0] + x[2] * y[3] - x[3] * y[2]) % F
    def span(x, y):
        S = set()
        for a in range(F):
            for b in range(F):
                w = tuple((a * x[i] + b * y[i]) % F for i in range(4))
                if any(w):
                    lead = next(c for c in w if c); inv = 1 if lead == 1 else 2
                    S.add(tuple((inv * c) % F for c in w))
        return frozenset(S)
    lines = set()
    for x, y in itertools.combinations(pts, 2):
        if form(x, y) == 0: lines.add(span(x, y))
    lines = sorted(lines, key=sorted); idx = {p: i for i, p in enumerate(pts)}; n = len(pts)
    return n + len(lines), [(idx[p], n + j) for j, L in enumerate(lines) for p in L]

def bfs_dist(adj, s):
    d = {s: 0}; q = [s]
    for u in q:
        for w in adj[u]:
            if w not in d: d[w] = d[u] + 1; q.append(w)
    return d

def embeds(nH, EH, nG, EG, g):
    """backtracking subgraph monomorphism H -> G for graphs of the same girth g.  Pruning: a path of
    length d < g/2 in H maps to a non-backtracking walk of length d in G, which in a graph of girth g is
    the unique shortest path; so dist_G(phi u, phi w) = dist_H(u, w) whenever dist_H(u, w) < g/2."""
    H, G = graph(nH, EH), graph(nG, EG)
    dH = {u: bfs_dist(H, u) for u in range(nH)}; dG = {x: bfs_dist(G, x) for x in range(nG)}
    r = (g - 1) // 2
    order = []; seen = set()
    for s in sorted(range(nH), key=lambda v: -len(H[v])):
        if s in seen: continue
        seen.add(s); q = [s]
        for u in q:
            order.append(u)
            for w in sorted(H[u], key=lambda v: -len(H[v])):
                if w not in seen: seen.add(w); q.append(w)
    phi = {}; used = set()
    def rec(i):
        if i == len(order): return True
        u = order[i]; mapped = [phi[w] for w in H[u] if w in phi]
        cand = set(G[mapped[0]]) if mapped else set(range(nG))
        near = [(w, dH[u][w]) for w in phi if dH[u].get(w, 99) <= r]
        for x in sorted(cand - used):
            if len(G[x]) >= len(H[u]) and all(dG[x].get(phi[w], 99) == dd for w, dd in near):
                phi[u] = x; used.add(x)
                if rec(i + 1): return True
                del phi[u]; used.discard(x)
        return False
    if not rec(0): return None
    assert all(phi[b] in G[phi[a]] for a, b in EH) and len(set(phi.values())) == nH
    return phi

for name, n, E, g in (("G24", 24, G24, 6), ("G76", 76, G76, 8)):
    t = time.time()
    assert len(set(map(frozenset, E))) == len(E) and girth(n, E) == g
    degs = sorted(len(v) for v in graph(n, E).values())
    prim = is_primitive(n, E); assert prim
    print("   %s: %d vertices, %d edges, girth %d, degrees %d..%d: PRIMITIVE (%.1fs)" % (name, n, len(E), g, degs[0], degs[-1], time.time() - t))
nP, EP = pg2(3); assert embeds(24, G24, nP, EP, 6)
nW, EW = gq_w3(); assert nW == 80 and len(EW) == 160 and girth(nW, EW) == 8
t = time.time(); assert embeds(76, G76, nW, EW, 8)
print("   G24 is a subgraph of the PG(2,3) incidence graph; G76 is a subgraph of the W(3) incidence graph (80 v, girth 8) (%.1fs)" % (time.time() - t))

if "--census" in sys.argv or "--census18" in sys.argv:
    nmax = 18 if "--census18" in sys.argv else 17
    vpath = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "zk", "_verify", "V-01-checks.py")
    src = open(vpath).read(); i = src.index("C_PRIM = r'''") + len("C_PRIM = r'''"); j = src.index("'''", i)
    d = tempfile.mkdtemp(prefix="nb34_"); cfile = os.path.join(d, "prim.c"); open(cfile, "w").write(src[i:j])
    subprocess.check_call(["cc", "-O2", "-o", cfile[:-2], cfile]); t = time.time()
    out = subprocess.run([cfile[:-2], "6", str(nmax)], capture_output=True, text=True).stdout.splitlines()
    cnt = [int(l.split("primitive ")[1]) for l in out if l.startswith("n=")]
    print("== 5. census: primitive graphs of girth >= 6 on 2..%d vertices: %s (%.0fs)" % (nmax, cnt, time.time() - t))
    assert sum(cnt) == 0

print("PASS: #34 primitive graphs of girth 6 (24 v) and 8 (76 v) verified (%.1fs)" % (time.time() - T0))
