#!/usr/bin/env python3
"""#35 -- a critical (minimal non-cubical) graph with e/n > 4/3 (Garey-Graham 1975, question (5)).

Cubical = embeddable in some hypercube Q(N): an injective vertex map sending edges to edges.
Critical = not cubical, every proper subgraph cubical (equivalently: connected, not cubical, G-e cubical
for every edge e).

G13: 13 vertices, 18 edges.  Checks:
  1. exhaustive embedding search (spanning tree, coordinate labels in canonical order), validated
     against an independent direct-placement search on random graphs;
  2. G13 not cubical (also by the hand argument in the note: the forced labels of the 3-square ladder);
  3. an explicit cube embedding of G13 - e for each of the 18 edges (printed; each is a certificate);
  4. images of G13 under the paper's transformation T (Thm 1: +3 vertices, +4 edges) are critical,
     checked directly (2 iterates with --quick, 3 by default).
"""
import sys, itertools, random, time
QUICK = "--quick" in sys.argv
T0 = time.time()

def adjacency(n, E):
    adj = {v: set() for v in range(n)}
    for a, b in E: adj[a].add(b); adj[b].add(a)
    return adj

def comps(n, adj):
    seen, out = set(), []
    for s in range(n):
        if s in seen: continue
        c = [s]; seen.add(s)
        for u in c:
            for w in sorted(adj[u]):
                if w not in seen: seen.add(w); c.append(w)
        out.append(c)
    return out

def embed_component(order, adj):
    """positions as bitmasks; vertex order = BFS order; each new vertex is placed at parent XOR one
    coordinate bit; new coordinates introduced in canonical order (bit maxlab+1 only).  Complete, since any
    embedding can be translated (root -> 0) and its coordinates permuted into this normal form."""
    idx = {v: i for i, v in enumerate(order)}
    par = {v: min((u for u in adj[v] if idx[u] < idx[v]), key=lambda u: idx[u]) for v in order[1:]}
    back = {v: [u for u in adj[v] if idx[u] < idx[v] and u != par[v]] for v in order[1:]}
    pos = {order[0]: 0}; used = {0}
    def rec(i, maxlab):
        if i == len(order): return True
        v = order[i]
        for lab in range(maxlab + 2):
            x = pos[par[v]] ^ (1 << lab)
            if x in used or any(bin(x ^ pos[u]).count("1") != 1 for u in back[v]): continue
            pos[v] = x; used.add(x)
            if rec(i + 1, max(maxlab, lab)): return True
            del pos[v]; used.discard(x)
        return False
    return dict(pos) if rec(1, -1) else None

def embedding(n, E):
    adj = adjacency(n, E); pos = {}; shift = 0
    cs = comps(n, adj)
    if len(cs) == 1:
        return embed_component(cs[0], adj)
    for c in cs:
        p = embed_component(c, adj)
        if p is None: return None
        width = max(1, max(p.values()).bit_length())
        for v in c: pos[v] = p[v] << shift          # disjoint coordinate blocks; components never collide
        shift += width + 1
        for v in c: pos[v] |= 1 << (shift - 1)       # distinguish components (a private coordinate)
    return pos

def check_embedding(n, E, pos):
    return len(set(pos.values())) == n and all(bin(pos[a] ^ pos[b]).count("1") == 1 for a, b in E)

def is_critical(n, E):
    if len(comps(n, adjacency(n, E))) != 1 or embedding(n, E) is not None: return False
    return all(embedding(n, [f for f in E if f != e]) is not None for e in E)

def brute_cubical(n, E):
    """different search: BFS order, try all positions in Q(n-1) adjacent to every placed neighbour"""
    adj = adjacency(n, E)
    for c in comps(n, adj):
        d = max(len(c) - 1, 1); idx = {v: i for i, v in enumerate(c)}; pos = {c[0]: 0}; used = {0}
        def rec(i):
            if i == len(c): return True
            v = c[i]; pl = [u for u in adj[v] if idx[u] < i]
            for b in range(d):
                x = pos[pl[0]] ^ (1 << b)
                if x in used or any(bin(x ^ pos[u]).count("1") != 1 for u in pl): continue
                pos[v] = x; used.add(x)
                if rec(i + 1): return True
                del pos[v]; used.discard(x)
            return False
        if not rec(1): return False
    return True

print("== 1. validation of the embedding search")
rng = random.Random(35); k = 0
for _ in range(150 if QUICK else 400):
    n = rng.randint(5, 9); A = list(range(n // 2)); B = list(range(n // 2, n))
    E = [(a, b) for a in A for b in B if rng.random() < 0.55]
    p = embedding(n, E); assert (p is not None) == brute_cubical(n, E)
    if p is not None: assert check_embedding(n, E, p)
    k += 1
K23 = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
assert is_critical(5, K23) and is_critical(5, [(i, (i + 1) % 5) for i in range(5)])
print("   %d random bipartite graphs: agrees with direct placement; K_{3,2} and C_5 critical" % k)

G13 = [(0, 1), (0, 2), (0, 10), (1, 7), (2, 3), (3, 4), (3, 9), (4, 5), (5, 6), (5, 8), (5, 10), (6, 7),
       (6, 12), (7, 8), (7, 9), (8, 11), (9, 12), (10, 11)]
print("== 2.-3. G13")
adj = adjacency(13, G13); assert len(comps(13, adj)) == 1 and len(G13) == 18
print("   degrees:", sorted(len(adj[v]) for v in range(13)), " e/n = 18/13 = %.4f > 4/3" % (18 / 13))
assert embedding(13, G13) is None
if not QUICK:
    t = time.time(); assert not brute_cubical(13, G13)
    print("   direct-placement search in Q(12) agrees (%.0fs)" % (time.time() - t))
print("   G13 is not cubical")
for e in G13:
    H = [f for f in G13 if f != e]; p = embedding(13, H); assert p is not None and check_embedding(13, H, p)
    N = max(p.values()).bit_length()
    print("   G13 - %-8s embeds in Q(%d): %s" % (e, N, " ".join(format(p[v], "0%db" % N) for v in range(13))))

print("== 4. images under T (Fig. 3 of the paper, as reconstructed: 4-cycle a-c-b-x with deg x = 2)")
def T_sites(n, E):
    a_ = adjacency(n, E); out = []
    for x in range(n):
        if len(a_[x]) != 2: continue
        p, q = sorted(a_[x])
        for a, b in ((p, q), (q, p)):
            for c in a_[a] & a_[b]:
                if c != x: out.append((a, c, b, x))
    return out
def apply_T(n, E, a, c, b, x):
    y, z, d = n, n + 1, n + 2
    return n + 3, [e for e in E if set(e) != {x, b}] + [(a, y), (y, z), (x, z), (z, d), (d, b)]
n, E = 13, list(G13)
for it in range(2 if QUICK else 3):
    s = T_sites(n, E); assert s
    n, E = apply_T(n, E, *s[0]); t = time.time()
    assert is_critical(n, E)
    print("   T^%d(G13): %d vertices, %d edges, critical (checked directly, %.1fs); e/n = %.4f" % (it + 1, n, len(E), time.time() - t, len(E) / n))
print("PASS: #35 G13 (13 vertices, 18 edges) is critical, e/n = 18/13 > 4/3 (%.1fs)" % (time.time() - T0))
