#!/usr/bin/env python3
"""V-09 verification checks (standard library only).

    python3 V-09-checks.py           default run (about 30-60 s)
    python3 V-09-checks.py --slow    adds: 2-colour threshold 60 for 1/x+1/y=1/z (~50 s),
                                     k=3 domino tilings of 27x10 and 10x32 (~4 min),
                                     n=6 cyclic-route Monte Carlo
    python3 V-09-checks.py --veryslow  adds k=3 tilings of 11x18, 12x17, 12x20, 13x16, 14x15, 14x16
                                     (cross-section 11-14 rows; hours, not completed in V-09)

Claims: FINDINGS #35, #36, #65, #67, #74, #76, #77, #5.
All algorithms here are written independently of the batch scripts.
"""
import sys, itertools, math, random, time

SLOW = "--slow" in sys.argv or "--veryslow" in sys.argv
VERYSLOW = "--veryslow" in sys.argv
sys.setrecursionlimit(100000)

def head(s):
    print("\n=== " + s); sys.stdout.flush()

# ---------------------------------------------------------------- #35 cubical / critical graphs
# Embedding search: BFS spanning tree; each tree edge gets a coordinate label, labels introduced in
# canonical (first-occurrence) order; position = XOR of labels along the tree path.  Every embedding
# into a cube can be normalised this way (translate the root to 0, permute coordinates), so the
# search is exhaustive.  Non-tree edges must join positions at Hamming distance 1; positions distinct.

def comps(n, E):
    adj = {v: set() for v in range(n)}
    for a, b in E: adj[a].add(b); adj[b].add(a)
    seen, out = set(), []
    for s in range(n):
        if s in seen: continue
        c = [s]; seen.add(s); i = 0
        while i < len(c):
            for w in sorted(adj[c[i]]):
                if w not in seen: seen.add(w); c.append(w)
            i += 1
        out.append(c)
    return adj, out

def embed_connected(order, adj):
    idx = {v: i for i, v in enumerate(order)}
    parent = {order[0]: None}
    for v in order[1:]:
        parent[v] = min((u for u in adj[v] if idx[u] < idx[v]), key=lambda u: idx[u])
    back = {v: [u for u in adj[v] if idx[u] < idx[v] and u != parent[v]] for v in order}
    pos = {order[0]: 0}; used = {0}
    def rec(i, maxlab):
        if i == len(order): return True
        v = order[i]; pp = pos[parent[v]]
        for lab in range(maxlab + 2):
            x = pp ^ (1 << lab)
            if x in used: continue
            if any(bin(x ^ pos[u]).count("1") != 1 for u in back[v]): continue
            pos[v] = x; used.add(x)
            if rec(i + 1, max(maxlab, lab)): return True
            del pos[v]; used.discard(x)
        return False
    return dict(pos) if rec(1, -1) else None

def is_cubical(n, E):
    adj, cs = comps(n, E)
    return all(embed_connected(c, adj) is not None for c in cs)

def is_critical(n, E):
    """paper's definition: G not cubical, every proper subgraph cubical.  Isolated vertices never
    matter (adding an isolated vertex to a cubical graph keeps it cubical), so it suffices to
    test G and G - e for every edge e."""
    if is_cubical(n, E): return False
    return all(is_cubical(n, [f for f in E if f != e]) for e in E)

def brute_cubical(n, E):
    """different search: place vertices in BFS order directly in Q(len(c)-1) (Fact 1), no label symmetry"""
    adj, cs = comps(n, E)
    for c in cs:
        d = max(len(c) - 1, 1); pos = {c[0]: 0}; used = {0}
        idx = {v: i for i, v in enumerate(c)}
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

G13 = [(0,1),(0,2),(0,10),(1,7),(2,3),(3,4),(3,9),(4,5),(5,6),(5,8),(5,10),(6,7),(6,12),(7,8),(7,9),(8,11),(9,12),(10,11)]

def apply_T(n, E, a, c, b, x):
    """T of Theorem 1 as reconstructed in batch 08 (4-cycle a-c-b-x, deg x = 2): delete x-b, add y,z,d,
    edges a-y, y-z, x-z, z-d, d-b (+3 vertices, +4 edges).  Only used to produce further test graphs;
    their criticality is checked directly, not inferred from Theorem 1."""
    y, z, d = n, n + 1, n + 2
    E2 = [e for e in E if set(e) != {x, b}] + [(a, y), (y, z), (x, z), (z, d), (d, b)]
    return n + 3, E2

def T_sites(n, E):
    adj, _ = comps(n, E); out = []
    for x in range(n):
        if len(adj[x]) != 2: continue
        p, q = sorted(adj[x])
        for a, b in ((p, q), (q, p)):
            for c in adj[a] & adj[b]:
                if c != x: out.append((a, c, b, x))
    return out

def check_35():
    head("#35  1975_01 question (5): a critical graph with e/n > 4/3")
    rnd = random.Random(1)
    # validate the checker against an independent brute force
    agree = 0
    for t in range(250):
        n = rnd.randint(6, 9); A = list(range(n // 2)); B = list(range(n // 2, n))
        E = [(a, b) for a in A for b in B if rnd.random() < 0.55]
        assert is_cubical(n, E) == brute_cubical(n, E); agree += 1
    for t in range(150):
        V = rnd.sample(range(16), rnd.randint(4, 12)); ix = {v: i for i, v in enumerate(V)}
        E = [(ix[a], ix[b]) for a in V for b in V if a < b and bin(a ^ b).count("1") == 1 and rnd.random() < 0.8]
        assert is_cubical(len(V), E)
    assert not is_cubical(5, [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)]) and is_critical(5, [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)])
    assert is_critical(5, [(i, (i + 1) % 5) for i in range(5)])
    print("checker agrees with a direct-placement brute force on %d random bipartite graphs; Q4 subgraphs cubical; K_{2,3}, C_5 critical" % agree)
    # G13
    deg = sorted(sum(1 for e in G13 if v in e) for v in range(13))
    adj, cs = comps(13, G13); assert len(cs) == 1
    col = {0: 0}; st = [0]
    while st:
        v = st.pop()
        for w in adj[v]:
            if w not in col: col[w] = 1 - col[v]; st.append(w)
            else: assert col[w] != col[v]
    assert len(G13) == 18 and not is_cubical(13, G13)
    for e in G13:
        assert is_cubical(13, [f for f in G13 if f != e])
    assert is_critical(13, G13)
    print("G13: connected, bipartite, 13 vertices, 18 edges, degrees", deg, "-> CRITICAL (not cubical; G13-e cubical for all 18 e)")
    print("   e/n = 18/13 = %.4f > 4/3 = %.4f;  Theorem 2 bound W(11)/11 = %.4f not violated" % (18 / 13, 4 / 3, sum(bin(i).count('1') for i in range(1, 12)) / 11))
    # T-iterates (checked directly)
    n, E = 13, list(G13); ratios = []
    for step in range(2):
        s = T_sites(n, E); assert s
        n, E = apply_T(n, E, *s[0])
        assert is_critical(n, E); ratios.append("%d/%d" % (len(E), n))
    print("   two T-iterates of G13 checked critical directly:", ratios, "(both > 4/3)")

# ---------------------------------------------------------------- #36 g(n,n) = O(n)
def longest_path_vertices(n, adj):
    best = 1 if n else 0
    reach = [0] * (1 << n)
    for v in range(n): reach[1 << v] |= 1 << v
    for mask in range(1, 1 << n):
        e = reach[mask]
        if not e: continue
        best = max(best, bin(mask).count("1"))
        for v in range(n):
            if e >> v & 1:
                w = adj[v] & ~mask
                while w:
                    lb = w & -w; reach[mask | lb] |= lb; w ^= lb
    return best

def kstar(n, adj):
    for k in range(1, n + 1):
        ok = True
        for A in itertools.combinations(range(n), k):
            NA = 0; Am = 0
            for a in A: NA |= adj[a]; Am |= 1 << a
            free = sum(1 for v in range(n) if not (Am >> v & 1) and not (NA >> v & 1))
            if free >= k: ok = False; break
        if ok: return k
    return n

def check_36():
    head("#36  1975_07: g(n,n) = O(n) (DFS lemma + union bound)")
    cnt = tight = 0
    for n in range(1, 7):
        pairs = list(itertools.combinations(range(n), 2))
        for bits in range(1 << len(pairs)):
            adj = [0] * n
            for i, (a, b) in enumerate(pairs):
                if bits >> i & 1: adj[a] |= 1 << b; adj[b] |= 1 << a
            k = kstar(n, adj); L = longest_path_vertices(n, adj)
            assert L >= n - 2 * k + 2; cnt += 1
            if L == n - 2 * k + 2: tight += 1
    print("DFS lemma (every two disjoint k-sets joined => path on >= m-2k+2 vertices): all %d graphs on <=6 vertices; equality in %d" % (cnt, tight))
    # union bound with the disjoint-sets property (not the paper's partition property)
    # N = 3n vertices, k = n/2, G(N, p = C/N): P(some disjoint k-sets with no edge) <= 3^N (1-p)^(k^2) <= exp(n(3 ln 3 - C/12))
    C = 40
    expo = 3 * math.log(3) - C / 12
    assert expo < 0
    for n in (10**3, 10**4, 10**5):
        N = 3 * n; k = n // 2; p = C / N
        logP = N * math.log(3) + k * k * math.log1p(-p)
        assert logP < -10
    print("union bound: N=3n, k=n/2, p=40/N gives log P(bad) <= n(3 ln3 - 40/12) = %.3f n < 0; expected edges ~ 20N = 60n;" % expo)
    print("   delete any n vertices: 2n remain, property survives, path on >= 2n - n + 2 = n+2 vertices.  g(n,n) <= ~120n w.h.p. construction")

# ---------------------------------------------------------------- #65 cyclic routes
def Fvec(perm, p):
    x = [0.0] * len(p); pr = 1.0
    for j in perm:
        x[j] = pr * (1 - p[j]); pr *= p[j]
    return x

def gsolve(M, b):
    n = len(M); A = [row[:] + [b[i]] for i, row in enumerate(M)]
    for c in range(n):
        piv = max(range(c, n), key=lambda r: abs(A[r][c]))
        A[c], A[piv] = A[piv], A[c]
        for r in range(n):
            if r != c:
                f = A[r][c] / A[c][c]
                for k in range(c, n + 1): A[r][k] -= f * A[c][k]
    return [A[i][n] / A[i][i] for i in range(n)]

def cyclic_fraction(n, p, samples, seed=1):
    """uniform points of conv{F(pi)} (= base polytope of 1 - prod_S p_i, Edmonds), cyclic test by solving
    the n x n system for each of the (n-1)! cyclic families directly (not via the Hamiltonian criterion)"""
    rnd = random.Random(seed)
    subsets = [S for r in range(1, n) for S in itertools.combinations(range(n), r)]
    tot = 1 - math.prod(p); cyc = []
    for rest in itertools.permutations(range(1, n)):
        order = (0,) + rest
        cols = [Fvec(order[i:] + order[:i], p) for i in range(n)]
        cyc.append([[cols[j][i] for j in range(n)] for i in range(n)])
    lo = [(1 - p[i]) * math.prod(p[j] for j in range(n) if j != i) for i in range(n)]
    hi = [1 - p[i] for i in range(n)]
    inside = good = 0
    while inside < samples:
        x = [rnd.uniform(lo[i], hi[i]) for i in range(n - 1)]; x.append(tot - sum(x))
        if not (lo[-1] <= x[-1] <= hi[-1]): continue
        if any(sum(x[i] for i in S) > 1 - math.prod(p[i] for i in S) + 1e-15 for S in subsets): continue
        inside += 1
        if any(min(gsolve(M, x)) >= -1e-12 for M in cyc): good += 1
    return good / inside

def check_65():
    head("#65  1981_07: cyclic routes reach (n-1)!/n^(n-2) of the polytope as blocking -> 1")
    # vertices of the base polytope by greedy = F(pi): check identity
    p = [0.3, 0.6, 0.8, 0.95]
    for perm in itertools.permutations(range(4)):
        x = Fvec(perm, p); pref = []
        for j in perm:
            S = pref + [j]
            g = (1 - math.prod(p[i] for i in S)) - (1 - math.prod(p[i] for i in pref))
            assert abs(x[j] - g) < 1e-15; pref = S
    print("F(pi) = greedy vertices of the submodular f(S)=1-prod_S p_i (so conv F = base polytope)")
    ns = (3, 4, 5, 6) if SLOW else (3, 4, 5)
    for n in ns:
        lim = math.factorial(n - 1) / n ** (n - 2)
        samp = 1500 if n == 6 else 4000
        fr = cyclic_fraction(n, [0.999] * n, samp)
        se = math.sqrt(lim * (1 - lim) / samp)
        assert abs(fr - lim) < 4 * se + 0.01, (n, fr, lim)
        print("n=%d  p=0.999: Monte Carlo %.3f  vs (n-1)!/n^(n-2) = %.4f" % (n, fr, lim))
    for pv in (0.5, 0.9):
        f3 = 2 * (1 + pv + pv * pv) / ((1 + 2 * pv) * (2 + pv)); fr = cyclic_fraction(3, [pv] * 3, 6000, seed=5)
        assert abs(fr - f3) < 0.03
        print("n=3 p=%.1f: Monte Carlo %.3f vs reader's exact %.4f" % (pv, fr, f3))
    fr = cyclic_fraction(5, [0.9] * 5, 3000, seed=2)
    print("n=5 p=0.9: %.3f ; n=5 p=0.5: %.3f  (fixed p: fraction larger, decay in n for FIXED p not established)" % (fr, cyclic_fraction(5, [0.5] * 5, 3000, seed=3)))
    # volume argument check: gap-cube per chamber = cell of A*_{n-1}: n! * (1/n) / n^(n-2)
    for n in range(3, 12):
        assert abs(math.factorial(n) / n / n ** (n - 2) - math.factorial(n - 1) / n ** (n - 2)) < 1e-15
    print("limit values: " + ", ".join("%d:%.4f" % (n, math.factorial(n - 1) / n ** (n - 2)) for n in range(3, 11)) + "  -> 0")

# ---------------------------------------------------------------- #67 U(n, cn^2)
def check_67():
    head("#67  1981_11: U(n,cn^2) = Theta(n/log n)")
    # lower bound: (n!)^(U+1) >= C(N,e)  (labelled graphs <= (unlabelled) * n!)
    for c in (0.05, 0.25, 0.4):
        rows = []
        for n in (10**2, 10**3, 10**4, 10**5):
            N = n * (n - 1) // 2; e = int(c * n * n)
            lC = math.lgamma(N + 1) - math.lgamma(e + 1) - math.lgamma(N - e + 1)
            lb = lC / math.lgamma(n + 1) - 1
            rows.append(lb / (n / math.log(n)))
        assert min(rows) > 0.05
        print("c=%.2f: counting lower bound / (n/ln n) at n=1e2..1e5: %s" % (c, ", ".join("%.3f" % r for r in rows)))
    # upper bound bookkeeping with Chung-Erdos (9) as quoted in 2018_08: f >= c1 sqrt(e) log n / log(C(n,2)/e), cn^{4/3} < e
    # steps from e0 = n^2/4 down to n^{4/3}: integral de / f(e)
    for n in (10**3, 10**6, 10**9, 10**12):
        N = n * n / 2; lo = n ** (4 / 3); e = n * n / 4; steps = 0.0
        # integrate in u = N/e (log scale)
        a, b = math.log(N / e), math.log(N / lo); K = 4000; h = (b - a) / K
        for i in range(K):
            u = math.exp(a + (i + 0.5) * h); ee = N / u
            steps += (ee * h) / (math.sqrt(ee) * math.log(n) / math.log(u))   # de = e d(log u)
        print("n=%.0e: sum de/f over [n^(4/3), n^2/4] = %.3f * n/log n (c1 = 1)" % (n, steps / (n / math.log(n))))
    # the paper's printed sketch: eps = 1/(100 log n) makes Case 1 (n^{2-eps} < e <= C(n,2)) empty
    for n in (10**3, 10**6):
        eps = 1 / (100 * math.log(n))
        assert n ** (2 - eps) > n * (n - 1) / 2
    print("Theorem 2 sketch: n^(2-eps) = %.3f n^2 > C(n,2) for eps=1/(100 ln n): Case 1 empty, Case 2 (c1 sqrt e per step) costs Theta(n)" % math.exp(-1 / 100))

# ---------------------------------------------------------------- #74 monograph sub-claims
def uf_triples(N):
    T = []
    for x in range(1, N + 1):
        for y in range(x, N + 1):
            if (x * y) % (x + y) == 0: T.append(tuple(sorted({x, y, x * y // (x + y)})))
    return T

def uf_colorable(N):
    by = {}
    for t in uf_triples(N): by.setdefault(max(t), []).append(t)
    col = {}
    def rec(v):
        if v > N: return True
        for c in ((0,) if v == 1 else (0, 1)):
            col[v] = c
            if all(len({col[a] for a in t}) > 1 for t in by.get(v, [])):
                if rec(v + 1): return True
        del col[v]; return False
    return rec(1)

def primes_below(n): return [p for p in range(2, n) if all(p % d for d in range(2, int(p ** .5) + 1))]
def isprime(m): return m > 1 and all(m % d for d in range(2, int(m ** .5) + 1))

def m_of(n, LIM):
    P = primes_below(n); sm = bytearray(LIM + 1); sm[1] = 1
    for v in range(2, LIM + 1):
        for p in P:
            if v % p == 0 and sm[v // p]: sm[v] = 1; break
    S = [v for v in range(1, LIM + 1) if sm[v]]
    bits = 0
    for v in S: bits |= 1 << v
    sums = 0
    for s in S: sums |= bits << s
    t = 2
    while t <= LIM and (sums >> t) & 1: t += 1
    return t - 1 if t <= LIM else None

def pstar(n, mod=8, res=7):
    P = primes_below(n); q = res
    while True:
        if isprime(q) and all(pow(r, (q - 1) // 2, q) == 1 for r in P) and q not in P: return q
        q += mod

def check_74():
    head("#74  1980_11 monograph: three sub-claims")
    # (a) L/u substitution: Schur triple u+v=w <-> 1/x+1/y=1/z
    for N in (6, 10, 12):
        L = math.lcm(*range(1, N + 1))
        for u in range(1, N + 1):
            for v in range(u, N + 1 - u):
                w = u + v; x, y, z = L // u, L // v, L // w
                assert x * u == L and y * v == L and z * w == L
                assert y * z + x * z == x * y          # 1/x+1/y = 1/z
    print("(a) x=L/u, y=L/v, z=L/w with u+v=w gives integers with 1/x+1/y=1/z (L=lcm(1..N)); Schur => partition regular")
    assert uf_colorable(59)
    print("    a 2-colouring of [1,59] with no monochromatic solution exists (x=y allowed)")
    if SLOW:
        t = time.time(); assert not uf_colorable(60)
        print("    [slow] none for [1,60] (%.0fs): threshold 60 confirmed" % (time.time() - t))
    # (b) m(n) and p*(n)
    rows = []
    for n in range(2, 31):
        ps = pstar(n); m = m_of(n, ps + 5)
        if n >= 3: assert m == ps - 1, (n, m, ps)
        rows.append((n, m, ps))
    assert rows[0] == (2, 2, 7)
    assert m_of(2, 10) == pstar(2, 4, 3) - 1          # n=2: least prime = 3 mod 4 is 3
    print("(b) m(n) = p*(n) - 1 for every 3 <= n <= 30 (p* = least prime = 7 mod 8 with all primes < n residues):")
    print("    " + ", ".join("%d:%d" % (n, m) for n, m, ps in rows if n in (3, 4, 6, 8, 12, 14, 18, 20, 24, 30)))
    print("    n=2: m(2)=2 but p*(2)=7 (the 7 mod 8 form needs 2 < n; with 'least prime = 3 mod 4' it is 3, and m=3-1 holds)")
    # obstruction proof re-checked numerically: p*(n) itself not a sum of two n-smooth numbers
    for n in (8, 14, 20):
        ps = pstar(n); P = primes_below(n)
        def smooth(v):
            for p in P:
                while v % p == 0: v //= p
            return v == 1
        assert not any(smooth(a) and smooth(ps - a) for a in range(1, ps))
    print("    direct check: p*(n) is not a sum of two n-smooth numbers for n=8,14,20")
    # (c) Kraft weighting
    rnd = random.Random(4)
    for (A, Bc) in [((2, 2, 3), (0, 1, 0)), ((2, 3, 3, 5), (1, -1, 2, 0)), ((2, 2), (0, 1))]:
        inv = sum(1 / a for a in A)
        if inv <= 1: continue
        lo, hi = 1.0, 60.0
        for _ in range(200):
            mid = (lo + hi) / 2
            if sum(a ** -mid for a in A) > 1: lo = mid
            else: hi = mid
        s = lo; C = 1 + max(0, max(Bc))
        for trial in range(30):
            leaves = [(1, 1)]                    # (value, product of multipliers)
            for step in range(rnd.randint(1, 60)):
                i = rnd.randrange(len(leaves)); v, P = leaves.pop(i)
                for a, b in zip(A, Bc): leaves.append((a * v + b, a * P))
            assert abs(sum(P ** -s for v, P in leaves) - 1) < 1e-9
            assert all(v <= C * P for v, P in leaves)
        Bbound = (C ** s / (s - 1)) ** (1 / (s - 1))
        print("(c) T: x -> %s: s=%.4f, C=%d, Kraft sum = 1 and value <= C*P on random trees; B = %.1f suffices"
              % (", ".join("%dx%+d" % ab for ab in zip(A, Bc)), s, C, Bbound))

# ---------------------------------------------------------------- #76 fault lines
def col_fills(rows, inmask):
    res = []
    def rec(r, out, vl):
        if r == rows: res.append((out, tuple(vl))); return
        if inmask >> r & 1: rec(r + 1, out, vl); return
        rec(r + 1, out | (1 << r), vl)
        if r + 1 < rows and not (inmask >> (r + 1) & 1): rec(r + 2, out, vl + [r])
    rec(0, 0, []); return res

def tiling_exists(rows, cols, k, want=False):
    cache = {}
    start = (0, (0,) * (rows - 1)); layer = {start: None}; hist = [layer]
    for c in range(cols):
        new = {}
        for (m, cnt) in layer:
            if m not in cache: cache[m] = col_fills(rows, m)
            for out, vl in cache[m]:
                if c == cols - 1:
                    if out: continue
                elif bin(out).count("1") < k: continue
                nc = list(cnt)
                for i in vl: nc[i] = min(k, nc[i] + 1)
                st = (out, tuple(nc))
                if st not in new: new[st] = ((m, cnt), vl, out)
        layer = new; hist.append(layer)
    fin = [st for st in layer if all(x >= k for x in st[1])]
    if not fin: return None
    if not want: return True
    st = fin[0]; info = []
    for c in range(cols, 0, -1):
        prev, vl, out = hist[c][st]; info.append((vl, out)); st = prev
    info.reverse(); g = [[None] * cols for _ in range(rows)]; did = 0
    for c, (vl, out) in enumerate(info):
        for i in vl: g[i][c] = g[i + 1][c] = did; did += 1
        for r in range(rows):
            if out >> r & 1: g[r][c] = g[r][c + 1] = did; did += 1
    return g

def cuts_ok(g, k):
    rows, cols = len(g), len(g[0]); cells = {}
    for r in range(rows):
        for c in range(cols): cells.setdefault(g[r][c], []).append((r, c))
    for cl in cells.values():
        assert len(cl) == 2 and abs(cl[0][0] - cl[1][0]) + abs(cl[0][1] - cl[1][1]) == 1
    v = [sum(g[r][c] == g[r][c + 1] for r in range(rows)) for c in range(cols - 1)]
    h = [sum(g[r][c] == g[r + 1][c] for c in range(cols)) for r in range(rows - 1)]
    return min(v + h) >= k

def stretch(g, k):
    rows, cols = len(g), len(g[0])
    for c in range(cols - 1):
        cut = [r for r in range(rows) if g[r][c] == g[r][c + 1]]
        if k <= len(cut) <= rows - k: break
    else: return None
    nid = max(max(r) for r in g) + 1; h = []
    for r in range(rows):
        row = list(g[r][:c + 1]) + [None, None] + list(g[r][c + 1:])
        if r in cut: row[c + 1] = row[c]; row[c + 2] = row[c + 3] = nid
        else: row[c + 1] = row[c + 2] = nid
        nid += 1; h.append(row)
    return h

def count_ok(p, q, k):
    """parity count: line crossing dimension d at distance t is cut c = d*t (mod 2) times"""
    if p * q % 2: return False
    need = 0
    for t in range(1, q):           # vertical lines, cross p rows
        c = (p * t) % 2; need += k if k % 2 == c else k + 1
    for t in range(1, p):
        c = (q * t) % 2; need += k if k % 2 == c else k + 1
    return need <= p * q // 2

def minimal(k, P=80):
    ok = [(p, q) for p in range(2, P) for q in range(2, P) if count_ok(p, q, k)]
    S = set(ok); mins = []
    for (p, q) in ok:
        if (p - 2, q) in S or (p, q - 2) in S: continue
        if p % 2 == 1 or (p % 2 == 0 and q % 2 == 0 and p <= q): mins.append((p, q))
    return sorted(mins)

def check_76():
    head("#76  1981_01: every fault-line cut by >= k dominoes")
    # parity rule on all tilings of small rectangles (via DP with k=0 is not enough: brute enumerate)
    def all_tilings(p, q):
        g = [[None] * q for _ in range(p)]; out = []
        def rec(i, did):
            while i < p * q and g[i // q][i % q] is not None: i += 1
            if i == p * q: out.append([row[:] for row in g]); return
            r, c = divmod(i, q)
            if c + 1 < q and g[r][c + 1] is None:
                g[r][c] = g[r][c + 1] = did; rec(i + 1, did + 1); g[r][c] = g[r][c + 1] = None
            if r + 1 < p:
                g[r][c] = g[r + 1][c] = did; rec(i + 1, did + 1); g[r][c] = g[r + 1][c] = None
        rec(0, 0); return out
    n = 0
    for p, q in [(3, 4), (4, 4), (4, 5), (5, 6), (3, 8)]:
        for g in all_tilings(p, q):
            for c in range(q - 1): assert sum(g[r][c] == g[r][c + 1] for r in range(p)) % 2 == p * (c + 1) % 2
            for r in range(p - 1): assert sum(g[r][c] == g[r + 1][c] for c in range(q)) % 2 == q * (r + 1) % 2
            n += 1
    print("parity rule c = (dimension x distance) mod 2 holds on all %d tilings of 3x4,4x4,4x5,5x6,3x8" % n)
    # k=1: Graham's theorem;  k=2: reader's criterion = count, checked exhaustively
    for p in range(2, 9):
        for q in range(p, 11):
            assert (tiling_exists(p, q, 1) is not None) == (p * q % 2 == 0 and p >= 5 and q >= 5 and (p, q) != (6, 6))
    def crit2(p, q):
        if p * q % 2: return False
        if p % 2 == 0 and q % 2 == 0: return (p - 4) * (q - 4) >= 8
        if p % 2 == 0: p, q = q, p
        return (p - 5) * (q - 4) >= 12
    for p in range(2, 40):
        for q in range(2, 40): assert crit2(p, q) == count_ok(p, q, 2)
    t = time.time()
    for p in range(2, 10):
        for q in range(p, 15 if p < 9 else 12):
            assert (tiling_exists(p, q, 2) is not None) == crit2(p, q), (p, q)
    print("k=1 DP reproduces the domino fault-free theorem (p<=8,q<=10); k=2: DP existence == reader's criterion for p<=9 (%.0fs)" % (time.time() - t))
    print("k=2 minimal rectangles:", minimal(2), " k=3 minimal rectangles:", minimal(3))
    assert minimal(2) == [(6, 8), (7, 10), (9, 8), (11, 6)]
    assert minimal(3) == [(9, 28), (10, 32), (11, 18), (12, 20), (13, 16), (14, 16), (15, 14), (17, 12), (27, 10)]
    for (r, c) in [(6, 8), (7, 10), (8, 9), (6, 11)]:
        g = tiling_exists(r, c, 2, True); assert g and cuts_ok(g, 2)
        h = stretch(g, 2); assert h and cuts_ok(h, 2)
        h2 = stretch([list(x) for x in zip(*g)], 2); assert h2 and cuts_ok(h2, 2)
    print("k=2 base tilings found by DP, verified cell by cell, both stretches keep >= 2 cuts")
    # stretch always possible: a line with k <= c <= rows-k exists when (q-1)(p-k+1)+k(p-1) > pq/2
    for k in (2, 3):
        for p in range(2 * k - 2 if k > 2 else 4, 60):
            for q in range(4, 60):
                if count_ok(p, q, k): assert (q - 1) * (p - k + 1) + k * (p - 1) > p * q / 2, (k, p, q)
    print("stretch line always exists for rectangles passing the count (k=2,3, sides < 60)")
    # k = 3 bases
    todo = [(9, 28)] + ([(10, 27), (10, 32)] if SLOW else []) + ([(11, 18), (12, 17), (12, 20), (13, 16), (14, 15), (14, 16)] if VERYSLOW else [])
    for (r, c) in todo:
        t = time.time(); g = tiling_exists(r, c, 3, True); assert g and cuts_ok(g, 3)
        h = stretch(g, 3); assert h and cuts_ok(h, 3)
        print("k=3: %dx%d has a tiling with every line cut >= 3 times (verified; stretch ok) [%.0fs]" % (r, c, time.time() - t))
    assert tiling_exists(9, 26, 3) is None
    print("k=3: 9x26 has none (count fails there: (9-7)(26-8)=36<40), consistent")

# ---------------------------------------------------------------- #77 universal trees
def U_r(N):
    U = [0] * (N + 1); U[1] = 1
    for m in range(2, N + 1): U[m] = sum(U[d] for d in range(1, m) if (m - 1) % d == 0)
    r = [0] * (N + 1)
    for m in range(1, N + 1): r[m] = r[m - 1] + U[m]
    return U, r

def uniform_seqs(m):
    out = [()]
    def rec(seq, size, layer):
        for b in range(1, m + 1):
            ns = size + layer * b
            if ns > m: break
            s = seq + (b,); out.append(s); rec(s, ns, layer * b)
    rec((), 1, 1); return out

def contains(ch, v, seq):
    if not seq: return True
    return sum(1 for c in ch[v] if contains(ch, c, seq[1:])) >= seq[0]

def rooted(adj, root, avoid):
    ch = {}; st = [(root, avoid)]
    while st:
        v, p = st.pop(); ch[v] = [w for w in adj[v] if w != p]
        for w in ch[v]: st.append((w, v))
    return ch

def check_77():
    head("#77  1981_04: u(n) > r(floor(n/2))/sqrt(floor(n/2)) (pair count)")
    U, r = U_r(3000)
    rr = [0, 1]
    for n in range(1, 400): rr.append(1 + sum(rr[n // k] for k in range(1, n + 1)))
    assert r[:401] == rr[:401]
    for m in range(1, 13): assert len(uniform_seqs(m)) == r[m]
    print("r(n) = #uniform rooted trees with <= n vertices = paper's recurrence (n<=400); r(1..13) =", r[1:14])
    rnd = random.Random(3)
    def rand_tree(n):
        adj = {0: []}
        for v in range(1, n):
            u = rnd.randrange(v); adj[v] = [u]; adj[u].append(v)
        return adj
    for t in range(120):
        n = rnd.randint(1, 11); adj = rand_tree(n); ch = rooted(adj, 0, None)
        L = {}; st = [(0, 0)]
        while st:
            v, d = st.pop(); L[d] = L.get(d, 0) + 1
            for w in ch[v]: st.append((w, d + 1))
        cnt = {}
        for s in uniform_seqs(n):
            if contains(ch, 0, s): cnt[len(s)] = cnt.get(len(s), 0) + 1
        assert cnt == L
    print("Goldberg-Lifshitz level form (#uniform subtrees of height h = #vertices at level h) on 120 random rooted trees")
    for t in range(50):
        v = rnd.randint(4, 22); m = rnd.randint(1, 6); adj = rand_tree(v); seqs = uniform_seqs(m); tot = 0
        for a in adj:
            for b in adj[a]:
                tot += sum(contains(rooted(adj, a, b), a, s) for s in seqs) * sum(contains(rooted(adj, b, a), b, s) for s in seqs)
        assert tot <= m * v * (v - 1)
    print("address count sum_{directed ab} #unif(U_a) #unif(U_b) <= m v(v-1) on 50 random host trees")
    known = {2: 2, 3: 3, 4: 5, 5: 7, 6: 10, 7: 14, 8: 18}
    for n, u in known.items():
        m = n // 2; assert r[m] / math.sqrt(m) < u
    worst = max(r[n] / (n * r[n // 2]) for n in range(20, 3001))
    assert worst < 3
    print("r(n) <= %.3f n r(n/2) for 20<=n<=3000 (and r(n)<=3n r(n/2) eventually by the recurrence) => u(n) >= c n^(-3/2) r(n)" % worst)
    for n in (100, 1000, 3000):
        lb = r[n // 2] / math.sqrt(n // 2)
        print("   n=%d: lower bound %.3g, r(n)=%.3g, exponent x in lb = r(n) n^-x: %.2f" % (n, lb, r[n], math.log(r[n] / lb) / math.log(n)))

# ---------------------------------------------------------------- #5 ratio limit
def subset_sums(ts):
    b = 1
    for t in ts: b |= b << t
    return b

def gaps(b, lo, hi):
    if hi < lo: return []
    w = hi - lo + 1; seg = (b >> lo) & ((1 << w) - 1)
    if seg == (1 << w) - 1: return []
    miss = ~seg & ((1 << w) - 1); out = []
    while miss and len(out) < 100000:
        lb = miss & -miss; out.append(lo + lb.bit_length() - 1); miss ^= lb
    return out

def check_5():
    head("#5  1964_05: (C)+(D) and lim t_{n+1}/t_n exists => limit is phi")
    phi = (1 + 5 ** .5) / 2
    def fl(alpha, LIM):
        out = []; n = 0
        while int(alpha ** n) <= LIM: out.append(int(alpha ** n)); n += 1
        return out
    # rho < phi: lemma P_j >= [theta, Sigma_j - theta] eventually, and sparse deletions harmless
    for alpha in (1.3, 1.45, 1.55, 1.6):
        T = fl(alpha, 2 * 10**5 if alpha < 1.58 else 3 * 10**6); J = len(T) - 1; top = T[J]
        b = subset_sums(T[:J]); g = gaps(b, 1, top - 1); theta = (max(g) + 1) if g else 1
        bad = [j for j in range(8, J + 1) if gaps(subset_sums(T[:j]), theta, sum(T[:j]) - theta)]
        # far-out deletions: only indices n where the margin sum_{i<n} t_i - t_{n+1} already exceeds 2*theta
        start = min(n for n in range(2, J - 1) if all(sum(T[:j]) - T[j + 1] > 2 * theta for j in range(n, J - 1)))
        gap = 4 if alpha < 1.58 else 10      # spacing must grow as rho -> phi (margin rho/(rho-1) - rho^2 -> 0)
        D = set(range(start, J - 1, gap)); Td = [t for i, t in enumerate(T[:J]) if i not in D]
        gd = gaps(subset_sums(Td), theta, top - 1)
        assert not gd
        print("floor(%.2f^n): lemma fails only at j in %s; deleting %d terms (every %d-th from index %d) leaves no gap in [theta, %d)" % (alpha, bad[:5], len(D), gap, start, top))
    # rho > phi: a single far deletion destroys completeness (gap t_{n+1}-1 and its Folkman descendants)
    for alpha in (1.65, 1.7, 1.8):
        T = fl(alpha, 10**6); J = len(T) - 1; top = T[J]; n0 = J - 6
        g = gaps(subset_sums(T[:n0] + T[n0 + 1:J]), 1, top - 1)
        assert T[n0 + 1] - 1 in g
        print("floor(%.2f^n): delete t_%d -> >=%d gaps above it below %d (t_{n+1}-1 among them)" % (alpha, n0, len([x for x in g if x > T[n0]]), top))
    # margin inequality: after deleting t_n, t_{n+1} <= Sigma_{n-1} - O(1) needs rho/(rho-1) > rho^2 <=> rho < phi
    for rho in (1.2, 1.5, 1.6, 1.61, 1.62, 1.7):
        assert (rho / (rho - 1) > rho ** 2) == (rho < phi)
    # ratio 1 (not covered by the reader): t_n = n, delete powers of two
    T = list(range(1, 400)); Td = [t for t in T if t & (t - 1)]
    assert gaps(subset_sums(Td), 1, 399) == [1, 2, 4]
    print("rho=1 example t_n=n: deleting all powers of 2 misses only 1,2,4 below 400 (and beyond: interval lemma)")
    # the paper's S: s_n = F_n - (-1)^n; (C) finite deletions spot-check
    F = [0, 1]
    while len(F) < 34: F.append(F[-1] + F[-2])
    S = [F[n] - (-1) ** n for n in range(1, 32)]
    for dele, bound in [((), 2), ((5,), 1600), ((20,), 17712)]:
        Sd = [s for i, s in enumerate(S[:-1]) if i not in dele]
        g = gaps(subset_sums(Sd), 1, S[-1] - 1)
        assert max(g) < bound
    print("s_n = F_n - (-1)^n: deleting s_6 or s_21 leaves no gap above 1591 resp. 17711 below s_31 = %d (consistent with (C));" % S[-1])
    print("   two or three deletions heal only slowly (gaps up to s_31 with 31 terms): a finite range cannot show (C) for them")

if __name__ == "__main__":
    t0 = time.time()
    for f in (check_35, check_36, check_65, check_67, check_74, check_76, check_77, check_5):
        f()
    print("\nV-09 checks: ALL PASSED (%.0fs%s)" % (time.time() - t0, ", slow" if SLOW else ""))
