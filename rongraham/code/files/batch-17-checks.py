#!/usr/bin/env python3
"""Reader computations for batch 17
(1983_01, 1983_02, 1983_03, 1983_04, 1983_05, 1983_06, 1983_07, 1983_09, 1984_02, 1984_03).

Run:  python3 batch-17-checks.py            (about a minute and a half)
      python3 batch-17-checks.py slow       (adds the long searches: about 16 minutes in all)
      python3 batch-17-checks.py 83_02      (only the checks whose name contains the argument;
                                             may be combined with slow)

Plain Python 3, standard library only.  Every block prints what it checked;
an AssertionError means a statement recorded in the notes is wrong.
The notes cite the blocks as `check_83_01`, `check_83_02`, ..., `check_84_03`.
Searches that were stopped at a node limit are reported as undecided, never asserted.
"""
import sys, time, math, cmath, random, itertools
from fractions import Fraction
from functools import lru_cache
from math import factorial

sys.setrecursionlimit(100000)


# ====================================================================================================
# 1983_01  Recent developments in Ramsey theory (ICM survey)
# ====================================================================================================

def aps(X, k):
    S = set(X); X = sorted(X); out = []
    for i, a in enumerate(X):
        for b in X[i+1:]:
            d = b - a
            if all(a + j*d in S for j in range(k)):
                out.append(tuple(a + j*d for j in range(k)))
    return out

def arrows(X, k):
    """True iff every 2-colouring of X contains a monochromatic k-term progression."""
    X = sorted(X); idx = {x: i for i, x in enumerate(X)}
    P = [tuple(idx[x] for x in p) for p in aps(X, k)]
    n = len(X)
    byLast = [[] for _ in range(n)]
    for p in P: byLast[max(p)].append(p)
    col = [-1]*n
    def rec(i):
        if i == n: return True
        for c in (0, 1):
            if i == 0 and c == 1: break
            col[i] = c
            if all(any(col[q] != c for q in p) for p in byLast[i]) and rec(i+1):
                return True
        col[i] = -1
        return False
    return not rec(0)

def check_83_01(slow=False):
    print("== 1983_01 Recent developments in Ramsey theory ==")
    # Table 1 / W(3), W(4)
    assert arrows(range(1, 10), 3) and not arrows(range(1, 9), 3)
    assert arrows(range(1, 36), 4) and not arrows(range(1, 35), 4)
    print("W(3)=9, W(4)=35 confirmed")
    # p.1563: {1,3,4,5,6,7,8,9,11} forces a 3-term progression
    X = [1, 3, 4, 5, 6, 7, 8, 9, 11]
    assert arrows(X, 3)
    assert all(not arrows([y for y in X if y != x], 3) for x in X)
    print("{1,3,4,5,6,7,8,9,11} -> AP(3), and it is critical")
    # Shor: no 8-element set. Partial check: all 8-subsets of [0,N] containing 0 and N.
    NMAX = 26 if slow else 20
    cnt8 = 0
    for N in range(7, NMAX+1):
        for mid in itertools.combinations(range(1, N), 6):
            Y = (0,) + mid + (N,)
            if len(aps(Y, 3)) < 7:      # a non-2-colourable 3-graph needs 7 edges
                continue
            if arrows(Y, 3): cnt8 += 1
    assert cnt8 == 0
    print("no 8-subset of an interval of length <=%d forces a 3-term progression" % NMAX)
    # all 9-point sets with the property inside [0,N], up to translation, dilation and reflection
    N9 = 16 if slow else 13
    found = set()
    for N in range(8, N9+1):
        for mid in itertools.combinations(range(1, N), 7):
            Y = (0,) + mid + (N,)
            if len(aps(Y, 3)) < 7: continue
            if arrows(Y, 3):
                g = 0
                for y in Y: g = math.gcd(g, y)
                Z = tuple(y//g for y in Y); R = tuple(sorted(Z[-1]-z for z in Z))
                found.add(min(Z, R))
    print("9-point sets forcing AP(3) with diameter <=%d (up to affine maps): %d" % (N9, len(found)))
    for Z in sorted(found): print("   ", Z, "diameter", Z[-1], "#3-APs:", len(aps(Z, 3)))
    four = {(0, 1, 2, 3, 4, 5, 6, 7, 8), (0, 2, 3, 4, 5, 6, 7, 8, 10), (0, 2, 3, 4, 5, 6, 8, 10, 12), (0, 2, 4, 5, 6, 7, 8, 10, 12)}
    assert {Z for Z in found if Z[-1] <= 15} == four          # exactly four of diameter <= 13 (fast) / <= 15 (slow)
    if slow:
        assert {Z for Z in found if Z[-1] == 16} == {(0, 2, 4, 5, 6, 8, 10, 12, 16), (0, 4, 5, 6, 7, 8, 10, 12, 16),
                                                      (0, 4, 5, 6, 8, 10, 11, 12, 16), (0, 4, 6, 7, 8, 9, 10, 12, 16)}
    # W*(4) <= 27
    s = "1001001101111111111111111111011001001"
    Y = [i for i, c in enumerate(s) if c == '1']
    assert len(s) == 37 and len(Y) == 27 and arrows(Y, 4)
    assert all(not arrows([z for z in Y if z != y], 4) for y in Y)
    assert s == s[::-1]
    print("the 27-point set of p.1563 forces AP(4); it is critical, symmetric, has", len(aps(Y, 4)), "4-APs")
    # greedy deletion from intervals [0,M] keeping the arrow property: critical sets
    def delete(M, order, k):
        X = list(range(M+1))
        for x in order:
            Z = [z for z in X if z != x]
            if arrows(Z, k): X = Z
        return X
    # (a) outer points first (with noise): arrives at exactly the 27-point set, e.g. for seeds 2 (M=38) and 3 (M=36)
    sizes = {}
    for seed in (range(0, 60) if slow else (2, 3)):
        rnd = random.Random(seed); M = 36 + seed % 3
        order = list(range(M+1)); rnd.shuffle(order)
        order.sort(key=lambda x: -abs(x-M/2)+rnd.random()*M*0.5)
        X = delete(M, order, 4); sizes[len(X)] = sizes.get(len(X), 0) + 1
        assert len(X) >= 27
        if len(X) == 27: assert [x - X[0] for x in X] == Y
        if seed in (2, 3): assert len(X) == 27
    print("outer-first random deletion from [0,36..38]: sizes of the critical AP(4)-forcing sets reached:", sorted(sizes.items()),
          "- every 27-point outcome is the set of p.1563, none is smaller")
    # (b) uniformly random order: critical sets of many sizes (Graham-Nesetril: arbitrarily large ones exist)
    rnd = random.Random(1); sizes = {}
    for trial in range(40 if slow else 6):
        M = rnd.randint(34, 44); order = list(range(M+1)); rnd.shuffle(order)
        X = delete(M, order, 4)
        assert len(X) >= 27 and all(not arrows([z for z in X if z != x], 4) for x in X[:3])
        sizes[len(X)] = sizes.get(len(X), 0) + 1
    print("uniform random deletion from [0,34..44]: sizes of critical AP(4)-forcing sets:", sorted(sizes.items()))
    rnd = random.Random(2); sizes = {}
    for trial in range(200):
        M = rnd.randint(9, 40); order = list(range(M+1)); rnd.shuffle(order)
        X = delete(M, order, 3)
        sizes[len(X)] = sizes.get(len(X), 0) + 1
    print("sizes of critical AP(3)-forcing sets found by random deletion from [0,9..40]:", sorted(sizes.items()))
    assert set(sizes) >= set(range(9, 18)) and min(sizes) == 9
    # tower conjecture against the known values
    tower = [None, 2, 4, 16, 65536]
    for k, w in [(1, 1), (2, 3), (3, 9), (4, 35)]:
        assert w <= tower[k]
    print("W(k) <= tower_k(2) holds for k<=4 (W(5)=178 trivially)")


# ====================================================================================================
# 1983_02  Edge-colored complete graphs with precisely colored subgraphs
# ====================================================================================================
def precise_colouring(m, s, t, k, limit=None, count=False, onto=True):
    """search for chi: E(K_m) -> [k] (onto [k] unless onto=False) with every K_s having exactly t colours.
    returns a colouring dict or None (or the number of colourings with colours in first-use order if count)."""
    edges = [(i, j) for j in range(m) for i in range(j)]          # ordered by larger endpoint
    eidx = {e: n for n, e in enumerate(edges)}
    subs = []
    for S in itertools.combinations(range(m), s):
        es = [eidx[(a, b)] for a, b in itertools.combinations(S, 2)]
        subs.append(es)
    byEdge = [[] for _ in edges]
    for es in subs:
        for e in es: byEdge[e].append(es)
    col = [-1]*len(edges); nodes = [0]; found = [0]
    ne = s*(s-1)//2
    def ok(e):
        for es in byEdge[e]:
            cs = set(); un = 0
            for x in es:
                c = col[x]
                if c < 0: un += 1
                else: cs.add(c)
            if len(cs) > t or len(cs) + un < t: return False
        return True
    def rec(n, mx):
        nodes[0] += 1
        if limit and nodes[0] > limit: raise TimeoutError
        if n == len(edges):
            if onto and mx != k-1: return False
            found[0] += 1
            return not count
        if onto and (k-1-mx) > len(edges)-n: return False
        for c in range(min(k, mx+2)):
            col[n] = c
            if ok(n) and rec(n+1, max(mx, c)): return True
        col[n] = -1
        return False
    r = rec(0, -1)
    if count: return found[0]
    return ({edges[i]: col[i] for i in range(len(edges))} if r else None)

def is_precise(m, chi, s, t):
    for S in itertools.combinations(range(m), s):
        if len({chi[(a, b)] for a, b in itertools.combinations(S, 2)}) != t: return False
    return True

def f_formula(k): return 5**(k//2) if k % 2 == 0 else 2*5**((k-1)//2)

def product5(chi, m, b, c):
    """[G0..G4](b,c): five copies of (K_m,chi), colour b between copies i,i+-1, c between i,i+-2."""
    new = {}
    for u in range(5*m):
        for v in range(u):
            i, x = divmod(u, m); j, y = divmod(v, m)
            if i == j: new[(v, u)] = chi[(min(x, y), max(x, y))]
            else: new[(v, u)] = b if (i-j) % 5 in (1, 4) else c
    return new, 5*m
def product2(chi, m, a):
    new = {}
    for u in range(2*m):
        for v in range(u):
            i, x = divmod(u, m); j, y = divmod(v, m)
            new[(v, u)] = chi[(min(x, y), max(x, y))] if i == j else a
    return new, 2*m

def alpha_partition(m, k, limit=None, verbose=False):
    """Is there a colouring of E(K_m) with k colours in which every (k+1)-set spans all k colours
    (equivalently each colour class has independence number <= k)?  DPLL with unit propagation.
    Returns a colouring (dict edge->colour), or None if none exists."""
    V = range(m)
    edges = list(itertools.combinations(V, 2)); eid = {e: i for i, e in enumerate(edges)}
    sets = [tuple(eid[p] for p in itertools.combinations(S, 2)) for S in itertools.combinations(V, k+1)]
    occ = [[] for _ in edges]
    for si, S in enumerate(sets):
        for e in S: occ[e].append(si)
    ne = len(edges); L = len(sets[0])
    col = [-1]*ne
    # cnt[si][c] = number of edges of set si that are assigned a colour != c ; has[si][c] = number with colour c
    non = [[0]*k for _ in sets]; has = [[0]*k for _ in sets]
    nodes = [0]
    def assign(e, c, trail):
        """assign and propagate; return False on conflict"""
        stack = [(e, c)]
        while stack:
            e, c = stack.pop()
            if col[e] != -1:
                if col[e] != c: return False
                continue
            col[e] = c; trail.append(e); bad = False
            for si in occ[e]:
                h = has[si]; n = non[si]
                h[c] += 1
                for d in range(k):
                    if d != c:
                        n[d] += 1
                        if h[d] == 0:
                            if n[d] == L: bad = True
                            elif n[d] == L-1:
                                for f in sets[si]:
                                    if col[f] == -1: stack.append((f, d)); break
            if bad: return False          # counters are complete for e, so undo() stays consistent
        return True
    def undo(trail):
        for e in trail:
            c = col[e]; col[e] = -1
            for si in occ[e]:
                has[si][c] -= 1
                n = non[si]
                for d in range(k):
                    if d != c: n[d] -= 1
    order = sorted(range(ne), key=lambda i: (max(edges[i]), min(edges[i])))
    def rec():
        nodes[0] += 1
        if limit and nodes[0] > limit: raise TimeoutError
        e = next((x for x in order if col[x] == -1), None)
        if e is None: return True
        for c in range(k):
            trail = []
            if assign(e, c, trail) and rec(): return True
            undo(trail)
        return False
    # symmetry breaking at vertex 0: colours of (0,1),...,(0,m-1) nondecreasing with class sizes nonincreasing
    for sizes in itertools.product(range(m), repeat=k):
        if sum(sizes) != m-1 or any(sizes[i] < sizes[i+1] for i in range(k-1)): continue
        trail = []; ok = True; v = 1
        for c in range(k):
            for _ in range(sizes[c]):
                if ok and not assign(eid[(0, v)], c, trail): ok = False
                v += 1
        if ok and rec():
            return {edges[i]: col[i] for i in range(ne)}
        undo(trail)
        if verbose: print("  degrees at vertex 0", sizes, "impossible; nodes so far", nodes[0], flush=True)
    return None
def exact_colouring(m, s, t, k, limit=None, onto=True):
    """chi: E(K_m) -> {0..k-1} (onto if onto) with every K_s spanning exactly t colours, or None.
    DFS with forward checking and smallest-domain branching; colours introduced in increasing order."""
    edges = list(itertools.combinations(range(m), 2)); eid = {e: i for i, e in enumerate(edges)}
    sets = [tuple(eid[p] for p in itertools.combinations(S, 2)) for S in itertools.combinations(range(m), s)]
    occ = [[] for _ in edges]
    for si, S in enumerate(sets):
        for e in S: occ[e].append(si)
    ne = len(edges); L = len(sets[0])
    col = [-1]*ne
    cnt = [[0]*k for _ in sets]; npres = [0]*len(sets); un = [L]*len(sets)
    used = [0]*k
    nodes = [0]
    def domain(f, maxc):
        dom = []
        for c in range(min(k, maxc+2)):
            ok = True
            for si in occ[f]:
                present = cnt[si][c] > 0
                if npres[si] == t and not present: ok = False; break
                if npres[si] + un[si] == t and present: ok = False; break
            if ok: dom.append(c)
        return dom
    def put(e, c):
        col[e] = c; used[c] += 1; good = True
        for si in occ[e]:
            if cnt[si][c] == 0: npres[si] += 1
            cnt[si][c] += 1; un[si] -= 1
            if npres[si] > t or npres[si] + un[si] < t: good = False
        return good
    def take(e):
        c = col[e]; col[e] = -1; used[c] -= 1
        for si in occ[e]:
            cnt[si][c] -= 1; un[si] += 1
            if cnt[si][c] == 0: npres[si] -= 1
    def rec(left, maxc):
        nodes[0] += 1
        if limit and nodes[0] > limit: raise TimeoutError
        if left == 0: return (not onto) or maxc == k-1
        if onto and (k-1-maxc) > left: return False
        best = None; bd = None
        for f in range(ne):
            if col[f] == -1:
                d = domain(f, maxc)
                if not d: return False
                if bd is None or len(d) < len(bd):
                    best, bd = f, d
                    if len(d) == 1: break
        for c in bd:
            if put(best, c) and rec(left-1, max(maxc, c)): return True
            take(best)
        return False
    r = rec(ne, -1)
    return ({edges[i]: col[i] for i in range(ne)} if r else None), nodes[0]
def twin_core(s, limit=5_000_000):
    """core K_s with colours 0 and s-2 nonzero colours: every (s-2)-subset spans exactly s-3 nonzero colours,
    every (s-1)-subset all s-2 nonzero colours, colour 0 occurs.  Then core + two twins gives K_(s+2) with exactly k = s colours
    and every K_s spanning exactly s-1 colours."""
    n = s; nz = s-2
    edges = list(itertools.combinations(range(n), 2)); idx = {e: i for i, e in enumerate(edges)}
    small = [[idx[e] for e in itertools.combinations(S, 2)] for S in itertools.combinations(range(n), s-2)]
    big = [[idx[e] for e in itertools.combinations(S, 2)] for S in itertools.combinations(range(n), s-1)]
    by_edge_small = [[] for _ in edges]; by_edge_big = [[] for _ in edges]
    for t in small:
        for e in t: by_edge_small[e].append(t)
    for t in big:
        for e in t: by_edge_big[e].append(t)
    col = [None]*len(edges); nodes = [0]
    def ok(e):
        for t in by_edge_small[e]:
            cs = {col[x] for x in t if col[x] is not None and col[x] != 0}
            un = sum(1 for x in t if col[x] is None)
            if len(cs) > s-3 or len(cs)+un < s-3: return False
        for t in by_edge_big[e]:
            cs = {col[x] for x in t if col[x] is not None and col[x] != 0}
            un = sum(1 for x in t if col[x] is None)
            if len(cs)+un < nz: return False
        return True
    def rec(i, used):
        nodes[0] += 1
        if nodes[0] > limit: raise TimeoutError
        if i == len(edges): return 0 in col
        for c in range(0, min(used+1, nz)+1):          # colours 0..nz, symmetry: nonzero colours introduced in order
            col[i] = c
            if ok(i) and rec(i+1, max(used, c)): return True
        col[i] = None
        return False
    try: found = rec(0, 0)
    except TimeoutError: return None, nodes[0]
    return (list(col) if found else False), nodes[0]
def twin_build(s, core):
    """K_(s+2): vertices 0..s-1 core, s and s+1 twins"""
    m = s+2; col = {}
    for i, e in enumerate(itertools.combinations(range(s), 2)): col[e] = 0 if core[i] == 0 else core[i]+1
    for v in range(s): col[(v, s)] = 0; col[(v, s+1)] = 0
    col[(s, s+1)] = 1
    return m, col
def lex_tail_block(s, b, q, limit=20_000_000):
    """block B on b vertices, colours 0..q-1 (all used) on the edges of B and as 'outgoing' colours c(v):
    for 1<=j<=s-1 every j-subset J has exactly j colours on (edges inside J) + (c(v), v in J);
    every s-subset of B spans exactly s-1 colours.  Then B followed by a lexicographic tail of t vertices is a colouring of
    K_(b+t) with exactly q+t-1 colours in which every K_s spans exactly s-1 colours."""
    V = range(b); edges = list(itertools.combinations(V, 2))
    items = [('c', v) for v in V] + [('e', e) for e in sorted(edges, key=lambda e: (e[1], e[0]))]
    val = {}
    cons = []          # (items, exact count)
    for j in range(1, s):
        for J in itertools.combinations(V, j):
            cons.append(([('c', v) for v in J] + [('e', e) for e in itertools.combinations(J, 2)], j))
    for J in itertools.combinations(V, s):
        cons.append(([('e', e) for e in itertools.combinations(J, 2)], s-1))
    by = {it: [] for it in items}
    for c in cons:
        for it in c[0]: by[it].append(c)
    nodes = [0]
    def ok(it):
        for its, cnt in by[it]:
            cs = {val[x] for x in its if x in val}; un = sum(1 for x in its if x not in val)
            if len(cs) > cnt or len(cs) + un < cnt: return False
        return True
    def rec(i, mx):
        nodes[0] += 1
        if nodes[0] > limit: raise TimeoutError
        if i == len(items): return mx == q-1
        if q-1-mx > len(items)-i: return False
        for c in range(min(q, mx+2)):
            val[items[i]] = c
            if ok(items[i]) and rec(i+1, max(mx, c)): return True
        val.pop(items[i], None)
        return False
    try: r = rec(0, -1)
    except TimeoutError: return None, nodes[0]
    return (dict(val) if r else False), nodes[0]
def lex_tail_build(s, b, q, val, t):
    m = b + t; chi = {}
    for (kind, x), c in val.items():
        if kind == 'e': chi[x] = c
    for v in range(b):
        for w in range(b, m): chi[(v, w)] = val[('c', v)]
    for i in range(b, m):
        for j in range(i+1, m): chi[(i, j)] = q + (i - b)
    return m, chi
def check_83_02(slow=False):
    print("== 1983_02 edge-coloured complete graphs with precisely coloured subgraphs ==")
    # f(3,3;k): proper edge colourings
    for k in range(2, 6):
        want = k+1 if k % 2 else k
        assert precise_colouring(want, 3, 3, k, onto=False) is not None and precise_colouring(want+1, 3, 3, k, onto=False) is None
    print("f(3,3;k) = k+1 (k odd), k (k even) for k=2..5 (at most k colours; with all k colours used k=2 is impossible)")
    # Theorem 1: f(1)=2, f(2)=5, f(3)=10 exactly; constructions for k<=6
    assert precise_colouring(5, 3, 2, 2) is not None and precise_colouring(6, 3, 2, 2) is None
    assert precise_colouring(10, 3, 2, 3) is not None
    t = time.time(); r = precise_colouring(11, 3, 2, 3); assert r is None
    print("f(2)=5, f(3)=10 (no 3-colouring of K_11 with every triangle 2-coloured; %.1fs)" % (time.time()-t))
    base1 = ({(0, 1): 0}, 2)
    cols = {1: base1}
    chi, m = {}, 1
    for k in range(2, 7):
        if k % 2 == 0:
            if k == 2: chi, m = product5({}, 1, 0, 1)
            else: chi, m = product5(cols[k-2][0], cols[k-2][1], k-2, k-1)
        else:
            chi, m = product2(cols[k-1][0], cols[k-1][1], k-1)
        cols[k] = (chi, m)
        assert m == f_formula(k) and is_precise(m, chi, 3, 2) and len(set(chi.values())) == k
    print("constructions with f(k) = 5^(k/2), 2*5^((k-1)/2) vertices verified for k<=6:", [f_formula(k) for k in range(1, 7)])
    # the other extremal colouring for k=3: five K_2's
    chi, m = product5({(0, 1): 0}, 2, 1, 2); assert m == 10 and is_precise(10, chi, 3, 2)
    a = sorted(list(chi.values()).count(c) for c in range(3))
    b = sorted(list(cols[3][0].values()).count(c) for c in range(3))
    print("two non-isomorphic extremal colourings for k=3: colour class sizes", a, "and", b)
    # Theorem 2: the printed colouring of K_{k+2}
    for k in range(4, 9):
        chi = {}
        for i in range(1, k+3):
            for j in range(i+1, k+3):
                if (i, j) in ((1, 2), (3, 4)): c = 1
                elif (i, j) in ((1, 3), (2, 4)): c = 2
                elif (i, j) in ((1, 4), (2, 3)): c = 3
                elif i <= 2: c = 2
                elif i <= 4: c = 3
                else: c = i-1
                chi[(i-1, j-1)] = c
        assert is_precise(k+2, chi, 4, 3) and len(set(chi.values())) == k
    print("Theorem 2 colouring of K_{k+2}: every K_4 has exactly 3 colours, k=4..8")
    r, nd = lex_tail_block(4, 4, 3); assert r                      # the same shape found by search: block of 4 vertices, 3 colours
    for t in range(1, 6):
        m, chi = lex_tail_build(4, 4, 3, r, t)
        assert m == len(set(chi.values())) + 2 and is_precise(m, chi, 4, 3)
    assert all(lex_tail_block(4, b, q)[0] is False for b in (2, 3, 4) for q in range(1, b) if (b, q) != (4, 3))
    assert precise_colouring(6, 4, 3, 4) is not None
    assert precise_colouring(7, 4, 3, 4, onto=False) is not None
    print("with at most 4 colours K_7 (indeed K_9) has every K_4 3-coloured: the definition of f needs 'onto'")
    if slow:
        t = time.time()
        assert precise_colouring(7, 4, 3, 4) is None
        print("f(4;4)=6: no colouring of K_7 using all of 4 colours (%.1fs)" % (time.time()-t))
    # base of the induction in Case 1: 3 colours, every K_4 three colours, no rainbow triangle => n<=4
    def case1(n):
        edges = [(i, j) for j in range(n) for i in range(j)]
        for cs in itertools.product(range(3), repeat=len(edges)):
            chi = dict(zip(edges, cs))
            if all(len({chi[(a, b)] for a, b in itertools.combinations(S, 2)}) == 3 for S in itertools.combinations(range(n), 4)) and \
               all(len({chi[(a, b)] for a, b in itertools.combinations(S, 2)}) < 3 for S in itertools.combinations(range(n), 3)):
                return True
        return False
    assert case1(4) and not case1(5)
    print("Case 1 base: with 3 colours, all K_4 3-coloured and no rainbow triangle forces n<=4")
    # (8): f(4;3) = 9 = f(k+1,k) for k=3
    r = alpha_partition(9, 3); assert r is not None and is_precise(9, {(min(e), max(e)): c for e, c in r.items()}, 4, 3)
    print("f(4;3) >= 9: a 3-colouring of K_9 with all three colours in every K_4 exists (also the affine plane of order 3, below)")
    if slow:
        t = time.time(); r = alpha_partition(10, 3); assert r is None
        print("f(4;3)=9: no 3-colouring of K_10 with all three colours in every K_4 (%.1fs)" % (time.time()-t))
    # Theorem 3 (stated without proof): f(s;k) = k+1 for 5 <= s <= k.  Lower bound: lexicographic colouring of K_(k+1)
    for (s, k) in [(5, 5), (5, 6), (6, 6), (5, 7), (6, 7), (7, 7)]:
        chi = {(i, j): i for j in range(k+1) for i in range(j)}
        assert is_precise(k+1, chi, s, s-1) and len(set(chi.values())) == k
    # ... but it FAILS at s = k = 5: K_7 with exactly 5 colours, every K_5 exactly 4 colours
    classes = {0: "01 02 03 04 05 12 16 26 35 36 46 56", 1: "06", 2: "13 14 45", 3: "15 23", 4: "24 25 34"}
    chi = {(int(e[0]), int(e[1])): c for c, es in classes.items() for e in es.split()}
    assert set(chi) == set(itertools.combinations(range(7), 2)) and set(chi.values()) == set(range(5))
    assert is_precise(7, chi, 5, 4)
    print("Theorem 3 FAILS at s=k=5: explicit colouring of K_7, exactly 5 colours, each of the 21 five-sets spans exactly 4  =>  f(5;5) >= 7")
    core, nodes = twin_core(5); assert core
    m, chi2 = twin_build(5, core); assert m == 7 and is_precise(7, chi2, 5, 4) and set(chi2.values()) == set(range(5))
    print("   independent search restricted to the twin shape finds one too (%d nodes)" % nodes)
    if slow:
        t = time.time(); r, nd = exact_colouring(7, 5, 4, 5)
        assert r is not None and is_precise(7, r, 5, 4) and len(set(r.values())) == 5
        print("   unrestricted search: K_7 with (s,k)=(5,5) found after %d nodes (%.1fs)" % (nd, time.time()-t))
        t = time.time(); core6, nodes = twin_core(6); assert core6 is False
        print("   the twin shape has no solution for s=k=6 (exhaustive, %d nodes, %.1fs)" % (nodes, time.time()-t))
        t = time.time(); r, nd = exact_colouring(8, 5, 4, 7)
        assert r is not None and is_precise(8, r, 5, 4)
        print("   (s,k)=(5,7): K_8 = K_(k+1) found by the unrestricted search (%.1fs)" % (time.time()-t))
        # the shape of Theorem 2's extremal colouring -- a special block followed by a lexicographic tail -- for s = 5
        t = time.time()
        for b in range(2, 7):
            for q in range(1, b):
                r, nd = lex_tail_block(5, b, q); assert r is False
        print("   s=5: no block of at most 6 vertices with fewer colours than vertices can be followed by a lexicographic tail (%.1fs)" % (time.time()-t))
        print("   not decided (exploratory runs, not repeated here): K_8 for (s,k)=(5,5),(5,6),(6,6) at 1.5e8 nodes each; K_9 for (5,7) at 4e6 nodes")
    # Theorem 4 lower bound: affine plane of order k (k a prime power): k parallel classes as colours, the last class arbitrary
    def gf_tables(q):
        if q in (2, 3, 5, 7): return (lambda a, b: (a+b) % q), (lambda a, b: (a*b) % q)
        assert q == 4                                             # GF(4) = {0,1,w,w+1} as 0,1,2,3
        mul = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
        return (lambda a, b: a ^ b), (lambda a, b: mul[a][b])
    for k in (2, 3, 4, 5, 7):
        add, mul = gf_tables(k)
        pts = [(x, y) for x in range(k) for y in range(k)]
        chi = {}
        for a in range(len(pts)):
            for b in range(a):
                (x1, y1), (x2, y2) = pts[a], pts[b]
                if x1 == x2: c = (y1+y2) % k            # the (k+1)-st class (vertical lines): coloured arbitrarily
                else:                                   # slope m with y1 - y2 = m (x1 - x2)
                    c = next(mm for mm in range(k) for z in range(k) if add(mul(mm, x1), z) == y1 and add(mul(mm, x2), z) == y2)
                chi[(b, a)] = c
        if k <= 5: assert is_precise(k*k, chi, k+1, k)
        else:
            rnd = random.Random(1)
            for _ in range(20000):
                S = rnd.sample(range(k*k), k+1)
                assert len({chi[(min(a, b), max(a, b))] for a, b in itertools.combinations(S, 2)}) == k
    print("k^2 <= f(k+1,k) from the affine plane of order k: k=2,3,4,5 (exhaustive), 7 (sampled) -- prime powers, not only primes")


# ====================================================================================================
# 1983_03  A canonical partition theorem for equivalence relations on Z^t
# ====================================================================================================
def rref(rows):
    """reduced row echelon form over Q of a list of integer vectors; returns tuple of tuples."""
    M = [[Fraction(x) for x in r] for r in rows]
    piv = 0; ncol = len(M[0]) if M else 0; out = []
    r = 0
    for c in range(ncol):
        p = None
        for i in range(r, len(M)):
            if M[i][c] != 0: p = i; break
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        pv = M[r][c]; M[r] = [x/pv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f*b for a, b in zip(M[i], M[r])]
        r += 1
        if r == len(M): break
    return tuple(tuple(row) for row in M[:r])

def crossing_directions(M, t):
    dirs = set()
    for v in itertools.product(range(-(M-1), M), repeat=t):
        if any(v):
            g = 0
            for x in v: g = math.gcd(g, abs(x))
            w = tuple(x//g for x in v)
            for x in w:
                if x != 0:
                    if x < 0: w = tuple(-y for y in w)
                    break
            dirs.add(w)
    return sorted(dirs)

def count_types(M, t):
    """|U(M,t)|: subspaces of Q^t with a basis of crossing directions, plus {0}."""
    D = crossing_directions(M, t)
    level = {()}            # subspaces as rref
    allsub = {()}
    for dim in range(1, t+1):
        new = set()
        for U in level:
            for d in D:
                V = rref(list(U) + [d])
                if len(V) == len(U) + 1: new.add(V)
        allsub |= new; level = new
    by_dim = {}
    for U in allsub: by_dim[len(U)] = by_dim.get(len(U), 0) + 1
    return len(allsub), [by_dim[k] for k in sorted(by_dim)]

def canonical_square_pattern(a, b, c, d):
    """classes of the points (0,0),(1,0),(0,1),(1,1) of a square; True iff the induced
    equivalence relation is one of the six canonical ones."""
    eq = (a == b, a == c, a == d, b == c, b == d, c == d)
    return eq in {
        (False,)*6,                                  # identity
        (True,)*6,                                   # one block
        (False, True, False, False, True, False),    # x = x'
        (True, False, False, False, False, True),    # y = y'
        (False, False, False, True, False, False),   # x+y
        (False, False, True, False, False, False),   # x-y
    }

def avoid_canonical_squares(N, limit=None):
    """search for an equivalence relation on N x N with no homothetic copy of {0,1}^2 of canonical type;
    returns one (as a restricted growth array) or None."""
    cells = [(x, y) for y in range(N) for x in range(N)]
    pos = {c: i for i, c in enumerate(cells)}
    byLast = [[] for _ in cells]
    for (x, y) in cells:
        for d in range(1, N):
            if x + d < N and y + d < N:
                q = (pos[(x, y)], pos[(x+d, y)], pos[(x, y+d)], pos[(x+d, y+d)])
                byLast[max(q)].append(q)
    lab = [0]*len(cells); nodes = [0]
    def rec(i, mx):
        nodes[0] += 1
        if limit and nodes[0] > limit: raise TimeoutError
        if i == len(cells): return True
        for c in range(mx + 2):
            lab[i] = c
            if all(not canonical_square_pattern(*(lab[j] for j in q)) for q in byLast[i]):
                if rec(i+1, max(mx, c)): return True
        return False
    ok = rec(0, -1)
    return (list(lab) if ok else None), nodes[0]

def check_83_03(slow=False):
    print("== 1983_03 canonical partition theorem on Z^t ==")
    for (M, t) in [(2, 1), (5, 1), (2, 2), (3, 2), (4, 2), (5, 2), (2, 3), (3, 3)] + ([(2, 4)] if slow else []):
        n, bd = count_types(M, t)
        print("  |U(M=%d,t=%d)| = %d   by dimension %s" % (M, t, n, bd))
    assert count_types(2, 2)[0] == 6          # the six pictures of the ICM survey
    # the patterns induced on {0,1}^2 by cosets of the six subspaces
    pats = set()
    for U in [(), ((1, 0),), ((0, 1),), ((1, 1),), ((1, -1),), ((1, 0), (0, 1))]:
        def cls(p):
            # canonical representative of p+U
            if len(U) == 0: return p
            if len(U) == 2: return 0
            u = U[0]; return p[0]*u[1] - p[1]*u[0]
        pts = [(0, 0), (1, 0), (0, 1), (1, 1)]
        pats.add(tuple(cls(p) == cls(q) for p, q in itertools.combinations(pts, 2)))
    assert len(pats) == 6
    for N in range(2, 10):
        try:
            sol, nodes = avoid_canonical_squares(N, limit=(2*10**7 if slow else 2*10**6))
        except TimeoutError:
            assert N == 9
            print("  N=9: search not finished (node limit)  =>  N*(2,2) >= 9 is all that is shown"); break
        assert sol is not None and N <= 8
        # re-verify the solution independently of the search
        lab = {(x, y): sol[y*N + x] for y in range(N) for x in range(N)}
        for x in range(N):
            for y in range(N):
                for d in range(1, N):
                    if x + d < N and y + d < N:
                        assert not canonical_square_pattern(lab[(x, y)], lab[(x+d, y)], lab[(x, y+d)], lab[(x+d, y+d)])
        print("  N=%d: an equivalence relation with no canonical square exists (%d nodes, %d classes)" % (N, nodes, len(set(sol))))


# ====================================================================================================
# 1983_04  Euclidean Ramsey theorems on the n-sphere
# ====================================================================================================
def chromatic_number(n, adj):
    order = sorted(range(n), key=lambda v: -len(adj[v]))
    for k in range(1, n+1):
        col = {}
        def rec(i, used):
            if i == n: return True
            v = order[i]
            for c in range(min(used+1, k)):
                if all(col.get(u) != c for u in adj[v]):
                    col[v] = c
                    if rec(i+1, max(used, c+1)): return True
                    del col[v]
            return False
        if rec(0, 0): return k

def check_83_04(slow=False):
    print("== 1983_04 Euclidean Ramsey theorems on the n-sphere ==")
    s3 = math.sqrt(3)/2
    T = [(1, 0), (-0.5, s3), (-0.5, -s3)]          # as printed, p.108
    assert all(abs(sum(t[i] for t in T)) < 1e-12 for i in range(2))          # t1+t2+t3 = 0
    assert abs(T[0][0]-T[1][0]-T[2][0] - 2) < 1e-12                            # t1-t2-t3 = (2,0) != 0
    H = [(1, 0), (0.5, s3), (0.5, -s3)]            # 1, e^{i pi/3}, e^{-i pi/3}
    assert all(abs(H[0][i]-H[1][i]-H[2][i]) < 1e-12 for i in range(2))        # t1-t2-t3 = 0
    print("printed T (cube roots of unity): dependence is t1+t2+t3=0 (no zero subsum => NOT sphere-Ramsey by Thm 1);")
    print("   t1-t2-t3=0 holds for (1,0),(1/2,+-sqrt3/2) (three consecutive vertices of a hexagon)")
    # Theorem 2: N_1 = r+1, N_{i+1} = 1 + r^(N_1...N_i) <= (r+2) tower m
    for r in range(2, 5):
        N = [r+1]; prod = r+1
        tower = [r+2]
        for i in range(1, 3):
            N.append(1 + r**prod); prod *= N[-1]
            if i < 2 or r == 2:
                pass
        # compare logs: N_2 <= (r+2)^(r+2); log N_3 <= (r+2)^(r+2) log(r+2)
        assert N[1] <= (r+2)**(r+2)
        assert math.log(N[2]) <= (r+2)**(r+2) * math.log(r+2)
        print("   r=%d: N_1=%d, N_2=%d, N_3 = 1+%d^%d" % (r, N[0], N[1], r, N[0]*N[1]))
    # small rectangle, r=2, on the 3 x 9 product (the paper's N_1=3, N_2=9): brute force over rows
    def grid_forces_rectangle(a, b):
        # every 2-colouring of an a x b grid has a monochromatic combinatorial rectangle?
        cols = list(itertools.product((0, 1), repeat=a))
        def bad(c1, c2):  # two columns create a mono rectangle
            return any(c1[i] == c2[i] == c1[j] == c2[j] for i in range(a) for j in range(i+1, a))
        # largest set of columns pairwise not bad, repeats not allowed if a column has two equal entries (always for a>=3)
        best = 0
        def rec(start, chosen):
            nonlocal best
            best = max(best, len(chosen))
            for i in range(start, len(cols)):
                c = cols[i]
                if all(not bad(c, d) for d in chosen): rec(i+1, chosen+[c])
        # for a>=3 a repeated column is bad with itself, so columns are distinct
        rec(0, [])
        return best < b
    assert grid_forces_rectangle(3, 9) and grid_forces_rectangle(3, 7) and not grid_forces_rectangle(3, 6)
    print("   2 colours: a 3 x 7 product already forces a monochromatic rectangle (paper: 3 x 9); 3 x 6 does not")
    # geometry of the small-brick point set, m=2, lambda1^2+lambda2^2 <= 2
    l1, l2 = 0.9, 1.0
    b1, b2 = l1/math.sqrt(2), l2/math.sqrt(2); g = math.sqrt(1-b1*b1-b2*b2)
    def pt(i, j, N1=3, N2=7):
        v = [0.0]*(N2+N1+1); v[i] = b2; v[N2+j] = b1; v[-1] = g; return v
    def dist(u, v): return math.sqrt(sum((a-b)**2 for a, b in zip(u, v)))
    P = [pt(0, 0), pt(0, 1), pt(1, 0), pt(1, 1)]
    assert all(abs(sum(x*x for x in p)-1) < 1e-12 for p in P)
    assert abs(dist(P[0], P[1])-l1) < 1e-12 and abs(dist(P[0], P[2])-l2) < 1e-12
    assert abs(dist(P[0], P[3])-math.hypot(l1, l2)) < 1e-12
    # Theorem 3: Frankl-Wilson families. range of lambda: lambda^2 = 4(1-alpha^2)/(1+eps) < 4
    # the colouring argument needs C(2N,N) > r*C(2N,q-1) with N=(1+eps)q: true for q large (exponentially so in 1/eps)
    for (eps_num, eps_den) in [(1, 2), (1, 4), (1, 8), (1, 16)]:
        lam_max = 2/math.sqrt(1+eps_num/eps_den)
        row = []
        for r in (2, 3, 5, 100):
            q = eps_den
            while True:
                N = q + q*eps_num//eps_den
                if math.comb(2*N, N) > r*math.comb(2*N, q-1): break
                q *= 2
            row.append((r, q))
            # monotone from there on (checked for three more doublings)
            for qq in (2*q, 4*q, 8*q):
                NN = qq + qq*eps_num//eps_den
                assert math.comb(2*NN, NN) > r*math.comb(2*NN, qq-1)
        print("   eps=%d/%d (lambda up to %.4f): least q=2^j with C(2N,N) > r C(2N,q-1): %s"
              % (eps_num, eps_den, lam_max, ", ".join("r=%d: q=%d" % rq for rq in row)))
    # smallest instance q=2, eps=1/2, N=3: 3-subsets of [6], adjacent iff they meet in exactly eps*q = 1 point
    V = list(itertools.combinations(range(6), 3))
    adj = [[j for j, G in enumerate(V) if j != i and len(set(F) & set(G)) == 1] for i, F in enumerate(V)]
    # independence number
    best = 0
    def rec(cands, size):
        nonlocal best
        best = max(best, size)
        for k, v in enumerate(cands):
            rec([u for u in cands[k+1:] if u not in adj[v]], size+1)
    rec(list(range(20)), 0)
    chi = chromatic_number(20, adj)
    print("   q=2, eps=1/2: 20 points on S^6 (lambda<=1.633); independence number %d (Frankl-Wilson bound %d); chromatic number %d"
          % (best, math.comb(6, 1), chi))
    assert best <= math.comb(6, 1)
    # product of two Frankl-Wilson blocks: a rectangle with lambda1^2+lambda2^2 < 4 on the unit sphere
    def fw_block(q, eps_num, eps_den, lam):
        N = q + q*eps_num//eps_den
        beta = lam/math.sqrt(8*q)
        return N, beta
    l1, l2 = 1.5, 1.2     # 1.5^2+1.2^2 = 3.69 < 4 ; neither construction of the paper reaches this rectangle
    N1, be1 = fw_block(16, 1, 16, l1)                # geometry only: for the colouring argument q is taken large, the norms do not change
    N2, be2 = fw_block(16, 1, 16, l2)
    norm2 = 2*N1*be1**2 + 2*N2*be2**2
    assert norm2 < 1
    al = math.sqrt(1-norm2)
    def vec(F, N, be): return [be if i in F else -be for i in range(2*N)]
    q = 16; e = 1     # eps*q = 1 : |F cap F'| = 1
    F = set(range(N1)); Fp = set(range(e)) | set(range(N1, N1+q))          # |F cap F'| = e
    G = set(range(N2)); Gp = set(range(e)) | set(range(N2, N2+q))
    pts = [[al]+vec(A, N1, be1)+vec(B, N2, be2) for A in (F, Fp) for B in (G, Gp)]
    assert all(abs(sum(x*x for x in p)-1) < 1e-12 for p in pts)
    assert abs(dist(pts[0], pts[2])-l1) < 1e-12 and abs(dist(pts[0], pts[1])-l2) < 1e-12
    assert abs(dist(pts[0], pts[3])-math.hypot(l1, l2)) < 1e-12 and abs(dist(pts[1], pts[2])-math.hypot(l1, l2)) < 1e-12
    print("   product of two Frankl-Wilson blocks (q=16, eps=1/16): a %.1f x %.1f rectangle (diagonal^2=%.2f<4) on S^%d,"
          % (l1, l2, l1*l1+l2*l2, 2*N1+2*N2))
    print("      norm^2 used by the blocks = %.4f <= 1" % norm2)
    # the bound sum (1+eps_i) lambda_i^2/4 <= 1 is attainable iff sum lambda_i^2 < 4
    assert abs(norm2 - (1+1/16)*(l1*l1+l2*l2)/4) < 1e-12


# ====================================================================================================
# 1983_05  The mathematics of perfect shuffles
# ====================================================================================================
# ---------- permutation groups: deterministic Schreier-Sims ----------
def pmul(g, h):            # apply g, then h
    return tuple(h[x] for x in g)
def pinv(g):
    r = [0]*len(g)
    for i, x in enumerate(g): r[x] = i
    return tuple(r)

class Group:
    """base and strong generating set by the Schreier-Sims method (iterative)."""
    def __init__(self, n):
        self.n = n; self.id = tuple(range(n))
        self.base = []; self.gens = []; self.trans = []       # per level: generators, transversal {point: perm}
    def _sift(self, g, lvl):
        for i in range(lvl, len(self.base)):
            t = self.trans[i].get(g[self.base[i]])
            if t is None: return g, i
            g = pmul(g, pinv(t))
        return g, len(self.base)
    def add_all(self, gens):
        stack = [(g, 0) for g in gens]
        while stack:
            g, lvl = stack.pop()
            h, i = self._sift(g, lvl)
            if h == self.id: continue
            if i == len(self.base):
                b = next(x for x in range(self.n) if h[x] != x)
                self.base.append(b); self.gens.append([]); self.trans.append({b: self.id})
            # h fixes base[lvl..i-1] and lies in the stabiliser of base[0..lvl-1]: a new strong generator
            # for every level lvl..i
            for l in range(lvl, i+1):
                self.gens[l].append(h)
                T = self.trans[l]; old = set(T.keys())
                queue = list(old)
                while queue:
                    x = queue.pop()
                    for s in self.gens[l]:
                        y = s[x]
                        if y not in T:
                            T[y] = pmul(T[x], s); queue.append(y)
                for x in T:
                    for s in (self.gens[l] if x not in old else [h]):
                        sg = pmul(pmul(T[x], s), pinv(T[s[x]]))
                        if sg != self.id: stack.append((sg, l+1))
    def order(self):
        o = 1
        for T in self.trans: o *= len(T)
        return o

def group_order(gens, n):
    G = Group(n)
    G.add_all(gens)
    return G.order()

# ---------- shuffles ----------
def out_shuffle(N):   # card at position j -> position
    return tuple((2*j) % (N-1) if j < N-1 else N-1 for j in range(N))
def in_shuffle(N):
    return tuple((2*j+1) % (N+1) for j in range(N))
def sign(p):
    seen = [False]*len(p); s = 1
    for i in range(len(p)):
        if not seen[i]:
            j = i; L = 0
            while not seen[j]: seen[j] = True; j = p[j]; L += 1
            if L % 2 == 0: s = -s
    return s
def bar(p):           # induced permutation on the n centrally symmetric pairs {x, 2n-1-x}
    N = len(p); n = N//2
    return tuple(min(p[x], N-1-p[x]) for x in range(n))
def mult_order(a, m):
    if m == 1: return 1
    k = 1; x = a % m
    while x != 1: x = x*a % m; k += 1
    return k
def cycle_type(p):
    seen = [False]*len(p); t = []
    for i in range(len(p)):
        if not seen[i]:
            j = i; L = 0
            while not seen[j]: seen[j] = True; j = p[j]; L += 1
            t.append(L)
    return sorted(t)
def perm_order(p):
    o = 1
    for L in cycle_type(p): o = o*L//math.gcd(o, L)
    return o

def theorem_order(n):
    M = factorial(n)*2**n
    if n & (n-1) == 0:                       # 2n = 2^k
        k = n.bit_length(); return k*2**k
    if n == 6: return 2**6*120
    if n == 12: return 2**11*95040
    if n % 4 == 2: return M
    if n % 4 in (1, 3): return M//2
    return M//4

def shortest_reversal_big(N, half):
    """shortest word in I,O reversing a deck of N cards, by meeting in the middle; elements of B_n are
    stored by the images of the top n positions.  Returns (length, word) or (None, None) if length > 2*half."""
    n = N//2
    I, O = in_shuffle(N), out_shuffle(N); Ii, Oi = pinv(I), pinv(O)
    ident = bytes(range(n)); z = bytes(N-1-x for x in range(n))
    def right(p, s): return bytes(s[v] for v in p)                    # p then s
    def left(si, t):                                                 # si then t  (t given on the top half)
        return bytes((t[y] if y < n else N-1-t[N-1-y]) for y in (si[x] for x in range(n)))
    def zmul(p): return bytes(N-1-v for v in p)
    S = [{ident}]; T = [{ident}]
    for a in range(1, half+1):
        S.append({right(p, s) for p in S[-1] for s in (I, O)})
        for b in (a-1, a):
            if b == a: T.append({left(si, t) for t in T[-1] for si in (Ii, Oi)})
            # word = w1 w2, |w1| = a, |w2| = b, w1 = z * w2^-1
            small, big = (S[a], T[b]) if len(S[a]) < len(T[b]) else (T[b], S[a])
            hit = next((p for p in small if zmul(p) in big), None)
            if hit is not None:
                p = hit if small is S[a] else zmul(hit)
                # reconstruct w1 backwards
                w1 = ""; cur = p
                for lvl in range(a, 0, -1):
                    for s, si, c in ((I, Ii, "I"), (O, Oi, "O")):
                        q = right(cur, si)
                        if q in S[lvl-1]: w1 = c+w1; cur = q; break
                    else: raise AssertionError
                w2 = ""; cur = zmul(p)             # = w2^-1, a word of length b in inverses, built by left mult.
                for lvl in range(b, 0, -1):
                    for s, si, c in ((I, Ii, "I"), (O, Oi, "O")):
                        q = left(s, cur)           # remove leading si
                        if q in T[lvl-1]: w2 = c+w2; cur = q; break
                    else: raise AssertionError
                word = w1+w2
                full = tuple(range(N))
                for c in word: full = tuple((I if c == "I" else O)[v] for v in full)
                assert full == tuple(N-1-x for x in range(N)), word
                return a+b, word
    return None, None

def check_83_05(slow=False):
    print("== 1983_05 the mathematics of perfect shuffles ==")
    # orders (Lemma 1)
    for N in range(2, 80, 2):
        assert perm_order(out_shuffle(N)) == mult_order(2, N-1) and perm_order(in_shuffle(N)) == mult_order(2, N+1)
    assert perm_order(out_shuffle(52)) == 8 and perm_order(in_shuffle(52)) == 52
    # the two orders after one shuffle, as printed on p.175
    N = 10; n = 5
    I, O = in_shuffle(N), out_shuffle(N)
    assert [pinv(I)[k] for k in range(N)] == [5, 0, 6, 1, 7, 2, 8, 3, 9, 4] and [pinv(O)[k] for k in range(N)] == [0, 5, 1, 6, 2, 7, 3, 8, 4, 9]
    # Lemma 2 (Elmsley): binary digits of k, 1 = in, 0 = out, bring the top card to position k
    for N in (10, 52, 64):
        for k in range(N):
            pos = 0
            for d in bin(k)[2:]:
                pos = in_shuffle(N)[pos] if d == '1' else out_shuffle(N)[pos]
            assert pos == k
    # Table III: signs of I, O and of the induced permutations of pairs
    tab = {}
    for n in range(4, 40):
        N = 2*n; I, O = in_shuffle(N), out_shuffle(N)
        row = (sign(I), sign(bar(I)), sign(O), sign(bar(O)))
        assert tab.setdefault(n % 4, row) == row
        # central symmetry
        assert all(I[x]+I[N-1-x] == N-1 and O[x]+O[N-1-x] == N-1 for x in range(N))
    assert tab == {0: (1, 1, 1, 1), 1: (-1, 1, 1, 1), 2: (-1, -1, -1, 1), 3: (1, 1, -1, -1)}
    print("Table III (sgn I, sgn Ibar, sgn O, sgn Obar) by n mod 4:", tab)
    # Table I and the Theorem: order of <I,O>
    top = 64 if slow else 52
    t = time.time()
    printed = {2: 2, 4: 8, 8: 24, 16: 64, 32: 160}
    for N in range(2, top+1, 2):
        n = N//2
        o = group_order([in_shuffle(N), out_shuffle(N)], N)
        assert o == theorem_order(n), (N, o)
    print("order of <I,O> agrees with the Theorem (hence with Table I) for 2n = 2..%d  (%.1fs)" % (top, time.time()-t))
    assert theorem_order(6) == factorial(6)*2**6//6 and theorem_order(12) == factorial(12)*2**12//(factorial(7)*2)
    # the image on pairs for 12 and 24 cards
    for N, want in ((12, 120), (24, 95040)):
        n = N//2
        o = group_order([bar(in_shuffle(N)), bar(out_shuffle(N))], n)
        assert o == want
    print("image on pairs: order 120 (12 cards, PGL(2,5)), 95040 (24 cards, M12)")
    # Lemma 3: lower bound 2n * ord_2(2n-1), with equality exactly for powers of two (in the range)
    eq = [N for N in range(2, 53, 2) if theorem_order(N//2) == N*mult_order(2, N-1)]
    print("decks 2n<=52 where |<I,O>| = 2n*ord_2(2n-1):", eq)
    # odd decks: order (2n-1)*ord_2(2n-1)
    for m in range(3, 40, 2):
        Oo = tuple((2*x) % m for x in range(m)); Io = tuple((2*x+1) % m for x in range(m))
        assert group_order([Oo, Io], m) == m*mult_order(2, m)
    print("odd decks: |<I,O>| = (2n-1)*ord_2(2n-1) for 3..39 cards")
    # reversal
    for m in range(1, 8):
        N = 2**m; p = tuple(range(N))
        for _ in range(m): p = pmul(p, in_shuffle(N))
        assert p == tuple(N-1-j for j in range(N))
    p = tuple(range(52))
    for _ in range(26): p = pmul(p, in_shuffle(52))
    assert p == tuple(51-j for j in range(52))
    w = "IOOIOOOOO"                       # the word printed on p.193 for 2n = 10
    p = tuple(range(10))
    for c in w: p = pmul(p, in_shuffle(10) if c == 'I' else out_shuffle(10))
    z10 = tuple(9-j for j in range(10))
    assert p != z10 and p == (9, 8, 7, 6, 4, 5, 3, 2, 1, 0)
    cnt9 = 0
    for wd in itertools.product("IO", repeat=9):
        q = tuple(range(10))
        for c in wd: q = pmul(q, in_shuffle(10) if c == 'I' else out_shuffle(10))
        cnt9 += (q == z10)
    assert cnt9 == 0
    print("2n=10: the printed word", w, "gives", p, "(reversal except the two middle cards); no word of length 9 reverses;")
    print("       IIIII does (2^5 = -1 mod 11)")
    # decks 2n = 2^m - 2 have n = 3 mod 4, so nothing reverses them
    assert all(((2**m-2)//2) % 4 == 3 for m in range(3, 20))
    res = []
    for N in range(2, (42 if slow else 30), 2):
        n = N//2
        o = mult_order(2, N+1)
        j = o//2 if (o % 2 == 0 and pow(2, o//2, N+1) == N) else None
        if n % 4 == 3:
            res.append((N, "impossible (n = 3 mod 4)")); assert j is None; continue
        L, wd = shortest_reversal_big(N, (21 if slow else 19))
        if j is not None: assert L is not None and L <= j
        res.append((N, L, wd, "in shuffles alone: %s" % j))
    print("shortest words reversing 2n cards:")
    for r in res: print("   ", r)
    assert [r for r in res if r[0] == 20][0][1] == 38
    p = tuple(range(20))
    for c in "IOIOIIOOIOIIOIIIOIOIOIIOOOOOIIOOIIOOOO": p = pmul(p, in_shuffle(20) if c == 'I' else out_shuffle(20))
    assert p == tuple(19-j for j in range(20))
    # Table IV: out shuffle of 64 cards
    O = out_shuffle(64); seen = set(); cyc = []
    for i in range(64):
        if i not in seen:
            c = [i]; j = O[i]
            while j != i: c.append(j); j = O[j]
            seen |= set(c); cyc.append(c)
    types = ["".join('0' if j < 32 else '1' for j in c) for c in cyc]
    def canon(t): return min(t[i:]+t[:i] for i in range(len(t)))
    assert len({canon(t) for t in types}) == len(types)        # Levy: all cycles have distinct types
    print("out shuffle of 64 cards, cycles and Levy types:", " ".join("%s:%s" % (tuple(c), t) for c, t in zip(cyc, types)))
    assert [15, 30, 60, 57, 51, 39] in cyc and [21, 42] in cyc and [23, 46, 29, 58, 53, 43] in cyc and [31, 62, 61, 59, 55, 47] in cyc
    assert types[cyc.index([21, 42])] == '01' and types[cyc.index([31, 62, 61, 59, 55, 47])] == '011111'
    assert len(cyc) == 14
    # a 2-cycle occurs in decks of size 4+6j only
    two = [N for N in range(2, 80, 2) if 2 in cycle_type(out_shuffle(N))]
    assert two == [N for N in range(2, 80, 2) if N % 6 == 4]
    # milk shuffle = out shuffle on pairs (Conway); Monge; down-and-under and Levy's set E
    def milk(m):
        r = []
        for j in range(m):
            y = (2*j) % (2*m-1)
            r.append(y if y < m else 2*m-1-y)
        return tuple(r)
    for m in range(2, 40):
        assert milk(m) == bar(out_shuffle(2*m))
    # order of the milk shuffle: least j with 2^j = +-1 mod 2m-1 (the paper says: the order of 2 mod 2m-1)
    for m in range(2, 200):
        j = 1
        while pow(2, j, 2*m-1) not in (1, 2*m-2): j += 1
        assert perm_order(milk(m)) == j
    assert perm_order(milk(5)) == 3 and mult_order(2, 9) == 6
    def down_under(m):
        deck = list(range(m)); out = []
        while deck:
            out.append(deck.pop(0))
            if deck: deck.append(deck.pop(0))
        r = [0]*m
        for pos, card in enumerate(out): r[card] = pos
        return tuple(r)
    assert milk(5) == (0, 2, 4, 3, 1) and down_under(5) == (0, 4, 1, 3, 2)
    E = [m for m in range(1, 400) if cycle_type(milk(m)) == cycle_type(down_under(m))]
    crit = [m for m in range(1, 400) if any(pow(2, r, 2*m-1) == (2*m-2) % (2*m-1) for r in range(1, 2*m+1))]
    print("Levy's set E below 400 (same cycle structure): %d members; criterion '2n-1 | 2^r+1': %d members; equal: %s"
          % (len(E), len(crit), E == crit))
    if E != crit:
        print("   in E but not criterion:", [m for m in E if m not in crit][:20], " criterion but not E:", [m for m in crit if m not in E][:20])
    # Lemma 5 and Table II: 24 cards, action on the 12 pairs
    def cyc(n, cs):
        p = list(range(n))
        for c in cs:
            for i in range(len(c)): p[c[i]] = c[(i+1) % len(c)]
        return tuple(p)
    Ob, Ib = bar(out_shuffle(24)), bar(in_shuffle(24))
    assert Ob == cyc(12, [(1, 2, 4, 8, 7, 9, 5, 10, 3, 6, 11)]) and Ib == cyc(12, [(0, 1, 3, 7, 8, 6, 10, 2, 5, 11), (4, 9)])
    blocks = {frozenset([1, 5, 7, 11, 0, 4])}; fr = list(blocks)       # first 6-set of Table II
    while fr:
        nf = []
        for B in fr:
            for g in (Ob, Ib):
                C = frozenset(g[x] for x in B)
                if C not in blocks: blocks.add(C); nf.append(C)
        fr = nf
    cover = {}
    for B in blocks:
        for F in itertools.combinations(sorted(B), 5): cover[F] = cover.get(F, 0)+1
    assert len(blocks) == 132 and len(cover) == math.comb(12, 5) and set(cover.values()) == {1}
    assert all(frozenset(range(12))-B in blocks for B in blocks)
    print("24 cards: the orbit of the 6-set {0,1,4,5,7,11} of pairs has 132 blocks = a Steiner system S(5,6,12)")
    # 12 cards: I^6 O^5 = (0,0'), Obar: x -> x+2, Ibar: x -> 2/x on GF(5) u {inf}
    I12, O12 = in_shuffle(12), out_shuffle(12); p = tuple(range(12))
    for c in "IIIIIIOOOOO": p = pmul(p, I12 if c == 'I' else O12)
    assert p == cyc(12, [(0, 11)])
    lab = ['inf', 2, 4, 3, 1, 0]
    def plus2(v): return v if v == 'inf' else (v+2) % 5
    def twoover(v): return 0 if v == 'inf' else ('inf' if v == 0 else (2*pow(v, 3, 5)) % 5)
    assert all(lab[bar(O12)[x]] == plus2(lab[x]) for x in range(6))
    # printed: "Ibar sends x -> 2/x"; that is an involution while Ibar is a 6-cycle.  In fact Ibar is x -> 2/x + 2,
    # and x -> 2/x is the central cut I O^-1 on pairs
    assert not all(lab[bar(I12)[x]] == twoover(lab[x]) for x in range(6))
    assert all(lab[bar(I12)[x]] == plus2(twoover(lab[x])) for x in range(6))
    cut = bar(pmul(I12, pinv(O12)))
    assert all(lab[cut[x]] == twoover(lab[x]) for x in range(6)) and cycle_type(bar(I12)) == [6]
    print("12 cards: Obar is x -> x+2, the cut (I O^-1)bar is x -> 2/x, and Ibar is x -> 2/x + 2 (printed: Ibar is x -> 2/x)")
    # Lemmas 10 and 11: O^-r I^r reverses each block of 2^r cards; I^r O^-r reverses the order of the packets of n/2^(r-1) cards
    for N2 in (12, 20, 24, 40, 48, 56):
        I2, O2 = in_shuffle(N2), out_shuffle(N2); n2 = N2//2
        k = (N2 & -N2).bit_length()-1
        for r in range(1, k+1):
            p = tuple(range(N2)); q = tuple(range(N2))
            for _ in range(r): p = pmul(p, pinv(O2)); q = pmul(q, I2)
            for _ in range(r): p = pmul(p, I2); q = pmul(q, pinv(O2))
            if r < k: assert p == tuple((x//2**r)*2**r+(2**r-1-x % 2**r) for x in range(N2))
            size = n2//2**(r-1); npk = N2//size
            assert q == tuple((npk-1-x//size)*size+x % size for x in range(N2))
    # Lemma 18: the computer checks
    b = cyc(24, [(0, 2, 4), (6, 8, 10), (12, 14, 16), (18, 20, 22), (5, 3, 1), (11, 9, 7), (17, 15, 13), (23, 21, 19)])
    c = cyc(24, [(3*i, 3*i+1, 3*i+2) for i in range(8)])
    h2 = tuple(4*(x//4)+(3-x % 4) for x in range(24)); h3 = tuple(8*(x//8)+(7-x % 8) for x in range(24))
    assert group_order([b, c, h3], 24) == factorial(24)//2 and group_order([b, c, h2], 24) == 95040
    print("Lemmas 10, 11 checked; <b,c,h(3)> = A_24 and |<b,c,h(2)>| = 95040 (Lemma 18)")
    # generalized shuffles with a packets: out is x -> a x (mod N-1), in is x+1 -> a(x+1) (mod N+1)
    def gen_shuffle(a, b, order):
        N = a*b; r = [0]*N
        for i in range(a):
            for j in range(b):
                r[i*b+j] = j*a + order.index(i)
        return tuple(r)
    print("generalized in/out shuffles with a packets (even decks): order, index in B_n, order of the image on pairs")
    for a in (3, 4, 5, 6):
        for b in range(2, 17):
            N = a*b
            if N % 2 or N > (48 if slow else 30): continue
            n2 = N//2
            Oa = gen_shuffle(a, b, list(range(a))); Ia = gen_shuffle(a, b, list(range(a))[::-1])
            assert Oa == tuple((a*x) % (N-1) if x < N-1 else N-1 for x in range(N))
            assert Ia == tuple((a*(x+1)) % (N+1)-1 for x in range(N))
            assert all(Oa[x]+Oa[N-1-x] == N-1 and Ia[x]+Ia[N-1-x] == N-1 for x in range(N))
            g = group_order([Oa, Ia], N); Bn = factorial(n2)*2**n2; gb = group_order([bar(Oa), bar(Ia)], n2)
            print("    a=%d 2n=%d: order %d = |B_n|/%d ; image on pairs n!/%d" % (a, N, g, Bn//g, factorial(n2)//gb))
            if a == 4:
                assert Oa == pmul(out_shuffle(N), out_shuffle(N)) and Ia == pmul(in_shuffle(N), in_shuffle(N))
            if N == 24:
                assert g == 2**11*95040 == group_order([Oa, Ia, in_shuffle(N), out_shuffle(N)], N)
            if (a, N) == (3, 12):
                # order 60 with 15 involutions, 20 elements of order 3, 24 of order 5: A_5
                els = {tuple(range(N))}; fr = list(els)
                while fr:
                    nf = []
                    for p in fr:
                        for sgen in (Oa, Ia):
                            q = pmul(p, sgen)
                            if q not in els: els.add(q); nf.append(q)
                    fr = nf
                cnt = {}
                for p in els: cnt[perm_order(p)] = cnt.get(perm_order(p), 0)+1
                assert cnt == {1: 1, 2: 15, 3: 20, 5: 24}
    # all a! pick-up orders, small cases
    for a, b in ((3, 2), (3, 3), (3, 4), (3, 5), (4, 2), (4, 3), (4, 4)):
        N = a*b
        gall = group_order([gen_shuffle(a, b, list(pp)) for pp in itertools.permutations(range(a))], N)
        print("    all %d! pick-up orders, %d packets of %d: order %d = %d!/%s" % (a, a, b, gall, N, factorial(N)//gall if factorial(N) % gall == 0 else "?"))


# ====================================================================================================
# 1983_06  On universal graphs for spanning trees
# ====================================================================================================
# ---------- all trees on n vertices up to isomorphism ----------
def tree_canon(adj):
    n = len(adj)
    if n == 1: return "()"
    deg = [len(a) for a in adj]; leaves = [v for v in range(n) if deg[v] <= 1]; rem = n; removed = [False]*n
    while rem > 2:
        nl = []
        for v in leaves:
            removed[v] = True; rem -= 1
            for w in adj[v]:
                if not removed[w]:
                    deg[w] -= 1
                    if deg[w] == 1: nl.append(w)
        leaves = nl
    centres = [v for v in range(n) if not removed[v]]
    def enc(v, p):
        return "(" + "".join(sorted(enc(w, v) for w in adj[v] if w != p)) + ")"
    return min(enc(c, -1) for c in centres) if len(centres) == 1 else min(enc(centres[0], centres[1]) + enc(centres[1], centres[0]), enc(centres[1], centres[0]) + enc(centres[0], centres[1]))

def all_trees(n):
    """list of adjacency lists of all non-isomorphic trees on n vertices"""
    cur = {"()": [[]]}
    for m in range(2, n+1):
        nxt = {}
        for adj in cur.values():
            for v in range(m-1):
                a = [list(x) for x in adj] + [[v]]
                a[v].append(m-1)
                c = tree_canon(a)
                if c not in nxt: nxt[c] = a
        cur = nxt
    return list(cur.values())

# ---------- the graph G(k) of Chung-Graham on the binary tree B(k) ----------
def Gk_vertices(k):
    """binary strings of length <= k in preorder (root, left subtree, right subtree)"""
    out = []
    def rec(s):
        out.append(s)
        if len(s) < k: rec(s+"0"); rec(s+"1")
    rec("")
    return out
def Gk_adjacent(a, b):
    """edge rule: alpha is joined to (i) its descendants, (ii) its left-hand brother and the brother's descendants,
    (iii) the left-hand brother of its father and that vertex's descendants"""
    for x, y in ((a, b), (b, a)):
        if y != x and y.startswith(x): return True                                   # (i)
        if x and x[-1] == "1" and y.startswith(x[:-1]+"0"): return True              # (ii)
        if len(x) >= 2 and x[-2] == "1" and y.startswith(x[:-2]+"0"): return True    # (iii)
    return False
def admissible_graph(n):
    """G_n: induced subgraph of G(k) on the first n vertices in preorder, k least with n <= 2^(k+1)-1"""
    k = 0
    while 2**(k+1)-1 < n: k += 1
    V = Gk_vertices(k)[:n]
    adj = [[j for j in range(n) if j != i and Gk_adjacent(V[i], V[j])] for i in range(n)]
    return V, adj

def embeds_spanning(tadj, gadj, root_image=None, troot=0, limit=None):
    """is the tree (adjacency lists) a spanning tree of the graph?  backtracking in BFS order of the tree,
    most constrained first"""
    n = len(tadj)
    order = [troot]; parent = {troot: -1}
    for v in order:
        for w in tadj[v]:
            if w not in parent: parent[w] = v; order.append(w)
    gset = [set(a) for a in gadj]
    tdeg = [len(a) for a in tadj]; gdeg = [len(a) for a in gadj]
    img = [-1]*n; used = [False]*len(gadj); nodes = [0]
    def rec(i):
        nodes[0] += 1
        if limit and nodes[0] > limit: raise TimeoutError
        if i == n: return True
        v = order[i]
        cands = range(len(gadj)) if parent[v] == -1 else gadj[img[parent[v]]]
        if parent[v] == -1 and root_image is not None: cands = [root_image]
        for x in cands:
            if not used[x] and gdeg[x] >= tdeg[v]:
                img[v] = x; used[x] = True
                if rec(i+1): return True
                used[x] = False
        img[v] = -1
        return False
    try:
        return rec(0)
    except TimeoutError:
        return None          # undecided within the node limit

def random_tree(n, rng):
    adj = [[] for _ in range(n)]
    for v in range(1, n):
        w = rng.randrange(v); adj[v].append(w); adj[w].append(v)
    return adj
def special_trees(n):
    out = {}
    out["path"] = [[j for j in (i-1, i+1) if 0 <= j < n] for i in range(n)]
    out["star"] = [list(range(1, n))] + [[0] for _ in range(n-1)]
    def from_parent(par):
        adj = [[] for _ in par]
        for v, p in enumerate(par):
            if p >= 0: adj[v].append(p); adj[p].append(v)
        return adj
    out["binary"] = from_parent([-1] + [(v-1)//2 for v in range(1, n)])
    out["ternary"] = from_parent([-1] + [(v-1)//3 for v in range(1, n)])
    for legs in (2, 3, 4, 5):
        par = [-1]
        for v in range(1, n): par.append(0 if v <= legs else v-legs)
        out["spider%d" % legs] = from_parent(par)
    h = n//2
    out["caterpillar"] = from_parent([-1] + [v-1 for v in range(1, h)] + [v-h for v in range(h, n)])
    out["broom"] = from_parent([-1] + [v-1 for v in range(1, h)] + [h-1]*(n-h))
    out["doublestar"] = from_parent([-1, 0] + [v % 2 for v in range(2, n)])
    return out

def star_statement(n, tmax, trees_by_size):
    """the induction statement (*) of the paper for the admissible graph G_n: for every tree T with |T| <= tmax
    and every vertex v of T there is an embedding onto the LAST |T| vertices of G_n in preorder (so that the rest
    is admissible) sending v to a vertex b with nu(b) < |T| <= nu(father of b).  Returns the list of failures."""
    V, gadj = admissible_graph(n)
    idx = {a: i for i, a in enumerate(V)}
    nu = [sum(1 for b in V if b != a and b.startswith(a)) for a in V]
    fails = []; tested = 0
    for m in range(1, tmax+1):
        suffix = list(range(n-m, n)); pos = {x: i for i, x in enumerate(suffix)}
        sub = [[pos[y] for y in gadj[x] if y in pos] for x in suffix]
        targets = [pos[x] for x in suffix if nu[x] < m and (V[x] == "" or m <= nu[idx[V[x][:-1]]])]
        for T in trees_by_size[m]:
            seen = set()
            for v in range(m):
                # vertices of T equivalent under automorphisms give the same answer: key by rooted canonical form
                key = rooted_canon(T, v)
                if key in seen: continue
                seen.add(key); tested += 1
                if not any(embeds_spanning(T, sub, root_image=b, troot=v) for b in targets):
                    fails.append((n, m, T, v))
    return fails, tested
def rooted_canon(adj, r):
    def enc(v, p): return "(" + "".join(sorted(enc(w, v) for w in adj[v] if w != p)) + ")"
    return enc(r, -1)

def check_83_06(slow=False):
    import random
    print("== 1983_06 universal graphs for spanning trees ==")
    # edge count of G(k): exact formula (5k-6)2^k + 5, against the paper's bound 5k 2^k
    for k in range(1, 13):
        V = Gk_vertices(k) if k <= 7 else None
        e = (5*k-6)*2**k+5; n = 2**(k+1)-1
        if k <= 7:
            e2 = 0
            for a in V:
                L = len(a)
                e2 += 2**(k-L+1)-2
                if a and a[-1] == "1": e2 += 2**(k-L+1)-1
                if L >= 2 and a[-2] == "1": e2 += 2**(k-L+2)-1
            assert e2 == e
            if k <= 5: assert e == sum(1 for i in range(n) for j in range(i) if Gk_adjacent(V[i], V[j]))
        assert e <= 5*k*2**k
        if k <= 8 or k == 12:
            print("  G(%d): n=%d  edges=%d=(5k-6)2^k+5  [paper: <= 5k2^k=%d]  K_n has %d  e/(n ln n)=%.3f"
                  % (k, n, e, 5*k*2**k, n*(n-1)//2, e/(n*math.log(n))))
    assert all(len(admissible_graph(n)[1]) == n and sum(map(len, admissible_graph(n)[1])) == n*(n-1) for n in range(1, 11))
    print("  G_n is the complete graph K_n for n <= 10 (G(2) = K_7); G_11 has", sum(map(len, admissible_graph(11)[1]))//2, "of 55 edges")
    # universality (spanning) of G_n: all trees
    top = 15 if slow else 13
    t = time.time()
    trees_by_size = {m: all_trees(m) for m in range(1, top+1)}
    assert [len(trees_by_size[m]) for m in range(1, 13)] == [1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551]
    for n in range(11, top+1):
        V, gadj = admissible_graph(n)
        e = sum(len(a) for a in gadj)//2
        bad = [T for T in trees_by_size[n] if not embeds_spanning(T, gadj)]
        print("  n=%2d: G_n has %3d edges (K_n: %3d); all %4d trees are spanning trees: %s  (%.1fs)"
              % (n, e, n*(n-1)//2, len(trees_by_size[n]), not bad, time.time()-t))
        assert not bad
    # the induction statement (*)
    for n in ((11, 12) if not slow else (11, 12, 13, 14)):
        fails, tested = star_statement(n, n, trees_by_size)
        print("  statement (*) for G_%d: %d (tree, vertex) pairs with |T| <= %d, failures: %d  (%.1fs)" % (n, tested, n, len(fails), time.time()-t))
        assert not fails
    # larger n: special and random trees, with a node limit (None = undecided, never counted as a success)
    rng = random.Random(83)
    for n in ((16, 20, 24) if not slow else (16, 20, 24, 31, 40)):
        V, gadj = admissible_graph(n)
        e = sum(len(a) for a in gadj)//2
        sp = special_trees(n)
        def try_embed(T):
            r = embeds_spanning(T, gadj, root_image=0, troot=max(range(n), key=lambda v: len(T[v])), limit=200000)
            return r if r else embeds_spanning(T, gadj, limit=200000)
        res = [try_embed(T) for T in sp.values()]
        nr = 100
        resr = [try_embed(random_tree(n, rng)) for _ in range(nr)]
        print("  n=%3d: G_n has %4d edges (K_n: %4d); special trees: %d embedded, %d undecided, %d fail; random recursive trees: %d embedded, %d undecided, %d fail  (%.1fs)"
              % (n, e, n*(n-1)//2, res.count(True), res.count(None), res.count(False), resr.count(True), resr.count(None), resr.count(False), time.time()-t))
        assert False not in res and False not in resr
    # edges of G_n against (1/2) n ln n (degree lower bound) and (5/ln 4) n ln n
    worst = 0
    for n in list(range(11, 1200)) + ([2047, 4095] if slow else []):
        k = 0
        while 2**(k+1)-1 < n: k += 1
        V = Gk_vertices(k)[:n]; e = 0
        cntpref = {}
        for a in V:
            for L in range(len(a)+1): cntpref[a[:L]] = cntpref.get(a[:L], 0)+1
        for a in V:
            e += cntpref[a]-1
            if a and a[-1] == "1": e += cntpref.get(a[:-1]+"0", 0)
            if len(a) >= 2 and a[-2] == "1": e += cntpref.get(a[:-2]+"0", 0)
        if n <= 40: assert e == sum(map(len, admissible_graph(n)[1]))//2
        assert e <= 5/math.log(4)*n*math.log(n)
        worst = max(worst, e/(n*math.log(n)))
        if n in (15, 31, 63, 100, 127, 255, 500, 511, 1000, 1023, 2047, 4095):
            print("  n=%4d: e(G_n)=%6d   e/(n ln n)=%.3f   [degree lower bound 0.5; paper's constant 5/ln 4 = 3.607]" % (n, e, e/(n*math.log(n))))
    print("  e(G_n) <= (5/ln 4) n ln n for all 11 <= n < 1200 (largest ratio %.3f); no O(n) term needed in this range" % worst)


# ====================================================================================================
# 1983_07  On complete bipartite subgraphs contained in spanning tree complements
# ====================================================================================================
def achievable(adj, rmax):
    """total[r] = bitmask of the a for which there are disjoint A, B, R covering the tree's vertices, |R| = r, |A| = a,
    no tree edge between A and B  (equivalently K_{a,b} is in the complement of the tree with a+b = n-r)."""
    n = len(adj)
    order = [0]; parent = [-1]*n; seen = [False]*n; seen[0] = True
    for v in order:
        for w in adj[v]:
            if not seen[w]: seen[w] = True; parent[w] = v; order.append(w)
    def sumset(x, y):
        if x == 0 or y == 0: return 0
        if bin(x).count("1") > bin(y).count("1"): x, y = y, x
        out = 0; i = 0
        while x:
            if x & 1: out |= y << i
            x >>= 1; i += 1
        return out
    R, A, B = 0, 1, 2
    dp = [None]*n
    for v in reversed(order):
        cur = [[0]*(rmax+1) for _ in range(3)]
        if rmax >= 1: cur[R][1] = 1          # a = 0
        cur[A][0] = 2                        # a = 1
        cur[B][0] = 1
        for c in adj[v]:
            if c == parent[v]: continue
            d = dp[c]; dp[c] = None
            allowed = {R: [d[R][r] | d[A][r] | d[B][r] for r in range(rmax+1)],
                       A: [d[R][r] | d[A][r] for r in range(rmax+1)],
                       B: [d[R][r] | d[B][r] for r in range(rmax+1)]}
            new = [[0]*(rmax+1) for _ in range(3)]
            for st in (R, A, B):
                for r1 in range(rmax+1):
                    x = cur[st][r1]
                    if not x: continue
                    for r2 in range(rmax+1-r1):
                        y = allowed[st][r2]
                        if y: new[st][r1+r2] |= sumset(x, y)
            cur = new
        dp[v] = cur
    d = dp[0]
    return [d[R][r] | d[A][r] | d[B][r] for r in range(rmax+1)]

def f_of_tree(adj, rmax=None):
    """least r such that K_{a,b} is in K_n - T for all a+b <= n-r  (a, b >= 0)"""
    n = len(adj)
    if rmax is None: rmax = min(n, 12)
    tot = achievable(adj, rmax)
    for r in range(rmax+1):
        if tot[r] == (1 << (n-r+1))-1: return r
    return None
def missing(adj, r):
    n = len(adj); tot = achievable(adj, r)[r]
    return [a for a in range(n-r+1) if not (tot >> a) & 1]

def brute_f(adj):
    n = len(adj)
    for r in range(n+1):
        ok = set()
        for Rset in itertools.combinations(range(n), r):
            Rs = set(Rset); comp = []; seen = set(Rs)
            for v in range(n):
                if v not in seen:
                    st = [v]; seen.add(v); sz = 0
                    while st:
                        x = st.pop(); sz += 1
                        for y in adj[x]:
                            if y not in seen: seen.add(y); st.append(y)
                    comp.append(sz)
            sums = {0}
            for sz in comp: sums |= {x+sz for x in sums}
            ok |= sums
        if all(a in ok for a in range(n-r+1)): return r
    return None

def ternary_tree(levels):
    n = (3**levels-1)//2
    adj = [[] for _ in range(n)]
    for v in range(1, n):
        p = (v-1)//3; adj[v].append(p); adj[p].append(v)
    return adj
def balanced_ternary(n):
    """a ternary tree on n vertices in which the three subtrees at every vertex differ in size by at most one"""
    adj = [[] for _ in range(n)]; nxt = [1]
    def build(v, size):
        rest = size-1
        for i in range(3):
            sz = rest//3 + (1 if i < rest % 3 else 0)
            if sz:
                c = nxt[0]; nxt[0] += 1
                adj[v].append(c); adj[c].append(v); build(c, sz)
    build(0, n)
    return adj

def check_83_07(slow=False):
    print("== 1983_07 complete bipartite subgraphs in spanning tree complements ==")
    t = time.time()
    # brute force agreement
    for n in range(2, 9):
        for T in all_trees(n): assert f_of_tree(T) == brute_f(T)
    # f(n) = max over all trees on n vertices
    top = 16 if slow else 13
    vals = {}
    for n in range(2, top+1):
        trees = all_trees(n)
        fs = [f_of_tree(T) for T in trees]
        vals[n] = max(fs)
        print("  n=%2d: f(n)=%d  (log_3 n = %.2f); number of trees with f(T)=0,1,2,...: %s   (%.1fs)"
              % (n, vals[n], math.log(n, 3), [fs.count(i) for i in range(max(fs)+1)], time.time()-t))
    # paths and stars
    for n in (5, 10, 30):
        path = [[j for j in (i-1, i+1) if 0 <= j < n] for i in range(n)]
        star = [list(range(1, n))] + [[0] for _ in range(n-1)]
        assert f_of_tree(path) == 1 and f_of_tree(star) == 1
    # complete ternary trees with L levels: n = (3^L - 1)/2
    for L in range(1, (8 if slow else 7)):
        T = ternary_tree(L); n = len(T)
        f = f_of_tree(T, rmax=L+2)
        extra = ""
        if L % 2 == 0:
            a = (3**L-1)//4
            tot = achievable(T, L+2)
            ra = next(r for r in range(L+3) if n-r >= a and (tot[r] >> a) & 1)
            extra = "; a=(3^L-1)/4=%d first achievable with %d deleted vertices" % (a, ra)
        print("  complete ternary tree, %d levels, n=%4d: f(T)=%d  log_3 n=%.2f  log n/log 3 - log n/loglog n=%s%s  (%.1fs)"
              % (L, n, f, math.log(n, 3) if n > 1 else 0, ("%.2f" % (math.log(n, 3)-math.log(n)/math.log(math.log(n)))) if n > 3 else "-", extra, time.time()-t))
    # balanced ternary trees on n vertices
    best = {}
    for n in list(range(3, 60)) + [100, 200, 364, 500] + ([1000, 1093] if slow else []):
        T = balanced_ternary(n); assert sum(map(len, T)) == 2*(n-1)
        best[n] = f_of_tree(T, rmax=10)
    print("  balanced ternary trees: f(T(n)) for n=3..59:", [best[n] for n in range(3, 60)])
    print("  larger:", {n: best[n] for n in best if n >= 100}, " ceil(log_3 n):", {n: math.ceil(math.log(n, 3)) for n in best if n >= 100})
    # the hardest sizes for complete ternary trees; the paper's a = (3^(2r)-1)/4
    for L, want in ((4, [19]), (6, [139, 177, 178, 179, 180, 181, 182, 183, 184, 222])):
        T = ternary_tree(L); f = f_of_tree(T, L+1)
        assert missing(T, f-1) == want
    print("  sizes a not reachable with f(T)-1 deletions: T_4:", [19], " T_6:", [139, 177, 178, 179, 180, 181, 182, 183, 184, 222])
    # the 7-vertex spider with three legs of length 2: the proof sketch's claim with floor(log 7/log 3) = 1 deletion fails
    spider = [[1, 2, 3], [0, 4], [0, 5], [0, 6], [1], [2], [3]]
    assert f_of_tree(spider) == 2 and missing(spider, 1) == [3] and int(math.log(7)/math.log(3)) == 1
    # uniformly random labelled trees (Pruefer codes)
    import random, heapq
    def prufer_tree(n, rng):
        seq = [rng.randrange(n) for _ in range(n-2)]
        deg = [1]*n
        for x in seq: deg[x] += 1
        adj = [[] for _ in range(n)]
        leaves = [v for v in range(n) if deg[v] == 1]; heapq.heapify(leaves)
        for x in seq:
            l = heapq.heappop(leaves); adj[l].append(x); adj[x].append(l)
            deg[x] -= 1
            if deg[x] == 1: heapq.heappush(leaves, x)
        a = heapq.heappop(leaves); b = heapq.heappop(leaves); adj[a].append(b); adj[b].append(a)
        return adj
    rng = random.Random(7); dist = {}
    for n in (20, 21, 50, 51, 100, 101, 200, 201, 400, 401):
        fs = [f_of_tree(prufer_tree(n, rng), rmax=6) for _ in range(200 if n <= 201 else 60)]
        dist[n] = {v: fs.count(v) for v in sorted(set(fs))}
    print("  f(T) for random labelled trees {n: {value: count}}:", dist, " (%.1fs)" % (time.time()-t))
    assert dist[100] == {1: 1, 2: 199} and dist[200] == {2: 200} and dist[400] == {2: 60} and dist[20] == {1: 150, 2: 50}
    assert [vals[n] for n in range(2, 14)] == [1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2]
    return vals


# ====================================================================================================
# 1983_09  Finding the convex hull of a simple polygon
# ====================================================================================================
def tri(a, b, c):
    """(a,b,c) of the paper: +1 if c is to the right of the directed line a->b, 0 if collinear, -1 if to the left"""
    cr = (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
    return -1 if cr > 0 else (1 if cr < 0 else 0)

class Exhausted(Exception): pass

def left_hull(path, variant="printed"):
    """Algorithm LeftHull of Graham-Yao, Fig. 3, literally.  path = (v_m, v_1, v_2, ..., v_{m-1}) for a clockwise polygon.
    Returns the stack Q = (q_0, ..., q_t)."""
    it = iter(path[2:]); prev = [path[1]]            # prev[0] = the input vertex read just before the current one
    def inp():
        try: return next(it)
        except StopIteration: raise Exhausted
    Q = [path[0], path[1]]; ybefore = [None, path[0]]   # ybefore[i] = input vertex immediately preceding Q[i]
    last = path[1]
    try:
        # Box I
        x = inp()
        while not tri(Q[-2], Q[-1], x) > 0:
            last = x; x = inp()
        Q.append(x); ybefore.append(last); last = x
        while True:
            # Box II
            x = inp()
            # Box III
            if variant != "noIII" and tri(Q[-2], Q[-1], x) >= 0:
                y = ybefore[-1]
                if variant == "onlyA": L = (Q[-2], Q[-1])
                elif variant == "onlyB": L = (Q[-1], Q[0])
                elif tri(y, Q[-1], x) < 0: L = (Q[-2], Q[-1])
                else: L = (Q[-1], Q[0])
                while not tri(L[0], L[1], x) < 0:
                    last = x; x = inp()
            # Box IV
            while not tri(Q[-2], Q[-1], x) > 0:
                Q.pop(); ybefore.pop()
            Q.append(x); ybefore.append(last); last = x
    except Exhausted:
        pass
    return Q

def graham_yao_hull(P, variant="printed"):
    """convex hull (extreme points, clockwise, starting at the lexicographically least vertex) of a clockwise simple polygon"""
    n = len(P)
    i1 = min(range(n), key=lambda i: P[i]); im = max(range(n), key=lambda i: P[i])
    def path(a, b):          # (v_b, v_a, v_{a+1}, ..., v_{b-1}) cyclically
        out = [P[b]]; i = a
        while i != b: out.append(P[i]); i = (i+1) % n
        return out
    up = left_hull(path(i1, im), variant); lo = left_hull(path(im, i1), variant)
    # up = (v_m, v_1, ..., ) ; lo = (v_1, v_m, ...)
    return up[1:] + [up[0]] + lo[2:]

def monotone_hull_cw(pts):
    pts = sorted(set(pts))
    def cross(o, a, b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
    lower = []
    for p in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 0: lower.pop()
        lower.append(p)
    upper = []
    for p in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 0: upper.pop()
        upper.append(p)
    ccw = lower[:-1] + upper[:-1]           # counterclockwise from the least point
    return [ccw[0]] + ccw[1:][::-1]          # clockwise from the least point

def seg_intersect(p, q, r, s):
    """do closed segments pq and rs share a point?"""
    def orient(a, b, c):
        v = (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
        return (v > 0)-(v < 0)
    def on(a, b, c): return min(a[0], b[0]) <= c[0] <= max(a[0], b[0]) and min(a[1], b[1]) <= c[1] <= max(a[1], b[1])
    o1, o2, o3, o4 = orient(p, q, r), orient(p, q, s), orient(r, s, p), orient(r, s, q)
    if o1 != o2 and o3 != o4: return True
    return (o1 == 0 and on(p, q, r)) or (o2 == 0 and on(p, q, s)) or (o3 == 0 and on(r, s, p)) or (o4 == 0 and on(r, s, q))
def is_simple(P):
    n = len(P)
    if len(set(P)) < n: return False
    for i in range(n):
        a, b = P[i], P[(i+1) % n]
        for j in range(i+1, n):
            c, d = P[j], P[(j+1) % n]
            if j == i+1 or (i == 0 and j == n-1):
                # adjacent edges: must meet only at the common vertex
                common = b if j == i+1 else a
                other1 = a if j == i+1 else b
                other2 = d if j == i+1 else c
                v = (other1[0]-common[0])*(other2[1]-common[1])-(other1[1]-common[1])*(other2[0]-common[0])
                if v == 0 and (other1[0]-common[0])*(other2[0]-common[0])+(other1[1]-common[1])*(other2[1]-common[1]) > 0: return False
                continue
            if seg_intersect(a, b, c, d): return False
    return True
def area2(P): return sum(P[i][0]*P[(i+1) % len(P)][1]-P[(i+1) % len(P)][0]*P[i][1] for i in range(len(P)))

def random_simple_polygon(n, rng, grid):
    """random points on a grid, untangled by 2-opt reversals; None if it fails"""
    pts = set()
    while len(pts) < n: pts.add((rng.randrange(grid), rng.randrange(grid)))
    P = list(pts); rng.shuffle(P)
    for _ in range(4000):
        if is_simple(P): break
        done = False
        for i in range(n):
            for j in range(i+2, n):
                if i == 0 and j == n-1: continue
                if seg_intersect(P[i], P[(i+1) % n], P[j], P[(j+1) % n]):
                    P[i+1:j+1] = P[i+1:j+1][::-1]; done = True; break
            if done: break
        if not done: return None
    if not is_simple(P) or area2(P) == 0: return None
    if area2(P) > 0: P = P[::-1]           # make it clockwise
    return P

def spiral_polygon(turns, rng):
    """a thin double spiral: a simple polygon whose boundary winds around its hull vertices many times"""
    outer = []; inner = []
    for i in range(4*turns+1):
        r = 10*(i+4); ang = i % 4
        d = [(1, 1), (-1, 1), (-1, -1), (1, -1)][ang]
        outer.append((d[0]*r, d[1]*r)); inner.append((d[0]*(r-4), d[1]*(r-4)))
    P = outer + inner[::-1]
    return P

def check_83_09(slow=False):
    print("== 1983_09 convex hull of a simple polygon (Graham-Yao) ==")
    rng = random.Random(1983); t = time.time()
    stats = {}
    for grid, label in ((1000, "general position"), (7, "7x7 grid (many collinear triples)"), (4, "4x4 grid")):
        tested = wrong = 0; ex = None
        trials = (4000 if slow else 1200)
        for _ in range(trials):
            n = rng.randrange(3, 13 if grid > 4 else 9)
            P = random_simple_polygon(n, rng, grid)
            if P is None: continue
            for shift in range(len(P)):                      # every starting vertex of the list
                Pc = P[shift:]+P[:shift]
                H = graham_yao_hull(Pc); want = monotone_hull_cw(Pc)
                tested += 1
                if H != want:
                    wrong += 1
                    if ex is None or len(Pc) < len(ex[0]): ex = (Pc, H, want)
        stats[label] = (tested, wrong, ex)
        print("  %s: %d (polygon, start) pairs, wrong hulls: %d  (%.1fs)" % (label, tested, wrong, time.time()-t))
        if ex: print("     smallest failing polygon:", ex[0], " output", ex[1], " hull", ex[2])
    # larger polygons in general position
    tested = wrong = 0
    for _ in range(150 if slow else 40):
        n = rng.randrange(13, 31)
        P = random_simple_polygon(n, rng, 1000)
        if P is None: continue
        for shift in range(0, len(P), 3):
            Pc = P[shift:]+P[:shift]; tested += 1
            wrong += graham_yao_hull(Pc) != monotone_hull_cw(Pc)
    print("  13..30 vertices, general position: %d pairs, wrong hulls: %d  (%.1fs)" % (tested, wrong, time.time()-t))
    assert wrong == 0 and all(v[1] == 0 for v in stats.values())
    # mutations: what Box III is for
    rng2 = random.Random(5)
    polys = []
    while len(polys) < (3000 if slow else 1200):
        P = random_simple_polygon(rng2.randrange(4, 10), rng2, 30)
        if P is not None: polys.append(P)
    for variant, text in (("noIII", "Box III omitted (a plain backtracking scan, as in Sklansky's method)"),
                          ("onlyA", "Box III always waiting to cross L[q_(t-1),q_t]"),
                          ("onlyB", "Box III always waiting to cross L[q_t,q_0]")):
        bad = [P for P in polys if graham_yao_hull(P, variant) != monotone_hull_cw(P)]
        small = min(bad, key=len) if bad else None
        print("  mutation: %s: wrong on %d of %d polygons; smallest: %s" % (text, len(bad), len(polys), small))
        assert bad
    # polygons on which case (a) of Box III is essential (the answer changes if it is replaced by case (b))
    essential = tested = 0
    for _ in range(2500 if slow else 700):
        P = random_simple_polygon(rng2.randrange(9, 17), rng2, 30)
        if P is None: continue
        want = monotone_hull_cw(P); tested += 1
        assert graham_yao_hull(P) == want
        essential += graham_yao_hull(P, "onlyB") != want
    print("  9..16 vertices on a 30x30 grid: %d polygons, all correct; case (a) of Box III essential for %d of them  (%.1fs)" % (tested, essential, time.time()-t))
    assert essential > 0
    # push/pop count: linear
    P = spiral_polygon(6, rng)
    if area2(P) > 0: P = P[::-1]
    print("  spiral with %d vertices simple: %s ; hull correct: %s" % (len(P), is_simple(P), graham_yao_hull(P) == monotone_hull_cw(P)))
    return stats


# ====================================================================================================
# 1984_02  On isometric embeddings of graphs
# ====================================================================================================
# ---------- exact linear algebra ----------
def charpoly(M):
    """coefficients c[0..n] of det(xI - M) = sum c[k] x^(n-k), exact (Faddeev-LeVerrier)"""
    n = len(M); c = [Fraction(1)]
    B = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for k in range(1, n+1):
        AB = [[sum(M[i][l]*B[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        ck = -sum(AB[i][i] for i in range(n))/k
        c.append(ck)
        B = [[AB[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return c
def inertia(M):
    """(n_plus, n_minus, n_zero) of a real symmetric matrix with rational entries; exact (Descartes' rule, all roots real)"""
    n = len(M)
    if n == 0: return (0, 0, 0)
    c = charpoly(M)
    n0 = 0
    while n0 < n and c[n-n0] == 0: n0 += 1
    nz = [x for x in c[:n-n0+1]]
    signs = [1 if x > 0 else -1 for x in nz if x != 0]
    pos = sum(1 for a, b in zip(signs, signs[1:]) if a != b)
    return (pos, n-n0-pos, n0)
def det(M):
    n = len(M); A = [[Fraction(x) for x in r] for r in M]; d = Fraction(1)
    for i in range(n):
        p = next((r for r in range(i, n) if A[r][i] != 0), None)
        if p is None: return Fraction(0)
        if p != i: A[i], A[p] = A[p], A[i]; d = -d
        d *= A[i][i]
        for r in range(i+1, n):
            f = A[r][i]/A[i][i]
            if f:
                for cc in range(i, n): A[r][cc] -= f*A[i][cc]
    return d
def rank(M):
    A = [[Fraction(x) for x in r] for r in M]; rk = 0; rows = len(A); cols = len(A[0]) if A else 0
    for cidx in range(cols):
        p = next((r for r in range(rk, rows) if A[r][cidx] != 0), None)
        if p is None: continue
        A[rk], A[p] = A[p], A[rk]
        for r in range(rows):
            if r != rk and A[r][cidx] != 0:
                f = A[r][cidx]/A[rk][cidx]
                for cc in range(cols): A[r][cc] -= f*A[rk][cc]
        rk += 1
    return rk
def cofsum(M):
    """sum of all cofactors = det(M+J) - det(M)"""
    n = len(M)
    return det([[M[i][j]+1 for j in range(n)] for i in range(n)]) - det(M)

# ---------- graphs ----------
def dist_matrix(adj):
    n = len(adj); D = []
    for s in range(n):
        d = [None]*n; d[s] = 0; q = [s]
        for v in q:
            for w in adj[v]:
                if d[w] is None: d[w] = d[v]+1; q.append(w)
        D.append(d)
    return D
def connected(adj):
    return all(x is not None for x in dist_matrix(adj)[0])
def edges_of(adj): return [(v, w) for v in range(len(adj)) for w in adj[v] if v < w]
def from_edges(n, E):
    adj = [[] for _ in range(n)]
    for a, b in E: adj[a].append(b); adj[b].append(a)
    return adj
def canon(n, E):
    adj = from_edges(n, E); es = set(E) | {(b, a) for a, b in E}
    inv = []
    for v in range(n):
        tri = sum(1 for a in adj[v] for b in adj[v] if a < b and (a, b) in es)
        inv.append((len(adj[v]), tuple(sorted(len(adj[w]) for w in adj[v])), tri))
    classes = {}
    for v in range(n): classes.setdefault(inv[v], []).append(v)
    keys = sorted(classes)
    best = None
    for perms in itertools.product(*[itertools.permutations(classes[k]) for k in keys]):
        order = [v for p in perms for v in p]; pos = {v: i for i, v in enumerate(order)}
        code = tuple(sorted((min(pos[a], pos[b]), max(pos[a], pos[b])) for a, b in E))
        if best is None or code < best: best = code
    return (tuple(sorted(inv)), best)
_graph_cache = {}
def all_graphs(n):
    """all graphs on n vertices up to isomorphism (edge lists), by adding one vertex"""
    if n in _graph_cache: return _graph_cache[n]
    if n == 1: res = [[]]
    else:
        seen = {}; 
        for E in all_graphs(n-1):
            for mask in range(1 << (n-1)):
                E2 = E + [(v, n-1) for v in range(n-1) if mask >> v & 1]
                c = canon(n, E2)
                if c not in seen: seen[c] = list(c[1])
        res = list(seen.values())
    _graph_cache[n] = res
    return res
def connected_graphs(n): return [from_edges(n, E) for E in all_graphs(n) if connected(from_edges(n, E))]

def theta_defect(D, e, f):
    (x, y), (a, b) = e, f
    return D[x][a]+D[y][b]-D[x][b]-D[y][a]
def theta_classes(adj, D=None):
    """classes of the transitive closure of theta on the edges (list of lists of edges)"""
    D = D or dist_matrix(adj); E = edges_of(adj); par = list(range(len(E)))
    def find(i):
        while par[i] != i: par[i] = par[par[i]]; i = par[i]
        return i
    for i in range(len(E)):
        for j in range(i+1, len(E)):
            if theta_defect(D, E[i], E[j]) != 0: par[find(i)] = find(j)
    cl = {}
    for i in range(len(E)): cl.setdefault(find(i), []).append(E[i])
    return list(cl.values())
def theta_transitive(adj, D=None):
    D = D or dist_matrix(adj); E = edges_of(adj)
    rel = {(i, j) for i in range(len(E)) for j in range(len(E)) if theta_defect(D, E[i], E[j]) != 0}
    return all((i, k) in rel for (i, j) in rel for (j2, k) in rel if j2 == j)
def is_bipartite(adj):
    D = dist_matrix(adj)
    return all((D[0][a]+D[0][b]) % 2 == 1 for a, b in edges_of(adj))
def djokovic(adj):
    """Djokovic's two conditions"""
    if not is_bipartite(adj): return False
    D = dist_matrix(adj); n = len(adj)
    for x, y in edges_of(adj):
        for (p, q) in ((x, y), (y, x)):
            N = [z for z in range(n) if D[p][z] < D[q][z]]
            for a in N:
                for b in N:
                    for c in range(n):
                        if D[a][c]+D[c][b] == D[a][b] and c not in N: return False
    return True
def negative_type(D):
    """is sum d_ij x_i x_j <= 0 on sum x = 0 ?  Equivalently the Gram matrix g_ij = d_i0 + d_j0 - d_ij (i,j>=1) is positive semidefinite"""
    n = len(D)
    if n <= 1: return True
    G = [[D[i][0]+D[j][0]-D[i][j] for j in range(1, n)] for i in range(1, n)]
    return inertia(G)[1] == 0
def hypermetric(D, bound=2):
    """checks sum d_ij b_i b_j <= 0 for all integer b with sum 1 and |b_i| <= bound; returns a violating b or None"""
    n = len(D)
    for b in itertools.product(range(-bound, bound+1), repeat=n-1):
        last = 1-sum(b)
        if abs(last) > bound: continue
        bb = b+(last,)
        if sum(D[i][j]*bb[i]*bb[j] for i in range(n) for j in range(i+1, n)) > 0: return bb
    return None

def l1_embeddable(D):
    """is D a nonnegative combination of cut semimetrics?  exact phase-1 simplex (Bland's rule)"""
    n = len(D); pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
    cuts = []
    for mask in range(1, 1 << (n-1)):
        S = [mask >> i & 1 for i in range(n-1)] + [0]
        cuts.append([int(S[i] != S[j]) for i, j in pairs])
    m = len(pairs); N = len(cuts)
    # tableau: rows = pairs, columns = cuts + artificials ; minimise sum of artificials
    T = [[Fraction(cuts[c][r]) for c in range(N)] + [Fraction(int(r == k)) for k in range(m)] + [Fraction(D[pairs[r][0]][pairs[r][1]])] for r in range(m)]
    basis = [N+r for r in range(m)]
    cost = [Fraction(0)]*N + [Fraction(1)]*m
    while True:
        # reduced costs
        y = [cost[basis[r]] for r in range(m)]
        red = [cost[j] - sum(y[r]*T[r][j] for r in range(m)) for j in range(N+m)]
        enter = next((j for j in range(N+m) if red[j] < 0), None)
        if enter is None: break
        best = None
        for r in range(m):
            if T[r][enter] > 0:
                ratio = T[r][-1]/T[r][enter]
                if best is None or ratio < best[0] or (ratio == best[0] and basis[r] < basis[best[1]]): best = (ratio, r)
        if best is None: break
        r = best[1]; piv = T[r][enter]
        T[r] = [x/piv for x in T[r]]
        for rr in range(m):
            if rr != r and T[rr][enter] != 0:
                f = T[rr][enter]; T[rr] = [a-f*b for a, b in zip(T[rr], T[r])]
        basis[r] = enter
    return sum(T[r][-1] for r in range(m) if basis[r] >= N) == 0

# ---------- root systems from the edges of a graph of negative type ----------
def root_types(adj):
    """For a graph of negative type: realise 2*d as squared Euclidean distances (Gram matrix g_ij = d_i0+d_j0-d_ij), so that
    every edge is a vector of squared length 2 and the inner product of two edge vectors is minus the theta-defect.
    Returns for each class of the closure of theta the pair (rank, number of roots generated by reflections) and its ADE name."""
    D = dist_matrix(adj); n = len(adj)
    G = [[D[i][0]+D[j][0]-D[i][j] for j in range(n)] for i in range(n)]       # row/column 0 are zero
    def vec(e):
        c = [0]*n; c[e[0]] += 1; c[e[1]] -= 1
        return tuple(c)
    def key(c): return tuple(sum(G[i][j]*c[j] for j in range(n)) for i in range(n))
    def ip(c, kd): return sum(ci*ki for ci, ki in zip(c, kd))
    out = []
    for cl in theta_classes(adj, D):
        roots = {}
        stack = []
        for e in cl:
            c = vec(e); k = key(c)
            assert ip(c, k) == 2
            for cc in (c, tuple(-x for x in c)):
                kk = key(cc)
                if kk not in roots: roots[kk] = cc; stack.append(kk)
        gens = list(roots.items())
        while stack:
            kb = stack.pop(); cb = roots[kb]
            for ka, ca in gens:
                t = ip(ca, kb)
                if t == 0: continue
                c2 = tuple(x-t*y for x, y in zip(cb, ca)); k2 = key(c2)
                if k2 not in roots:
                    roots[k2] = c2; stack.append(k2)
                    if len(roots) > 400: raise ValueError("not a finite root system")
        rk = rank([list(k) for k in roots])
        cnt = len(roots)
        name = None
        if cnt == rk*(rk+1): name = "A%d" % rk
        elif rk >= 4 and cnt == 2*rk*(rk-1): name = "D%d" % rk
        elif (rk, cnt) in ((6, 72), (7, 126), (8, 240)): name = "E%d" % rk
        out.append((rk, cnt, name))
    return sorted(out)

def K(n): return [[j for j in range(n) if j != i] for i in range(n)]
def cycle(n): return [[(i-1) % n, (i+1) % n] for i in range(n)]
def complete_multipartite(parts):
    n = sum(parts); cls = [i for i, p in enumerate(parts) for _ in range(p)]
    return [[w for w in range(n) if cls[w] != cls[v]] for v in range(n)]
def cube(m): return [[v ^ (1 << i) for i in range(m)] for v in range(1 << m)]
def minus(adj, E):
    E = {frozenset(e) for e in E}
    return [[w for w in adj[v] if frozenset((v, w)) not in E] for v in range(len(adj))]
def random_tree_84_02(n, rng):
    adj = [[] for _ in range(n)]
    for v in range(1, n):
        p = rng.randrange(v); adj[v].append(p); adj[p].append(v)
    return adj

def check_84_02(slow=False):
    print("== 1984_02 isometric embeddings of graphs (Graham, survey) ==")
    t = time.time(); rng = random.Random(84)
    # (3) and the values quoted: n_-(K_n) = n-1, trees, cycles
    for n in range(2, 9):
        assert inertia(dist_matrix(K(n))) == (1, n-1, 0)
        assert inertia(dist_matrix(cycle(n)))[:2] == ((1, n-1) if n % 2 else (1, n//2)) or n == 2
    # tree determinant (7) and the reduced matrix D'
    for n in range(2, 11):
        for _ in range(6):
            T = random_tree_84_02(n, rng); D = dist_matrix(T)
            assert det(D) == (-1)**(n-1)*(n-1)*2**(n-2) and inertia(D) == (1, n-1, 0)
            assert cofsum(D) == (-2)**(n-1)
            # P D P^t with rows e_v - e_father(v): bordered -2I
            fa = [None]+[min(T[v]) for v in range(1, n)]            # father = the earlier neighbour (root 0)
            for v in range(1, n):
                assert D[v][0]-D[fa[v]][0] == 1
                for w in range(1, n):
                    assert D[v][w]-D[fa[v]][w]-D[v][fa[w]]+D[fa[v]][fa[w]] == (-2 if v == w else 0)
    print("  tree determinant (-1)^(n-1)(n-1)2^(n-2), cofactor sum (-2)^(n-1), reduced matrix = -2I bordered by ones: ok (n<=10)")
    # GHH block formulas on random block graphs
    def glue(blocks):
        adj = [list(r) for r in blocks[0]]
        for B in blocks[1:]:
            at = rng.randrange(len(adj)); off = len(adj); m = len(B)
            name = [at]+[off+i for i in range(m-1)]
            adj += [[] for _ in range(m-1)]
            for i in range(m):
                for j in B[i]:
                    if name[j] not in adj[name[i]]: adj[name[i]].append(name[j])
        return adj
    pool = [K(2), K(3), K(4), cycle(4), cycle(5), complete_multipartite([2, 3]), cycle(6)]
    for _ in range(25):
        bl = [rng.choice(pool) for _ in range(rng.randrange(2, 5))]
        G = glue(bl); D = dist_matrix(G)
        cofs = [cofsum(dist_matrix(B)) for B in bl]; dets = [det(dist_matrix(B)) for B in bl]
        prod = Fraction(1)
        for c in cofs: prod *= c
        assert cofsum(D) == prod
        tot = Fraction(0)
        for k in range(len(bl)):
            term = dets[k]
            for i in range(len(bl)):
                if i != k: term *= cofs[i]
            tot += term
        assert det(D) == tot
    print("  Graham-Hoffman-Hosoya: cof(G) = prod cof(G_i), det D(G) = sum_k det D(G_k) prod_{i!=k} cof(G_i): 25 random block graphs ok")
    # Theorem 1 as printed, and with V^2
    pts = [(0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
    H = [[sum(a != b for a, b in zip(p, q)) for q in pts] for p in pts]
    V = abs(det([[a-b for a, b in zip(p, pts[0])] for p in pts[1:]]))
    assert det(H) == -48 and V == 2 and (-1)**3*3*2**2 == -12
    print("  Theorem 1 as printed fails for {000,110,101,011}: det = -48, formula -12; volume V = 2, and -12*V^2 = -48")
    seenV = set(); cnt = 0
    while cnt < (300 if slow else 120):
        n = rng.randrange(2, 7)
        P = [tuple(rng.randrange(2) for _ in range(n)) for _ in range(n+1)]
        V = abs(det([[a-b for a, b in zip(p, P[0])] for p in P[1:]]))
        if V == 0: continue
        mu = [rng.randrange(1, 6) for _ in range(n)]
        Hm = [[sum(m for a, b, m in zip(p, q, mu) if a != b) for q in P] for p in P]
        H1 = [[sum(a != b for a, b in zip(p, q)) for q in P] for p in P]
        pm = 1
        for m in mu: pm *= m
        assert det(H1) == (-1)**n*n*2**(n-1)*V*V
        assert det(Hm) == (-1)**n*2**(n-1)*sum(mu)*pm*V*V
        seenV.add(int(V)); cnt += 1
    print("  corrected Theorems 1 and 2 (factor V^2) on %d random full-dimensional sets with random weights; V occurring: %s" % (cnt, sorted(seenV)))
    # small graphs: Djokovic, Theorem 3, theta, negative type
    stats = {"graphs": 0, "partial cubes": 0, "neg type": 0, "n+=1 not neg type": 0, "single class": 0, "hypermetric": 0, "l1": 0}
    not_neg = {}; types = {}; first = {}; nt_not_hyp = []; hyp_not_l1 = []; onepos = []
    nmax = 7 if slow else 6
    for n in range(2, nmax+1):
        for adj in connected_graphs(n):
            D = dist_matrix(adj); stats["graphs"] += 1
            cls = theta_classes(adj, D); ine = inertia(D)
            pc = djokovic(adj)
            # Djokovic's relation is transitive exactly for partial cubes among bipartite graphs
            assert pc == (is_bipartite(adj) and theta_transitive(adj, D))
            if pc:
                stats["partial cubes"] += 1
                assert ine[0] == 1 and ine[1] == len(cls) and ine[2] == n-1-len(cls)     # Theorem 3: dim = n_- , rank = dim+1
                assert (det(D) != 0) == (len(edges_of(adj)) == n-1)
            nt = negative_type(D)
            # reader: negative type <=> the theta-defect matrix of a spanning tree is negative semidefinite
            fa = {}; order = [0]
            for v in order:
                for w in adj[v]:
                    if w not in fa and w != 0: fa[w] = v; order.append(w)
            TE = [(v, fa[v]) for v in order[1:]]
            Theta = [[theta_defect(D, e, f) for f in TE] for e in TE]
            assert all(Theta[i][i] == -2 for i in range(len(TE)))
            assert nt == (inertia(Theta)[0] == 0)
            if pc:
                # reader: for an isometric subgraph of a cube the reduced matrix is -2 sum u_k u_k^t (u_k = signed tree edges of class k)
                cls_of = {frozenset(e): i for i, c in enumerate(cls) for e in c}
                for i, e in enumerate(TE):
                    for j, f in enumerate(TE):
                        assert Theta[i][j] in (0, 2, -2) and (Theta[i][j] != 0) == (cls_of[frozenset(e)] == cls_of[frozenset(f)])
                assert rank(Theta) == len(cls)
            if theta_transitive(adj, D):
                # Theorem 4 for H = K_3: every component of the graph formed by one class is K_2 or K_3
                for c in cls:
                    vs = sorted({v for e in c for v in e}); comp = {v: v for v in vs}
                    def fnd(v):
                        while comp[v] != v: v = comp[v]
                        return v
                    for a, b in c: comp[fnd(a)] = fnd(b)
                    groups = {}
                    for v in vs: groups.setdefault(fnd(v), []).append(v)
                    for g in groups.values():
                        ne = sum(1 for a, b in c if a in g and b in g)
                        assert (len(g), ne) in ((2, 1), (3, 3))
                stats["theta transitive"] = stats.get("theta transitive", 0)+1
            if len(cls) == 1: stats["single class"] += 1
            if nt:
                stats["neg type"] += 1
                assert ine[0] == 1
                ty = tuple(x[2] for x in root_types(adj))
                assert None not in ty
                assert len(ty) == len(cls)
                types[ty] = types.get(ty, 0)+1
                for x in ty:
                    if x not in first: first[x] = (n, sorted(edges_of(adj)))
                hyp = hypermetric(D, 2 if n <= 6 else 1) is None
                if hyp:
                    stats["hypermetric"] += 1
                    if n <= 6:
                        l1 = l1_embeddable(D)
                        stats["l1"] += l1
                        if not l1: hyp_not_l1.append(adj)
                else: nt_not_hyp.append((n, ty, sorted(edges_of(adj))))
            else:
                not_neg.setdefault(n, []).append(adj)
                if ine[0] == 1: stats["n+=1 not neg type"] += 1; onepos.append(sorted(edges_of(adj)))
    print("  connected graphs on 2..%d vertices: %s  (%.1fs)" % (nmax, stats, time.time()-t))
    print("  not of negative type, by order:", {n: len(v) for n, v in not_neg.items()})
    assert 4 not in not_neg and len(not_neg[5]) == 2 and len(not_neg[6]) == 27
    assert set(first) <= {"A1", "A2", "A3", "A4", "A5", "A6", "D4", "D5", "D6", "E6"}
    assert first["D4"][0] == 5 and first["D4"][1] == [(0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
    if nmax == 7:
        assert stats["n+=1 not neg type"] == 7 and stats["neg type"] == 565 and types[("E6",)] == 30 and first["E6"][0] == 7
        assert [(0, 5), (0, 6), (1, 5), (1, 6), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] in onepos       # K_{1,1,5}
    else:
        assert stats == {"graphs": 142, "partial cubes": 21, "neg type": 113, "n+=1 not neg type": 0, "single class": 61, "hypermetric": 105, "l1": 105, "theta transitive": stats["theta transitive"]}
    print("  on 5 vertices:", [sorted(edges_of(a)) for a in not_neg[5]])
    print("  root systems of the theta-classes (graphs of negative type): irreducible types and where first seen:")
    for x in sorted(first, key=lambda s: (s[0], int(s[1:]))): print("     %s: %d vertices, edges %s" % (x, first[x][0], first[x][1]))
    print("  multiset of types -> number of graphs:", dict(sorted(types.items(), key=lambda kv: -kv[1])[:12]), "...")
    print("  negative type but not hypermetric (order, root types, edges), first few of %d:" % len(nt_not_hyp))
    for x in nt_not_hyp[:4]: print("     ", x)
    print("     root types occurring among them:", sorted({x[1] for x in nt_not_hyp})[:20])
    print("  hypermetric but not l1-embeddable among graphs on <= 6 vertices:", len(hyp_not_l1))
    assert all(any(x[0] == "D" for x in ty) for (nn, ty, ee) in nt_not_hyp if nn <= 6)
    assert not hyp_not_l1 and nt_not_hyp[0][2] == [(0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
    if onepos: print("  n_+ = 1 but not of negative type: %d graphs, e.g." % len(onepos), onepos[0])
    # the named examples
    K23 = complete_multipartite([2, 3]); D = dist_matrix(K23)
    assert inertia(D) == (2, 3, 0) and not negative_type(D)
    K113 = complete_multipartite([1, 1, 3]); D = dist_matrix(K113)        # = K_5 - K_3 = (three independent points) joined to an edge
    assert negative_type(D) and hypermetric(D, 1) is not None
    print("  K_{3,2}: inertia (n+,n-,n0) =", inertia(dist_matrix(K23)), "; K_5-K_3: negative type, violates the hypermetric inequality at b =", hypermetric(D, 1))
    for name, G in (("K_7 minus a path with 2 edges", minus(K(7), [(0, 1), (1, 2)])), ("K_7 minus a path with 3 edges", minus(K(7), [(0, 1), (1, 2), (2, 3)])),
                    ("K_7 minus an edge", minus(K(7), [(0, 1)]))):
        D = dist_matrix(G)
        print("  %s: negative type %s, hypermetric (|b_i|<=3) %s, l1-embeddable %s, root types %s" % (name, negative_type(D), hypermetric(D, 3) is None, l1_embeddable(D), [x[2] for x in root_types(G)]))
    D = dist_matrix(minus(K(7), [(0, 1), (1, 2)]))
    assert hypermetric(D, 3) is None and not l1_embeddable(D)
    K115 = complete_multipartite([1, 1, 5]); D = dist_matrix(K115)
    assert inertia(D)[0] == 1 and not negative_type(D) and negative_type(dist_matrix(complete_multipartite([1, 1, 4])))
    print("  K_{1,1,5}: n_+ = 1 and not of negative type (K_{1,1,4} is of negative type, root type %s)" % [x[2] for x in root_types(complete_multipartite([1, 1, 4]))])
    # Figure 1(b): the nine labelled vertices in K_3^3
    lab = ["100", "000", "101", "110", "211", "210", "010", "011", "111"]
    Fg = [[j for j in range(9) if sum(a != b for a, b in zip(lab[i], lab[j])) == 1] for i in range(9)]
    D = dist_matrix(Fg)
    iso = all(D[i][j] == sum(a != b for a, b in zip(lab[i], lab[j])) for i in range(9) for j in range(9))
    cl = theta_classes(Fg, D)
    single = []
    for i in range(9):
        for j in range(i+1, 9):
            if j not in Fg[i]:
                G2 = [list(r) for r in Fg]; G2[i].append(j); G2[j].append(i)
                if len(theta_classes(G2)) == 1: single.append((lab[i], lab[j]))
    print("  Figure 1(b): %d vertices, %d edges, isometric in K_3^3: %s, theta-classes: %d (sizes %s), root types %s" % (9, len(edges_of(Fg)), iso, len(cl), sorted(map(len, cl)), [x[2] for x in root_types(Fg)]))
    print("     non-edges whose addition leaves a single theta-class: %d of %d; among them (100,111): %s" % (len(single), 36-len(edges_of(Fg)), ("100", "111") in single))
    assert iso and len(cl) == 3
    # larger named graphs: root types
    named = {"C_5": cycle(5), "C_7": cycle(7), "K_6": K(6), "octahedron K_{2,2,2}": complete_multipartite([2, 2, 2]), "K_{2,2,2,2}": complete_multipartite([2, 2, 2, 2]),
             "Q_3": cube(3), "K_3 x K_3": [[j for j in range(9) if (i//3 == j//3) != (i % 3 == j % 3)] for i in range(9)],
             "Petersen": [[(i+1) % 5, (i-1) % 5, i+5] for i in range(5)] + [[5+(i+2) % 5, 5+(i-2) % 5, i] for i in range(5)],
             "wheel W_5 (hub + C_5)": [[(i+1) % 5, (i-1) % 5, 5] for i in range(5)] + [[0, 1, 2, 3, 4]],
             "wheel W_6 (hub + C_6)": [[(i+1) % 6, (i-1) % 6, 6] for i in range(6)] + [[0, 1, 2, 3, 4, 5]],
             "wheel W_7 (hub + C_7)": [[(i+1) % 7, (i-1) % 7, 7] for i in range(7)] + [[0, 1, 2, 3, 4, 5, 6]]}
    for name, G in named.items():
        D = dist_matrix(G)
        if negative_type(D): print("     %-24s negative type; inertia %s; root types %s" % (name, inertia(D), [x[2] for x in root_types(G)]))
        else: print("     %-24s NOT of negative type; inertia %s" % (name, inertia(D)))
    return stats, types, first


# ====================================================================================================
# 1984_03  Anti-Hadamard matrices
# ====================================================================================================
def inv_exact(A):
    """(det, inverse) with exact rationals; inverse None if singular"""
    n = len(A); M = [[Fraction(x) for x in A[i]] + [Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    d = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None: return Fraction(0), None
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]; piv = M[c][c]
        M[c] = [x/piv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]; M[r] = [a-f*b for a, b in zip(M[r], M[c])]
    return d, [row[n:] for row in M]
def mu_exact(A):
    d, B = inv_exact(A)
    return None if B is None else sum(x*x for r in B for x in r)
def chi_exact(A):
    d, B = inv_exact(A)
    return max(abs(x) for r in B for x in r)
def mu_float(A):
    """sum of squares of the entries of the inverse, floating point; None if (numerically) singular"""
    n = len(A); M = [list(map(float, A[i])) + [1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(M[r][c]))
        if abs(M[p][c]) < 1e-9: return None
        if p != c: M[c], M[p] = M[p], M[c]
        piv = M[c][c]; Mc = [x/piv for x in M[c]]; M[c] = Mc
        for r in range(n):
            if r != c:
                f = M[r][c]
                if f: M[r] = [a-f*b for a, b in zip(M[r], Mc)]
    return sum(x*x for r in M for x in r[n:])
def matmul(A, B): return [[sum(a*b for a, b in zip(r, c)) for c in zip(*B)] for r in A]
def toeplitz(s):
    """T(a_-(n-1),...,a_0,...,a_(n-1)) with (i,j) entry a_(j-i)"""
    n = (len(s)+1)//2; a = [int(c) for c in s]
    return [[a[j-i+n-1] for j in range(n)] for i in range(n)]
def hankel(s): return toeplitz(s)[::-1]              # reflect in a horizontal mirror
def circulant(s):
    a = [int(c) for c in s]; n = len(a)
    return [[a[(j-i) % n] for j in range(n)] for i in range(n)]
def phi(A):
    """(18): the (+1,-1) matrix of order n+1 with first row and column +1 and J - 2A below"""
    n = len(A)
    return [[1]*(n+1)] + [[1]+[1-2*A[i][j] for j in range(n)] for i in range(n)]

TABLE2 = {1: "1", 2: "110", 3: "11101", 4: "1001101", 5: "110011010", 6: "01100110100", 7: "1100011101100", 8: "101111001101110",
          9: "10010011110001001", 10: "0101110011110100010", 11: "100110010111100110011", 12: "11000100101111100010010",
          13: "1100011101001001110101001"}
MU_T = {1: 1, 2: 3, 3: 7, 4: 16, 5: 46, 6: 138, 7: 601, 8: 2619, 9: 16162, 10: 93531, 11: 654700, 12: 4442304, 13: 32609366}
M62 = ["110000", "101100", "011010", "010011", "011101", "100111"]
M72 = ["1111000", "1101011", "1000101", "1100100", "0011110", "0100110", "0110001"]
M82 = ["01111000", "10110110", "11100101", "11011001", "10011111", "01101011", "01001100", "00111101"]
M83 = ["00011001", "01110010", "00101110", "11001010", "01000111", "10110101", "10010111", "11101101"]
def rows(S): return [[int(c) for c in r] for r in S]
TABLE4 = {"5.2": ("11000", 2), "7.3": ("1100000", 2), "8.4": ("11100000", 3), "9.2": ("110000000", 2), "10.2": ("1110000000", 3),
          "11.2": ("10111010000", 5), "12.2": ("111110000000", 5), "13.2": ("1011110100000", 6), "14.1": ("11001001100000", 5),
          "15.1": ("110010010101000", 198), "16.1": ("1011101000000000", 15), "17.1": ("11010110000000000", 5),
          "18.1": ("101000010010010000", 80), "18.2": ("111000000010000000", 8), "19.1": ("1101110110000000000", 7),
          "19.2": ("0010001001111111111", 12), "23.1": ("00100110000110000110010", 8), "29.1": ("10011100001010110101000011100", 13)}
# Table 3: n -> (mu_c, lambda_c, chi_c)
TABLE3 = {1: (1, 1, 1), 2: (2, 1, 1), 3: (3, 1, 1), 4: (4, 1, 1), 5: (6.25, 0.6180, 1), 6: (6, 1, 1), 7: (12.25, 0.4450, 1), 8: (15.111, 0.4142, 1),
          9: (20.25, 0.3473, 1), 10: (21.111, 0.3820, 1), 11: (260.04, 0.08816, 2.2), 12: (35.04, 0.2679, 1), 13: (412.03, 0.07010, 2.167),
          14: (173.04, 0.1099, 1.8), 15: (267.97, 0.08693, 1.641), 16: (302.15, 0.08239, 1.867), 17: (4660.04, 0.02073, 5.6),
          18: (160.31, 0.1206, 1.4), 19: (7878.02, 0.01594, 6.583)}

def circ_stats(a):
    """(mu, min |eigenvalue|, max |entry of inverse|, |det|) of the circulant with first row a (floats); None if singular"""
    n = len(a); w = [cmath.exp(2j*math.pi*k/n) for k in range(n)]
    lam = [sum(w[(j*k) % n] for j in range(n) if a[j]) for k in range(n)]
    ab = [abs(z) for z in lam]
    if min(ab) < 1e-9: return None
    inv = [1/z for z in lam]
    b = [abs(sum(inv[k]*w[(-j*k) % n] for k in range(n)))/n for j in range(n)]
    det = 1.0
    for x in ab: det *= x
    return (sum(1/(x*x) for x in ab), min(ab), max(b), det)

def well_signed(X):
    n = len(X)
    for i in range(n):
        for k in range(i+1, n):
            pr = [X[i][j]*X[k][j] for j in range(n)]
            if any(x > 0 for x in pr) and any(x < 0 for x in pr): return False
    return True
def P_of(X):
    """P(X) for a symmetric well-signed X: signs a*t_i*t_j agreeing with the nonzero entries, -1 replaced by 0; None if impossible"""
    n = len(X)
    for a in (1, -1):
        t = [0]*n; ok = True
        for s in range(n):
            if t[s]: continue
            t[s] = 1; q = [s]
            for i in q:
                for j in range(n):
                    if X[i][j] != 0:
                        want = (1 if X[i][j] > 0 else -1)*a*t[i]
                        if j == i:
                            if want != t[i]: ok = False
                        elif t[j] == 0: t[j] = want; q.append(j)
                        elif t[j] != want: ok = False
        if ok: return [[1 if a*t[i]*t[j] > 0 else 0 for j in range(n)] for i in range(n)]
    return None
def seed_stats(A0):
    """for a symmetric (0,1) matrix with a well-signed inverse: (det, chi, lambda1, lambda2) of A0^-1 P(A0^-1); None if not applicable"""
    d, B = inv_exact(A0)
    if B is None or not well_signed(B): return None
    P = P_of(B)
    if P is None: return None
    M = matmul(B, P); tr = sum(M[i][i] for i in range(len(M))); M2 = matmul(M, M); tr2 = sum(M2[i][i] for i in range(len(M)))
    # two nonzero eigenvalues: x + y = tr, x^2 + y^2 = tr2
    prod = (tr*tr-tr2)/2; disc = float(tr*tr-4*prod)
    l1 = (float(tr)+math.sqrt(disc))/2; l2 = (float(tr)-math.sqrt(disc))/2
    return d, max(abs(x) for r in B for x in r), l1, l2

def fib(n):
    a, b = 1, 1              # F_0 = F_1 = 1
    for _ in range(n): a, b = b, a+b
    return a

def check_84_03(slow=False):
    print("== 1984_03 anti-Hadamard matrices (Graham-Sloane) ==")
    t0 = time.time()
    # --- Table 2 / Table 1: the Toeplitz record holders
    dets = []
    for n, s in TABLE2.items():
        A = toeplitz(s); d, B = inv_exact(A); m = sum(x*x for r in B for x in r)
        assert m == MU_T[n], (n, m)
        dets.append(int(d))
    assert all(abs(d) == 1 for d in dets)
    print("  Table 2: the 13 Toeplitz matrices have mu = 1, 3, 7, 16, 46, 138, 601, 2619, 16162, 93531, 654700, 4442304, 32609366 and determinant +-1: ok")
    # Figure 1 as printed
    assert toeplitz(TABLE2[4]) == rows(["1101", "0110", "0011", "1001"]) and toeplitz(TABLE2[5]) == rows(["11010", "01101", "00110", "10011", "11001"])
    # Figure 2
    fig2 = {"6.2": (rows(M62), 146), "7.2": (rows(M72), 624), "8.2": (rows(M82), 2646), "8.3": (rows(M83), 2955)}
    for name, (A, want) in fig2.items():
        d, B = inv_exact(A); m = sum(x*x for r in B for x in r)
        sym = all(A[i][j] == A[j][i] for i in range(len(A)) for j in range(len(A)))
        print("  (%s): mu = %s (Table 1: %d), det = %s, symmetric: %s" % (name, m, want, d, sym))
        assert m == want and abs(d) == 1
    assert all(rows(M72)[i][j] == rows(M72)[j][i] for i in range(7) for j in range(7))
    # --- the map phi: (19), (20) and the last column of Table 1
    best01 = {1: toeplitz(TABLE2[1]), 2: toeplitz(TABLE2[2]), 3: toeplitz(TABLE2[3]), 4: toeplitz(TABLE2[4]), 5: toeplitz(TABLE2[5]), 6: rows(M62), 7: rows(M72), 8: rows(M83)}
    for n in range(9, 13): best01[n] = toeplitz(TABLE2[n])
    col = {}
    for n, A in best01.items():
        Ph = phi(A); d, B = inv_exact(Ph); dA, BA = inv_exact(A)
        assert abs(d) == 2**n*abs(dA)                         # (19) with n-1 -> n
        one = [Fraction(1)]*n
        BA1 = [sum(r) for r in BA]; oneBA = [sum(BA[i][j] for i in range(n)) for j in range(n)]; tot = sum(BA1)
        want = [[1-tot/2]+[x/2 for x in oneBA]] + [[BA1[i]/2]+[-BA[i][j]/2 for j in range(n)] for i in range(n)]
        assert B == want                                        # (20)
        col[n+1] = sum(x*x for r in B for x in r)
    print("  last column of Table 1, mu(phi(A)) for the best (0,1) matrices of order n-1:", {n: str(v) for n, v in col.items()})
    assert [col[n] for n in range(2, 14)] == [1, Fraction(3, 2), Fraction(5, 2), 5, Fraction(25, 2), 38, 158, Fraction(1551, 2), Fraction(8583, 2), Fraction(47547, 2), 169250, 1251981]
    best_mu = dict(MU_T); best_mu.update({6: 146, 7: 624, 8: 2955})
    print("     ratio mu_pm(n) / (mu(n-1)/4):", {n: round(float(col[n]*4/best_mu[n-1]), 3) for n in range(3, 14)})
    # --- exhaustive: all invertible (0,1) matrices of order n (rows = an n-subset of the nonzero vectors, up to order)
    def canon_form(A):
        n = len(A); best = None
        for B in (A, [list(r) for r in zip(*A)]):
            for perm in itertools.permutations(range(n)):
                c = tuple(sorted(tuple(r[p] for p in perm) for r in B))
                if best is None or c < best: best = c
        return best
    exh = {}; hyper = {}; minmu = {}; wsigned = {}
    for n in range(1, (6 if slow else 5)):
        best = None; arg = []; least = None; argmin = None; far = None; argfar = None
        vecs = [[(v >> (n-1-j)) & 1 for j in range(n)] for v in range(1, 1 << n)]
        for combo in itertools.combinations(range(len(vecs)), n):
            A = [vecs[i] for i in combo]
            m = mu_float(A)
            if m is None: continue
            if best is None or m > best+1e-6: best = m; arg = [A]
            elif abs(m-best) < 1e-6: arg.append(A)
            if least is None or m < least-1e-9: least = m; argmin = A
        # the hyperplane problem: c A = (1,...,1); distance of the hyperplane through the rows of A from the origin is 1/|c|
        for A in ([argmin] + arg):
            pass
        if n <= 4 or slow:
            for combo in itertools.combinations(range(len(vecs)), n):
                A = [vecs[i] for i in combo]
                M = [list(map(float, r)) + [1.0] for r in zip(*A)]            # solve A^t c = 1
                ok = True
                for c in range(n):
                    pv = max(range(c, n), key=lambda r: abs(M[r][c]))
                    if abs(M[pv][c]) < 1e-9: ok = False; break
                    M[c], M[pv] = M[pv], M[c]
                    piv = M[c][c]; M[c] = [x/piv for x in M[c]]
                    for r in range(n):
                        if r != c and M[r][c]: M[r] = [a-M[r][c]*b for a, b in zip(M[r], M[c])]
                if not ok: continue
                c2 = sum(M[r][n]**2 for r in range(n))
                if far is None or c2 > far+1e-9: far = c2; argfar = A
            dB = inv_exact(argfar)[1]; cvec = [sum(dB[i][j] for i in range(n)) for j in range(n)]
            hyper[n] = (sum(x*x for x in cvec), [str(x) for x in cvec], mu_exact(argfar))
        minmu[n] = (mu_exact(argmin), Fraction(4*n*n, (n+1)**2))
        wsigned[n] = {well_signed(inv_exact(A)[1]) for A in arg}
        ex = mu_exact(arg[0]); assert all(mu_exact(A) == ex for A in arg)
        forms = {canon_form(A) for A in arg}
        exh[n] = (ex, len(forms), {abs(int(inv_exact(A)[0])) for A in arg})
        assert ex == MU_T[n] and canon_form(toeplitz(TABLE2[n])) in forms
        # conjecture (21) at this order: maximisers of mu(phi(A)) versus maximisers of mu(A)
        bestp = None; argp = []
        for combo in itertools.combinations(range(len(vecs)), n):
            A = [vecs[i] for i in combo]
            m = mu_float(phi(A))
            if m is None: continue
            if bestp is None or m > bestp+1e-6: bestp = m; argp = [A]
            elif abs(m-bestp) < 1e-6: argp.append(A)
        formsp = {canon_form(A) for A in argp}
        # weak form of (21): every maximiser of mu(phi(.)) has, among the (0,1) cores of its +-1 matrix, an anti-Hadamard matrix
        def cores(M):
            m = len(M); out = []
            for r in range(m):
                for c in range(m):
                    N = [[M[i][j]*M[r][j] for j in range(m)] for i in range(m)]                 # row r becomes all +1
                    N = [[N[i][j]*N[i][c] for j in range(m)] for i in range(m)]                 # column c becomes all +1 (row r stays +1 up to a global sign)
                    if N[r][c] < 0: N = [[-x for x in row] for row in N]
                    sgn = N[r][0] if c != 0 else N[r][1 % m]
                    out.append([[(1-N[i][j])//2 for j in range(m) if j != c] for i in range(m) if i != r])
            return out
        weak = True
        reps = {}
        for A in argp: reps.setdefault(canon_form(A), A)
        for A in reps.values():
            best_core = max(mu_exact(C) for C in cores(phi(A)) if inv_exact(C)[1] is not None)
            if best_core != ex: weak = False
        exh[n] += (mu_exact(phi(argp[0])), formsp == forms, len(formsp), formsp <= forms, forms <= formsp, weak)
    print("  exhaustive over all (0,1) matrices: n -> (mu(n), classes of maximisers up to row/column permutation and transpose, |det| of maximisers,")
    print("        mu_pm(n+1), same maximisers for phi?, classes for phi, phi-maximisers subset, superset, every phi-maximiser equivalent to phi(anti-Hadamard)):")
    for n, v in exh.items(): print("     n=%d: %s" % (n, tuple(str(x) for x in v)))
    assert all(v[7] and v[8] for v in exh.values()) and not exh[2][4]
    # the smallest counterexample to the 'if' half of (21): phi(I_2) is a (+1,-1) anti-Hadamard matrix of order 3, I_2 is not anti-Hadamard
    I2 = [[1, 0], [0, 1]]
    assert mu_exact(phi(I2)) == Fraction(3, 2) == exh[2][3] and mu_exact(I2) == 2 < exh[2][0]
    print("     counterexample to 'phi(A) anti-Hadamard => A anti-Hadamard': A = I_2, mu(I_2) = 2 < mu(2) = 3, mu(phi(I_2)) = 3/2 = mu_pm(3)")
    print("  least mu over invertible (0,1) matrices against 4n^2/(n+1)^2 (conjecture (1)):", {n: (str(a), str(b)) for n, (a, b) in minmu.items()})
    assert all(a >= b for a, b in minmu.values()) and minmu[3][0] == minmu[3][1] == Fraction(9, 4)
    print("  inverses of the anti-Hadamard matrices well signed:", wsigned, "; of (6.2), (7.2), (8.2), (8.3):", [well_signed(inv_exact(A)[1]) for A, w in fig2.values()])
    print("  hyperplane problem: n -> (1/delta(n)^2 = max |c|^2, c, mu of that matrix):", hyper)
    print("     for comparison 1/distance^2 for the Table 2 matrices:", {n: str(sum(x*x for x in [sum(col) for col in zip(*inv_exact(toeplitz(TABLE2[n]))[1])])) for n in range(1, 9)},
          "and for t_n:", {n: str(sum(x*x for x in [sum(col) for col in zip(*inv_exact([[1 if (j == i or (j > i and (j-i) % 2 == 1)) else 0 for j in range(n)] for i in range(n)])[1])])) for n in range(1, 9)})
    # reader: by the (+1,-1) symmetry, 1/delta(n)^2 = 4 max over (+1,-1) matrices M of order n+1, columns r of M^-1 and coordinates j of (|col_r|^2 - entry_j^2)
    def pm_hyper(M):
        d, B = inv_exact(M); m = len(M); best = 0
        for r in range(m):
            col = [B[i][r]**2 for i in range(m)]; tot = sum(col)
            best = max(best, 4*(tot-min(col)))
        return best
    for n in range(1, 5):
        vecs = [[(v >> (n-1-j)) & 1 for j in range(n)] for v in range(1, 1 << n)]; bestv = 0
        for combo in itertools.combinations(range(len(vecs)), n):
            A = [vecs[i] for i in combo]
            if mu_float(A) is None: continue
            bestv = max(bestv, pm_hyper(phi(A)))
        assert bestv == hyper[n][0], (n, bestv, hyper[n])
    pmh = {n: pm_hyper(phi(best01[n])) for n in range(1, 13)}
    tnh = {}
    for n in range(1, 13):
        tn = [[1 if (j == i or (j > i and (j-i) % 2 == 1)) else 0 for j in range(n)] for i in range(n)]
        tnh[n] = sum(x*x for x in [sum(c) for c in zip(*inv_exact(tn)[1])])
    print("     reader: hyperplanes from the (+1,-1) forms of the record matrices: n -> lower bound for 1/delta(n)^2:", {n: str(v) for n, v in pmh.items()})
    print("             against t_n:", {n: str(v) for n, v in tnh.items()})
    assert all(pmh[n] >= 4*n*col[n+1]/(n+1)**2 for n in range(1, 13)) and pmh[12] > 50*tnh[12] and pmh[4] == 7 == hyper[4][0]
    # --- exhaustive Toeplitz
    for n in range(1, (9 if slow else 8)):
        best = None; arg = []
        for bits in itertools.product("01", repeat=2*n-1):
            A = toeplitz("".join(bits)); m = mu_float(A)
            if m is None: continue
            if best is None or m > best*(1+1e-9): best = m; arg = [A]
            elif abs(m-best) <= best*1e-9: arg.append(A)
        assert mu_exact(arg[0]) == MU_T[n] and all(abs(inv_exact(A)[0]) == 1 for A in arg)
    print("  exhaustive Toeplitz, n <= %d: mu_T(n) as in Table 1; every maximiser has determinant +-1  (%.1fs)" % (8 if slow else 7, time.time()-t0))
    # --- triangular matrices: Theorem 4, Lemma 9, (35)-(37)
    def tri_inverse(U):
        n = len(U); B = [[0]*n for _ in range(n)]
        for j in range(n):
            B[j][j] = 1
            for i in range(j-1, -1, -1): B[i][j] = -sum(U[i][k]*B[k][j] for k in range(i+1, j+1))
        return B
    for n in range(1, (8 if slow else 7)):
        pos = [(i, j) for i in range(n) for j in range(i+1, n)]; bm = bc = 0
        for mask in range(1 << len(pos)):
            U = [[int(i == j) for j in range(n)] for i in range(n)]
            for b, (i, j) in enumerate(pos):
                if mask >> b & 1: U[i][j] = 1
            B = tri_inverse(U)
            m = sum(x*x for r in B for x in r); c = max(abs(x) for r in B for x in r)
            if m > bm: bm = m
            if c > bc: bc = c
        want = fib(n-1)**2+n+((-1)**n-1)//2
        assert bm == want and bc == (fib(n-2) if n >= 2 else 1), (n, bm, bc)
    print("  triangular (0,1) matrices, exhaustive n <= %d: mu_t(n) = F_(n-1)^2 + n + ((-1)^n - 1)/2 and chi_t(n) = F_(n-2)  (%.1fs)" % (7 if slow else 6, time.time()-t0))
    for n in range(2, 31):
        tn = [[1 if (j == i or (j > i and (j-i) % 2 == 1)) else 0 for j in range(n)] for i in range(n)]      # (35): a_0 = a_1 = a_3 = a_5 = ... = 1
        B = tri_inverse(tn)
        assert all(B[i][j] == (0 if j < i else 1 if j == i else (-1)**(j-i)*fib(j-i-1)) for i in range(n) for j in range(n))      # (36)
        assert sum(x*x for r in B for x in r) == fib(n-1)**2+n+((-1)**n-1)//2                                    # (37)
    g = (3+math.sqrt(5))/2
    print("  t_n: inverse (36) and mu(t_n) = F_(n-1)^2 + n + ((-1)^n-1)/2 for n <= 30; mu(t_30)/((1/5)((3+sqrt5)/2)^30) = %.6f" % ((fib(29)**2+30)/(g**30/5)))
    # Lemma 9: greatest determinant of a (0,1) matrix with zeros above the first superdiagonal
    def hess_max(n):
        free = [(i, j) for i in range(n) for j in range(n) if j-i <= 1]; best = 0
        for mask in range(1 << len(free)):
            A = [[0]*n for _ in range(n)]
            for b, (i, j) in enumerate(free):
                if mask >> b & 1: A[i][j] = 1
            # determinant of a lower Hessenberg matrix by the standard recurrence on leading minors
            d = [1]
            for k in range(1, n+1):
                s = A[k-1][k-1]*d[k-1]; prod = 1
                for i in range(k-1, 0, -1):
                    prod *= A[i-1][i]
                    if not prod: break
                    s += (-1)**(k-i)*A[k-1][i-1]*prod*d[i-1]
                d.append(s)
            if abs(d[n]) > best: best = abs(d[n])
        return best
    hs = [hess_max(n) for n in range(1, (6 if slow else 5))]
    assert hs == [1]+[fib(n-1) for n in range(2, len(hs)+1)]
    print("  Lemma 9: h(n) for n = 1..%d: %s (= 1, F_1, F_2, ...)  (%.1fs)" % (len(hs), hs, time.time()-t0))
    # --- Section IV: the iterative construction
    A0 = hankel(TABLE2[4])
    assert A0 == rows(["1001", "0011", "0110", "1101"])
    d, B0 = inv_exact(A0)
    assert B0 == [[2, -1, 1, -1], [-1, 0, 0, 1], [1, 0, 1, -1], [-1, 1, -1, 1]] and well_signed(B0)                       # (29)
    P0 = P_of(B0); assert P0 == rows(["1010", "0101", "1010", "0101"])                                                  # (30)
    assert matmul(B0, P0) == [[3, -2, 3, -2], [-1, 1, -1, 1], [2, -1, 2, -1], [-2, 2, -2, 2]]
    st = seed_stats(A0)
    print("  seed (4.1): eigenvalues of A0^-1 P(A0^-1): %.4f, %.4f ; rho1 = %.4f, rho2 = %.4f" % (st[2], st[3], st[2]**0.25, (4*16*st[1])**0.25))
    assert abs(st[2]-7.162) < 1e-3 and abs(st[3]-0.838) < 1e-3
    # Lemma 6 and (25), (26)
    A = A0; B = [[int(x) for x in r] for r in B0]; chis = [max(abs(x) for r in B for x in r)]
    for k in range(1, 5):
        n = len(A); P = P_of(B)
        Y = matmul(matmul(B, P), B)
        assert well_signed(Y) and P_of(Y) == P and all(Y[i][j] == Y[j][i] for i in range(n) for j in range(n))                # Lemma 6
        pi = [sum(x for x in r if x > 0) for r in B]; nu = [sum(x for x in r if x < 0) for r in B]
        assert all(Y[i][j] == (pi[i]*pi[j]+nu[i]*nu[j] if P[i][j] else pi[i]*nu[j]+nu[i]*pi[j]) for i in range(n) for j in range(n))   # (24)
        A = [[0]*n+A[i] for i in range(n)] + [A[i]+P[i] for i in range(n)]                                                   # (25)
        B = [[-Y[i][j] for j in range(n)]+B[i] for i in range(n)] + [B[i]+[0]*n for i in range(n)]                          # (26)
        I = matmul(A, B)
        assert all(I[i][j] == int(i == j) for i in range(2*n) for j in range(2*n)) and well_signed(B)
        chis.append(max(abs(x) for r in B for x in r))
    print("     chi(A_k) for k = 0..4 (orders 4..64):", chis, " chi^(1/n):", [round(c**(1/(4*2**k)), 4) for k, c in enumerate(chis)])
    S17 = "111111010011000111111010010000000"
    st = seed_stats(hankel(S17))
    print("  seed (31), order 17: det %s, chi(A0) = %s, lambda1 = %.4e, lambda2 = %.3f ; rho1 = %.4f, rho1^2 = %.4f, rho2 = %.4f" % (st[0], st[1], st[2], st[3], st[2]**(1/17), st[2]**(2/17), (4*289*st[1])**(1/17)))
    assert abs(st[0]) == 1 and abs(st[2]**(1/17)-2.274) < 1e-3 and abs((4*289*float(st[1]))**(1/17)-2.890) < 2e-3
    # the paper prints lambda1 = 1.165...e6, lambda2 = -2.90...; computed: 1.16397e6 and +0.845 (trace = sum of positive entries = 1163966)
    d17, B17 = inv_exact(hankel(S17))
    assert sum(x for r in B17 for x in r if x > 0) == 1163966 and sum(x for r in B17 for x in r if x < 0) == -1164709 and all(x != 0 for r in B17 for x in r)
    assert abs(st[2]-1163965.155) < 1e-2 and abs(st[3]-0.84494) < 1e-4
    print("  the Table 2 matrices as seeds (Hankel form): n -> rho1 = lambda1^(1/n):")
    line = []
    for n in range(2, 14):
        st = seed_stats(hankel(TABLE2[n]))
        line.append("%d: %s" % (n, "inverse not well signed" if st is None else "%.4f" % (st[2]**(1/n))))
    print("     " + "; ".join(line))
    # --- Section V: the Toeplitz family T_n
    p = [1, 1, 2]; q = [0, 1, 1]
    for n in range(3, 60): p.append(p[n-1]+q[n-1]); q.append(q[n-1]+p[n-2])
    assert p[:11] == [1, 1, 2, 3, 5, 9, 16, 28, 49, 86, 151] and q[:11] == [0, 1, 1, 2, 4, 7, 12, 21, 37, 65, 114]
    assert all(p[n] == 2*p[n-1]-p[n-2]+p[n-3] and q[n] == 2*q[n-1]-q[n-2]+q[n-3] for n in range(4, 60))
    def Tn(n):
        a = {0: 1, 1: 1, 2: 0, 3: 1}
        def e(k):
            if k >= 0: return a.get(k, 0)
            return 1 if (-k) % 4 in (3, 0) else 0
        return [[e(j-i) for j in range(n)] for i in range(n)]
    assert Tn(8) == rows(["11010000", "01101000", "00110100", "10011010", "11001101", "01100110", "00110011", "10011001"])
    fig3_bad = fig3_fixed = 0
    for n in range(8, (41 if slow else 31)):
        d, B = inv_exact(Tn(n))
        assert abs(d) == 1 and max(abs(x) for r in B for x in r) == p[n-2] and B[0][n-1] == p[n-2]
        assert all(B[i][j] == B[n-1-j][n-1-i] for i in range(n) for j in range(n))                 # persymmetric
        # Figure 3, rows 1-4
        assert [B[0][j] for j in range(n-3)] == [-p[j+1] for j in range(n-3)] and B[0][n-3] == q[n-2]
        assert [B[1][j] for j in range(n-3)] == [1]+[q[j] for j in range(1, n-3)] and B[1][n-3] == -p[n-4] and B[1][n-2] == p[n-5]
        assert [B[2][j] for j in range(n-3)] == [-1]+[-q[j+1] for j in range(1, n-3)] and [B[2][j] for j in range(n-3, n)] == [p[n-3], -p[n-4], q[n-2]]
        assert [B[3][j] for j in range(n-3)] == [1]+[p[j] for j in range(1, n-3)] and [B[3][j] for j in range(n-3, n)] == [-q[n-3], q[n-4], -p[n-3]]
        fig3_bad += (B[0][n-2] == -q[n-1]) + (B[1][n-1] == -q[n-1]); fig3_fixed += (B[0][n-2] == -q[n-3]) + (B[1][n-1] == -q[n-3])
    print("  T_n (33): det +-1, chi(T_n) = p_(n-2) in the top right corner, persymmetric, rows 1-4 of Figure 3: ok for 8 <= n <= %d," % (40 if slow else 30))
    print("     except the entries printed -q_(n-1) at (1,n-1) and (2,n): equal to -q_(n-1) in %d cases, to -q_(n-3) in %d cases" % (fig3_bad, fig3_fixed))
    assert fig3_bad == 0
    d, B = inv_exact(Tn(8))
    assert B[0] == [-1, -2, -3, -5, -9, 12, -7, 16] and B[1] == [1, 1, 1, 2, 4, -5, 3, -7]                      # (34)
    f = lambda x: x**3-2*x*x+x-1
    lo, hi = 1.5, 2.0
    for _ in range(60):
        mid = (lo+hi)/2
        if f(mid) > 0: hi = mid
        else: lo = mid
    print("     rho_3 = %.5f, rho_3^2 = %.4f ; mu(T_30)^(1/30) = %.4f" % (lo, lo*lo, float(mu_exact(Tn(30)))**(1/30)))
    assert abs(lo-1.75488) < 1e-5 and abs(lo*lo-3.0796) < 1e-4
    # --- circulants
    for name, (s, dt) in TABLE4.items():
        st = circ_stats([int(c) for c in s]); n = len(s)
        assert st is not None and abs(st[3]-dt) < 1e-6, (name, st)
    print("  Table 4: the 18 circulants have the listed |det|")
    cmp = {}
    for name, (s, dt) in TABLE4.items():
        st = circ_stats([int(c) for c in s]); n = len(s); cmp.setdefault(n, []).append((name, round(st[0], 2), round(st[1], 5), round(st[2], 3)))
    for n in (23, 29): print("     n=%d: %s (Table 3: mu %s, lambda %s, chi %s)" % (n, cmp[n], "4.51e5" if n == 23 else "5.77e6", "0.002106" if n == 23 else "0.0005888", "41.125" if n == 23 else "117.309"))
    nmax = 19 if slow else 14
    disagree = []
    for n in range(1, nmax+1):
        bm = 0; bl = 9; bc = 0
        for v in range(1, 1 << n):
            # necklace representative only
            x = v; ok = True
            for _ in range(n-1):
                x = ((x << 1) | (x >> (n-1))) & ((1 << n)-1)
                if x < v: ok = False; break
            if not ok: continue
            st = circ_stats([(v >> (n-1-j)) & 1 for j in range(n)])
            if st is None: continue
            bm = max(bm, st[0]); bl = min(bl, st[1]); bc = max(bc, st[2])
        want = TABLE3[n]
        okm = abs(bm-want[0]) <= 0.006*max(1, want[0]/100); okl = abs(bl-want[1]) <= 6e-5; okc = abs(bc-want[2]) <= 6e-4*max(1, want[2])
        if not (okm and okl and okc): disagree.append((n, round(bm, 3), round(bl, 5), round(bc, 4), want))
    print("  exhaustive circulants n <= %d against Table 3; disagreements (n, mu, lambda, chi, table): %s  (%.1fs)" % (nmax, disagree, time.time()-t0))
    # the 'amusing exercise': sum_{k=1}^{[n/4]} (-1)^{w(k-1)} cos(2 pi k / n), n = 2p
    def primes(N):
        s = bytearray([1])*(N+1); s[0:2] = b"\x00\x00"
        for i in range(2, int(N**0.5)+1):
            if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
        return [i for i in range(N+1) if s[i]]
    out = []
    for pp in [7, 17, 31, 67, 127, 257, 521, 1031, 2053, 4099, 8191, 16411, 32771, 65537, 131071]:
        n = 2*pp; S = sum((-1)**bin(k-1).count("1")*math.cos(2*math.pi*k/n) for k in range(1, n//4+1))
        out.append((pp, "%.2e" % abs(S), "%.2e" % (n**(-0.25*math.log2(n)))))
    print("  sum_{k<=[n/4]} (-1)^{w(k-1)} cos(2 pi k/n), n = 2p: (p, |sum|, n^(-(1/4) log2 n)):", out)
    assert abs(sum((-1)**bin(k-1).count("1")*math.cos(2*math.pi*k/2062) for k in range(1, 2062//4+1))) > 1e-3 > 1e6*2062**(-0.25*math.log2(2062))
    # with the upper limit a power of two the sum is Re( z prod_{j<m} (1 - z^(2^j)) ) and the bound holds
    worst = 0
    for pp in primes(3000)[3:]:
        n = 2*pp; m = (n//4).bit_length()-1
        S = sum((-1)**bin(k-1).count("1")*math.cos(2*math.pi*k/n) for k in range(1, 2**m+1))
        prod = 1.0; z = cmath.exp(2j*math.pi/n); val = z
        for j in range(m): prod *= 2*math.sin(math.pi*2**j/n); val *= (1-z**(2**j))
        assert abs(S-val.real) < 1e-11 and abs(val.real) <= prod and abs(val.real) > 0.3*prod
        ratio = prod/n**(-0.25*math.log2(n)); worst = max(worst, ratio)
    print("     with upper limit 2^m <= n/4 instead of [n/4]: |sum| <= prod_{j<m} 2 sin(2^j pi/n) <= %.3g * n^(-(1/4) log2 n) for all primes 7 <= p < 3000 (ratio %.2g at p = %d)" % (worst, ratio, pp))
    assert worst < 6 and ratio < 1e-3
    return exh, disagree


CHECKS = [check_83_01, check_83_02, check_83_03, check_83_04, check_83_05, check_83_06, check_83_07,
          check_83_09, check_84_02, check_84_03]

if __name__ == '__main__':
    SLOW = 'slow' in sys.argv[1:]
    ONLY = [a for a in sys.argv[1:] if a != 'slow']
    t_all = time.time()
    for fn in CHECKS:
        if ONLY and not any(a in fn.__name__ for a in ONLY):
            continue
        t0 = time.time()
        fn(slow=SLOW)
        print('   [%s: %.1fs]\n' % (fn.__name__, time.time() - t0), flush=True)
    print('all requested checks passed (%.0fs)' % (time.time() - t_all))
