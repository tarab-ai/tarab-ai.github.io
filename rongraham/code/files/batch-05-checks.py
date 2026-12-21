"""
Reader computations for batch 05
(1971_04 + 1970_07, 1971_05, 1971_06, 1971_07, 1971_08, 1972_01, 1972_02, 1972_04, 1972_05).
Pure standard library.  Run:  python3 batch-05-checks.py            (whole file, about 30 seconds)
                              python3 batch-05-checks.py 1971_05 1972_01  (selected sections)
Every claim tagged [reader-computation] in the batch-05 notes is reproduced by a section below.

Sections
  1971_04  calibration function F(m,n) = 2 "up-arrow^m" n; M-map (Propositions 4, 5) by brute force on a small
         alphabet; planar quadruples of the n-cube are exactly the 2-parameter sets (Z_2 acting);
         N* >= 6 (and colourings of the 6- and 7-cube) by local search; the non-example on p.283;
         Hales-Jewett recursion N(r,2) = r; Corollary 10 (dual Ramsey) smallest case
  1971_06  Folkman's doubling step N = 2 W(M, r) on the smallest case; the 2-adic colouring; Schur-type numbers
  1971_05  (with 1972_02) distance matrices: exact inertia; trees, cycles, K_n, K_{n1,n2}; printed addressings;
         Fig. 7 graph; exact N(G) for all small graphs; negative type versus n_+ = 1; K_{1,1,3}
  1971_07  recurrence (1) for f_n(i,j): Table I, the thresholds, the Hwang-Lin closed form, R/S/X proportions;
         thresholds through n = 225 (155, 219), where they part from the sqrt2-sequence of 1970_02
         (with N2 = 320 the same code gives the next threshold, 310, in about 40 s)
  1971_08  Table 1 (thresholds of completeness), a(n+1)+b, theta_S(n) for tails of the squares, questions 10, 11, 12 (small cases)
  1972_01  Frobenius numbers: Theorem 1, g(2,t), g(3,t), the lower-bound family, Theorem 2 for small n,
         the extremal sets (i)-(iii) as printed and as corrected
  1972_04  Coffman-Graham Algorithm A against brute force; Fig. 4 (three processors), Fig. 5 (lengths 1, 2)
  1972_05  anomaly example; bounds (3), (6) extremal families; Spencer's example; bin packing figures 19, 21-25;
         the "max >= 1/5" theorem (must be "min"); sum 1/(2^n - 1); critical-path examples Fig. 26, 27;
         Coffman-Graham lists on the Fig. 27 graph; the interchange bound (8) under three readings of "interchange"
"""
import itertools, math, random, sys
from fractions import Fraction as Fr

SECTIONS = sys.argv[1:]
def want(name):
    return not SECTIONS or name in SECTIONS

def ok(cond, msg):
    print(("   ok   " if cond else "   FAIL ") + msg)
    if not cond:
        raise SystemExit("check failed: " + msg)

# ====================================================================================================
# 1971_04  Ramsey's theorem for n-parameter sets
# ====================================================================================================
def parameter_sets(A, B, H, n, k):
    """All k-parameter sets in A^n (as frozensets of points).
    A: list of letters; B: allowed constants; H: list of permutations of A given as dicts."""
    out = set()
    for blocks in itertools.product(range(k + 1), repeat=n):          # block index of each coordinate
        if any(b not in blocks for b in range(1, k + 1)):
            continue
        choices = []
        for j in range(n):
            choices.append([('c', b) for b in B] if blocks[j] == 0 else [('p', h) for h in range(len(H))])
        for f in itertools.product(*choices):
            pts = set()
            for params in itertools.product(A, repeat=k):
                x = []
                for j in range(n):
                    kind, v = f[j]
                    x.append(v if kind == 'c' else H[v][params[blocks[j] - 1]])
                pts.add(tuple(x))
            out.add(frozenset(pts))
    return out

def sec_71_04():
    print("== 1971_04 Ramsey's theorem for n-parameter sets (Graham-Rothschild)")
    # --- calibration function, p.290
    sys.setrecursionlimit(100000)
    def F(m, n):
        if m == 1: return 2 ** n
        if n == 2: return 4
        return F(m - 1, F(m, n - 1))
    def arrow(a, m, b):                       # Knuth: a "up-arrow^m" b
        if m == 1: return a ** b
        if b == 1: return a
        return arrow(a, m - 1, arrow(a, m, b - 1))
    small = [(1, 5), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (4, 2), (5, 2), (10, 2)]
    ok(all(F(m, n) == arrow(2, m, n) for m, n in small), "F(m,n) = 2 arrow^m n on " + str(small))
    ok(F(2, 3) == 16 and F(2, 4) == 65536 and F(3, 3) == 65536, "F(2,3)=16, F(2,4)=F(3,3)=65536")
    ok(F(2, 5).bit_length() == 65537, "F(2,5) = 2^65536 (19729 decimal digits)")
    print("        F(3,4) = F(2,65536) is a tower of 65536 twos; F(4,3) = F(3,4); F(12,3) = 2 arrow^12 3;")
    print("        the paper's estimate is N* <= F(F(F(F(F(F(F(12,3),3),3),3),3),3),3)")

    # --- parameter sets, small exhaustive facts
    A = [0, 1]
    e = {0: 0, 1: 1}; s = {0: 1, 1: 0}
    # counting: canonical forms.  number of k-parameter sets in A^n with B = A, H = Z_2
    for n in range(1, 5):
        for k in range(0, n + 1):
            got = len(parameter_sets(A, A, [e, s], n, k))
            # blocks: ordered (S0 | unordered S1..Sk), constants 2^{|S0|}, twists 2^{|Si|-1}
            # => 2^{n-k} * #(partitions of [n] into S0 and k nonempty unordered blocks)
            def cnt(n, k):
                tot = 0
                for blocks in itertools.product(range(k + 1), repeat=n):
                    if all(b in blocks for b in range(1, k + 1)):
                        tot += 1
                return tot // math.factorial(k) * 2 ** (n - k)
            ok(got == cnt(n, k), "A=B={0,1}, H=Z_2: %d %d-parameter sets in A^%d (canonical-form count)" % (got, k, n)) if (n, k) in [(3, 1), (4, 2), (4, 3)] else None
            assert got == cnt(n, k)
    # Corollary 12, claim (6): 2^k cube vertices in a k-flat  <=>  k-parameter set (H = Z_2, B = A); k = 2
    for n in (3, 4, 5):
        P2 = parameter_sets(A, A, [e, s], n, 2)
        pts = list(itertools.product(A, repeat=n))
        planar = set()
        for q in itertools.combinations(pts, 4):
            a, b, c, d = q
            # four distinct 0/1 points are coplanar (affinely dependent) iff some pairing has equal sums
            def add(u, v): return tuple(x + y for x, y in zip(u, v))
            if add(a, b) == add(c, d) or add(a, c) == add(b, d) or add(a, d) == add(b, c):
                planar.add(frozenset(q))
        ok(planar == P2 and len(P2) == 2 ** (n - 2) * (3 ** n - 2 ** (n + 1) + 1) // 2,
           "n=%d: the %d coplanar quadruples of cube vertices are exactly the 2-parameter sets" % (n, len(P2)))
    # p.283: the plane spanned by (1,1,0) and (0,1,1) over GF(2) is not a 2-parameter set
    S = frozenset([(0, 0, 0), (1, 1, 0), (0, 1, 1), (1, 0, 1)])
    ok(S not in parameter_sets(A, A, [e, s], 3, 2), "p.283: {000,110,011,101} is a 2-dim affine subspace of GF(2)^3 but not a 2-parameter set")
    aff2 = set()
    for a in itertools.product(A, repeat=3):
        for u in itertools.product(A, repeat=3):
            for v in itertools.product(A, repeat=3):
                T = frozenset(tuple((a[i] + x * u[i] + y * v[i]) % 2 for i in range(3)) for x in A for y in A)
                if len(T) == 4: aff2.add(T)
    ok(len(aff2) == 14 and len(parameter_sets(A, A, [e, s], 3, 2)) == 12,
       "GF(2)^3 has 14 affine planes, only 12 are 2-parameter sets (the 2 missing: even- and odd-weight vectors)")
    # lines: every affine line of GF(3)^n is a 1-parameter set (Corollary 1, k = 1), n = 2, 3
    A3 = [0, 1, 2]
    Haff = [{y: (a * y + b) % 3 for y in A3} for a in (1, 2) for b in A3]
    for n in (2, 3):
        lines = set()
        for u in itertools.product(A3, repeat=n):
            for v in itertools.product(A3, repeat=n):
                if any(v):
                    lines.add(frozenset(tuple((u[i] + t * v[i]) % 3 for i in range(n)) for t in A3))
        ok(lines == parameter_sets(A3, A3, Haff, n, 1), "GF(3)^%d: the %d affine lines = the 1-parameter sets (affine group)" % (n, len(lines)))

    # --- the map M (Propositions 4 and 5) by brute force:  A = {0,1}, B = A, H = Z_2, n = 3
    # L = columns in A^t (t = 2):  L_A = {(0,0),(1,1)},  L_H = {l0^e = (0,1), l0^s = (1,0)};  C = L_B u L_H = L
    L = [(0, 0), (1, 1), (0, 1), (1, 0)]
    LH = [(0, 1), (1, 0)]
    HL = [{c: tuple(h[x] for x in c) for c in L} for h in (e, s)]      # H acting on L coordinatewise
    n = 3
    def Mmap(P):                                                        # P: set of points of L^n
        out = set()
        for x in P:
            for row in range(2):
                out.add(tuple(x[j][row] for j in range(n)))
        return frozenset(out)
    for k in (0, 1):
        # k-parameter sets in L^n together with a flag "some constant coordinate is in L_H" (V_0* nonempty)
        imgs = set(); bad = 0
        for blocks in itertools.product(range(k + 1), repeat=n):
            if any(b not in blocks for b in range(1, k + 1)): continue
            choices = [[('c', c) for c in L] if blocks[j] == 0 else [('p', h) for h in range(2)] for j in range(n)]
            for f in itertools.product(*choices):
                if not any(f[j][0] == 'c' and f[j][1] in LH for j in range(n)): continue       # V_0* empty
                pts = set()
                for params in itertools.product(L, repeat=k):
                    pts.add(tuple(f[j][1] if f[j][0] == 'c' else HL[f[j][1]][params[blocks[j] - 1]] for j in range(n)))
                imgs.add(Mmap(pts))
        target = parameter_sets(A, A, [e, s], n, k + 1)
        ok(imgs == target, "M maps the %d-parameter sets of L^3 with V_0* nonempty ONTO the %d (%d+1)-parameter sets of A^3" % (k, len(target), k))

    # --- Hales-Jewett recursion of Lemma 4:  N(r,1) = 1,  N(r,t) = c_r + ... + c_1  =>  N(r,2) = r
    def HJ2(r):       # exact: least n such that every r-colouring of {0,1}^n has a monochromatic line
        n = 1
        while True:
            pts = list(itertools.product([0, 1], repeat=n))
            lines = [tuple(sorted(pts.index(p) for p in Ls)) for Ls in parameter_sets([0, 1], [0, 1], [e], n, 1)]
            good = False
            for col in itertools.product(range(r), repeat=len(pts)):
                if all(col[a] != col[b] for a, b in lines):
                    good = True; break
            if not good: return n
            n += 1
    ok(HJ2(2) == 2 and HJ2(3) == 3, "Hales-Jewett numbers for a 2-letter alphabet: HJ(2 colours) = 2, HJ(3 colours) = 3 = Lemma 4's N(r,2) = r")

    # --- Corollary 10 (partitions, inverted order): smallest nontrivial case k = 2, l = 3, r = 2
    # 2-block partitions of [n] = nonempty proper subsets modulo complement; a 3-block partition {a,b,c}
    # has the three 2-block coarsenings a|bc, b|ac, c|ab.
    def dual_ramsey_good_colouring(n):
        full = (1 << n) - 1
        norm = lambda m: m if m & 1 else full ^ m
        P2 = sorted(set(norm(m) for m in range(1, full)))
        idx = {m: i for i, m in enumerate(P2)}
        triples = set()
        for a in range(1, full):
            rest = full ^ a
            b = rest
            while b:
                c = rest ^ b
                if c and a < b < c:
                    triples.add(tuple(sorted((idx[norm(a)], idx[norm(b)], idx[norm(c)]))))
                b = (b - 1) & rest
        by = [[] for _ in P2]
        for t in triples: by[t[2]].append(t)
        col = [None] * len(P2)
        def bt(i):
            if i == len(P2): return True
            for c in ((0, 1) if i else (0,)):
                col[i] = c
                if all(not (col[t[0]] == c and col[t[1]] == c) for t in by[i]) and bt(i + 1): return True
            col[i] = None
            return False
        return len(P2), len(triples), bt(0)
    vals = {n: dual_ramsey_good_colouring(n) for n in (3, 4, 5, 6)}
    ok(vals[3][2] and vals[4][2] and vals[5][2] and not vals[6][2] and vals[6][:2] == (31, 90),
       "Corollary 10, k=2, l=3, r=2: 2-colourings of the 2-block partitions with no monochromatic triple exist for n <= 5, "
       "none for n = 6 (31 partitions, 90 triples): M(2,3,2) = 6")

    # --- N* >= 6: a 2-colouring of the 496 segments of the 5-cube with no monochromatic planar K_4
    def planar_free_colouring(n, seed, max_steps):
        pts = list(itertools.product([0, 1], repeat=n))
        ip = {p: i for i, p in enumerate(pts)}
        E = {}
        for a in range(len(pts)):
            for b in range(a + 1, len(pts)):
                E[(a, b)] = len(E)
        quads = []
        for q in parameter_sets([0, 1], [0, 1], [e, s], n, 2):
            v = sorted(ip[p] for p in q)
            quads.append([E[(v[i], v[j])] for i in range(4) for j in range(i + 1, 4)])
        on = [[] for _ in E]
        for qi, q in enumerate(quads):
            for ed in q: on[ed].append(qi)
        rnd = random.Random(seed)
        col = [rnd.randint(0, 1) for _ in E]
        ssum = [sum(col[ed] for ed in q) for q in quads]
        bad = set(i for i, v in enumerate(ssum) if v in (0, 6))
        print("        (%d-cube: random start has %d monochromatic planar quadruples)" % (n, len(bad)))
        steps = 0
        while bad and steps < max_steps:
            steps += 1
            q = rnd.choice(tuple(bad))
            best = None; bestd = None
            for ed in quads[q]:
                d = 0
                for qi in on[ed]:
                    v = ssum[qi]; nv = v + (1 - 2 * col[ed])
                    d += (nv in (0, 6)) - (v in (0, 6))
                if bestd is None or d < bestd or (d == bestd and rnd.random() < 0.5):
                    best, bestd = ed, d
            if bestd > 0 and rnd.random() < 0.6:
                best = rnd.choice(quads[q])
            ed = best
            for qi in on[ed]:
                ssum[qi] += 1 - 2 * col[ed]
                if ssum[qi] in (0, 6): bad.add(qi)
                else: bad.discard(qi)
            col[ed] ^= 1
        recount = sum(1 for q in quads if sum(col[ed] for ed in q) in (0, 6))      # independent recount
        return len(E), len(quads), (not bad) and recount == 0, steps
    ne, nq, found, steps = planar_free_colouring(5, 1, 200000)
    ok(found and ne == 496 and nq == 720, "5-cube: 496 segments, 720 planar quadruples; a colouring with no monochromatic planar K_4 found (%d flips): N* >= 6" % steps)
    ne, nq, found, steps = planar_free_colouring(6, 1, 2000000)
    ok(found and ne == 2016 and nq == 4816, "6-cube: 2016 segments, 4816 planar quadruples; a good colouring found too (%d flips): N* >= 7" % steps)
    ne, nq, found, steps = planar_free_colouring(7, 1, 2000000)
    ok(found and ne == 8128 and nq == 30912, "7-cube: 8128 segments, 30912 planar quadruples; a good colouring found too (%d flips): N* >= 8" % steps)

if want("1971_04"):
    sec_71_04()

# ====================================================================================================
# 1971_05 / 1972_02  addressing for loop switching; squashed cubes; distance matrices of graphs
# ====================================================================================================
def dist_matrix(n, edges):
    INF = 10 ** 9
    d = [[0 if i == j else INF for j in range(n)] for i in range(n)]
    for a, b in edges: d[a][b] = d[b][a] = 1
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if d[i][k] + d[k][j] < d[i][j]: d[i][j] = d[i][k] + d[k][j]
    return d

def charpoly(M):
    """integer coefficients c[0..n] of det(xI - M) (Faddeev-LeVerrier; exact for integer matrices)."""
    n = len(M)
    c = [1]
    B = [[0] * n for _ in range(n)]
    for k in range(1, n + 1):
        MB = [[sum(M[i][l] * B[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        B = [[MB[i][j] + (c[k - 1] if i == j else 0) for j in range(n)] for i in range(n)]
        tr = sum(sum(M[i][l] * B[l][i] for l in range(n)) for i in range(n))
        assert tr % k == 0
        c.append(-tr // k)
    return c

def inertia(M):
    """(n_plus, n_minus, n_zero) of an integer symmetric matrix; all roots are real, so Descartes' rule is exact."""
    c = charpoly(M); n = len(M)
    zero = 0
    while zero < n and c[n - zero] == 0: zero += 1
    cc = c[:n - zero + 1]
    def changes(seq):
        s = [x for x in seq if x != 0]
        return sum(1 for a, b in zip(s, s[1:]) if (a > 0) != (b > 0))
    pos = changes(cc)
    neg = changes([x if (len(cc) - 1 - i) % 2 == 0 else -x for i, x in enumerate(cc)])
    assert pos + neg + zero == n
    return pos, neg, zero

def det(M):
    return (-1) ** len(M) * charpoly(M)[len(M)]

def negative_type(d):
    """sum d_ij x_i x_j <= 0 whenever sum x_i = 0   <=>   (d_0i + d_0j - d_ij) is positive semidefinite."""
    n = len(d)
    q = [[Fr(d[0][i] + d[0][j] - d[i][j]) for j in range(1, n)] for i in range(1, n)]
    m = n - 1
    for k in range(m):
        if q[k][k] < 0: return False
        if q[k][k] == 0:
            if any(q[k][j] != 0 for j in range(k, m)): return False
            continue
        for i in range(k + 1, m):
            f = q[i][k] / q[k][k]
            if f:
                for j in range(k, m): q[i][j] -= f * q[k][j]
    return True

_addr_tab = {}
def has_addressing(d, k):
    """an addressing of length k over {0,1,d} (returned as tuples with 2 = d), or None.  Exhaustive backtracking;
    the first vertex is normalised to d...d0...0 (coordinates may be permuted, and 0/1 swapped in a coordinate)."""
    n = len(d)
    if k not in _addr_tab:
        words = list(itertools.product((0, 1, 2), repeat=k))
        _addr_tab[k] = (words, [sum(1 << i for i, c in enumerate(w) if c == 0) for w in words],
                        [sum(1 << i for i, c in enumerate(w) if c == 1) for w in words],
                        [bin(x).count('1') for x in range(1 << k)])
    words, z, o, pc = _addr_tab[k]
    first = [i for i, w in enumerate(words) if 1 not in w and list(w) == sorted(w, reverse=True)]
    assign = [None] * n
    def rec(t, cands):
        if t == n: return True
        for a in cands[t]:
            assign[t] = a
            za, oa = z[a], o[a]
            newc = list(cands); good = True
            for u in range(t + 1, n):
                need = d[t][u]
                lst = [b for b in cands[u] if pc[(za & o[b]) | (oa & z[b])] == need]
                if not lst: good = False; break
                newc[u] = lst
            if good and rec(t + 1, newc): return True
        return False
    if rec(0, [first] + [range(len(words))] * (n - 1)):
        return [''.join('01d'[c] for c in words[a]) for a in assign]
    return None

def addr_ok(addr, d):
    hd = lambda a, b: sum(1 for x, y in zip(a, b) if (x, y) in (('0', '1'), ('1', '0')))
    return all(hd(addr[i], addr[j]) == d[i][j] for i in range(len(d)) for j in range(len(d)))

def N_exact(d, lo=0):
    k = lo
    while True:
        a = has_addressing(d, k)
        if a is not None:
            assert addr_ok(a, d)
            return k, a
        k += 1

def graphs_upto_iso(nmax):
    """all graphs on <= nmax vertices up to isomorphism (edge lists), by adding one vertex at a time."""
    def canon(n, edges):
        best = None
        for p in itertools.permutations(range(n)):
            m = 0
            for a, b in edges:
                x, y = p[a], p[b]
                if x > y: x, y = y, x
                m |= 1 << (y * (y - 1) // 2 + x)
            if best is None or m < best: best = m
        return best
    decode = lambda n, m: [(x, y) for y in range(n) for x in range(y) if m >> (y * (y - 1) // 2 + x) & 1]
    reps = {1: {0}}
    for n in range(2, nmax + 1):
        new = set()
        for m in reps[n - 1]:
            base = decode(n - 1, m)
            for sub in range(1 << (n - 1)):
                new.add(canon(n, base + [(v, n - 1) for v in range(n - 1) if sub >> v & 1]))
        reps[n] = new
    return {n: [decode(n, m) for m in sorted(reps[n])] for n in reps}

def sec_71_05():
    print("== 1971_05 / 1972_02 addressing for loop switching, squashed cubes (Graham-Pollak)")
    rnd = random.Random(5)
    # --- the six-loop example (1971_05 Fig. 6 and the addresses printed with it)
    A, B, C, D, E, F = range(6)
    d6 = dist_matrix(6, [(A, C), (A, E), (C, E), (C, F), (E, B), (F, D), (B, D)])
    printed = ['1111d', '001dd', '11d0d', '000d1', '10dd0', '010dd']
    ok(addr_ok(printed, d6), "1971_05 six-loop example: the printed addresses A..F reproduce all 15 distances")
    ok(inertia(d6) == (1, 5, 0) and N_exact(d6, 5)[0] == 5, "   its distance matrix has n+ = 1, n- = 5, so N = 5 is best possible")
    # Brandenburg-Gopinath-Kurshan: D = P Q^t + Q P^t with P = [addr is 0], Q = [addr is 1]
    P = [[int(c == '0') for c in w] for w in printed]; Q = [[int(c == '1') for c in w] for w in printed]
    ok(all(sum(P[i][t] * Q[j][t] + Q[i][t] * P[j][t] for t in range(5)) == d6[i][j] for i in range(6) for j in range(6)),
       "1972_02 matrix criterion D = P Q^t + Q P^t on the same example")

    # --- complete graphs: Theorem 2 / (7)
    for n in range(2, 9):
        Kn = dist_matrix(n, [(i, j) for i in range(n) for j in range(i)])
        assert inertia(Kn) == (1, n - 1, 0) and det(Kn) == (-1) ** (n - 1) * (n - 1)
        assert det([[2 * x for x in r] for r in Kn]) == (-1) ** (n - 1) * (n - 1) * 2 ** n
    ok(True, "K_n, n <= 8: inertia (1, n-1, 0); det D(K_n) = (-1)^(n-1) (n-1); det 2D(K_n) = (-1)^(n-1) (n-1) 2^n  "
             "(1972_02 p.108 prints the latter as det D(K_n))")
    for n in range(2, 7):
        Kn = dist_matrix(n, [(i, j) for i in range(n) for j in range(i)])
        assert has_addressing(Kn, n - 2) is None and has_addressing(Kn, n - 1) is not None
    ok(True, "K_n, n <= 6, by exhaustive search without eigenvalues: no addressing of length n-2 "
             "(= no partition of the edges into n-2 complete bipartite graphs), one of length n-1")

    # --- trees: Theorem 3 / (8)
    def prufer_tree(seq):
        n = len(seq) + 2
        deg = [1] * n
        for x in seq: deg[x] += 1
        edges = []
        for x in seq:
            leaf = min(i for i in range(n) if deg[i] == 1)
            edges.append((leaf, x)); deg[leaf] -= 1; deg[x] -= 1
        u, v = [i for i in range(n) if deg[i] == 1]
        edges.append((u, v))
        return edges
    cnt = 0
    for n in range(2, 8):
        for seq in itertools.product(range(n), repeat=n - 2):
            dT = dist_matrix(n, prufer_tree(seq)); cnt += 1
            assert det(dT) == (-1) ** (n - 1) * (n - 1) * 2 ** (n - 2)
            if n <= 6: assert inertia(dT) == (1, n - 1, 0)
    for _ in range(40):
        n = rnd.randint(8, 13)
        edges = prufer_tree([rnd.randrange(n) for _ in range(n - 2)])
        dT = dist_matrix(n, edges)
        assert det(dT) == (-1) ** (n - 1) * (n - 1) * 2 ** (n - 2)
        # the d-free addressing: one coordinate per edge, 0 on one side of the edge and 1 on the other
        addr = []
        for v in range(n):
            w = ''
            for a, b in edges:
                w += '0' if dT[v][a] < dT[v][b] else '1'
            addr.append(w)
        assert addr_ok(addr, dT)
    ok(True, "trees: det D = (-1)^(n-1) (n-1) 2^(n-2) for all %d labelled trees on <= 7 vertices and 40 random trees on 8-13; "
             "inertia (1, n-1, 0); edge-cut addressing of length n-1 without d's" % cnt)
    print("        sequence (n = 1..8):", [(-1) ** (n - 1) * (n - 1) * 2 ** (n - 2) if n > 1 else 0 for n in range(1, 9)],
          " (the paper lists 1, 0, -1, 4, -12, 32 starting from the empty tree)")

    # --- cycles: Theorem 4 / (10)
    for n in range(3, 14):
        Cn = dist_matrix(n, [(i, (i + 1) % n) for i in range(n)])
        ip, im, iz = inertia(Cn)
        assert ip == 1 and im == (n - 1 if n % 2 else n // 2)
        assert negative_type(Cn)                    # the cycle metric is the Lee metric; cf. 1968_03 Theorem 2
        if n % 2:                                   # 1971_05: P(z_k) = 2 sum_j j cos(2 pi j k / n) < 0 for k != 0
            m = n // 2
            assert all(2 * sum(j * math.cos(2 * math.pi * j * k / n) for j in range(1, m + 1)) < -1e-9 for k in range(1, n))
        if n <= 9:
            assert N_exact(Cn, max(ip, im))[0] == max(ip, im)
    ok(True, "cycles C_3..C_13: n+ = 1, n- = n-1 (odd) or n/2 (even); N(C_n) attains it for n <= 9; "
             "odd cycles: every nontrivial circulant eigenvalue negative; all are of negative type (Lee metric)")

    # --- complete bipartite graphs: (11) and the summary on p.109
    for n1 in range(1, 7):
        for n2 in range(n1, 8):
            Kb = dist_matrix(n1 + n2, [(i, n1 + j) for i in range(n1) for j in range(n2)])
            assert det(Kb) == (-1) ** (n1 + n2) * 2 ** (n1 + n2 - 2) * (3 * n1 * n2 - 4 * n1 - 4 * n2 + 4)
            ip, im, iz = inertia(Kb)
            assert im == (n1 + n2 - 2 if n1 >= 2 else n1 + n2 - 1)
    res = {}
    for n1, n2 in [(1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (3, 3), (2, 5), (3, 4)]:
        Kb = dist_matrix(n1 + n2, [(i, n1 + j) for i in range(n1) for j in range(n2)])
        ip, im, iz = inertia(Kb)
        res[(n1, n2)] = (N_exact(Kb, max(ip, im))[0], ip, im)
    print("        (n1,n2): (N, n+, n-) =", res)
    ok(all(res[(1, m)][0] == m for m in (2, 3, 4, 5)) and res[(2, 2)][0] == 2 and res[(2, 3)] == (4, 2, 3) and res[(2, 5)][0] == 5,
       "K_{n1,n2}: det formula (11) and n- for n1 <= 6, n2 <= 7; N(K_{1,m}) = m, N(K_{2,2}) = 2, N(K_{2,5}) = 5 = n1+n2-2, "
       "N(K_{2,3}) = 4 > max(n+, n-) = 3")

    # --- 1971_05 Fig. 7: claimed n+ = 1, n- = 5, N = 6
    T1, T2, T3, B1, B2, B3, I1, I2 = range(8)
    E7 = [(T1, T2), (T2, T3), (B1, B2), (B2, B3), (T1, B1), (T3, B3),
          (I1, T1), (I1, B1), (I1, T2), (I1, B2), (I2, T2), (I2, B2), (I2, T3), (I2, B3)]
    d7 = dist_matrix(8, E7)
    a5 = ['00000', '00001', '00011', '01d00', '1d1dd', '01d11', '0010d', '1d0d1']
    ok(inertia(d7) == (1, 5, 2), "1971_05 Fig. 7 (as drawn: 8 vertices, 14 edges): n+ = 1, n- = 5 as stated")
    ok(addr_ok(a5, d7), "   BUT the graph has an addressing of length 5 (T1..T3, B1..B3, I1, I2 = %s): N = 5, not 6" % ' '.join(a5))
    alt = {'without the two vertical sides': [e for e in E7 if e not in ((T1, B1), (T3, B3))],
           'without the four horizontal edges': E7[4:], 'with the edge I1-I2 added': E7 + [(I1, I2)], 'with the edge T2-B2 added': E7 + [(T2, B2)]}
    for name, E in alt.items():
        dd = dist_matrix(8, E); inn = inertia(dd)
        print("        variant %-34s inertia %s  N = %d" % (name, inn, N_exact(dd, max(inn[:2]))[0]))

    # --- all connected graphs on <= 6 vertices
    G = graphs_upto_iso(6)
    tot = 0; excess = {}; nt_eq = True; worst = 0
    for n in range(2, 7):
        for E in G[n]:
            dd = dist_matrix(n, E)
            if max(max(r) for r in dd) > n: continue
            tot += 1
            ip, im, iz = inertia(dd)
            N = N_exact(dd, max(ip, im))[0]
            assert N <= n - 1
            if N > max(ip, im): excess[n] = excess.get(n, 0) + 1
            if negative_type(dd) != (ip == 1): nt_eq = False
    ok(tot == 1 + 2 + 6 + 21 + 112 and excess == {5: 1, 6: 6},
       "all %d connected graphs on 2..6 vertices: N <= n-1 always; N > max(n+, n-) for exactly %s graphs "
       "(K_{2,3} is the only one on 5 vertices)" % (tot, excess))
    ok(nt_eq, "   and for every one of them:  distance matrix of negative type  <=>  n+ = 1")
    # negative type always forces n+ = 1 (trace 0 gives one positive eigenvalue, negative semidefiniteness on a
    # hyperplane allows at most one).  The converse fails first on 7 vertices: every 7-vertex graph is a 6-vertex
    # graph plus a vertex, so the loop below is exhaustive (isomorphic copies are repeated).
    tested = 0; sep = []
    for E6 in G[6]:
        for sub in range(1, 64):
            E = E6 + [(v, 6) for v in range(6) if sub >> v & 1]
            dd = dist_matrix(7, E)
            if max(max(r) for r in dd) > 7: continue
            tested += 1
            if not negative_type(dd) and inertia(dd)[0] == 1: sep.append(sorted(E))
    K115 = sorted([(0, 6)] + [(0, c) for c in range(1, 6)] + [(c, 6) for c in range(1, 6)])
    ok(len(sep) > 0 and K115 in sep,
       "7 vertices (%d connected one-vertex extensions tested): %d have n+ = 1 without being of negative type, "
       "among them K_{1,1,5}" % (tested, len(sep)))
    for m in range(1, 9):       # K_{1,1,m}: x = (-m/2, -m/2, 1, ..., 1) gives sum_{i<j} d_ij x_i x_j = m(m-4)/4
        dd = dist_matrix(m + 2, [(0, 1)] + [(a, c) for a in (0, 1) for c in range(2, m + 2)])
        x = [Fr(-m, 2), Fr(-m, 2)] + [1] * m
        val = sum(dd[i][j] * x[i] * x[j] for i in range(m + 2) for j in range(i))
        assert val == Fr(m * (m - 4), 4) and inertia(dd)[0] == 1 and negative_type(dd) == (m <= 4)
    ok(True, "K_{1,1,m}, m <= 8: always n+ = 1; negative type exactly for m <= 4 (the form equals m(m-4)/4 at x = (-m/2,-m/2,1,..,1))")

    # --- 1971_05 Fig. 10(b): K_{1,1,3}; doubling the distances does not remove the d's
    dk = dist_matrix(5, [(0, 1)] + [(a, c) for a in (0, 1) for c in (2, 3, 4)])
    b = [-1, -1, 1, 1, 1]
    pent = sum(b[i] * b[j] * dk[i][j] for i in range(5) for j in range(i))
    ok(pent == 1 and inertia(dk)[0] == 1 and negative_type(dk),
       "K_{1,1,3}: negative type and n+ = 1, but the pentagonal inequality fails (sum b_i b_j d_ij = +1 for b = (-1,-1,1,1,1)): "
       "no multiple of the metric embeds in a 0/1 cube")
    ok(N_exact(dk, 0)[0] == 4 and inertia(dk) == (1, 4, 0), "   N(K_{1,1,3}) = 4 = n- with d's")

if want("1971_05") or want("1972_02"):
    sec_71_05()

# ====================================================================================================
# 1971_06  a survey of finite Ramsey theorems
# ====================================================================================================
def sec_71_06():
    print("== 1971_06 survey of finite Ramsey theorems (Graham-Rothschild)")
    # Theorem (I) (Folkman / Rado / Sanders) for t = 2: least N such that every r-colouring of [1, N] has distinct
    # x, y with x, y, x+y of one colour
    def weak_schur(r):
        best = 0
        col = {}
        def bt(n):
            nonlocal best
            best = max(best, n - 1)
            for c in range(r if n > 1 else 1):
                if all(not (col[x] == c and col[n - x] == c) for x in range(1, (n + 1) // 2) if 2 * x != n):
                    col[n] = c
                    bt(n + 1)
                    del col[n]
        bt(1)
        return best + 1
    ok([weak_schur(r) for r in (1, 2, 3)] == [3, 9, 24], "finite-sums theorem, t = 2: N(2 terms; r colours) = 3, 9, 24 for r = 1, 2, 3")
    # one colour: t integers with all subset sums <= N exist iff N >= t(t+1)/2   (the r = 1 start of the induction)
    ok(all(sum(range(1, t + 1)) == t * (t + 1) // 2 for t in range(1, 9)), "r = 1: N(t) = t(t+1)/2 (take 1, 2, ..., t)")
    # problem 1: if s + s is admitted there is no infinite version: colour n by the parity of the exponent of 2
    v2 = lambda n: (n & -n).bit_length() - 1
    ok(all(v2(n) % 2 != v2(2 * n) % 2 for n in range(1, 5000)), "colouring by parity of the exponent of 2: n and n + n always differ")
    # (LE) -> (VdW): a monochromatic solution of x_2 - x_1 = x_3 - x_2 = ... is an arithmetic progression;
    # smallest van der Waerden numbers as a sanity check of the objects named in Diagram 1
    def vdw(k, r):
        n = 1
        while True:
            col = [0] * (n + 1)
            def bt(i):
                if i > n: return True
                for c in range(r if i > 1 else 1):
                    col[i] = c
                    good = True
                    d = 1
                    while i - (k - 1) * d >= 1:
                        if all(col[i - j * d] == c for j in range(1, k)): good = False; break
                        d += 1
                    if good and bt(i + 1): return True
                return False
            if not bt(1): return n
            n += 1
    ok(vdw(3, 2) == 9 and vdw(3, 3) == 27 and vdw(4, 2) == 35, "van der Waerden numbers W(3;2) = 9, W(3;3) = 27, W(4;2) = 35")

if want("1971_06"):
    sec_71_06()

# ====================================================================================================
# 1971_07  on sorting by comparisons: merging two elements into n
# ====================================================================================================
def sec_71_07():
    print("== 1971_07 on sorting by comparisons (Graham)")
    NMAX = 56
    # f[n][i][j], 1 <= i, j <= n+1:  alpha < beta are to be merged into b_1 < ... < b_n, knowing alpha < b_i and
    # beta > b_(n+1-j)  (i = n+1 or j = n+1: no information).  Recurrence (1) of the paper.
    f = [None] * (NMAX + 1)
    for n in range(NMAX + 1):
        fn = [[0] * (n + 2) for _ in range(n + 2)]
        for i in range(1, n + 2):
            for j in range(1, n + 2):
                if i == 1 and j == 1: continue
                best = 10 ** 9
                rowj = None
                for k in range(1, i):                       # compare alpha with b_k
                    g = f[n - k]
                    v = max(fn[k][j], g[min(i - k, n - k + 1)][min(j, n - k + 1)])
                    if v < best: best = v
                for k in range(1, j):                       # compare beta with b_(n+1-k)
                    g = f[n - k]
                    v = max(fn[i][k], g[min(i, n - k + 1)][min(j - k, n - k + 1)])
                    if v < best: best = v
                fn[i][j] = best + 1
        f[n] = fn
    h2 = [f[n][n + 1][n + 1] for n in range(NMAX + 1)]
    ok(h2[:8] == [0, 2, 3, 4, 5, 5, 6, 6], "Table I corner entries: h(2, n) for n = 0..7 = 0, 2, 3, 4, 5, 5, 6, 6")
    # independent check of the recurrence: brute-force minimax over all comparison strategies for small n
    from functools import lru_cache
    def brute(n):
        outcomes = [(a, b) for a in range(n + 1) for b in range(a, n + 1)]     # alpha in gap a, beta in gap b, a <= b
        @lru_cache(None)
        def best(S):
            if len(S) <= 1: return 0
            m = 10 ** 9
            for k in range(1, n + 1):
                for who in (0, 1):
                    lo = frozenset(o for o in S if o[who] < k); hi = S - lo
                    if lo and hi: m = min(m, 1 + max(best(lo), best(hi)))
            return m
        return best(frozenset(outcomes))
    ok([brute(n) for n in range(1, 8)] == h2[1:8], "   brute-force minimax over all strategies agrees for n = 1..7")
    # h(1, n) = 1 + floor(log2 n)  appears as f_n(1, n+1)
    ok(all(f[n][1][n + 1] == 1 + int(math.log2(n)) for n in range(1, NMAX + 1)), "h(1, n) = 1 + floor(log2 n) = f_n(1, n+1)")
    # thresholds: least n with h(2, n) = t
    least = {}
    for n in range(1, NMAX + 1):
        least.setdefault(h2[n], n)
    pred = {t: (12 * 2 ** ((t - 2) // 2)) // 7 if t % 2 == 0 else (17 * 2 ** ((t - 3) // 2)) // 7 for t in range(2, 13)}
    ok(all(least[t] == pred[t] for t in range(2, 13)) and all(h2[n] <= h2[n + 1] for n in range(NMAX)),
       "least n with h(2,n) = t is floor(12/7 * 2^((t-2)/2)) (t even), floor(17/7 * 2^((t-3)/2)) (t odd), t = 2..12: %s"
       % [least[t] for t in range(2, 13)])
    ceil_pred = {t: -((-12 * 2 ** ((t - 2) // 2)) // 7) if t % 2 == 0 else -((-17 * 2 ** ((t - 3) // 2)) // 7) for t in range(2, 13)}
    ok(all(ceil_pred[t] == least[t] + 1 for t in range(2, 13)), "   (read as ceilings, the same expressions give N = n + 1)")
    def clog(num, den):                          # ceil(log2(num/den)), exact
        k = 0
        while den * 2 ** k < num: k += 1
        return k
    ok(all(h2[n] == clog(7 * (n + 1), 12) + clog(14 * (n + 1), 17) for n in range(1, NMAX + 1)),
       "h(2, n) = ceil(lg(7(n+1)/12)) + ceil(lg(14(n+1)/17)) for n <= %d (the Hwang-Lin form)" % NMAX)
    # information-theoretic bound and the regular / special / extraspecial trichotomy
    def flog(x): return -1 if x == 0 else x.bit_length() - 1
    cnt = [0, 0, 0]
    for n in range(1, NMAX + 1):
        for i in range(2, n + 2):
            for j in range(2, n + 2):
                R = 2 + flog(i - 1) + flog(j - 1)
                poss = i * j - (math.comb(i + j - n - 1, 2) if i + j - n - 1 >= 2 else 0)
                assert 2 ** f[n][i][j] >= poss and 0 <= R - f[n][i][j] <= 2
                cnt[R - f[n][i][j]] += 1
    ok(True, "all n <= %d, 2 <= i, j <= n+1: 2^f >= ij - C(i+j-n-1, 2) and f_n(i,j) is R, R-1 or R-2 "
             "(regular / special / extraspecial: %d / %d / %d entries)" % (NMAX, cnt[0], cnt[1], cnt[2]))
    # corner entries h(2,n) = f_n(n+1,n+1) over a dyadic block 2^k <= n < 2^(k+1): fractions 3/14, 1/2, 2/7
    for k in (3, 4):
        c = [0, 0, 0]
        for n in range(2 ** k, 2 ** (k + 1)):
            c[2 + 2 * k - h2[n]] += 1
        print("        block 2^%d <= n < 2^%d: regular %d, special %d, extraspecial %d of %d  (limits 2/7, 1/2, 3/14)" % (k, k + 1, c[0], c[1], c[2], 2 ** k))
    closed = lambda n: clog(7 * (n + 1), 12) + clog(14 * (n + 1), 17)
    k = 12; c = [0, 0, 0]
    for n in range(2 ** k, 2 ** (k + 1)):
        c[2 + 2 * k - closed(n)] += 1
    ok(abs(c[2] / 2 ** k - 3 / 14) < 1e-3 and abs(c[1] / 2 ** k - 1 / 2) < 1e-3 and abs(c[0] / 2 ** k - 2 / 7) < 1e-3,
       "   from the closed form, block k = 12: fractions %.4f, %.4f, %.4f = 2/7, 1/2, 3/14" % (c[0] / 2 ** k, c[1] / 2 ** k, c[2] / 2 ** k))

    # --- beyond n = 56: the thresholds 155 and 219 separate formula (1971_07) from the Hwang-Lin sequence of 1970_02
    # (a_1 = 1, a_(n+1) = floor(sqrt(2 a_n (a_n + 1))) = 1,2,3,4,6,9,13,19,27,38,54,77,109,154,218,...; noted by the batch-04 reader).
    # Same recurrence, made fast: in  min_k max(A(k), B(k))  the term A(k) = f_n(k, j) is nondecreasing in k (less information)
    # and B(k) = f_(n-k)(i-k, j) is nonincreasing (smaller problem), so the minimum is at the crossing; and f_n(i,j) = f_n(j,i).
    N2 = 225
    g = [None] * (N2 + 1)
    for n in range(N2 + 1):
        gn = [[0] * (n + 2) for _ in range(n + 2)]
        for i in range(1, n + 2):
            gi = gn[i]
            for j in range(1, i + 1):
                if i == 1 and j == 1: continue
                best = 10 ** 9
                if i > 1:
                    lo, hi = 1, i - 1
                    while lo < hi:
                        k = (lo + hi) // 2
                        if gn[k][j] >= g[n - k][min(i - k, n - k + 1)][min(j, n - k + 1)]: hi = k
                        else: lo = k + 1
                    for k in (lo - 1, lo):
                        if 1 <= k < i:
                            v = max(gn[k][j], g[n - k][min(i - k, n - k + 1)][min(j, n - k + 1)])
                            if v < best: best = v
                if j > 1:
                    lo, hi = 1, j - 1
                    while lo < hi:
                        k = (lo + hi) // 2
                        if gi[k] >= g[n - k][min(i, n - k + 1)][min(j - k, n - k + 1)]: hi = k
                        else: lo = k + 1
                    for k in (lo - 1, lo):
                        if 1 <= k < j:
                            v = max(gi[k], g[n - k][min(i, n - k + 1)][min(j - k, n - k + 1)])
                            if v < best: best = v
                gi[j] = best + 1; gn[j][i] = best + 1
        g[n] = gn
    assert all(g[n] == f[n] for n in range(NMAX + 1))            # the shortcut reproduces the full table for n <= 56
    least2 = {}
    for n in range(1, N2 + 1): least2.setdefault(g[n][n + 1][n + 1], n)
    formula = [(12 * 2 ** ((t - 2) // 2)) // 7 if t % 2 == 0 else (17 * 2 ** ((t - 3) // 2)) // 7 for t in range(2, 17)]
    hl = [1]
    while len(hl) < 15: hl.append(math.isqrt(2 * hl[-1] * (hl[-1] + 1)))
    ok([least2[t] for t in range(2, 17)] == formula and formula[-3:] == [109, 155, 219] and hl[-3:] == [109, 154, 218]
       and all(g[n][n + 1][n + 1] == clog(7 * (n + 1), 12) + clog(14 * (n + 1), 17) for n in range(1, N2 + 1)),
       "thresholds for t = 2..16 from the recurrence, n <= %d: ..., 109, 155, 219 = formula of 1971_07; the 1970_02 sequence "
       "floor(sqrt(2a(a+1))) gives ..., 109, 154, 218: equal for 13 terms, then one short" % N2)
    ok(Fr(12, 7) == 1 + Fr(10, 7) / 2 and Fr(17, 7) == 1 + Fr(10, 7) and Fr(10, 7) ** 2 > 2,
       "   12/7 and 17/7 are 1 + 1/sqrt2 and 1 + sqrt2 (the constants of 1970_02) with sqrt2 replaced by 10/7")

if want("1971_07"):
    sec_71_07()

# ====================================================================================================
# 1971_08  on sums of integers taken from a fixed sequence
# ====================================================================================================
def largest_nonsum(term, L, n0=1):
    """largest integer < L that is not a sum of distinct terms term(n0), term(n0+1), ...; also certifies (by the
    doubling lemma) that every integer >= L is a sum, provided term(n+1) <= 2 term(n) from some point on."""
    mask = (1 << L) - 1
    terms = []
    n = n0
    while term(n) < L:
        if term(n) > 0: terms.append(term(n))
        n += 1
    R = 1
    cert = False
    for idx, s in enumerate(terms):
        R |= (R << s) & mask
        if not cert and idx + 1 < len(terms):
            nxt = terms[idx + 1]
            comp = ~R & mask
            th = comp.bit_length() - 1          # not final, but if the window (th, th + nxt] is full ...
            if th + nxt < L and all(b <= 2 * a for a, b in zip(terms[idx:], terms[idx + 1:])):
                window = (R >> (th + 1)) & ((1 << nxt) - 1)
                if window == (1 << nxt) - 1:
                    cert = True                 # sums of the first idx+1 terms fill (th, th + s_(idx+2)]; doubling does the rest
    comp = ~R & mask
    return comp.bit_length() - 1, cert

def sec_71_08():
    print("== 1971_08 on sums of integers taken from a fixed sequence (Graham)")
    rows = [('n(n+1)/2', lambda n: n * (n + 1) // 2, 33), ('n^2', lambda n: n * n, 128), ('n^2+1', lambda n: n * n + 1, 51),
            ('n^2+2', lambda n: n * n + 2, 91), ('n^2+3', lambda n: n * n + 3, 120), ('n^2+4', lambda n: n * n + 4, 92),
            ('n^2+5', lambda n: n * n + 5, 117), ('(n+1)^2-1', lambda n: (n + 1) ** 2 - 1, 156),
            ('n^3', lambda n: n ** 3, 12758), ('n^3+1', lambda n: n ** 3 + 1, 8293), ('n^4', lambda n: n ** 4, 5134240)]
    for name, fn, printed in rows:
        L = 40 * 10 ** 6 if name == 'n^4' else 200000
        th, cert = largest_nonsum(fn, L)
        ok(th == printed and cert, "Table 1: %-10s (n >= 1): largest non-sum %d, certified complete above it" % (name, th))
    # last row of Table 1:  a(n+1)+b with (a,b) = 1,  printed value (a-2)a(a+1)/2 + ab + 1
    fits = {'a=1': True, 'a>=2, k>=0, value-1': True, 'k>=1': True, 'k>=2': True}
    for a in range(1, 9):
        for b in range(1, 9):
            if math.gcd(a, b) != 1: continue
            fm = (a - 2) * a * (a + 1) // 2 + a * b + 1
            t = [largest_nonsum(lambda k: a * k + b, 3000, k0)[0] for k0 in (0, 1, 2)]     # terms a k + b, k >= k0
            if a == 1 and t[1] != fm: fits['a=1'] = False
            if a >= 2 and t[0] != fm - 1: fits['a>=2, k>=0, value-1'] = False
            if t[1] != fm + a * a - 1: fits['k>=1'] = False
            if t[2] != fm + 2 * a * a - 1: fits['k>=2'] = False
    ok(all(fits.values()),
       "Table 1 last row, a, b <= 8 coprime, f = (a-2)a(a+1)/2 + ab + 1: the largest non-sum of {ak+b : k >= k0} is "
       "f - 1 (k0 = 0, a >= 2), f + a^2 - 1 (k0 = 1), f + 2a^2 - 1 (k0 = 2); the printed f matches only a = 1")
    # theta_S(n) for the squares (Graham-Linnik: theta_S(n)/n^2 asymptotically oscillates between 4 and 5)
    def theta_tail(m):
        L = 8 * m * m + 2000; mask = (1 << L) - 1; R = 1; n = m
        while n * n < L:
            R |= (R << (n * n)) & mask; n += 1
        return (~R & mask).bit_length() - 1
    ratios = [(m, round(theta_tail(m) / m / m, 3)) for m in (1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024)]
    ok(ratios[0] == (1, 128.0) and 5 < ratios[-1][1] < 5.3 and all(a[1] > b[1] for a, b in zip(ratios, ratios[1:])),
       "squares from n^2 on: theta_S(n)/n^2 = %s  (still above 5 at n = 1024)" % ratios)
    # question 10: distinct nonzero residues mod p can be ordered with distinct partial sums
    def has_good_order(S, p):
        S = list(S)
        def bt(used, s, seen):
            if used == (1 << len(S)) - 1: return True
            for i, a in enumerate(S):
                if not used >> i & 1:
                    t = (s + a) % p
                    if not seen >> t & 1 and bt(used | 1 << i, t, seen | 1 << t): return True
            return False
        return bt(0, 0, 0)
    tot = 0
    for p in (3, 5, 7, 11, 13):
        for mask in range(1, 1 << (p - 1)):
            S = [a for a in range(1, p) if mask >> (a - 1) & 1]
            tot += 1
            assert has_good_order(S, p), (p, S)
    ok(True, "question 10 (rearrangement conjecture): true for all %d nonempty subsets of Z_p \\ {0}, p <= 13" % tot)
    # question 11: p residues, all nonempty zero-sum subfamilies of one size r  =>  at most two distinct values
    worst = 0; cases = 0
    for p in (3, 5, 7):
        for A in itertools.combinations_with_replacement(range(p), p):
            sizes = set()
            reach = {(0, 0)}
            for a in A:
                reach |= {((s + a) % p, c + 1) for s, c in reach}
            sizes = {c for s, c in reach if s == 0 and c > 0}
            if len(sizes) == 1:
                cases += 1
                worst = max(worst, len(set(A)))
    ok(worst == 2, "question 11: for p = 3, 5, 7 every family of p residues whose zero-sum subfamilies all have one size "
                   "(%d families) takes at most 2 values" % cases)

    # question 12: S = (floor(alpha), floor(beta), floor(2 alpha), floor(2 beta), ...), alpha/beta irrational: complete?
    # samples alpha = sqrt(ma), beta = sqrt(mb); all subset sums up to 2^18 from the terms floor(2^n alpha), floor(2^n beta), n <= 18
    def q12(ma, mb, K=18):
        terms = []
        for n in range(K + 1):
            terms += [math.isqrt(ma * 4 ** n), math.isqrt(mb * 4 ** n)]
        limit = 2 ** K; mask = (1 << (limit + 1)) - 1; S = 1
        for t in terms:
            if 0 < t <= limit: S |= (S << t) & mask
        missing = [x for x in range(1, limit + 1) if not S >> x & 1]
        return missing[-1] if missing else 0
    samples = [(2, 3), (2, 5), (3, 7), (5, 6), (10, 11), (50, 99), (101, 300), (1000, 3001)]
    assert all(math.isqrt(a * b) ** 2 != a * b for a, b in samples)          # sqrt(b/a) irrational
    last = [q12(a, b) for a, b in samples]
    ok(last == [0, 0, 0, 24, 111, 258, 162, 7227],
       "question 12, alpha = sqrt(a), beta = sqrt(b) for (a,b) = %s: largest integer below 2^18 that is not a sum of distinct terms: %s "
       "(so each sample looks complete, with a small threshold)" % (samples, last))

if want("1971_08"):
    sec_71_08()

# ====================================================================================================
# 1972_01  on a linear diophantine problem of Frobenius
# ====================================================================================================
def frobenius(A):
    """G(A): the largest integer that is not a nonnegative integer combination of A (gcd 1 required)."""
    B = max(A) * max(A) + 1
    mask = (1 << B) - 1
    R = 1
    for a in A:
        x = a
        while x < B:
            R |= (R << x) & mask
            x *= 2
    return (~R & mask).bit_length() - 1

def sec_72_01():
    print("== 1972_01 on a linear diophantine problem of Frobenius (Erdos-Graham)")
    from functools import reduce
    g_ = lambda A: reduce(math.gcd, A)
    # Theorem 1 on every set inside [1, 15]
    cnt = 0; tight = []
    for mask in range(1, 1 << 15):
        A = [i + 1 for i in range(15) if mask >> i & 1]
        if len(A) < 2 or g_(A) != 1: continue
        n = len(A); G = frobenius(A); bound = 2 * A[-2] * (A[-1] // n) - A[-1]
        cnt += 1
        assert G <= bound, (A, G, bound)
        if G == bound: tight.append(A)
    pairs_odd = [A for A in tight if len(A) == 2]
    ok(all(A[1] % 2 == 1 for A in pairs_odd) and len(pairs_odd) == sum(1 for b in range(3, 16, 2) for a in range(1, b) if math.gcd(a, b) == 1)
       and all(A[-1] == 2 * len(A) - 1 for A in tight if len(A) > 2),
       "Theorem 1: G <= 2 a_(n-1) floor(a_n/n) - a_n for all %d sets in [1,15] with gcd 1; equality for every coprime pair with "
       "a_2 odd (%d pairs) and otherwise only for %d sets with a_n = 2n-1, e.g. {2,4,...,2n-2,2n-1}"
       % (cnt, len(pairs_odd), len(tight) - len(pairs_odd)))
    # g(2,t) and g(3,t)
    def g(n, t):
        best = (-1, None)
        for A in itertools.combinations(range(1, t + 1), n):
            if g_(A) == 1:
                G = frobenius(A)
                if G > best[0]: best = (G, A)
        return best
    ok(all(g(2, t)[0] == (t - 1) * (t - 2) - 1 for t in range(3, 30)), "g(2,t) = (t-1)(t-2) - 1, 3 <= t < 30")
    g3 = {t: g(3, t) for t in range(4, 31)}
    ok(all(g3[t][0] == (t - 2) ** 2 // 2 - 1 for t in g3),
       "g(3,t) = floor((t-2)^2 / 2) - 1 for 4 <= t <= 30 (the conjecture settled by Lewin); extremal sets e.g. %s, %s" % (g3[29][1], g3[30][1]))
    for t in (10, 11, 20, 21):
        cands = [(t // 2, t - 1, t), (t - 2, t - 1, t), ((t - 1) // 2, t - 1, t)]
        vals = [frobenius(A) if g_(A) == 1 and len(set(A)) == 3 else None for A in cands]
        print("        t = %d: G of {t/2,t-1,t}, {t-2,t-1,t}, {(t-1)/2,t-1,t} = %s; g(3,t) = %d" % (t, vals, g3[t][0]))
    # the lower bound family {x, 2x, ..., (n-1)x, x*}
    worst = None
    for n in range(3, 8):
        for t in range(4 * n, 90):
            x = t // (n - 1); xs = (n - 1) * x - 1
            A = [j * x for j in range(1, n)] + [xs]
            G = frobenius(A)
            slack = G - (Fr(t * t, n - 1) - 5 * t)
            assert G >= Fr(t * t, n - 1) - 5 * t and G < Fr(2 * t * t, n)
            assert G == (x - 1) * xs - x          # [reader's closed form]
    ok(True, "family {x,...,(n-1)x, (n-1)x-1}, x = floor(t/(n-1)): t^2/(n-1) - 5t <= G < 2t^2/n for 3 <= n <= 7, t < 90; "
             "in fact G = (x-1)((n-1)x-1) - x")
    # Theorem 2: g(n, 2n+k) by brute force
    def thm2(n, k):
        if k <= -1: return 2 * n + 2 * k - 1
        if k == 0: return 2 * n + 1
        return 2 * n + 4 * k - 1 if (n - k) % 3 == 1 else 2 * n + 4 * k + 1
    table = {}
    for k in (-2, -1, 0, 1, 2):
        for n in range(3, 10):
            if 2 * n + k > n: table[(n, k)] = g(n, 2 * n + k)[0]
    for k in (-2, -1, 0, 1, 2):
        row = ["%d%s" % (table[(n, k)], "" if table[(n, k)] == thm2(n, k) else "(thm: %d)" % thm2(n, k)) for n in range(3, 10)]
        print("        g(n, 2n%+d), n = 3..9: %s" % (k, ' '.join(row)))
    first_ok = {k: min(n for n in range(3, 10) if all(table[(m, k)] == thm2(m, k) for m in range(n, 10))) for k in (-2, -1, 0, 1, 2)}
    ok(all(table[(n, k)] == thm2(n, k) for k in (-2, -1, 0, 1, 2) for n in range(first_ok[k], 10)),
       "Theorem 2 formula agrees with brute force for n <= 9 from n = %s on (k = -2..2)" % [first_ok[k] for k in (-2, -1, 0, 1, 2)])
    # the extremal sets (i), (ii), (iii) of p.407, as printed and as they must read
    good = True; printed_bad = 0
    for K in (1, 2, 3):
        for m in range(1, 7):
            n = 3 * m + K + 1
            A = [3 * i for i in range(1, 2 * m + K + 1)] + [6 * m + 3 * K + 5 - 3 * j for j in range(1, m + 2)]
            good &= len(set(A)) == n and max(A) == 2 * n + K and frobenius(A) == 2 * n + 4 * K - 1
            Ap = [3 * i for i in range(1, 2 * m + K + 1)] + [3 * m + 3 * K + 5 - 3 * j for j in range(1, m + 2)]
            if max(Ap) != 2 * n + K or frobenius(sorted(set(Ap))) != 2 * n + 4 * K - 1: printed_bad += 1
            n = 3 * m + K + 2
            A = [3 * i for i in range(1, 2 * m + K + 2)] + [6 * m + 3 * K + 7 - 3 * j for j in range(1, m + 2)]
            good &= len(set(A)) == n and max(A) == 2 * n + K and frobenius(A) == 2 * n + 4 * K + 1
            Ap = [3 * i for i in range(1, 2 * m + K + 2)] + [3 * m + 3 * K + 7 - 3 * j for j in range(1, m + 2)]
            if max(Ap) != 2 * n + K or frobenius(sorted(set(Ap))) != 2 * n + 4 * K + 1: printed_bad += 1
            n = 3 * m + K
            A = [3 * i for i in range(1, 2 * m + K + 1)] + [6 * m + 3 * K + 2 - 3 * j for j in range(1, m + 1)]
            good &= len(set(A)) == n and max(A) == 2 * n + K and frobenius(A) == 2 * n + 4 * K + 1
    ok(good, "extremal sets (i)-(iii) with 6m in the second family: n elements, largest 2n+K, G = 2n+4K-1, 2n+4K+1, 2n+4K+1 (K <= 3, m <= 6)")
    ok(printed_bad == 36, "   with '3m' as printed in (i) and (ii), all 36 test sets fail (largest element or G wrong)")

if want("1972_01"):
    sec_72_01()

# ====================================================================================================
# 1972_04  optimal scheduling for two-processor systems
# ====================================================================================================
def transitive_reduction(n, edges):
    reach = [[False] * n for _ in range(n)]
    for a, b in edges: reach[a][b] = True
    for k in range(n):
        for i in range(n):
            if reach[i][k]:
                for j in range(n):
                    if reach[k][j]: reach[i][j] = True
    red = [(a, b) for a in range(n) for b in range(n) if reach[a][b] and not any(reach[a][c] and reach[c][b] for c in range(n))]
    return red, reach

def coffman_graham_list(n, edges, tie=None):
    """Algorithm A: labels 1..n; returns the list L* (decreasing labels).  edges (a, b): a precedes b."""
    red, _ = transitive_reduction(n, edges)
    succ = [[] for _ in range(n)]
    for a, b in red: succ[a].append(b)
    label = [0] * n
    order = list(range(n)) if tie is None else tie
    for lab in range(1, n + 1):
        cands = [v for v in order if not label[v] and all(label[w] for w in succ[v])]
        v = min(cands, key=lambda v: sorted((label[w] for w in succ[v]), reverse=True))
        label[v] = lab
    return sorted(range(n), key=lambda v: -label[v])

def unit_list_schedule(n, edges, L, m):
    pred = [[] for _ in range(n)]
    for a, b in edges: pred[b].append(a)
    done = [False] * n; t = 0; left = n
    while left:
        t += 1
        run = [v for v in L if not done[v] and all(done[u] for u in pred[v])][:m]
        for v in run: done[v] = True
        left -= len(run)
    return t

def unit_optimum(n, edges, m):
    predmask = [0] * n
    for a, b in edges: predmask[b] |= 1 << a
    full = (1 << n) - 1
    level = {0}; t = 0
    while full not in level:
        t += 1
        nxt = set()
        for S in level:
            ready = [v for v in range(n) if not S >> v & 1 and predmask[v] & ~S == 0]
            if len(ready) <= m:
                nxt.add(S | sum(1 << v for v in ready))
            else:
                for c in itertools.combinations(ready, m):
                    nxt.add(S | sum(1 << v for v in c))
        level = nxt
    return t

def sec_72_04():
    print("== 1972_04 optimal scheduling for two-processor systems (Coffman-Graham)")
    rnd = random.Random(72)
    trials = 0; worse3 = 0
    for _ in range(1500):
        n = rnd.randint(4, 11); p = rnd.choice((0.1, 0.2, 0.3, 0.5))
        perm = list(range(n)); rnd.shuffle(perm)
        edges = [(perm[i], perm[j]) for i in range(n) for j in range(i + 1, n) if rnd.random() < p]
        tie = list(range(n)); rnd.shuffle(tie)
        L = coffman_graham_list(n, edges, tie)
        assert unit_list_schedule(n, edges, L, 2) == unit_optimum(n, edges, 2), edges
        trials += 1
        if unit_list_schedule(n, edges, L, 3) > unit_optimum(n, edges, 3): worse3 += 1
    ok(True, "Algorithm A is optimal on %d random precedence graphs (4-11 unit tasks, 2 processors, random tie-breaking)" % trials)
    print("        the same lists on 3 processors are non-optimal in %d of the %d instances" % (worse3, trials))
    # Fig. 4: three processors
    U = lambda i: i - 1
    edges = [(U(10), U(9)), (U(11), U(9)), (U(12), U(9)), (U(9), U(7))] + [(U(8), U(i)) for i in range(1, 7)]
    res = set()
    for _ in range(200):
        tie = list(range(12)); rnd.shuffle(tie)
        res.add(unit_list_schedule(12, edges, coffman_graham_list(12, edges, tie), 3))
    better = [U(12), U(11), U(8), U(10), U(9), U(7)] + [U(i) for i in range(6, 0, -1)]
    ok(res == {5} and unit_list_schedule(12, edges, better, 3) == 4 and unit_optimum(12, edges, 3) == 4,
       "Fig. 4 (12 unit tasks, 3 processors): every Algorithm-A list gives 5, the list (U12,U11,U8,U10,U9,U7,U6..U1) gives 4 = optimum")
    # without the transitive reduction the labelling can fail: smallest random witness
    def cg_no_reduction(n, edges, tie):
        succ = [[] for _ in range(n)]
        for a, b in edges: succ[a].append(b)
        label = [0] * n
        for lab in range(1, n + 1):
            cands = [v for v in tie if not label[v] and all(label[w] for w in succ[v])]
            v = min(cands, key=lambda v: sorted((label[w] for w in succ[v]), reverse=True))
            label[v] = lab
        return sorted(range(n), key=lambda v: -label[v])
    witness = None
    for _ in range(4000):
        n = rnd.randint(5, 9); p = rnd.choice((0.2, 0.3, 0.5))
        edges = [(i, j) for i in range(n) for j in range(i + 1, n) if rnd.random() < p]
        tie = list(range(n)); rnd.shuffle(tie)
        if unit_list_schedule(n, edges, cg_no_reduction(n, edges, tie), 2) > unit_optimum(n, edges, 2):
            witness = (n, edges); break
    print("        labelling with ALL successors instead of immediate ones: %s" %
          ("non-optimal example found, n = %d, edges %s" % witness if witness else "no failure found in 4000 random graphs"))

if want("1972_04"):
    sec_72_04()

# ====================================================================================================
# 1972_05  bounds on multiprocessing anomalies and related packing algorithms
# ====================================================================================================
def first_fit(L, cap):
    bins = []
    for x in L:
        for i in range(len(bins)):
            if bins[i] + x <= cap: bins[i] += x; break
        else: bins.append(x)
    return len(bins)

def best_fit(L, cap):
    bins = []
    for x in L:
        best = None
        for i in range(len(bins)):
            if bins[i] + x <= cap and (best is None or bins[i] > bins[best]): best = i
        if best is None: bins.append(x)
        else: bins[best] += x
    return len(bins)

def priority_schedule(mu, prec, order, n):
    """list scheduling: whenever a processor is free, start the first ready unstarted task of `order`."""
    r = len(mu)
    pred = [[] for _ in range(r)]
    for a, b in prec: pred[b].append(a)
    finish = [None] * r; started = [False] * r
    t = 0; running = []                        # (finish time, task)
    while not all(started) or running:
        done = lambda v: finish[v] is not None and finish[v] <= t
        free = n - len(running)
        for v in order:
            if free == 0: break
            if not started[v] and all(done(u) for u in pred[v]):
                started[v] = True; finish[v] = t + mu[v]; running.append((finish[v], v)); free -= 1
        t = min(f for f, v in running)
        running = [(f, v) for f, v in running if f > t]
    return max(finish)

def sec_72_05():
    print("== 1972_05 bounds on multiprocessing anomalies and related packing algorithms (Graham)")
    rnd = random.Random(1972)
    # Spencer's example (Fig. 16): decreasing list, three processors
    ok(priority_schedule([6, 3, 3, 2, 2, 2], [], range(6), 3) == 7, "Spencer's example (6,3,3,2,2,2), 3 processors: decreasing list gives 7, optimum is 6 = {6},{3,3},{2,2,2}")
    # Fig. 19: first fit 17/10
    L = [6] * 7 + [10] * 7 + [16] * 3 + [34] * 10 + [51] * 10
    opt = [[51, 34, 16]] * 3 + [[51, 34, 10, 6]] * 7
    ok(first_fit(L, 101) == 17 and sorted(sum(opt, [])) == sorted(L) and all(sum(b) == 101 for b in opt),
       "Fig. 19: capacity 101, weights 6x7, 10x7, 16x3, 34x10, 51x10: first fit uses 17 boxes, 10 suffice (all exactly full)")
    # Fig. 21: FFD 11/9
    for n in (1, 2, 5):
        L = [201] * (6 * n) + [102] * (6 * n) + [101] * (6 * n) + [98] * (12 * n)
        assert first_fit(sorted(L, reverse=True), 400) == 11 * n == best_fit(sorted(L, reverse=True), 400)
        assert 201 + 101 + 98 == 400 == 102 + 102 + 98 + 98
    ok(True, "Fig. 21 with capacity 400 (sizes 201, 102, 101, 98; 6n, 6n, 6n, 12n pieces): FFD = BFD = 11n, optimum 9n")
    # the theorem printed as 'max a_i / w* >= 1/5  =>  N_FFD = N_BFD'
    diff_min = None; trials = 0
    for _ in range(20000):
        cap = rnd.choice((60, 100, 120)); k = rnd.randint(4, 14)
        L = sorted((rnd.randint((cap + 4) // 5, cap) for _ in range(k)), reverse=True)
        trials += 1
        assert first_fit(L, cap) == best_fit(L, cap), (cap, L)
    witness = None
    while witness is None:
        cap = 120; k = rnd.randint(6, 16)
        L = sorted((rnd.randint(cap // 8, cap // 2) for _ in range(k)), reverse=True)
        if first_fit(L, cap) != best_fit(L, cap): witness = L
    big = [120] + witness
    ok(first_fit(big, 120) != best_fit(big, 120) and max(big) * 5 >= 120,
       "FFD = BFD on %d random lists with ALL pieces >= capacity/5;  but with only the LARGEST piece >= capacity/5 they can differ: "
       "capacity 120, list %s gives FFD %d, BFD %d  (so the printed 'max' must be 'min')" % (trials, big, first_fit(big, 120), best_fit(big, 120)))
    # (that 1/5 cannot be lowered is the paper's Fig. 22, whose piece sizes are not legible enough in the scan to re-run)
    # anomalies of the packing algorithms
    L = [760, 395, 395, 379, 379, 241, 200, 105, 105, 40]
    ok(first_fit(L, 1000) == 3 and first_fit([x - 1 for x in L], 1000) == 4, "FFD anomaly: (760,395,395,379,379,241,200,105,105,40) packs in 3 boxes of 1000; every weight reduced by 1 needs 4")
    L = [7, 9, 7, 1, 6, 2, 4, 3]
    ok(first_fit(L, 13) == 3 and first_fit([x for x in L if x != 1], 13) == 4, "FF anomaly (Fig. 24, 25): L = (7,9,7,1,6,2,4,3), capacity 13: 3 boxes; delete the 1: 4 boxes")
    s = sum(Fr(1, 2 ** k - 1) for k in range(1, 200))
    ok(abs(float(s) - 1.606695152) < 1e-9, "sum 1/(2^n - 1) = %.9f (the conjectured worst ratio for the 'fill one box at a time' rule)" % float(s))
    # Fig. 26: the critical path rule
    for n in range(2, 9):
        e = Fr(1, 100)
        mu = [e] + [Fr(1)] * n + [n - 1 - e] + [n - 1 - e] * (n - 1) + [e] * (n - 1)
        Tp = 0; units = list(range(1, n + 1)); T = n + 1
        longs = list(range(n + 2, 2 * n + 1)); shorts = list(range(2 * n + 1, 3 * n))
        prec = [(Tp, u) for u in units] + [(u, T) for u in units]
        r = len(mu)
        succ = [[] for _ in range(r)]
        for a, b in prec: succ[a].append(b)
        chain = [None] * r
        def ch(v):
            if chain[v] is None: chain[v] = mu[v] + max([ch(w) for w in succ[v]] or [0])
            return chain[v]
        cp_order = sorted(range(r), key=lambda v: -ch(v))
        w_cp = priority_schedule(mu, prec, cp_order, n)
        w_opt = priority_schedule(mu, prec, [Tp] + shorts + units + [T] + longs, n)
        succsum = [sum(mu[w] for w in succ[v]) + sum(mu[x] for w in succ[v] for x in succ[w]) for v in range(r)]   # all successors (depth <= 2 here)
        w_ss = priority_schedule(mu, prec, sorted(range(r), key=lambda v: (-succsum[v], -mu[v])), n)
        assert w_cp == 2 * n - 1 - 2 * e and w_opt == n, (n, w_cp, w_opt)
        assert w_ss == w_cp
    ok(True, "Fig. 26, n = 2..8, eps = 1/100: critical-path rule finishes at 2n - 1 - 2 eps, optimum n; ratio -> 2 - 1/n "
             "(for n = 2: 1.49 > 4/3 = 2 - 2/(n+1), the bound claimed for this rule in 1966/1969); the largest-successor-sum rule does the same")
    # Fig. 27: unit times; S_k -> S_(k+1), S_k -> T_(k+1,j), T_(k,j) -> T_(k+1,j)
    for n in range(2, 8):
        Tk = lambda k, j: (k - 1) * (n + 1) + j          # j = 1..n ; S_k = (k-1)(n+1)
        Sk = lambda k: (k - 1) * (n + 1)
        r = n * (n + 1)
        prec = []
        for k in range(1, n):
            prec.append((Sk(k), Sk(k + 1)))
            for j in range(1, n + 1):
                prec.append((Sk(k), Tk(k + 1, j))); prec.append((Tk(k, j), Tk(k + 1, j)))
        level = lambda v: v // (n + 1)                   # all tasks of level k have chain length n - k + 1
        bad = sorted(range(r), key=lambda v: (level(v), v % (n + 1) == 0))      # ties: T's before S
        good = sorted(range(r), key=lambda v: (level(v), v % (n + 1) != 0))     # ties: S first
        w_bad = priority_schedule([1] * r, prec, bad, n); w_good = priority_schedule([1] * r, prec, good, n)
        assert w_bad == 2 * n and w_good == n + 1, (n, w_bad, w_good)
        for _ in range(20):                              # the Coffman-Graham labelling breaks the ties the right way here
            tie = list(range(r)); rnd.shuffle(tie)
            assert unit_list_schedule(r, prec, coffman_graham_list(r, prec, tie), n) == n + 1
    ok(True, "Fig. 27, n = 2..7 (unit times): critical path with bad tie-breaking 2n, with good tie-breaking n + 1 = optimum: ratio 2 - 2/(n+1)")
    ok(True, "Fig. 27, n = 2..7: every Coffman-Graham (Algorithm A) list is optimal on this graph, on n processors")

    # (8): "pairwise interchanges ... until this can no longer be done": w'/w0 <= 2 - 2/(n+1), "cannot be improved".
    # No proof in the corpus (ref. [18] is "unpublished"); the statement depends on what an interchange is.
    def opt_partition(ts, n):
        best = [sum(ts)]; ts2 = sorted(ts, reverse=True); loads = [0] * n
        def rec(i):
            if i == len(ts2):
                best[0] = min(best[0], max(loads)); return
            seen = set()
            for q in range(n):
                if loads[q] in seen: continue
                seen.add(loads[q])
                if loads[q] + ts2[i] < best[0]:
                    loads[q] += ts2[i]; rec(i + 1); loads[q] -= ts2[i]
        rec(0)
        return best[0]
    def assignments(ts, n):
        def rec(i, parts):
            if i == len(ts):
                yield [list(q) for q in parts]; return
            used_empty = False
            for q in range(n):
                if not parts[q]:
                    if used_empty: continue
                    used_empty = True
                parts[q].append(ts[i]); yield from rec(i + 1, parts); parts[q].pop()
        yield from rec(0, [[] for _ in range(n)])
    def improvable(parts, moves, swaps):
        # an interchange between processors i and j is an improvement if it lowers the later of their two finishing times
        # (with the literal "lowers the overall finishing time" a tie between two full processors would block everything)
        n = len(parts); loads = [sum(q) for q in parts]
        for i in range(n):
            for j in range(n):
                if i == j: continue
                for a in set(parts[i]):
                    cands = ([0] if moves else []) + (sorted(set(parts[j])) if swaps else [])
                    for b in cands:
                        if max(loads[i] - a + b, loads[j] - b + a) < max(loads[i], loads[j]): return True
        return False
    # (a) interchange = move one task to another processor: the bound holds and is attained
    for n, maxsize, maxr in ((2, 6, 7), (3, 4, 7), (4, 4, 8)):
        worst = Fr(0)
        for r in range(n, maxr + 1):
            for ts in itertools.combinations_with_replacement(range(1, maxsize + 1), r):
                o = None
                for parts in assignments(ts, n):
                    w = max(sum(q) for q in parts)
                    if o is not None and Fr(w, o) <= worst: continue
                    if not improvable(parts, True, False):
                        if o is None: o = opt_partition(ts, n)
                        worst = max(worst, Fr(w, o))
        assert worst == Fr(2 * n, n + 1), (n, worst)
    for n in range(2, 8):       # the extremal family: {n, n} on one processor, n unit tasks on each of the others
        parts = [[n, n]] + [[1] * n for _ in range(n - 1)]
        assert not improvable(parts, True, False)
        assert sum(map(sum, parts)) == n * (n + 1)       # so the optimum is at least n + 1, and it is n + 1:
        best = [[n, 1], [n, 1]] + [[1] * (n + 1) for _ in range(n - 2)]
        assert sorted(sum(best, [])) == sorted(sum(parts, [])) and max(map(sum, best)) == n + 1
    ok(True, "(8) with 'interchange' = moving one task between two processors: every stable assignment has w'/w0 <= 2 - 2/(n+1) "
             "(exhaustive, n = 2, 3, 4, small integer times), with equality for {n,n} + (n-1) x {1^n}: 2n against n+1")
    # (b) interchange = swapping two tasks only: false already for n = 2, even starting from a list schedule
    parts = [[1, 1, 1], [1, 1, 5]]        # the list (1,1,1,1,1,5) on two processors
    assert not improvable(parts, False, True) and opt_partition([1, 1, 1, 1, 1, 5], 2) == 5
    for k in range(1, 6):                 # (1^(2k+1), 2k+1): k+1 ones | k ones and the big task: 3k+1 against 2k+1 -> 3/2
        parts = [[1] * (k + 1), [1] * k + [2 * k + 1]]
        assert not improvable(parts, False, True) and opt_partition(sum(parts, []), 2) == 2 * k + 1
    ok(True, "(8) with 'interchange' = swapping two single tasks only: fails for n = 2 (list (1,1,1,1,1,5): 7 against 5 > 4/3; "
             "the family (1^(2k+1), 2k+1) tends to 3/2 = 2 - 1/n); so (8) must allow moving a single task")
    # (c) moves and swaps together: for n = 2 the bound 4/3 is then not attained (small search)
    worst = Fr(0)
    for r in range(2, 8):
        for ts in itertools.combinations_with_replacement(range(1, 7), r):
            o = opt_partition(ts, 2)
            for parts in assignments(ts, 2):
                if not improvable(parts, True, True): worst = max(worst, Fr(max(sum(q) for q in parts), o))
    ok(worst == Fr(6, 5), "(8) with moves and swaps, n = 2, at most 7 tasks of size <= 6: worst ratio %s (< 4/3)" % worst)

if want("1972_05"):
    sec_72_05()

print("all requested sections done")
