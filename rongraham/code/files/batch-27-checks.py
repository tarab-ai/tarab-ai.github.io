#!/usr/bin/env python3
"""Batch 27 reader computations (1997-99). Plain python3, standard library only.

Run all default checks:      python3 batch-27-checks.py
Run one block:               python3 batch-27-checks.py 97_02
Long optional runs (not default):
    python3 batch-27-checks.py curved7   # curved hexagonal packings for k=7 (720 placements, ~15 s)
    python3 batch-27-checks.py s5        # generating-triple graph of S_5 (1.4M vertices, several minutes)
"""
import sys, math, cmath, itertools, random
from fractions import Fraction
from math import comb, sqrt, pi, sin, gcd

def close(a, b, tol=1e-9):
    return abs(a - b) <= tol * max(1.0, abs(a), abs(b))

# ---------------------------------------------------------------- 1997_01
def check_97_01():
    """Steiner ratio for the dual norm.
    (a) Theorem 4.1's proof needs: maximal outerplanar graphs (= triangulations of a
        convex polygon, up to rotation/reflection) are unique for n<=5. Count them:
        n=3..8 -> 1,1,1,3,4,12. So the method stops exactly at n=6.
    (b) The L_p counterexample of p.263: no proportional distance-preserving
        duality, the two ratios differ for 1<p<2."""
    def triangulations(n):
        # triangulations of convex n-gon as sets of diagonals
        def tri(vs):
            if len(vs) < 3: return [frozenset()]
            if len(vs) == 3: return [frozenset()]
            a, b = vs[0], vs[-1]
            out = []
            for i in range(1, len(vs) - 1):
                c = vs[i]
                left = tri(vs[:i + 1]); right = tri(vs[i:])
                extra = set()
                if i > 1: extra.add(frozenset((a, c)))
                if i < len(vs) - 2: extra.add(frozenset((c, b)))
                for L in left:
                    for R in right:
                        out.append(frozenset(L | R | extra))
            return out
        return set(tri(list(range(n))))
    def canon(T, n):
        forms = []
        for r in range(n):
            for s in (1, -1):
                forms.append(tuple(sorted(tuple(sorted(((s * x + r) % n) for x in d)) for d in T)))
        return min(forms)
    counts = []
    for n in range(3, 9):
        Ts = triangulations(n)
        counts.append(len({canon(T, n) for T in Ts}))
    assert counts == [1, 1, 1, 3, 4, 12], counts
    # (b) L_p example
    for p in (1.2, 1.5, 1.8):
        q = p / (p - 1)
        nrm = lambda v, s: (abs(v[0]) ** s + abs(v[1]) ** s) ** (1 / s)
        x, y = (1, 0), (0, 1)
        z = (0.5 ** (1 / p), 0.5 ** (1 / p)); zs = (0.5 ** (1 / q), 0.5 ** (1 / q))
        r1 = nrm((x[0] - y[0], x[1] - y[1]), p) / nrm((x[0] - y[0], x[1] - y[1]), q)
        r2 = nrm((x[0] - z[0], x[1] - z[1]), p) / nrm((x[0] - zs[0], x[1] - zs[1]), q)
        assert abs(r1 - r2) > 1e-3
    print("97_01 ok: triangulation types n=3..8:", counts)

# ---------------------------------------------------------------- 1997_02
def curved_build(k, choices):
    """Outside-in construction of a curved hexagonal packing of h(k)=3k(k+1)+1 unit
    disks (the referee's method, p.184): outer layer = 6k disks equally spaced on the
    circle of radius P=1/(2 sin(pi/6k)); each inner layer starts with a disk in one of
    the gaps of the previous layer and is rolled clockwise, every disk touching the
    previous one and the outer layer. choices[l] = start gap for layer l (l=k-2..1)."""
    R = 1 / (2 * sin(pi / (6 * k)))
    outer = [R * cmath.exp(2j * pi * j / (6 * k)) for j in range(6 * k)]
    layers = {k: outer}; allpts = list(outer); closures = []
    for l in range(k - 1, 0, -1):
        O = layers[l + 1]; m = len(O)
        s = 0 if l == k - 1 else choices[l]
        a, b = O[s % m], O[(s + 1) % m]
        mid = (a + b) / 2; h = sqrt(max(0, 1 - abs(a - b) ** 2 / 4)); u = (b - a) / abs(b - a) * 1j
        ring = [min((mid + h * u, mid - h * u), key=abs)]
        while len(ring) < 6 * l:
            c = ring[-1]; best = None
            for o in O:
                d = abs(o - c)
                if d > 2 - 1e-12 or d < 1e-9: continue
                mid = (o + c) / 2; h = sqrt(max(0, 1 - d * d / 4)); u = (o - c) / d * 1j
                for y in (mid + h * u, mid - h * u):
                    if abs(y) >= abs(o): continue
                    if any(abs(y - p) < 1 - 1e-9 for p in O): continue
                    if any(abs(y - p) < 1 - 1e-9 for p in ring[:-1]): continue
                    rot = (cmath.phase(c) - cmath.phase(y - c)) % (2 * pi)
                    if rot < 1e-9: continue
                    if best is None or rot < best[0]: best = (rot, y)
            if best is None: return None
            ring.append(best[1])
        closures.append(abs(ring[-1] - ring[0]))
        layers[l] = ring; allpts += ring
    allpts.append(0j)
    mind = min(abs(p - q) for p, q in itertools.combinations(allpts, 2))
    c1 = min(abs(p) for p in layers[1])
    return allpts, mind, c1, closures

def curved_classes(k):
    def canon(pts, refl):
        forms = []
        for r in range(6 * k):
            w = cmath.exp(2j * pi * r / (6 * k))
            for f in ((False, True) if refl else (False,)):
                q = [(p.conjugate() if f else p) * w for p in pts]
                forms.append(tuple(sorted((round(z.real, 6) + 0.0, round(z.imag, 6) + 0.0) for z in q)))
        return min(forms)
    rot, full, n = set(), set(), 0
    for ch in itertools.product(*[range(l + 1) for l in range(1, k - 1)]):
        pts, mind, c1, cl = curved_build(k, {l: ch[l - 1] for l in range(1, k - 1)})
        assert close(mind, 1.0, 1e-8) and close(c1, 1.0, 1e-8), (k, ch, mind, c1)
        assert all(close(x, 1.0, 1e-7) for x in cl), (k, ch, cl)   # every ring closes up in contact
        n += 1; rot.add(canon(pts, False)); full.add(canon(pts, True))
    return n, len(rot), len(full)

def check_97_02(kmax=6):
    """Curved hexagonal packings. (a) D/d = 1 + 1/sin(pi/6k), density = h(k)(d/D)^2,
    agree with every printed value; limit pi^2/12 = (pi/(2 sqrt3))^2.
    (b) The outside-in construction gives, for every one of the (k-1)! start choices,
    a valid packing (min distance exactly 1, central disk touching layer 1); these
    fall into exactly (k-1)! classes under rotation and (k-1)!/2 under congruence,
    i.e. the authors' unproved count m(k) = max((k-1)!/2,1), and every packing is
    chiral for k>=3 (as the 1995 preprint says)."""
    printed = {1: (3.00000000000000, 0.77777777777778), 2: (4.8637033051563, 0.80319214461341),
               3: (6.7587704831436, 0.80996513779820), 4: (8.6612975755404, 0.81313735972642),
               5: (10.566772233506, 0.81499829406214), 6: (12.473713245670, 0.81622935362082),
               7: (14.381489999655, 0.81710701192903), 8: (16.289788298679, 0.81776562948873),
               13: (25.834885197829, 0.81954773488724)}
    for k, (Dd, den) in printed.items():
        h = 3 * k * (k + 1) + 1; D = 1 + 1 / sin(pi / (6 * k))
        assert abs(D - Dd) < 2e-12 * Dd and abs(h / D ** 2 - den) < 1e-13, k
    k = 10 ** 5; D = 1 + 1 / sin(pi / (6 * k))
    assert abs((3 * k * (k + 1) + 1) / D ** 2 - pi ** 2 / 12) < 1e-4
    assert close(pi ** 2 / 12, (pi / (2 * sqrt(3))) ** 2)
    # h(k)-1 packings for k=1,2 have the same D/d as h(k): 1998_01 table d(18)=d(19)=2 sin(pi/12)
    res = {}
    for k in range(2, kmax + 1):
        n, r, f = curved_classes(k)
        assert n == math.factorial(k - 1) and r == n and f == max(n // 2, 1), (k, n, r, f)
        res[k] = f
    print("97_02 ok: congruence classes of curved hexagonal packings", res)

# ---------------------------------------------------------------- 1997_03
def check_97_03():
    """Patterns in disk packings. (a) formulas (2) and (3) for n_p(k) agree; Fig.5.1 is
    n_5(3)=256. (b) formula (1) gives sqrt(3)/8 = 0.2165063509461 at k=7,p=4,alpha=pi/6,
    and the two hexagonal extremes at alpha=0, pi/3. (c) the torus ratios sqrt(1-1/9409)
    (112 rows of 97) and sqrt(49/48)=1.01036 (8 columns of 7) are exact. (d) printed
    triangle densities converted to point-spreading distances d(n) in a unit triangle:
    d(16)=0.21623 <= 1967_01's d_15 = 1/(1+2 sqrt3)=0.22401 (box-principle duality)."""
    D = lambda m: m * (m + 1) // 2 if m >= 0 else 0
    for p in range(0, 12):
        for k in range(1, 12):
            assert D((k + 1) * p - 1) + (2 * p + 1) * D(k) == D((k + 1) * (p + 1) - 2) + k
    assert D(4 * 6 - 2) + 3 == 256
    f = lambda k, p, a: ((k - 1) * sqrt(3) / 2 + 1 + sin(a)) / ((k + 2 * math.cos(a) - 1) * p)
    assert close(f(7, 4, pi / 6), sqrt(3) / 8) and close(f(7, 4, pi / 6), 0.2165063509461, 1e-12)
    # alpha = pi/3: k+1 rows of pk disks; alpha = 0: k rows of p(k+1) disks (unit disks, walls)
    assert close(f(7, 4, pi / 3), (1 + 7 * sqrt(3) / 2) / (7 * 4))
    assert close(f(7, 4, 0), (1 + 6 * sqrt(3) / 2) / (8 * 4))
    assert close(sqrt(1 - 1 / 9409), 112 * sqrt(3) / 2 / 97) and close(sqrt(1 - 1 / 9409), 0.9999468579779, 1e-12)
    assert close(7 / (8 * sqrt(3) / 2), sqrt(49 / 48)) and abs(sqrt(49 / 48) - 1.01036) < 1e-5
    def spread(n, den):   # disks of diameter dl in a unit triangle -> d(n)
        dl = sqrt(den * sqrt(3) / (n * pi)); return dl / (1 - sqrt(3) * dl)
    d16 = spread(16, 0.718174807623)
    assert 0.2162 < d16 < 0.2163 and d16 < 1 / (1 + 2 * sqrt(3))
    d67a, d67b = spread(67, 0.811959863130), spread(67, 0.811951836945)
    assert d67a > d67b
    print("97_03 ok: d(16)=%.6f, d(67)=%.8f (best) vs %.8f (t67b)" % (d16, d67a, d67b))

# ---------------------------------------------------------------- 1997_04
def check_97_04():
    """Euclidean Ramsey chapter. Moser spindle: 7 points, 11 unit distances, no proper
    3-colouring. W(m) table vs the two $1000 conjectures (tower; 2^{m^2}); Berlekamp
    W(p+1) >= p 2^p consistent with W(3)=9, W(4)=35."""
    s3 = sqrt(3)
    A = 0j; B = complex(s3 / 2, 0.5); C = complex(s3 / 2, -0.5); Dp = complex(s3, 0)
    th = 2 * math.asin(1 / (2 * s3))   # rotate rhombus so the far tips are 1 apart
    rot = cmath.exp(1j * th)
    E, F, G = B * rot, C * rot, Dp * rot
    P = [A, B, C, Dp, E, F, G]
    edges = [(i, j) for i, j in itertools.combinations(range(7), 2) if close(abs(P[i] - P[j]), 1.0, 1e-9)]
    assert len(edges) == 11, len(edges)
    assert not any(all(c[i] != c[j] for i, j in edges) for c in itertools.product(range(3), repeat=7))
    W = {1: 1, 2: 3, 3: 9, 4: 35, 5: 178}
    tower = lambda m: 2 if m == 1 else 2 ** tower(m - 1)
    for m in (1, 2, 3, 4): assert W[m] <= tower(m)
    for m in W: assert W[m] <= 2 ** (m * m)
    for p in (2, 3): assert W[p + 1] >= p * 2 ** p
    print("97_04 ok: Moser spindle 11 edges, chromatic number > 3; W(m)<=2^(m^2) for m<=5")

# ---------------------------------------------------------------- 1997_05 / 1997_06
def tridiag_eigs(a, b):
    """all eigenvalues of symmetric tridiagonal (diag a, offdiag b) by Sturm bisection."""
    n = len(a)
    lo = min(a[i] - (abs(b[i - 1]) if i > 0 else 0) - (abs(b[i]) if i < n - 1 else 0) for i in range(n))
    hi = max(a[i] + (abs(b[i - 1]) if i > 0 else 0) + (abs(b[i]) if i < n - 1 else 0) for i in range(n))
    def count_below(x):
        c, d = 0, 1.0
        for i in range(n):
            d = a[i] - x - (b[i - 1] ** 2 / d if i > 0 else 0)
            if d == 0: d = 1e-300
            if d < 0: c += 1
        return c
    out = []
    for k in range(n):
        l, h = lo, hi
        for _ in range(200):
            m = (l + h) / 2
            if count_below(m) > k: h = m
            else: l = m
        out.append((l + h) / 2)
    return out

def aldous_blocks(n):
    """Spectrum of the Aldous cube walk (x_i <- x_i + x_j) on Q_n minus 0 via the
    blocks P_j of 1997_06 eq.(12): P_j(k,k)=1-k/n, P_j(k,k+1)=k sqrt((k-j+1)(n-k-j))/(n(n-1)),
    j<=k<=n-j, with k=0 removed for j=0 (punctured cube)."""
    blocks = []
    for j in range(0, n // 2 + 1):
        ks = list(range(max(j, 1), n - j + 1))
        a = [1 - k / n for k in ks]
        b = [k * sqrt((k - j + 1) * (n - k - j)) / (n * (n - 1)) for k in ks[:-1]]
        blocks.append((j, tridiag_eigs(a, b) if ks else []))
    return blocks

def lazy_gap_bruteforce(states, moves, iters=4000, seed=1):
    """1 - second largest eigenvalue of the (symmetric, regular) walk P, by power
    iteration on (I+P)/2 orthogonal to constants."""
    idx = {s: i for i, s in enumerate(states)}; N = len(states)
    nbr = [[idx[t] for t in moves(s)] for s in states]
    rnd = random.Random(seed); v = [rnd.random() - 0.5 for _ in range(N)]
    mu = 0
    for _ in range(iters):
        m = sum(v) / N; v = [x - m for x in v]
        w = [0.5 * v[i] + 0.5 * sum(v[t] for t in nbr[i]) / len(nbr[i]) for i in range(N)]
        nw = sqrt(sum(x * x for x in w)); nv = sqrt(sum(x * x for x in v))
        mu = nw / nv; v = [x / nw for x in w]
    return 2 * (1 - mu)

def check_97_06():
    """Stratified walks. (a) f^(k)=1/(k+1)-2/(n+1) satisfies eq.(18) exactly, so the
    comparison path has lambda^_1 = 1/n. (b) the blocks P_j reproduce the brute-force
    spectral gap of the Aldous walk for n<=7; (c) lambda_1(P_0') >= (n+1)/(3n(n-1))
    (eq.31) and the gap of the whole walk is attained in P_0 for 3<=n<=40; n*gap -> ~1/2?
    (printed); (d) the row-sum bound (33) s(k,i) <= 1-k/(2n)."""
    for n in range(4, 30):
        d = lambda k: Fraction(n * n * (n * n - 1), n - 3) if k == 1 else Fraction(n * (n + 1) * comb(n, k))
        w = lambda k: Fraction((k + 2) * (n - k) * comb(n, k)) if 1 <= k <= n - 1 else Fraction(0)
        f = lambda k: Fraction(1, k + 1) - Fraction(2, n + 1)
        for k in range(1, n + 1):
            lhs = Fraction(1, n) * d(k) * f(k)
            rhs = (f(k) - f(k + 1)) * w(k) + (f(k) - f(k - 1)) * w(k - 1)
            assert lhs == rhs, (n, k)
            # comparison constants used for (31): d^_k/d_k >= (n+1)/(n-1), w_k/w^_k >= 1/3
            assert d(k) / (n * (n - 1) * comb(n, k)) >= Fraction(n + 1, n - 1)
            if k <= n - 1: assert Fraction(k * (n - k) * comb(n, k)) / w(k) >= Fraction(1, 3)
    for n in range(3, 8):
        states = [s for s in itertools.product((0, 1), repeat=n) if any(s)]
        def moves(s):
            out = []
            for i in range(n):
                for j in range(n):
                    if i != j:
                        t = list(s); t[i] ^= s[j]; out.append(tuple(t))
            return out
        g_bf = lazy_gap_bruteforce(states, moves, iters=3000)
        eig = sorted(e for _, es in aldous_blocks(n) for e in es)
        assert close(eig[-1], 1.0, 1e-9)
        assert abs((1 - eig[-2]) - g_bf) < 1e-5, (n, 1 - eig[-2], g_bf)
    table = {}
    for n in list(range(3, 41)) + [80, 160]:
        bl = aldous_blocks(n)
        e0 = sorted(bl[0][1]); gap0 = 1 - e0[-2]
        assert gap0 >= (n + 1) / (3 * n * (n - 1)) - 1e-12
        rest = max((max(es) for j, es in bl[1:] if es), default=-1)
        # p.207 says all eigenvalues outside P_0 are "significantly smaller": true only for n>=8;
        # for 3<=n<=7 the spectral gap of the walk is attained in P_1 (still >= 1/(2n), eq.(34)).
        if n >= 8: assert rest < e0[-2]
        else: assert rest > e0[-2]
        for j, es in bl[1:]:
            if es: assert max(es) <= 1 - j / (2 * n) + 1e-12
        table[n] = n * gap0
    # n*gap -> 1 (slowly): the true relaxation time is ~n, three times better than the bound 3n
    assert 0.97 < table[80] < table[160] < 1.0
    print("97_06 ok: n*gap of the Aldous cube walk:", {n: round(table[n], 4) for n in (5, 10, 20, 40, 80, 160)})

def check_97_05():
    """Random walks on generating n-tuples (product replacement). (a) eq.(20): the
    normalized-Laplacian gap of the Cartesian power K_r^n is r/((r-1)n), not the printed
    (r-1)/(r n) (smaller, so the paper's bound stays valid). (b) n*lambda_1 of the walk on
    generating n-tuples for G=Z_3, Z_5, Z_6 stays bounded for small n (evidence for the
    c_r n log n conjecture; the paper proves c_r n^2 log n)."""
    for r, n in ((2, 3), (2, 4), (3, 2), (3, 3), (4, 2)):
        states = list(itertools.product(range(r), repeat=n))
        def moves(s):
            return [s[:i] + (x,) + s[i + 1:] for i in range(n) for x in range(r) if x != s[i]]
        lam = lazy_gap_bruteforce(states, moves, iters=1500)
        # lazy_gap returns gap of P = I - L (normalized Laplacian), i.e. lambda_1
        assert abs(lam - r / ((r - 1) * n)) < 1e-6, (r, n, lam)
        assert (r - 1) / (r * n) < lam
    out = {}
    for m in (3, 5, 6):
        for n in (2, 3, 4):
            if m ** n > 1300: continue
            states = [s for s in itertools.product(range(m), repeat=n) if gcd(gcd(*s), m) == 1] if n > 1 else None
            def moves(s, m=m, n=n):
                res = []
                for i in range(n):
                    for j in range(n):
                        if i != j:
                            for e in (1, -1):
                                t = list(s); t[i] = (s[i] + e * s[j]) % m; res.append(tuple(t))
                return res
            lam = lazy_gap_bruteforce(states, moves, iters=2500)
            out[(m, n)] = round(n * lam, 3)
    print("97_05 ok: K_r^n gap = r/((r-1)n); n*lambda_1 for (Z_m, n):", out)

# ---------------------------------------------------------------- 1998_01
def check_98_01():
    """Circles in a circle: every printed (n, d, density) row satisfies
    density = n (d/2)^2/(1+d/2)^2 to the printed 9 digits; closed forms d = 2 sin(pi/k)
    for the listed (n,k), d(31)=1/sqrt7, d(55)=1/sqrt13; D_n = 1+2/d_n reproduces 1997_02's
    D/d for n=18,19,37,61 and h(k)+-1."""
    rows = """2 2.000000000 0.500000000;3 1.732050808 0.646170928;4 1.414213562 0.686291501;
5 1.175570505 0.685210244;6 1.000000000 0.666666667;7 1.000000000 0.777777778;8 0.867767478 0.732502069;
9 0.765366865 0.689407990;10 0.710978236 0.687797433;11 0.684040287 0.714460109;12 0.660152735 0.739021298;
13 0.618033989 0.724465170;14 0.600884161 0.747252762;15 0.567962868 0.733759381;16 0.553185219 0.751097773;
17 0.527421466 0.740302448;18 0.517638090 0.760918874;19 0.517638090 0.803192145;20 0.485163607 0.762248290;
21 0.470331769 0.761232561;22 0.450478965 0.743480797;23 0.440024233 0.747984753;24 0.429953937 0.751378942;
25 0.420802424 0.755401397;26 0.414235061 0.765434356;27 0.407631028 0.773959740;28 0.398808512 0.773919353;
29 0.389211228 0.769590369;30 0.384782538 0.781006050;31 0.377964473 0.783164386;32 0.368360556 0.774106260;
33 0.364517627 0.784270529;34 0.356445428 0.777947412;35 0.351051420 0.780342492;36 0.348022566 0.790883977;
37 0.347296355 0.809965138;38 0.335464260 0.784024549;39 0.330148274 0.782916696;40 0.326592122 0.788189950;
41 0.319488189 0.777873793;42 0.315119609 0.778132009;43 0.311529156 0.781028893;44 0.307785274 0.782631916;
45 0.304130893 0.784005834;46 0.300743743 0.785985500;47 0.297434477 0.787760508;48 0.294495666 0.790723359;
49 0.290407648 0.787746731;50 0.287872703 0.791602691;51 0.284595948 0.791423233;52 0.282297789 0.795561354;
53 0.278567684 0.792161024;54 0.277624221 0.802313910;55 0.277350098 0.815754986;56 0.270854069 0.796673375;
57 0.268557864 0.798823587;58 0.265796493 0.798150306;59 0.263417848 0.799121719;60 0.261567159 0.802599163;
61 0.261052384 0.813137360;62 0.255435495 0.795231105;63 0.253409898 0.796722906;64 0.251194079 0.796843244;
65 0.249457513 0.799375705"""
    bad = []
    for row in rows.replace("\n", "").split(";"):
        n, d, den = row.split(); n = int(n); d = float(d); den = float(den)
        calc = n * (d / 2) ** 2 / (1 + d / 2) ** 2
        if abs(calc - den) > 5e-9: bad.append((n, calc, den))
    assert not bad, bad
    dl = [(int(r.split()[0]), float(r.split()[1])) for r in rows.replace("\n", "").split(";")]
    eq = [n for (m, a), (n, b) in zip(dl, dl[1:]) if abs(a - b) < 1e-9]
    assert eq == [7, 19], eq      # d_{n-1} = d_n only for n = 7, 19 in Table 1
    for n, k in ((6, 6), (7, 6), (8, 7), (9, 8), (11, 9), (18, 12), (19, 12), (37, 18), (61, 24)):
        dd = dict((int(r.split()[0]), float(r.split()[1])) for r in rows.replace("\n", "").split(";"))
        assert abs(dd[n] - 2 * sin(pi / k)) < 1e-9, n
    assert abs(1 / sqrt(7) - 0.377964473) < 1e-9 and abs(1 / sqrt(13) - 0.277350098) < 1e-9
    D = lambda d: 1 + 2 / d
    assert abs(D(0.517638090) - 4.8637033) < 1e-6 and abs(D(0.347296355) - 6.7587705) < 1e-6
    assert abs(D(0.261052384) - 8.6612976) < 1e-6 and abs(D(0.348022566) - 6.7467538) < 1e-6
    assert abs(D(0.335464260) - 6.9618870) < 1e-6 and abs(D(0.255435495) - 8.8297654) < 1e-6
    print("98_01 ok: all 64 rows of Table 1 self-consistent; closed forms confirmed")

# ---------------------------------------------------------------- 1998_02
def check_98_02():
    """Forced convex n-gons: the bounds in order, and the 1935 cap-cup lemma is sharp for
    small a,b (the Erdos-Szekeres construction is not rebuilt; we only compare numbers)."""
    for n in range(4, 30):
        es = comb(2 * n - 4, n - 2) + 1; cg = comb(2 * n - 4, n - 2)
        kp = comb(2 * n - 4, n - 2) + 7 - 2 * n; tv = comb(2 * n - 5, n - 2) + 2
        low = 2 ** (n - 2) + 1
        assert low <= tv <= kp <= cg < es, n
        assert comb(2 * n - 5, n - 2) == comb(2 * n - 5, n - 3)
    # g(4)=5, g(5)=9 below every upper bound
    assert 5 <= comb(4, 2) and 9 <= comb(6, 3) + 7 - 10
    print("98_02 ok: 2^(n-2)+1 <= TV <= KP <= CG < ES for 4<=n<30")

# ---------------------------------------------------------------- 1999_01
def components(states, moves):
    idx = {s: i for i, s in enumerate(states)}; seen = [-1] * len(states); comps = []
    for i0 in range(len(states)):
        if seen[i0] >= 0: continue
        c = len(comps); seen[i0] = c; stack = [states[i0]]; size = 0
        while stack:
            s = stack.pop(); size += 1
            for t in moves(s):
                j = idx[t]
                if seen[j] < 0: seen[j] = c; stack.append(t)
        comps.append(size)
    return seen, comps

def abelian_check(ms, t):
    """G = Z_m1 x ... x Z_mn with m_n | ... | m_1, generating t-tuples, moves g_i <- g_i +- g_j."""
    n = len(ms)
    elems = list(itertools.product(*[range(m) for m in ms]))
    def gen(tup):
        # subgroup generated: closure under addition
        S = {tuple(0 for _ in ms)}; frontier = list(S)
        while frontier:
            new = []
            for x in frontier:
                for g in tup:
                    y = tuple((a + b) % m for a, b, m in zip(x, g, ms))
                    if y not in S: S.add(y); new.append(y)
            frontier = new
        return len(S) == len(elems)
    states = [tup for tup in itertools.product(elems, repeat=t) if gen(tup)]
    def moves(s):
        out = []
        for i in range(t):
            for j in range(t):
                if i != j:
                    for e in (1, -1):
                        g = tuple((a + e * b) % m for a, b, m in zip(s[i], s[j], ms))
                        out.append(s[:i] + (g,) + s[i + 1:])
        return out
    seen, comps = components(states, moves)
    return states, seen, comps

def det_mod(M, mod):
    n = len(M)
    if n == 1: return M[0][0] % mod
    return sum((-1) ** c * M[0][c] * det_mod([r[:c] + r[c + 1:] for r in M[1:]], mod) for c in range(n)) % mod

def euler_phi(m): return sum(1 for a in range(1, m + 1) if gcd(a, m) == 1)

def check_99_01(s5=False):
    """Graph of generating t-tuples of an abelian group: connected for t>=n+1, phi(m_n)
    equal components for t=n, labelled by det mod m_n; |X| for Z_6 x Z_2, t=2 is 48.
    S_4: |X(S_4,3)| = 10080 and the graph is connected (the paper's conjecture, n=4)."""
    for ms, t in (((6,), 1), ((6,), 2), ((5,), 2), ((4, 2), 2), ((4, 2), 3), ((3, 3), 2), ((3, 3), 3),
                  ((4, 4), 2), ((6, 2), 2), ((2, 2), 2), ((2, 2, 2), 3), ((6, 3), 2)):
        n = len(ms)
        states, seen, comps = abelian_check(ms, t)
        if t >= n + 1:
            assert len(comps) == 1, (ms, t, comps)
        elif t == n:
            mn = ms[-1]
            assert len(comps) == euler_phi(mn) and len(set(comps)) == 1, (ms, t, comps)
            # components = constant det mod m_n
            lab = {}
            for s, c in zip(states, seen):
                dval = det_mod([list(g) for g in s], mn)
                assert gcd(dval, mn) == 1
                lab.setdefault(c, set()).add(dval)
            assert all(len(v) == 1 for v in lab.values())
            assert len({min(v) for v in lab.values()}) == euler_phi(mn)
        if ms == (6, 2) and t == 2: assert len(states) == 48
    # S_4, t = 3
    def perm_group_check(N):
        G = list(itertools.permutations(range(N)))
        mul = lambda p, q: tuple(p[q[i]] for i in range(N))
        inv = lambda p: tuple(sorted(range(N), key=lambda i: p[i]))
        def generates(tup):
            S = {tuple(range(N))}; fr = list(S)
            while fr:
                nw = []
                for x in fr:
                    for g in tup:
                        y = mul(x, g)
                        if y not in S: S.add(y); nw.append(y)
                fr = nw
            return len(S) == len(G)
        states = [tup for tup in itertools.product(G, repeat=3) if generates(tup)]
        def moves(s):
            out = []
            for i in range(3):
                for j in range(3):
                    if i != j:
                        for g in (mul(s[i], s[j]), mul(s[i], inv(s[j]))):
                            out.append(s[:i] + (g,) + s[i + 1:])
            return out
        seen, comps = components(states, moves)
        return len(states), comps
    size, comps = perm_group_check(4)
    assert size == 10080 and len(comps) == 1, (size, comps)
    msg = "S_4: 10080 generating triples, connected"
    if s5:
        size5, comps5 = perm_group_check(5)
        assert size5 == 1401120, size5
        msg += "; S_5: %d triples, %d component(s)" % (size5, len(comps5))
    print("99_01 ok: abelian theorem verified on 12 cases;", msg)

# ---------------------------------------------------------------- 1999_02
def mono_ap(col, N, k, diffs):
    for d in diffs:
        for x in range(1, N - (k - 1) * d + 1):
            c = col[x]
            if all(col[x + i * d] == c for i in range(1, k)): return (x, d)
    return None

def check_99_02():
    """Common differences in van der Waerden's theorem. The explicit colourings of
    Theorems 2.1, 2.2 (a_k = 3^{k-1}: no monochromatic 5-term A-a.p.), 2.3 (a_i = 2^i:
    no 3-term) and Proposition 2.1 (m=3, a_i = 3*2^{i-1}; 3 colours; no 3-term A-a.p.,
    no 3-term a.p. mod 3) on long intervals. Also: f(x)=(x^2-13)(x^2-17)(x^2-221) has a
    root mod every m<=3000; a translate x+P of the primes contains multiples of every
    m<=60 only for x=+-1 (reader's inference: the only candidates for a large translate)."""
    # Theorem 2.1: A with no multiple of n, colouring blocks of length n
    n = 4; N = 400
    col = [None] + [((x - 1) // n) % 2 for x in range(1, N + 1)]
    A = [d for d in range(1, 100) if d % n]
    assert mono_ap(col, N, n + 1, A) is None
    # Theorem 2.2 with a_k = 3^{k-1}: build chi recursively by the block rule
    a = [3 ** i for i in range(9)]
    pat = {1: [1]}           # colour pattern of [1, a_k]
    def comp(p): return [1 - x for x in p]
    for k in range(2, len(a) + 1):
        ak = a[k - 1]
        # greedy coefficients c_j^{(k)} (top-down), each >= 2 for this sequence
        cs = {}; rem = ak
        for j in range(k - 1, 0, -1):
            if j == 1: cs[1] = rem // a[0]; rem -= cs[1] * a[0]
            else:
                c = (rem - 2 * a[0]) // a[j - 1] if j > 1 else 0
                # largest c with rem >= (c+1) a_j and rest still fillable
                c = rem // a[j - 1] - 1
                cs[j] = c; rem -= c * a[j - 1]
        assert rem == 0 and sum(cs[j] * a[j - 1] for j in cs) == ak
        p = []
        for j in range(k - 1, 0, -1):
            for t in range(1, cs[j] + 1):
                p += pat[j] if t % 2 == 1 else comp(pat[j])
        pat[k] = p
    col = [None] + pat[len(a)]
    N = len(col) - 1
    assert mono_ap(col, N, 5, a[:-1]) is None
    # Theorem 2.3 with a_i = 2^i
    a = [2 ** i for i in range(1, 12)]; N = a[-1]
    col = [None] * (N + 1)
    for x in range(1, a[0] + 1): col[x] = 1
    for i in range(len(a) - 1):
        for x in range(a[i] + 1, a[i + 1] + 1): col[x] = 1 - col[x - a[i]]
    assert mono_ap(col, N, 3, a) is None
    # Proposition 2.1, m=3, a_i = 3*2^{i-1}
    m = 3; a = [3 * 2 ** i for i in range(10)]; N = a[-1]
    C1 = {1: 1, 2: 2, 3: 3}; C2 = {1: 3, 2: 1, 3: 2}
    swap = lambda c: {1: 2, 2: 3, 3: 1}[c]      # C1 -> C2 elementwise: 1->3? use block rule below
    col = [None] * (N + 1)
    for x in range(1, a[0] + 1): col[x] = C1[(x - 1) % m + 1]
    def bar(block):
        if block == [C1[i] for i in (1, 2, 3)]: return [C2[i] for i in (1, 2, 3)]
        if block == [C2[i] for i in (1, 2, 3)]: return [C1[i] for i in (1, 2, 3)]
        raise AssertionError(block)
    for i in range(1, len(a)):
        prev = a[i - 1]
        for kk in range(1, a[i] // prev):
            for j in range(1, prev // m + 1):
                src = col[(kk - 1) * prev + (j - 1) * m + 1:(kk - 1) * prev + j * m + 1]
                col[kk * prev + (j - 1) * m + 1:kk * prev + j * m + 1] = bar(src)
    assert mono_ap(col, N, 3, a) is None
    # no monochromatic 3-term a.p. mod 3 among increasing sequences: check all triples x<y<z
    # with y-x == z-y (mod 3), y-x not 0 mod 3, within a window
    W = 60
    for x in range(1, W):
        for y in range(x + 1, W):
            if (y - x) % 3 == 0: continue
            for z in range(y + 1, W):
                if (z - y) % 3 == (y - x) % 3:
                    assert not (col[x] == col[y] == col[z])
    # f has roots mod every m
    f = lambda x, mm: ((x * x - 13) * (x * x - 17) * (x * x - 221)) % mm
    for mm in range(2, 3001):
        assert any(f(x, mm) == 0 for x in range(mm)), mm
    # translates of the primes
    primes = [p for p in range(2, 5000) if all(p % q for q in range(2, int(p ** 0.5) + 1))]
    good = [x for x in range(-12, 13) if all(any((x + p) % mm == 0 for p in primes if p > 100) for mm in range(2, 61))]
    assert good == [-1, 1], good
    print("99_02 ok: colourings of Thms 2.1-2.3, Prop 2.1 verified; f has roots mod all m<=3000; translates x+P: only x=+-1")

if __name__ == "__main__":
    args = sys.argv[1:]
    blocks = {"97_01": check_97_01, "97_02": check_97_02, "97_03": check_97_03, "97_04": check_97_04,
              "97_05": check_97_05, "97_06": check_97_06, "98_01": check_98_01, "98_02": check_98_02,
              "99_01": check_99_01, "99_02": check_99_02}
    if not args:
        for f in blocks.values(): f()
        print("all requested checks passed")
    elif args[0] == "curved7":
        print("k=7:", curved_classes(7))
    elif args[0] == "s5":
        check_99_01(s5=True)
    else:
        for a_ in args: blocks[a_]()
        print("all requested checks passed")
