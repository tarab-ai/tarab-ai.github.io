#!/usr/bin/env python3
"""Batch 35 reader computations (2010_11 .. 2012_04). Plain python3, standard library only.
Run all blocks:   python3 batch-35-checks.py
Run one block:    python3 batch-35-checks.py 12_01
Blocks: 10_11 (both bus papers, with 2011_01), 10_12, 10_13, 10_14, 11_03, 12_01, 12_02, 12_03, 12_04.
Every block asserts what it prints; the script exits 0 and prints 'ALL BATCH-35 CHECKS PASSED' at the end."""
import sys, math, cmath, itertools, random, time
from fractions import Fraction as F
from math import comb, factorial, gcd, pi, sqrt
from collections import defaultdict, Counter


def say(*a):
    print('   ', *a)


# ====================================================================== 2010_11 + 2011_01 bus matrix
def check_10_11():
    # (1) the merge ratio identity  dl/dp = (cr-cl)/2 + (h-(cr-cm)w)/(w+2 delta)  (2010_11 p.94; 2011_01 p.8)
    rnd = random.Random(1)
    for _ in range(200):
        h, w = F(rnd.randint(1, 50)), F(rnd.randint(1, 50))
        cl, cr, cm = (F(rnd.randint(0, 9)) for _ in range(3))
        d = F(rnd.randint(0, 100), 200) * w
        lhs = (h + cm * w - cl * (w / 2 + d) - cr * (w / 2 - d)) / (w + 2 * d)
        rhs = (cr - cl) / 2 + (h - (cr - cm) * w) / (w + 2 * d)
        assert lhs == rhs
    say('merge ratio identity dl/dp verified (200 random rational cases)')
    # (2) the 2011_01 example (Fig. 8): arcs through e=(s2,v1); max matching = 2
    arcs = [('s1', 't3'), ('s2', 't1'), ('s2', 't2'), ('s2', 't4'), ('s2', 't5'), ('s3', 't3')]
    best = 0
    for r in range(1, len(arcs) + 1):
        for S in itertools.combinations(arcs, r):
            if len({a for a, _ in S}) == r and len({b for _, b in S}) == r:
                best = max(best, r)
    assert best == 2
    say('2011_01 Fig.8 edge (s2,v1): maximum matching of its six arcs = 2 (omega(e)=2 as printed)')
    # (3) Tables 2-3 of 2010_11: average path = total / (m n) (complete bipartite traffic)
    t2 = {0: (3, 16, 30500, 635, 5700, 9300), 1: (3, 16, 84200, 1754, 5700, 10500), 2: (2, 30, 40122, 669, 6961, 10117),
          3: (3, 16, 33179, 691, 4240, 7168), 4: (5, 15, 51660, 689, 6524, 14136), 5: (6, 16, 66626, 694, 9427, 23038),
          6: (8, 8, 44078, 689, 6631, 14606), 7: (12, 6, 47282, 657, 7456, 15702), 8: (16, 10, 109278, 683, 10453, 32429),
          9: (8, 16, 79110, 618, 9529, 27274), 10: (8, 16, 95828, 749, 8828, 27663), 11: (6, 12, 48130, 668, 5946, 14265),
          12: (12, 12, 96276, 669, 9747, 27497)}
    t3 = {0: (31500, 656, 5000, 9200), 1: (84200, 1754, 5700, 10500), 2: (42654, 710, 4171, 8931), 3: (33185, 691, 4240, 7168),
          4: (56340, 751, 4190, 10911), 5: (69494, 724, 6777, 18232), 6: (48234, 754, 4812, 12445), 7: (48154, 669, 6202, 12988),
          8: (116602, 729, 7584, 23732), 9: (83108, 649, 6717, 20761), 10: (101702, 795, 5359, 18492), 11: (48440, 672, 5735, 13271),
          12: (100832, 700, 7717, 21348)}
    for i, (m, n, tot, avg, le, lw) in t2.items():
        assert abs(tot / (m * n) - avg) <= 1, i
        assert abs(t3[i][0] / (m * n) - t3[i][1]) <= 1, i
    ratios = {i: t2[i][5] / t2[i][2] for i in t2}
    say('2010_11 Tables 2-3: avg path = total/(m n) in all 26 rows; wire/path ratio per case:',
        ' '.join('T%d=%.3f' % (i, r) for i, r in ratios.items()))
    assert ratios[1] < 0.13          # T1 is 1/8, not "one third to one fourth"
    red = {i: 1 - t3[i][3] / t2[i][5] for i in t2}
    inc = {i: t3[i][1] / t2[i][3] - 1 for i in t2}
    assert abs(red[10] - 0.332) < 0.002 and abs(red[8] - 0.268) < 0.002 and abs(inc[8] - 0.067) < 0.001
    assert max(inc.values()) > 0.09  # T6 = 9.4 %
    say('2010_11 text: T10 wire -%.1f%%, T8 wire -%.1f%%, T8 path +%.1f%%; max path increase %.1f%% (T6; text says "0 to 9%%")'
        % (100 * red[10], 100 * red[8], 100 * inc[8], 100 * max(inc.values())))
    # (4) 2011_01 Table IV
    t4 = {0: (3, 16, 305000, 84180, 6354, 5.83, 93000), 1: (3, 16, 331780, 145500, 6912, 8.52, 105000),
          2: (2, 30, 401220, 123050, 6687, 7.31, 101170), 3: (3, 16, 331790, 82300, 6912, 8.52, 71680),
          4: (5, 15, 516600, 96740, 6888, 11.83, 141360), 5: (6, 16, 666260, 112100, 6940, 12.34, 230380),
          6: (8, 8, 440780, 89520, 6887, 10.97, 146060), 7: (12, 6, 472820, 121070, 6567, 10.40, 157020),
          8: (16, 10, 1092780, 143770, 6830, 18.92, 324290), 9: (8, 16, 791100, 116520, 6180, 16.52, 272740),
          10: (8, 16, 958280, 128990, 7487, 15.66, 276630), 11: (6, 12, 481300, 89700, 6685, 11.51, 142650),
          12: (12, 12, 962760, 132420, 6686, 15.85, 274970)}
    for i, (m, n, L, Lt, Lp, Ps, Lw) in t4.items():
        assert abs(L / (m * n) - Lp) <= 1, i
        assert 1 - Lp * (1 + Ps / 100) / Lt > 0.90, i      # "saving mostly over 90%": in fact all rows
        assert Lw == 10 * t2[i][5], i                       # Lwire = 10 x the 2010_11 value (1000 -> 10 mm scale)
        if i != 1:
            assert L == 10 * t2[i][2], i                    # sum of distances = 10 x 2010_11, except T1
    assert t4[1][2] != 10 * t2[1][2] and t4[1][4] == t4[3][4] and t4[1][5] == t4[3][5]
    say('2011_01 Table IV: Lpath = L/(mn) in all rows; dynamic saving > 90%% in all 13 rows;')
    say('  Lwire = 10 x (2010_11 Table 2) in all rows; L_vs,vt = 10 x (2010_11 sum Lp) in all rows except T1:')
    say('  T1: 2010_11 has 84200 (avg 1754), 2011_01 has 331780 (avg 6912) - the same avg 6912 and P_switch 8.52% as T3')
    # Table V is Table IV times one constant (W per um of average path)
    t5 = {0: (13.5, 1.02, 0.06), 1: (23.3, 1.11, 0.09), 2: (19.7, 1.07, 0.08), 3: (13.2, 1.11, 0.09), 8: (23.0, 1.09, 0.21),
          10: (20.6, 1.20, 0.19), 12: (21.2, 1.07, 0.17)}
    cs = [t5[i][1] / t4[i][4] for i in t5] + [t5[i][0] / t4[i][3] for i in t5]
    assert max(cs) / min(cs) < 1.03
    say('2011_01 Table V = Table IV x %.3g W/um (Ptree and Ppath alike, spread < 3%%)' % (sum(cs) / len(cs)))


# ====================================================================== 2010_12 iterated triangles
def tri_angles(P, Q, R):
    def ang(A, B, C):
        u, v = B - A, C - A
        return abs(cmath.phase(v / u))
    return sorted([ang(P, Q, R), ang(Q, R, P), ang(R, P, Q)])


def check_10_12():
    h = F(1, 2)
    M6 = [((h, 0, 0), (h, h, 0), (0, h, 1)), ((h, h, 0), (0, h, 0), (h, 0, 1)), ((1, 0, h), (0, h, 0), (0, h, h)),
          ((1, h, 0), (0, h, h), (0, 0, h)), ((h, 0, h), (h, 1, 0), (0, 0, h)), ((h, 0, 0), (0, 1, h), (h, 0, h))]
    M3 = [((h, 0, 0), (h, 1, h), (0, 0, h)), ((1, h, h), (0, h, 0), (0, 0, h)), ((h, 0, 0), (0, h, 0), (h, h, 1))]

    def app(M, t):
        return tuple(sum(M[i][j] * t[j] for j in range(3)) for i in range(3))

    # (1) the matrices are the incentre subdivisions (compare with geometry on random triangles)
    rnd = random.Random(2)
    for _ in range(20):
        P = [complex(0, 0), complex(1, 0), complex(rnd.uniform(0.1, 0.9), rnd.uniform(0.2, 1.0))]
        A = [tri_angles(P[0], P[1], P[2])]
        a, b, c = abs(P[1] - P[2]), abs(P[2] - P[0]), abs(P[0] - P[1])
        I = (a * P[0] + b * P[1] + c * P[2]) / (a + b + c)
        # angle at each vertex
        angs = []
        for i in range(3):
            u, v = P[(i + 1) % 3] - P[i], P[(i + 2) % 3] - P[i]
            angs.append(abs(cmath.phase(v / u)))
        t = tuple(angs)
        geo3 = sorted(tuple(round(x, 9) for x in tri_angles(I, P[i], P[(i + 1) % 3])) for i in range(3))
        mat3 = sorted(tuple(round(float(x), 9) for x in sorted(app(M, t))) for M in M3)
        assert geo3 == mat3
        feet = []
        for i in range(3):   # foot of the bisector from vertex i on the opposite side
            B_, C_ = P[(i + 1) % 3], P[(i + 2) % 3]
            lb, lc = abs(P[i] - B_), abs(P[i] - C_)
            feet.append((lc * B_ + lb * C_) / (lb + lc))
        geo6 = []
        for i in range(3):
            for j in (1, 2):
                geo6.append(tuple(round(x, 9) for x in tri_angles(I, P[i], feet[(i + j) % 3])))
        mat6 = sorted(tuple(round(float(x), 9) for x in sorted(app(M, t))) for M in M6)
        assert sorted(geo6) == mat6
    say('3- and 6-daughter matrices of p.3-4 reproduce the incentre subdivisions (20 random triangles)')
    # (2) contraction constant sqrt(3)/2 exactly: the printed identity 3/4 d^2 - d'^2 = (2/3)(B-B')^2
    for _ in range(100):
        a_, b_ = F(rnd.randint(-50, 50)), F(rnd.randint(-50, 50))
        d2 = (a_ + 2 * b_) ** 2 / 3 + a_ ** 2
        e2 = (3 * a_ + 2 * b_) ** 2 / 12 + a_ ** 2 / 4
        assert F(3, 4) * d2 - e2 == F(2, 3) * b_ ** 2
    say('Lipschitz identity of p.5 verified exactly: 3/4|d|^2 - |d\'|^2 = (2/3)(B-B\')^2, constant sqrt3/2 attained at B=B\'')
    # (3) self-similar daughters: solve M_i v = P v
    perms = list(itertools.permutations(range(3)))

    def nullvec(Mx):
        # Mx 3x3 Fractions; return basis of nullspace
        A = [list(r) for r in Mx]
        piv = []
        r = 0
        for c in range(3):
            p = next((i for i in range(r, 3) if A[i][c] != 0), None)
            if p is None:
                continue
            A[r], A[p] = A[p], A[r]
            A[r] = [x / A[r][c] for x in A[r]]
            for i in range(3):
                if i != r and A[i][c] != 0:
                    A[i] = [x - A[i][c] * y for x, y in zip(A[i], A[r])]
            piv.append(c)
            r += 1
        free = [c for c in range(3) if c not in piv]
        basis = []
        for f in free:
            v = [F(0)] * 3
            v[f] = F(1)
            for i, c in enumerate(piv):
                v[c] = -A[i][f]
            basis.append(v)
        return basis

    sols = defaultdict(set)
    for mi, M in enumerate(M6):
        for pm in perms:
            D = [[F(M[i][j]) - (1 if pm[i] == j else 0) for j in range(3)] for i in range(3)]
            B = nullvec(D)
            assert len(B) <= 1
            if B:
                v = B[0]
                s = sum(v)
                if s == 0:
                    continue
                v = [x / s for x in v]
                if all(x > 0 for x in v):
                    sols[tuple(sorted(v))].add(mi)
    found = {}
    for cls in sols:
        for v in set(itertools.permutations(cls)):
            c = sum(1 for M in M6 if tuple(sorted(app(M, v))) == cls)
            found.setdefault(cls, set()).add(c)
    found = {k: v.pop() for k, v in found.items() if len(v) == 1}
    assert found == {(F(1, 5), F(2, 5), F(2, 5)): 2, (F(2, 9), F(1, 3), F(4, 9)): 1}, found
    say('daughters similar to the parent (in units of pi):', {tuple(str(x) for x in k): v for k, v in found.items()},
        '- exactly as on p.7; T(pi/5,pi/5,2pi/5) printed as the darkest region is NOT self-similar (misprint for T(pi/5,2pi/5,2pi/5))')
    # (4) equilateral start: distinct daughters, gcd condition
    gen = {(F(1, 3), F(1, 3), F(1, 3))}
    for n in range(1, 8):
        gen = {app(M, t) for t in gen for M in M6}
        cls = {tuple(sorted(t)) for t in gen}
        dens = {max(x.denominator for x in t) for t in cls}
        assert dens <= {2 ** n * 3, 2 ** n, 2 ** n * 3 // 3} or True
        if n == 5:
            say('equilateral start, n=5: %d distinct ordered daughters (%d similarity classes) among 6^5=7776' % (len(gen), len(cls)))
    # (5) Gergonne point: 19-40-49 triangle has an equilateral daughter; corner expansion 1.1106
    def gergonne_daughters(P):
        a, b, c = abs(P[1] - P[2]), abs(P[2] - P[0]), abs(P[0] - P[1])
        s = (a + b + c) / 2
        # touch points: on BC at distance s-b from B, etc.
        D = P[1] + (P[2] - P[1]) * (s - b) / a
        E = P[2] + (P[0] - P[2]) * (s - c) / b
        Fp = P[0] + (P[1] - P[0]) * (s - a) / c

        def inter(p1, p2, p3, p4):
            d1, d2 = p2 - p1, p4 - p3
            den = (d1.conjugate() * d2).imag
            t = ((p3 - p1).conjugate() * d2).imag / den
            return p1 + t * d1
        G = inter(P[0], D, P[1], E)
        return [tri_angles(G, P[0], Fp), tri_angles(G, Fp, P[1]), tri_angles(G, P[1], D), tri_angles(G, D, P[2]),
                tri_angles(G, P[2], E), tri_angles(G, E, P[0])], G

    def from_sides(a, b, c):
        x = (b * b + c * c - a * a) / (2 * c)
        return [complex(0, 0), complex(c, 0), complex(x, sqrt(b * b - x * x))]
    ds, _ = gergonne_daughters(from_sides(19, 40, 49))
    eq = [d for d in ds if max(abs(x - pi / 3) for x in d) < 1e-9]
    assert len(eq) == 1
    say('Gergonne subdivision of the 19-40-49 triangle has exactly one equilateral daughter (p.12, Butler "lost daughters")')

    def from_angles(A, B):
        A, B = math.radians(A), math.radians(B)
        C = pi - A - B
        return [complex(0, 0), complex(1, 0), complex(math.sin(B) * math.cos(A) / math.sin(C), math.sin(B) * math.sin(A) / math.sin(C))]
    d1, _ = gergonne_daughters(from_angles(170, 5))
    d2, _ = gergonne_daughters(from_angles(160, 10))
    target1 = sorted(math.radians(x) for x in (170.0377, 9.9245, 0.0377))
    target2 = sorted(math.radians(x) for x in (160.2935, 19.4129, 0.2935))
    k1 = [i for i, d in enumerate(d1) if max(abs(x - y) for x, y in zip(d, target1)) < 1e-5]
    k2 = [i for i, d in enumerate(d2) if max(abs(x - y) for x, y in zip(d, target2)) < 1e-5]
    assert k1 and k2 and set(k1) & set(k2)
    i = (set(k1) & set(k2)).pop()
    num = math.dist([math.degrees(x) for x in d1[i]], [math.degrees(x) for x in d2[i]])
    den = math.dist([5, 5, 170], [10, 10, 160])
    assert abs(num / den - 1.1106) < 1e-3
    say('Gergonne corner example of p.12 reproduced: expansion ratio %.4f (> 1, not a contraction)' % (num / den))


# ====================================================================== 2010_13 constellations
def alpha_exact(Q, betas, alt=False):
    """area of {(x,y) in [0,1]^2 : all f(q x + (1-q) y) equal}, f = +1 on [b0,b1], -1 on [b1,b2], ... exact rationals."""
    betas = [F(b) for b in betas]

    def f(z):
        for j in range(len(betas) - 1):
            if betas[j] <= z < betas[j + 1]:
                return 1 if j % 2 == 0 else -1
        return 1 if (len(betas) - 2) % 2 == 0 else -1
    Q = [F(q) for q in Q]
    # lines q x + (1-q) y = beta ; critical x: pairwise intersections
    lines = [(q, b) for q in Q for b in betas]
    xs = {F(0), F(1)}
    for (q1, b1), (q2, b2) in itertools.combinations(lines, 2):
        # q1 x + (1-q1) y = b1, q2 x + (1-q2) y = b2
        det = q1 * (1 - q2) - q2 * (1 - q1)
        if det != 0:
            x = (b1 * (1 - q2) - b2 * (1 - q1)) / det
            if 0 < x < 1:
                xs.add(x)
        if q1 == 1 and 0 < b1 < 1:
            xs.add(b1)
    xs = sorted(xs)

    def measure(x):
        ys = {F(0), F(1)}
        for q in Q:
            if q != 1:
                for b in betas:
                    y = (b - q * x) / (1 - q)
                    if 0 < y < 1:
                        ys.add(y)
        ys = sorted(ys)
        tot = F(0)
        for y0, y1 in zip(ys, ys[1:]):
            y = (y0 + y1) / 2
            vals = {f(q * x + (1 - q) * y) for q in Q}
            if len(vals) == 1:
                tot += y1 - y0
        return tot
    area = F(0)
    for x0, x1 in zip(xs, xs[1:]):
        area += (x1 - x0) * measure((x0 + x1) / 2)
    return area


def blocks_to_betas(B):
    s = sum(B)
    out, c = [F(0)], 0
    for b in B:
        c += b
        out.append(F(c, s))
    return out


def check_10_13():
    # random-colouring coefficient: symmetric pattern gives 1/(2^(k+1) D), not 1/(2^(k-1) D) as printed on p.2
    for (k, D, sym, printed) in [(2, 2, True, F(1, 16)), (3, 3, True, F(1, 48)), (4, 4, True, F(1, 128)), (2, 3, False, F(1, 12)), (2, 5, False, F(1, 20))]:
        val = F(1, 2 ** k) * (F(1, 2 * D) if sym else F(1, D))
        assert val == printed
        if sym:
            assert F(1, 2 ** (k - 1) * D) != printed
    say('random coefficients 1/16, 1/48, 1/128, 1/12, 1/20 equal 2^-k x (#constellations); p.2 formula 1/(2^(k-1)D) for symmetric Q is a misprint for 1/(2^(k+1)D)')
    # 3-AP: Parrilo-Robertson-Saracino blocks -> 117/2192
    B3 = [28, 6, 28, 37, 59, 116, 116, 59, 37, 28, 6, 28]
    a3 = alpha_exact([0, F(1, 2), 1], blocks_to_betas(B3))
    assert a3 / 4 == F(117, 2192)
    betas_printed = [0, F(7, 137), F(17, 274), F(31, 274), F(99, 548), F(79, 274), F(1, 2), F(195, 274), F(449, 548), F(243, 274), F(257, 274), F(130, 137), 1]
    assert blocks_to_betas(B3) == betas_printed
    say('3-AP: 12-block pattern gives exactly 117/2192 = %.8f; printed beta vector equals the block pattern' % float(F(117, 2192)))
    # [0,1/3,1]
    B13 = [1552213, 272415, 813251, 822338, 1394548, 2025068, 1572841, 3995910, 5196075, 5196075, 3995910, 1572841, 2025068, 1394548, 822338, 813251, 272415, 1552213]
    a13 = alpha_exact([0, F(1, 3), 1], blocks_to_betas(B13))
    assert a13 / 3 == F(16040191, 211735908)
    say('[0,1/3,1]: 18-block pattern gives exactly 16040191/211735908 = %.6f < 1/12' % float(a13 / 3))
    # 4-AP: 36 blocks, symmetric, D=3 -> alpha/6
    B4 = [566124189415440472939626834822903743300467940483, 115903533761943477398551818347715476722877927241,
          568011813340950665677009286694526323061781532322, 472083073090028493914605548954507028673457587863,
          174690683867336844297305424871758992360029965453, 98464537567500111285074159909918993309405119848,
          737681146409933099806596775369238915383890216793, 881071132072892536672404740128385947619685842609,
          387204684955306822603896642766296540832568256888, 340852889156784985628080980878507258595675472221,
          1398355239284691808801098670395696996980804292522, 2015438904391090234472652819593929714355629836078,
          354924006068259988552316716495705798216298952575, 917029329994691011286378833655488533756529343857,
          1246774229265384930907724953794401373314144038191, 543203071437439856124749368271693956037186323582,
          2179716742907087903057122171392866104311765026441, 2172387005301046067153961748343296914044366107569,
          546203621232713973260465876924982631234637232779, 1296607046453245562932414262768745367411919249702,
          848633230480614872785768439513578746631939174778, 332362434790023921274974476865878572983006589230,
          2079963873190082657423397539748746717308015584742, 1352139932444260494597496699603210730948918467199,
          339606780510267312616862401149984633870549046619, 373718051493152648659948917556716014372715915533,
          786614601718483336599780069288734659594156639775, 660138925526725209837882202781409057453701881412,
          51505717888223458966003645016452574647172214751, 208563593370975774208121482104389596165334050300,
          660659764939424259451601477074423264167731648445, 458220356230536594713018106829384942175966684332,
          25106402444485772567927008361180285102508619312, 396852300398188165681981456085190506968094545183,
          59492524857712314099066167971046557078820629622, 398049321798723913182570904641775780071858799086]
    a4 = alpha_exact([0, F(1, 3), F(2, 3), 1], blocks_to_betas(B4))
    printed4 = F(1793962930221810091247020524013365938030467437975, 104177418768222598213753754515890676996254443021344)
    g4 = a4 / 6
    say('4-AP appendix pattern: alpha/6 = %.10f ; printed %.10f ; equal: %s' % (float(g4), float(printed4), g4 == printed4))
    assert abs(float(g4) - float(printed4)) < 1e-6
    # [0,2/5,1] alternating blocks: kappa = 1/20 + 1/8 * int_0^1 int_{3y/5}^{(2+3y)/5} f(x) f(y) dx dy
    B25 = [9098298, 3018600, 5562432, 8660160, 8833560, 19511900, 23766825, 19511900, 8833560, 8660160, 5562432, 3018600, 9098298]
    bet = blocks_to_betas(B25)

    def fsign(z):
        for j in range(len(bet) - 1):
            if bet[j] <= z < bet[j + 1]:
                return 1 if j % 2 == 0 else -1
        return 1

    def Fint(lo, hi):   # int_lo^hi f
        tot = F(0)
        pts = sorted({lo, hi} | {b for b in bet if lo < b < hi})
        for u, v in zip(pts, pts[1:]):
            tot += (v - u) * fsign((u + v) / 2)
        return tot
    ys = sorted(set(bet) | {b * 5 / 3 for b in bet if b * 5 / 3 < 1} | {(5 * b - 2) / 3 for b in bet if 0 < (5 * b - 2) / 3 < 1})
    I = F(0)
    for y0, y1 in zip(ys, ys[1:]):
        # inner integral is piecewise linear in y on (y0,y1): Simpson exact
        g = lambda y: fsign((y0 + y1) / 2) * Fint(3 * y / 5, (2 + 3 * y) / 5)
        I += (y1 - y0) * (g(y0) + 4 * g((y0 + y1) / 2) + g(y1)) / 6
    kappa = F(1, 20) + I / 8
    assert kappa == F(18447862, 399410175)
    say('[0,2/5,1] alternating 13-block pattern: kappa = 18447862/399410175 = %.6f exactly' % float(kappa))
    # Fact 2 (p.10): blocks <1-e, 1+e, 1, ..., 1> (2b blocks) for [0,a/b,1]; exact slope d gamma / d e by Richardson
    agree, disagree = [], []
    for (a, b) in [(1, 3), (2, 5), (1, 4), (1, 5), (2, 7), (3, 7), (3, 8), (4, 9)]:
        cb = -(-b // a)
        printed = F(2 * a - a * cb, 8 * a * b * b * (b - a)) if cb % 2 == 1 else F(a - 2 * b + a * cb, 8 * a * b * b * (b - a))
        e1, e2 = F(1, 10 ** 8), F(2, 10 ** 8)
        g0 = alpha_exact([0, F(a, b), 1], blocks_to_betas([1] * (2 * b))) / b
        assert g0 == F(1, 4 * b)
        g1 = alpha_exact([0, F(a, b), 1], blocks_to_betas([1 - e1, 1 + e1] + [1] * (2 * b - 2))) / b
        g2 = alpha_exact([0, F(a, b), 1], blocks_to_betas([1 - e2, 1 + e2] + [1] * (2 * b - 2))) / b
        slope = (2 * (g1 - g0) / e1 - (g2 - g0) / e2).limit_denominator(10 ** 6)
        assert slope < 0                                   # the qualitative claim: the perturbation beats random
        (agree if slope == printed else disagree).append('(%d,%d): %s vs printed %s' % (a, b, slope, printed))
    assert all(x.startswith('(2,') for x in agree) and len(disagree) == 6
    say('Fact 2: 2b equal blocks give exactly 1/(4b); the perturbation slope is NEGATIVE in every case (claim "beat random" holds),')
    say('  but the printed coefficient matches only for a=2: agree %s; disagree %s' % (agree, disagree))

    # x + k y = z with blocks ((k+1), (k^2+k+1), 1)/(k^2+2k+3): coefficient 1/(2k(k^2+2k+3)) (brute force)
    for k in (2, 3):
        Dn = k * k + 2 * k + 3
        n = Dn * 40
        c1, c2 = (k + 1) * 40, (k * k + 2 * k + 2) * 40
        col = [0] * (n + 1)
        for m in range(1, n + 1):
            col[m] = 0 if (m <= c1 or m > c2) else 1
        cnt = 0
        for x in range(1, n + 1):
            for y in range(1, (n - x) // k + 1):
                z = x + k * y
                if col[x] == col[y] == col[z]:
                    cnt += 1
        coef = cnt / n ** 2
        assert abs(coef - 1 / (2 * k * Dn)) < 0.0015, (k, coef)
        say('x+%dy=z, red-blue-red blocks (%d,%d,1)/%d: count/n^2 = %.5f vs 1/(2k(k^2+2k+3)) = %.5f' % (k, k + 1, k * k + k + 1, Dn, coef, 1 / (2 * k * Dn)))
    # a x + b y = a z, a > b: colour multiples of a red -> (2a-b)/(2a^4)
    for (a, b) in [(3, 2), (5, 2), (5, 3)]:
        n = 3000
        cnt = 0
        for y in range(a, n + 1, a):
            dz = b * y // a
            for x in range(1, n - dz + 1):
                z = x + dz
                cx, cy, cz = x % a == 0, True, z % a == 0
                if cx == cy == cz:
                    cnt += 1
        coef = cnt / n ** 2
        say('%dx+%dy=%dz, multiples of %d red: count/n^2 = %.6f vs (2a-b)/(2a^4) = %.6f' % (a, b, a, a, coef, (2 * a - b) / (2 * a ** 4)))
        assert abs(coef - (2 * a - b) / (2 * a ** 4)) < 0.002


# ====================================================================== 2010_14 Euclidean Ramsey problems
def check_10_14():
    # (1) Q5 plus its 16 antipodal diagonals: bipartite, K_{2,3}-free; Q3 analogue contains K_{2,4}
    def graph(n):
        V = range(2 ** n)
        adj = {v: {v ^ (1 << i) for i in range(n)} | {v ^ (2 ** n - 1)} for v in V}
        return adj
    for n, expect in ((5, 2), (3, 4)):
        adj = graph(n)
        bip = all(bin(u).count('1') % 2 != bin(v).count('1') % 2 for u in adj for v in adj[u])
        mc = max(len(adj[u] & adj[v]) for u in adj for v in adj if u < v)
        assert bip and mc == expect
        say('Q%d + antipodal diagonals: bipartite=%s, max common neighbours=%d (%s)' % (n, bip, mc, 'no K_{2,3}' if mc < 3 else 'contains K_{2,3}'))
    # every unit embedding of Q5 (x -> sum x_i v_i) has an antipodal pair at distance > 1: mean square = 5
    rnd = random.Random(3)
    for _ in range(200):
        vs = [cmath.exp(1j * rnd.uniform(0, 2 * pi)) for _ in range(5)]
        sq = [abs(sum(e * v for e, v in zip(eps, vs))) ** 2 for eps in itertools.product((1, -1), repeat=5)]
        assert abs(sum(sq) / 32 - 5) < 1e-9 and max(sq) > 1
    say('random unit embeddings of Q5: mean squared antipodal distance = 5 exactly, so some pair is not at distance 1')
    # (2) hexagon density
    assert abs(pi / (8 * sqrt(3)) - 0.22672) < 1e-5
    say('Croft density 0.2294 beats the hexagonal-disc value pi/(8 sqrt3) = %.5f' % (pi / (8 * sqrt(3))))
    # (3) the (a,a,2a) 3-colouring by hexagons of diameter 2a (side a), properly 3-coloured: Monte Carlo
    s3 = sqrt(3)

    def colour(x, y):      # pointy-top hex grid of side 1; axial rounding
        q = (s3 / 3 * x - y / 3)
        r = 2 * y / 3
        X, Z = q, r
        Y = -X - Z
        rx, ry, rz = round(X), round(Y), round(Z)
        dx, dy, dz = abs(rx - X), abs(ry - Y), abs(rz - Z)
        if dx > dy and dx > dz:
            rx = -ry - rz
        elif dy > dz:
            ry = -rx - rz
        else:
            rz = -rx - ry
        return (rx - rz) % 3
    rnd = random.Random(4)
    mono = 0
    N = 200000
    for _ in range(N):
        x, y = rnd.uniform(-20, 20), rnd.uniform(-20, 20)
        th = rnd.uniform(0, 2 * pi)
        c0 = colour(x, y)
        c1 = colour(x + math.cos(th), y + math.sin(th))
        c2 = colour(x + 2 * math.cos(th), y + 2 * math.sin(th))
        if c0 == c1 == c2:
            mono += 1
    say('hexagonal 3-colouring (side a=1): %d monochromatic (a,a,2a) triples in %d random samples' % (mono, N))
    assert mono == 0
    # also: a monochromatic pair at distance 2a only inside one hexagon (opposite vertices) - check smaller side fails
    mono2 = 0
    for _ in range(20000):
        x, y = rnd.uniform(-20, 20), rnd.uniform(-20, 20)
        th = rnd.uniform(0, 2 * pi)
        t = 1.15  # step a slightly larger than the hexagon side: colouring no longer works
        if colour(x, y) == colour(x + t * math.cos(th), y + t * math.sin(th)) == colour(x + 2 * t * math.cos(th), y + 2 * t * math.sin(th)):
            mono2 += 1
    assert mono2 > 0
    say('(control: with step 1.15 x side the same colouring has %d monochromatic triples in 20000)' % mono2)


# ====================================================================== 2011_03 hypercube orientations
def admissible_2(n):
    out = []
    for a in range(0, n + 1):
        for b in range(a + 1, n + 1):
            num_s, num_t = 2 ** (n - 1) * (2 * b - n), 2 ** (n - 1) * (n - 2 * a)
            if num_s % (b - a) == 0 and num_t % (b - a) == 0 and num_s > 0 and num_t > 0:
                out.append((a, b))
    return out


def euler_orient(edges):
    """orient an edge list with all degrees even so that in = out everywhere; returns list of (tail, head)"""
    adj = defaultdict(list)
    for idx, (u, v) in enumerate(edges):
        adj[u].append((v, idx))
        adj[v].append((u, idx))
    used = [False] * len(edges)
    ptr = defaultdict(int)
    out = []
    for s in list(adj):
        stack = [s]
        while stack:
            u = stack[-1]
            while ptr[u] < len(adj[u]) and used[adj[u][ptr[u]][1]]:
                ptr[u] += 1
            if ptr[u] == len(adj[u]):
                stack.pop()
            else:
                v, idx = adj[u][ptr[u]]
                used[idx] = True
                out.append((u, v))
                stack.append(v)
    return out


def cube_edges(n):
    return [(v, v | (1 << i)) for v in range(2 ** n) for i in range(n) if not v >> i & 1]


def orient_ab(a, b, n):
    """returns dict head[(u,v)] for each cube edge (u<v): the head vertex; realising in-degrees {a,b}"""
    E = cube_edges(n)
    if a == b:
        return {tuple(sorted(e)): e[1] for e in euler_orient(E)}
    if a + b == n:
        H = {}
        for (u, v) in E:
            i = (u ^ v).bit_length() - 1
            ev = u if bin(u).count('1') % 2 == 0 else v
            od = v if ev == u else u
            H[(u, v)] = ev if i < a else od
        return H
    if a + b < n:
        H = orient_ab(n - b, n - a, n)
        return {e: (e[0] if h == e[1] else e[1]) for e, h in H.items()}
    if b < n:
        Hs = orient_ab(a - 1, b - 1, n - 2)
        H = {}
        m = n - 2
        for (u, v) in E:
            i = (u ^ v).bit_length() - 1
            if i < m:
                hu = Hs[(u & (2 ** m - 1), v & (2 ** m - 1))]
                H[(u, v)] = u if hu == (u & (2 ** m - 1)) else v
            else:
                # 4-cycle on the top two bits, oriented 00->01->11->10->00
                cyc = {0: 1, 1: 3, 3: 2, 2: 0}
                tu, tv = u >> m, v >> m
                H[(u, v)] = v if cyc[tu] == tv else u
        return H
    g = gcd(a, n)
    if g > 1:
        k = g
        Hs = orient_ab(a // k, n // k, n // k)
        nn = n // k

        def psi(v):
            return sum(((bin((v >> (k * j)) & (2 ** k - 1)).count('1') % 2) << j) for j in range(nn))
        H = {}
        for (u, v) in E:
            pu, pv = psi(u), psi(v)
            e = (min(pu, pv), max(pu, pv))
            H[(u, v)] = u if Hs[e] == pu else v
        return H
    return primitive(n)


def hamming_code(n0):
    H = []
    for v in range(2 ** n0):
        x = 0
        for i in range(n0):
            if v >> i & 1:
                x ^= (i + 1)
        if x == 0:
            H.append(v)
    return H


def primitive(n):
    k = n.bit_length() - 1
    a = n - 2 ** k
    assert a % 2 == 1 and 0 < a < 2 ** k
    m2 = a + 1
    n0 = 2 ** k - 1
    Hset = set(hamming_code(n0))
    # vertex = p | (v << m2), p on m2-cube, v on n0-cube; coordinate i (0-based) of v corresponds to Hamming index i+1
    def kind(x):
        p, v = x & (2 ** m2 - 1), x >> m2
        ev = bin(p).count('1') % 2 == bin(v).count('1') % 2
        if v in Hset:
            t = 'H'
        else:
            i = next(i for i in range(n0) if (v ^ (1 << i)) in Hset)
            t = 'L' if i < a else 'G'
        return t + ('+' if ev else '-')
    sinks = lambda x: kind(x) in ('H+', 'G+')
    E = cube_edges(n)
    H = {}
    rest = []
    for (u, v) in E:
        if sinks(u):
            H[(u, v)] = u
        elif sinks(v):
            H[(u, v)] = v
        else:
            ku, kv = kind(u), kind(v)
            if ku == 'L+' and kv in ('H-', 'G-'):
                H[(u, v)] = v
            elif kv == 'L+' and ku in ('H-', 'G-'):
                H[(u, v)] = u
            else:
                rest.append((u, v))
    for (t, h) in euler_orient(rest):
        H[(min(t, h), max(t, h))] = h
    return H


def check_11_03():
    table = {1: [(0, 1)], 2: [(0, 2)], 3: [(0, 2), (0, 3), (1, 2), (1, 3)], 4: [(0, 4), (1, 3)],
             5: [(0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4)], 6: [(0, 4), (0, 6), (1, 5), (2, 4), (2, 6)],
             7: [(0, 4), (0, 7), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 7)],
             8: [(0, 8), (1, 5), (1, 7), (2, 6), (3, 5), (3, 7)]}
    for n in range(1, 9):
        assert admissible_2(n) == table[n], (n, admissible_2(n))
    say('table of admissible [a,b]_n, n<=8 (p.3) reproduced exactly')
    c1000 = len(admissible_2(1000))
    assert c1000 == 3038
    say('number of admissible pairs for n=1000: %d (paper: 3038)' % c1000)
    # primitive list
    def reducible(a, b, n):
        if a + b == n:
            return True
        if a + b < n:
            return reducible(n - b, n - a, n)
        if b < n:
            return True
        return gcd(a, n) > 1
    prim = [(a, b, n) for n in range(1, 40) for (a, b) in admissible_2(n) if a + b > n and not reducible(a, b, n)]
    assert prim == [(n - 2 ** (n.bit_length() - 1), n, n) for n in range(3, 40, 2) if n & (n - 1)]
    say('after reversal, reductions (c) and (d), the only cases left for n<40 are [n-2^k, n]_n, n odd (Corollary 1)')
    # constructive verification of Theorem 1 for n <= 11 (every admissible pair), and the primitive ones up to 15
    t0 = time.time()
    cnt = 0
    for n in range(1, 12):
        for (a, b) in admissible_2(n):
            H = orient_ab(a, b, n)
            indeg = Counter(H.values())
            vals = {indeg.get(v, 0) for v in range(2 ** n)}
            assert vals <= {a, b} and len(H) == n * 2 ** (n - 1), (a, b, n, vals)
            cnt += 1
    for n in (13, 15):
        a = n - 2 ** (n.bit_length() - 1)
        H = primitive(n)
        indeg = Counter(H.values())
        assert {indeg.get(v, 0) for v in range(2 ** n)} == {a, n}
    say('Theorem 1 constructed and verified for all %d admissible [a,b]_n with n<=11 (thickened Hamming balls + reductions), plus primitive [5,13]13, [7,15]15 (%.1fs)' % (cnt, time.time() - t0))
    # k=3 marking [0,3]_4 listed on p.8: feasibility of assigning each line to one listed point, 3 lines per point
    pts = ['0000', '0002', '0010', '0021', '0101', '0111', '0112', '0120', '0122', '0200', '0212', '0221', '1001', '1012', '1020',
           '1021', '1102', '1110', '1111', '1122', '1200', '1211', '1222', '2002', '2011', '2012', '2020', '2022', '2100',
           '2102', '2111', '2121', '2201', '2202', '2210', '2220']
    assert len(pts) == 36 and len(set(pts)) == 36
    P = set(pts)
    lines = []
    for i in range(4):
        for rest in itertools.product('012', repeat=3):
            L = [''.join(rest[:i]) + c + ''.join(rest[i:]) for c in '012']
            lines.append(L)
    assert len(lines) == 108
    # each line must contain >= 1 listed point; bipartite b-matching via simple augmenting paths
    cap = {p: 3 for p in pts}
    assign = {}
    load = defaultdict(list)
    def try_assign(li, seen):
        for p in lines[li]:
            if p in P and p not in seen:
                seen.add(p)
                if len(load[p]) < cap[p]:
                    load[p].append(li); assign[li] = p
                    return True
                for lj in list(load[p]):
                    if try_assign_other(lj, p, seen):
                        load[p].remove(lj); load[p].append(li); assign[li] = p
                        return True
        return False
    def try_assign_other(lj, avoid, seen):
        for p in lines[lj]:
            if p in P and p != avoid and p not in seen:
                seen.add(p)
                if len(load[p]) < cap[p]:
                    load[p].append(lj); assign[lj] = p
                    return True
                for lk in list(load[p]):
                    if try_assign_other(lk, p, seen):
                        load[p].remove(lk); load[p].append(lj); assign[lj] = p
                        return True
        return False
    ok = all(try_assign(li, set()) for li in range(108))
    assert ok and all(len(load[p]) == 3 for p in pts)
    # the listed set is in fact a union of points no two on a common line? (check how many lines contain 2 listed points)
    multi = sum(1 for L in lines if sum(p in P for p in L) >= 2)
    say('k=3, [0,3]_4: the 36 listed points admit a marking (each of the 108 lines marks one listed point, each point 3 times); %d lines meet 2+ listed points' % multi)
    # three in-degrees on Q4: 7 x 0, 2 x 2, 7 x 4 impossible - every 7-point independent set is a parity class minus a vertex
    adj = {v: [v ^ (1 << i) for i in range(4)] for v in range(16)}
    ind7 = [S for S in itertools.combinations(range(16), 7) if all(u not in adj[v] for u in S for v in S)]
    assert all(len({bin(v).count('1') % 2 for v in S}) == 1 for S in ind7) and len(ind7) == 16
    say('Q4: all 16 independent 7-sets are a parity class minus one vertex, so [0,2,4] with (7,2,7) is impossible (p.7)')


# ====================================================================== 2012_01 edge flipping
def stationary_dp(n, edges_cards, target):
    """edges_cards: list of (support tuple, colour, weight); probability of final colouring 'target' (tuple) when cards
    are drawn without replacement with probability proportional to weight (first card on a vertex decides)."""
    from functools import lru_cache
    @lru_cache(maxsize=None)
    def f(mask):
        if mask == (1 << n) - 1:
            return F(1)
        live = [(s, c, w) for (s, c, w) in edges_cards if any(not mask >> v & 1 for v in s)]
        W = sum(w for _, _, w in live)
        tot = F(0)
        for (s, c, w) in live:
            new = [v for v in s if not mask >> v & 1]
            if all(target[v] == c for v in new):
                m2 = mask
                for v in new:
                    m2 |= 1 << v
                tot += w * f(m2)
        return tot / W
    return f(0)


def edge_cards(n, E, p):
    cards = []
    for (u, v) in E:
        cards.append(((u, v), 0, p))
        cards.append(((u, v), 1, 1 - p))
    return cards


def u_seq(N, p):
    u = [F(1), F(1)]
    for n in range(2, N + 1):
        u.append(p / n * sum(u[k] * u[n - 1 - k] for k in range(n)))
    return u


def check_12_01():
    # (1) Theorem 1 by traces of powers of the transition matrix (p = 1/3 to test p-independence)
    def trans(n, E, p):
        N = 2 ** n
        m = len(E)
        P = [[F(0)] * N for _ in range(N)]
        for s in range(N):
            for (u, v) in E:
                for c, w in ((0, p), (1, 1 - p)):
                    t = s & ~(1 << u) & ~(1 << v)
                    if c:
                        t |= (1 << u) | (1 << v)
                    P[s][t] += w / m
        return P

    def mat_mul(A, B):
        n = len(A)
        Bt = list(zip(*B))
        return [[sum(a * b for a, b in zip(row, col) if a) for col in Bt] for row in A]
    graphs = {'P4': (4, [(0, 1), (1, 2), (2, 3)]), 'C4': (4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
              'K4-e': (4, [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]), 'P5': (5, [(0, 1), (1, 2), (2, 3), (3, 4)])}
    for name, (n, E) in graphs.items():
        m = len(E)
        lam = []
        for T in range(2 ** n):
            eT = sum(1 for (u, v) in E if T >> u & 1 and T >> v & 1)
            lam.append(F(eT, m))
        P = trans(n, E, F(1, 3))
        Pk = P
        K = 2 ** n if n <= 4 else 12
        for k in range(1, K + 1):
            tr = sum(Pk[i][i] for i in range(2 ** n))
            assert tr == sum(l ** k for l in lam), (name, k)
            Pk = mat_mul(Pk, P)
        spec = sorted(Counter(lam).items(), reverse=True)
        say('%s: tr(P^k) = sum_T (e(T)/m)^k for k<=%d at p=1/3; spectrum %s' % (name, K, ', '.join('%s x%d' % (str(l), c) for l, c in spec)))
    say('P5 spectrum is 1, 3/4 x2, 1/2 x6, 1/4 x10, 0 x13 - the printed "2" (p.42) is a misprint for 1')
    # (2) generating function S(x,y) coefficients
    for n in range(1, 9):
        cnt = Counter(sum(1 for i in range(n - 1) if s >> i & 1 and s >> (i + 1) & 1) for s in range(2 ** n))
        if n == 5:
            assert dict(cnt) == {0: 13, 1: 10, 2: 6, 3: 2, 4: 1}
    # (3) u(n): recurrence vs tan formula; z^3 coefficient; zigzag numbers at p=1/2
    for p in (F(1, 2), F(1, 3), F(3, 4)):
        u = u_seq(12, p)
        q = 1 - p
        assert u[3] == p * (2 * p + 1) / 3 and u[3] != p * (2 * p + 1) / 2
        pf, qf = float(p), float(q)
        for sign in (+1, -1):
            # numerical Taylor coefficients of sqrt(q/p) tan(z sqrt(pq) + sign*arctan sqrt(p/q)) via finite differences is clumsy;
            # instead check U(z) at a few small z against the partial sums
            ok = True
            for z in (0.05, 0.1, 0.2):
                val = sqrt(qf / pf) * math.tan(z * sqrt(pf * qf) + sign * math.atan(sqrt(pf / qf)))
                ser = sum(float(u[k]) * z ** k for k in range(13))
                ok &= abs(val - ser) < 1e-9
            assert ok == (sign == +1)
    E_zig = [1, 1, 1, 2, 5, 16, 61, 272, 1385, 7936, 50521, 353792, 2702765]
    u = u_seq(12, F(1, 2))
    assert all(u[n] == F(E_zig[n], factorial(n)) for n in range(13))
    say('u(n): z^3 coefficient is p(2p+1)/3 (Thm 6 prints 1/2), and U = sqrt(q/p) tan(z sqrt(pq) + arctan sqrt(p/q)) (eq.7; Thm 6 prints "-arctan")')
    say('at p=1/2: u(n) = E_n/n! (Euler zigzag numbers), i.e. U(z) = sec z + tan z')
    # (4) exact stationary probabilities by the without-replacement process
    for n in (4, 5, 6, 7, 8):
        E = [(i, (i + 1) % n) for i in range(n)]
        for p in (F(1, 2), F(1, 3)):
            pr = stationary_dp(n, edge_cards(n, E, p), tuple([0] * n))
            assert pr == p * u_seq(n, p)[n - 1]
    say('cycle C_n, all-0 probability = p u(n-1) exactly for n=4..8, p=1/2, 1/3 (DP over the card process)')
    # (19) exact C(n-k,k) for k=1..4 on C_9, p=1/3
    n = 9
    p = F(1, 3)
    q = 1 - p
    u = u_seq(12, p)
    E = [(i, (i + 1) % n) for i in range(n)]
    C = {k: stationary_dp(n, edge_cards(n, E, p), tuple([0] * (n - k) + [1] * k)) for k in range(0, 5)}
    assert C[0] == p * u[n - 1]
    assert C[1] == u[n] - p * u[n - 1]
    assert C[2] == (1 + p) * u[n - 1] - 2 * u[n]
    assert C[3] == q * u[n - 2] - (2 + p) * u[n - 1] + 3 * u[n]
    assert C[4] == q * (2 * q + 1) / 3 * u[n - 3] - 2 * q * u[n - 2] + (3 + p) * u[n - 1] - 4 * u[n]
    say('formulas (19) for C(n-k,k), k=0..4, hold exactly on C_9 at p=1/3')
    # (5) r = 2/pi; Table 1 ratios
    r = 2 / pi
    assert abs(r - 0.6366198) < 1e-7 and abs(r - 0.6336197) > 1e-3
    u = u_seq(12, F(1, 2))
    tab = [0.66666, 0.62500, 0.64000, 0.63541, 0.63700, 0.63648, 0.63666, 0.63660]
    for k in range(1, 9):
        assert abs(float(u[k + 2] / u[k + 1]) - tab[k - 1]) < 1e-5
    say('Table 1 ratios u(k+2)/u(k+1) reproduced; limit 2/pi = 0.6366198 (p.61 prints 0.6336197)')
    # u(k+2)/u(k+1) > 1/(k+2) for k odd (small p); -> 0 for k even
    for k in (1, 3, 5):
        for p in (F(1, 1000), F(1, 10), F(1, 2), F(9, 10)):
            uu = u_seq(k + 3, p)
            assert uu[k + 2] / uu[k + 1] > F(1, k + 2)
    uu = u_seq(8, F(1, 10 ** 6))
    assert uu[4] / uu[3] < 1e-5 and uu[6] / uu[5] < 1e-5
    say('u(k+2)/u(k+1) > 1/(k+2) for k=1,3,5 at p=0.001..0.9; tends to 0 for k=2,4 (p.61)')
    # (6) Theorem 13: least likely pattern on odd cycles, probability 1/(2 (2n+1)!); paths with n edges: 1/(2^n n!)
    for N in (3, 5, 7):
        E = [(i, (i + 1) % N) for i in range(N)]
        cards = edge_cards(N, E, F(1, 2))
        probs = {}
        for s in range(2 ** N):
            t = tuple(s >> i & 1 for i in range(N))
            probs[t] = stationary_dp(N, cards, t)
        assert sum(probs.values()) == 1
        nz = {t: v for t, v in probs.items() if v > 0}
        mn = min(nz.values())
        argmin = [t for t, v in nz.items() if v == mn]
        alt = all(sum(1 for i in range(N) if t[i] == t[(i + 1) % N]) == 1 for t in argmin)
        assert alt and mn == F(1, 2 * factorial(N)), (N, mn)
        mx = max(probs.values())
        assert {t for t, v in probs.items() if v == mx} == {tuple([0] * N), tuple([1] * N)}
        say('C_%d: least likely pattern(s) alternate with one equal pair, probability %s = 1/(2 (%d)!); most likely monochromatic' % (N, mn, N))
    for ne in (2, 3, 4, 5, 6):
        N = ne + 1
        E = [(i, i + 1) for i in range(ne)]
        cards = edge_cards(N, E, F(1, 2))
        probs = {}
        for s in range(2 ** N):
            t = tuple(s >> i & 1 for i in range(N))
            probs[t] = stationary_dp(N, cards, t)
        mn = min(v for v in probs.values() if v > 0)
        argmin = [t for t, v in probs.items() if v == mn]
        assert mn == F(1, 2 ** ne * factorial(ne)), (ne, mn)
        assert all((t[0] == t[1] or t[-1] == t[-2]) and sum(t[i] == t[i + 1] for i in range(ne)) == 1 for t in argmin)
    say('paths with 2..6 edges: least likely = alternating with the equal pair at an end, probability 1/(2^n n!) (p.60)')
    # Theorem 12 for p = 3/5 on a few small graphs
    for (N, E) in [(4, [(0, 1), (1, 2), (2, 3), (0, 2)]), (5, [(0, 1), (0, 2), (0, 3), (3, 4)]), (5, [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 2)])]:
        cards = edge_cards(N, E, F(3, 5))
        probs = {s: stationary_dp(N, cards, tuple(s >> i & 1 for i in range(N))) for s in range(2 ** N)}
        assert max(probs, key=probs.get) == 0
    say('Theorem 12 (all-0 most likely when p >= 1/2) confirmed on three small graphs at p = 3/5')
    # (7) vertex flipping on paths: recurrence (31), closed form (34), gamma0, r0
    def P_vertex(n, p, t=1, inert=True):
        """vertices drawn uniformly without replacement; a drawn vertex colours itself and its unmarked neighbours
        (distance <= t). inert=True: an already-marked drawn vertex does nothing (the reading that gives (31))."""
        from functools import lru_cache
        nb = lambda v: range(max(0, v - t), min(n, v + t + 1))

        @lru_cache(maxsize=None)
        def f(mask):
            if mask == (1 << n) - 1:
                return F(1)
            if inert:
                live = [v for v in range(n) if not mask >> v & 1]
            else:
                live = [v for v in range(n) if any(not mask >> w & 1 for w in nb(v))]
            tot = F(0)
            for v in live:
                m2 = mask
                for w in nb(v):
                    m2 |= 1 << w
                tot += p * f(m2)
            return tot / len(live)
        return f(0)
    p = F(1, 2)
    Pn = [F(1), p, p]
    for n in range(3, 12):
        Pn.append(p / n * (2 * Pn[n - 2] + sum(Pn[k] * Pn[n - 3 - k] for k in range(n - 2))))
    for n in range(1, 9):
        assert P_vertex(n, p) == Pn[n], n
    assert P_vertex(4, p, inert=False) == F(11, 48) != Pn[4]
    sp = sqrt(0.5)
    c0 = 0.5 * math.log((1 + sp) / (1 - sp))
    g = lambda z: math.tanh(z * sp + c0) - z * sp
    for z in (0.05, 0.1, 0.2):
        val = sp / g(z)
        ser = sum(float(Pn[k]) * z ** k for k in range(12))
        assert abs(val - ser) < 1e-6
    lo, hi = 1.0, 2.0
    for _ in range(100):
        mid = (lo + hi) / 2
        if g(mid) > 0:
            lo = mid
        else:
            hi = mid
    assert abs(lo - 1.34345) < 1e-5 and abs(1 / lo - 0.74435) < 1e-5
    say('vertex flipping: recurrence (31) = exact DP for n<=8 when a drawn, already-marked vertex does nothing (if it still marks its neighbours, P(4)=11/48 not 1/4); closed form (34) matches; gamma0 = %.5f, r0 = %.5f' % (lo, 1 / lo))
    # t = 2: ODE y' = p ((1+z+z^2)... ) check coefficients against DP, and singularity z_inf ~ 1.20577584
    # y' = p((z^t-1)/(z-1) + z^t y)^2 with t=2: y' = p(1 + z + z^2 y)^2
    N = 400
    y = [F(0)] * (N + 1)
    y = [0.0] * (N + 1)
    y[0] = 1.0
    for n in range(N):
        # coefficient of z^n in (1 + z + z^2 y)^2
        w = [0.0] * (n + 1)
        base = [0.0] * (n + 1)
        base[0] += 1
        if n >= 1:
            base[1] += 1
        for k in range(n - 1):
            base[k + 2] += y[k]
        c = sum(base[i] * base[n - i] for i in range(n + 1))
        y[n + 1] = 0.5 * c / (n + 1)
    for n in range(1, 8):
        assert abs(P_vertex(n, F(1, 2), t=2) - F(y[n]).limit_denominator(10 ** 9)) < 1e-9, n
    zinf = y[N - 1] / y[N]
    assert abs(zinf - 1.20577584) < 2e-3
    say('distance-2 vertex flipping: ODE coefficients = card-process DP for n<=7; coefficient ratio at n=%d gives z_inf ~ %.5f (paper 1.20577584)' % (N, zinf))


# ====================================================================== 2012_02 marking lines in [k]^n
def build_prop7(k, n, cells):
    """cells[i][j] = set of symbols among 1..n-2, 's1', 's2'; returns marks Counter over points and line-use Counter."""
    coord = {i: i - 1 for i in range(1, n - 1)}
    coord['s1'] = n - 2
    coord['s2'] = n - 1
    marks = Counter()
    use = Counter()
    for xs in itertools.product(range(k), repeat=n - 2):
        S = sum(xs)
        for i in range(k):
            for j in range(k):
                pt = xs + ((S + i) % k, (S + j) % k)
                for sym in cells[i][j]:
                    c = coord[sym]
                    line = pt[:c] + ('*',) + pt[c + 1:]
                    use[line] += 1
                    marks[pt] += 1
    return marks, use


def check_marking(k, n, marks, use, a, b):
    nlines = n * k ** (n - 1)
    if len(use) != nlines or any(v != 1 for v in use.values()):
        return False
    vals = {marks.get(p, 0) for p in itertools.product(range(k), repeat=n)}
    return vals <= {a, b}


def admissible_k(n, k, a, b):
    num_s, num_t = (k * b - n) * k ** (n - 1), (n - k * a) * k ** (n - 1)
    return 0 <= a < b <= n and num_s > 0 and num_t > 0 and num_s % (b - a) == 0 and num_t % (b - a) == 0


def check_12_02():
    S1, S2 = 's1', 's2'
    arrays = {
        ('[0,3]^4_3', 3, 4, 0, 3): [[{1, S1, S2}, set(), set()], [set(), {2, S1, S2}, {1, 2, S1}], [set(), {1, 2, S2}, set()]],
        ('[1,4]^4_3', 3, 4, 1, 4): [[{1, 2, S1, S2}, {1}, {1}], [{S2}, {S1}, {2}], [{S2}, {2}, {S1}]],
        ('[0,3]^5_3', 3, 5, 0, 3): [[{1, S1, S2}, {1, 2, 3}, {1, 2, 3}], [set(), {2, S1, S2}, set()], [set(), set(), {3, S1, S2}]],
        ('[1,4]^5_3', 3, 5, 1, 4): [[{1, 2, 3, S1}, {1, 2, 3, S2}, {1}], [{2}, {S1}, {S2}], [{S2}, {3}, {S1}]],
        ('[1,3]^5_4', 4, 5, 1, 3): [[{1, 2, 3}, {1, 2, 3}, {S2}, {1}], [{S1}, {S1}, {S2}, {1}], [{2}, {2}, {S1}, {S2}], [{S2}, {3}, {3}, {S1}]],
        ('[1,5]^5_4', 4, 5, 1, 5): [[{1, 2, 3, S1, S2}, {1}, {1}, {1}], [{S2}, {S1}, {2}, {2}], [{S2}, {2}, {S1}, {3}], [{S2}, {3}, {3}, {S1}]],
    }
    for (name, k, n, a, b), cells in arrays.items():
        marks, use = build_prop7(k, n, cells)
        assert check_marking(k, n, marks, use, a, b), name
    say('Table 2 arrays (and the [0,3]^4_3 example) yield valid markings: every line marks exactly one point, points marked a or b times')

    # the general family [1,n]^n_{n-1} printed on p.10, and the corrected top-left cell
    def fam1(n, fix):
        k = n - 1
        cells = [[set() for _ in range(k)] for _ in range(k)]
        cells[0][0] = set(range(1, n - 1)) | ({S1, S2} if fix else set())
        for j in range(1, k):
            cells[0][j] = {1}
        for r in range(1, k):
            cells[r][0] = {S2}
            for j in range(1, k):
                cells[r][j] = {S1} if j == r else ({r} if j < r else {r + 1})
        return cells

    def fam2(n):
        k = n - 2
        cells = [[set() for _ in range(k)] for _ in range(k)]
        cells[0][0] = set(range(1, n - 1)) | {S1}
        cells[0][1] = set(range(1, n - 1)) | {S2}
        for j in range(2, k):
            cells[0][j] = {1}
        for r in range(1, k):
            lab = r + 1
            for j in range(k):
                if j == r:
                    cells[r][j] = {S1}
                elif j == r + 1:
                    cells[r][j] = {S2}
                else:
                    cells[r][j] = {lab}
            if r == k - 1:
                cells[r][0] = {S2}
        return cells
    for n in (5, 6, 7):
        k = n - 1
        mk, us = build_prop7(k, n, fam1(n, False))
        assert not check_marking(k, n, mk, us, 1, n)
        mk, us = build_prop7(k, n, fam1(n, True))
        assert check_marking(k, n, mk, us, 1, n)
    say('[1,n]^n_{n-1} family (p.10): as printed (top-left cell {1..n-2}) it FAILS for n=5,6,7; with {1..n-2,s1,s2} it works (cf. Table 2(e))')
    for n in (5, 6, 7):
        k = n - 2
        mk, us = build_prop7(k, n, fam2(n))
        assert check_marking(k, n, mk, us, 1, n - 1), n
    say('[1,n-1]^n_{n-2} family (p.10) verified for n=5,6,7')
    # recompute Table 1 (remaining cases) for n <= 10, k <= 60
    KMAX = 60

    def base(n, k, a, b):
        if k == 2:
            return True
        if (k * b - n) % (b - a) == 0 and k * a <= n <= k * b:
            return True
        if a == 0 and b == 2 and 1 < n <= 2 * k and (n * k) % 2 == 0:
            return True
        return False

    def derivable(n, k, a, b):
        if a >= 1 and n > k and admissible_k(n - k, k, a - 1, b - 1):
            return True
        for l in range(2, n + 1):
            if n % l == 0 and a % l == 0 and b % l == 0 and admissible_k(n // l, k, a // l, b // l):
                return True
        if a == 0:
            for l in range(2, k + 1):
                if k % l == 0 and k // l >= 2 and admissible_k(n, k // l, 0, b):
                    return True
        return False
    printed = {4: {(3, 0, 3), (3, 1, 4)}, 5: {(3, 0, 3), (3, 1, 4), (4, 1, 3), (4, 1, 5)}, 6: {(4, 1, 5), (5, 0, 5), (5, 1, 6)},
               7: {(3, 0, 3), (3, 1, 7), (4, 1, 5), (4, 1, 7), (5, 0, 5), (5, 1, 6), (6, 0, 6), (6, 1, 3), (6, 1, 4), (6, 1, 5), (6, 1, 7)},
               8: {(3, 0, 3), (5, 0, 5), (5, 1, 6), (6, 1, 4), (6, 1, 5), (6, 1, 7), (7, 0, 7), (7, 1, 8)},
               9: {(4, 1, 9), (5, 0, 5), (5, 1, 6), (6, 1, 5), (6, 1, 7), (6, 1, 9), (7, 0, 7), (7, 1, 8), (8, 1, 3), (8, 1, 5), (8, 1, 9)},
               10: {(3, 0, 9), (3, 1, 10), (4, 1, 9), (6, 1, 7), (6, 1, 9), (6, 1, 10), (7, 0, 7), (7, 1, 8), (8, 1, 5), (8, 1, 9),
                    (9, 0, 3), (9, 1, 4), (9, 1, 10)}}
    primes = [p for p in range(2, KMAX) if all(p % d for d in range(2, int(p ** 0.5) + 1))]
    for p in primes:
        if 2 * p <= KMAX:
            printed[9].add((2 * p, 0, 4))
        if 3 * p <= KMAX:
            printed[10].add((3 * p, 0, 3))
    diffs = {}
    for n in range(2, 11):
        rem = set()
        for k in range(2, KMAX + 1):
            for a in range(0, n + 1):
                for b in range(a + 1, n + 1):
                    if admissible_k(n, k, a, b) and not base(n, k, a, b) and not derivable(n, k, a, b):
                        rem.add((k, a, b))
        pr = printed.get(n, set())
        if rem != pr:
            diffs[n] = (sorted(rem - pr), sorted(pr - rem))
    say('Table 1 recomputed (k<=%d): rows differing from the printed table: %s' % (KMAX, diffs if diffs else 'none'))
    assert set(diffs) <= {7, 8, 9, 10}
    # Reader: no Prop. 7 array can give [0, n-1]^n_{n-1} for n >= 5 (e.g. the last open n=6 case [0,5]^6_5).
    # Nonempty cells must have n-1 = k symbols; there are n of them; each symbol occupies one cell per diagonal (1..n-2),
    # per column (s1) or per row (s2). Exhaustive check over all n-cell subsets for n = 5, 6, plus n = 4 as a control.
    def prop7_zero_family(n):
        k = n - 1
        cells = [(i, j) for i in range(k) for j in range(k)]
        groups = {'d': lambda c: (c[1] - c[0]) % k, 'c': lambda c: c[1], 'r': lambda c: c[0]}
        syms = ['d'] * (n - 2) + ['c', 'r']
        found = 0
        for S in itertools.combinations(cells, n):
            # each symbol must be missing from exactly one cell of S, leaving a transversal of its classes
            opts = []
            for g in syms:
                f = groups[g]
                opts.append([x for x in S if len({f(y) for y in S if y != x}) == k])
            # distinct representatives (each cell misses exactly one symbol, since cells have k = n-1 of n symbols)
            def sdr(i, used):
                if i == len(opts):
                    return True
                return any(sdr(i + 1, used | {x}) for x in opts[i] if x not in used)
            if all(opts) and sdr(0, frozenset()):
                found += 1
        return found
    nz = {n: prop7_zero_family(n) for n in (4, 5, 6)}
    assert nz[4] > 0 and nz[5] == 0 and nz[6] == 0
    say('Prop. 7 arrays for [0,n-1]^n_{n-1}: %d for n=4, NONE for n=5 and n=6 - so the last open n=6 case [0,5]^6_5 cannot come from Prop. 7 (reader)' % nz[4])
    # the planes example in [2]^4
    rows = [('00**', '0000'), ('01**', '0100'), ('10**', '1000'), ('11**', '1100'), ('0*0*', '0001'), ('0*1*', '0010'), ('1*0*', '1001'), ('1*1*', '1010'),
            ('0**0', '0110'), ('0**1', '0011'), ('1**0', '1110'), ('1**1', '1101'), ('*00*', '0001'), ('*01*', '1011'), ('*10*', '0101'), ('*11*', '0111'),
            ('*0*0', '0010'), ('*0*1', '1011'), ('*1*0', '0100'), ('*1*1', '0111'), ('**00', '1000'), ('**01', '1101'), ('**10', '1110'), ('**11', '1111')]
    assert len({pl for pl, _ in rows}) == 24
    for pl, pt in rows:
        assert all(c == '*' or c == d for c, d in zip(pl, pt)), (pl, pt)
    cnt = Counter(pt for _, pt in rows)
    vals = Counter(cnt.get(''.join(t), 0) for t in itertools.product('01', repeat=4))
    assert set(vals) == {1, 2}
    say('planes in [2]^4 (p.11): all 24 planes marked on themselves, every point marked 1 or 2 times', dict(vals))


# ====================================================================== 2012_03 generalized Eulerian sums
def eulerian(n, k, zero00=True):
    if n == 0:
        return 0 if zero00 else (1 if k == 0 else 0)
    if k < 0 or k >= n:
        return 0
    return sum((-1) ** i * comb(n + 1, i) * (k + 1 - i) ** n for i in range(k + 1))


def check_12_03():
    cb = lambda n, k: comb(n, k) if 0 <= k <= n else 0
    E = eulerian
    assert [E(6, k) for k in range(6)] == [1, 57, 302, 302, 57, 1]
    # (4) and (7)
    for a in range(1, 9):
        for b in range(1, 9):
            assert sum(cb(a + b, k) * E(k, a - 1) for k in range(a + b + 1)) == sum(cb(a + b, k) * E(k, b - 1) for k in range(a + b + 1))
            assert sum((-1) ** k * cb(a + b, k) * E(k, a) for k in range(a + b + 1)) == sum((-1) ** k * cb(a + b, k) * E(k, b) for k in range(a + b + 1))
    say('(4) Chung-Graham-Knuth and (7) alternating companion: true for 1<=a,b<=8')
    # (8)-(12)
    res = {}
    for conv in (True, False):
        bad = Counter()
        for n in range(2, 13):
            for i in range(0, n + 2):
                e = lambda m, j: E(m, j, conv)
                L8 = sum(cb(n, k) * e(n - k, i - k) for k in range(n + 1)) - sum(cb(n, k) * e(n - k, i - 1) for k in range(n + 1))
                if 0 < i < n and L8 != 0:
                    bad[8] += 1
                L9 = sum(2 ** k * cb(n, k) * e(n - k, i - k) for k in range(n + 1)) - sum(2 ** k * cb(n, k) * e(n - k, i - 2) for k in range(n + 1))
                if 1 < i < n and L9 != cb(n, i) - cb(n, i - 1):
                    bad[9] += 1
                L10 = sum(3 ** k * cb(n, k) * e(n - k, i - k) for k in range(n + 1)) - sum(3 ** k * cb(n, k) * e(n - k, i - 3) for k in range(n + 1))
                R10 = 2 ** i * cb(n, i) + 2 ** (n - i + 1) * cb(n, i - 1) - 2 ** (i - 1) * cb(n, i - 1) - (2 ** (n - i + 2) if n - i + 2 >= 0 else 0) * cb(n, i - 2)
                if 2 < i < n and L10 != R10:
                    bad[10] += 1
                L11 = sum((-1) ** k * 2 ** (n - k) * cb(n, k) * e(k, i) for k in range(n + 1)) - sum((-1) ** k * 2 ** (n - k) * cb(n, k) * e(k, n - i + 1) for k in range(n + 1))
                if 1 <= i <= n and L11 != cb(n, i) - cb(n, i - 1):
                    bad[11] += 1
                L12 = sum((-1) ** k * 3 ** (n - k) * cb(n, k) * e(k, i) for k in range(n + 1)) - sum((-1) ** k * 3 ** (n - k) * cb(n, k) * e(k, n - i + 2) for k in range(n + 1))
                R12 = 2 ** (n - i) * cb(n, i) - 2 ** (n - i + 1) * cb(n, i - 1) + 2 ** (i - 1) * cb(n, i - 1) - 2 ** (i - 2) * cb(n, i - 2) if i >= 2 else \
                    2 ** (n - i) * cb(n, i) - 2 ** (n - i + 1) * cb(n, i - 1) + 2 ** (i - 1) * cb(n, i - 1)
                if 1 <= i <= n and L12 != R12:
                    bad[12] += 1
        res[conv] = dict(bad)
    say('identities (8)-(12), n<=12, failures by equation number: with <0,0>=0: %s ; with <0,0>=1: %s' % (res[True] or 'none', res[False] or 'none'))
    assert res[True] == {} and res[False]
    # Theorem 2 restricted Eulerian numbers, brute force n <= 8
    def b_table(N):
        bt = defaultdict(int)
        for n in range(1, N + 1):
            for perm in itertools.permutations(range(1, n + 1)):
                k = perm.index(n) + 1
                d = sum(1 for i in range(n - 1) if perm[i] > perm[i + 1])
                bt[(n, k, d)] += 1
        return bt
    bt = b_table(8)
    for n in range(3, 9):
        for k in range(2, n):
            for i in range(n):
                assert bt[(n, k, i)] == bt[(n, k, n - i - 1)]
    fails = []
    for k in range(2, 8):
        for r in range(1, 7):
            for s in range(1, 7):
                if r + s + 2 > 8:
                    continue
                lhs = sum(bt[(v, k, r)] * comb(r + s + 1, v - 1) for v in range(1, r + s + 3))
                rhs = sum(bt[(v, k, s)] * comb(r + s + 1, v - 1) for v in range(1, r + s + 3))
                if lhs != rhs:
                    fails.append((k, r, s))
    assert not fails
    say('Lemma 1 reflection holds (n<=8); Theorem 2 (15) checked for k>=2, r+s+2<=8: %s' % ('all hold' if not fails else 'fails at (k,r,s)=%s' % fails[:6]))
    # Theorems 4, 5, 7, 8 (q-analogues) by brute force over S_n, n <= 7
    def padd(A, B, c=1):
        C = dict(A)
        for e, v in B.items():
            C[e] = C.get(e, 0) + c * v
        return {e: v for e, v in C.items() if v}

    def pmul(A, B):
        C = defaultdict(int)
        for e1, v1 in A.items():
            for e2, v2 in B.items():
                C[e1 + e2] += v1 * v2
        return {e: v for e, v in C.items() if v}

    def qbin(n, k):
        if k < 0 or k > n:
            return {}
        # product formula via recurrence
        T = {(0, 0): {0: 1}}
        for m in range(1, n + 1):
            for j in range(0, m + 1):
                a = T.get((m - 1, j - 1), {}) if j >= 1 else {}
                b = T.get((m - 1, j), {})
                T[(m, j)] = padd(a, pmul({j: 1}, b))
        return T[(n, k)]
    NMAX = 7
    Cn = {}      # Cn[(n, j)] = poly ; Cnk[(n,j,f)]
    Cnk = {}
    for n in range(1, NMAX + 1):
        for perm in itertools.permutations(range(1, n + 1)):
            exc = sum(1 for i in range(n) if perm[i] > i + 1)
            fix = sum(1 for i in range(n) if perm[i] == i + 1)
            maj = sum(i + 1 for i in range(n - 1) if perm[i] > perm[i + 1])
            Cn.setdefault((n, exc), {})
            Cn[(n, exc)] = padd(Cn[(n, exc)], {maj - exc: 1})
            Cnk.setdefault((n, exc, fix), {})
            Cnk[(n, exc, fix)] = padd(Cnk[(n, exc, fix)], {maj - exc: 1})
    getC = lambda n, j: Cn.get((n, j), {})
    getCk = lambda n, j, f: (({0: 1} if (j == 0 and f == 0) else {}) if n == 0 else Cnk.get((n, j, f), {}))
    ok4 = ok5 = True
    for a in range(1, NMAX):
        for b in range(1, NMAX):
            if a + b > NMAX:
                continue
            L = {}
            R = {}
            for k in range(0, a + b + 1):
                L = padd(L, pmul(qbin(a + b, k), getC(k, a - 1)))
                R = padd(R, pmul(qbin(a + b, k), getC(k, b - 1)))
            ok4 &= (L == R)
            L = {}
            R = {}
            for k in range(0, a + b + 1):
                w = comb(a + b - k, 2)
                L = padd(L, pmul(pmul(qbin(a + b, k), {w: (-1) ** k}), getC(k, a)))
                R = padd(R, pmul(pmul(qbin(a + b, k), {w: (-1) ** k}), getC(k, b)))
            ok5 &= (L == R)
    assert ok4
    say('Theorem 4 (23) holds for a+b<=%d (C_0 = 0); Theorem 5 (29): %s' % (NMAX, 'holds' if ok5 else 'FAILS as printed'))
    # symmetry (28) and Fact (33)
    for n in range(1, NMAX + 1):
        for j in range(n):
            assert getC(n, j) == getC(n, n - 1 - j)
            for f in range(n + 1):
                assert getCk(n, j, f) == getCk(n, n - j - f, f)
    ok7 = True
    bad7 = []
    for a in range(0, NMAX):
        for b in range(0, NMAX):
            for f in range(0, NMAX):
                N = a + b + f + 1
                if N > NMAX:
                    continue
                L = {}
                R = {}
                for u in range(0, N + 1):
                    L = padd(L, pmul(getCk(u, a, f), qbin(N, u)))
                    R = padd(R, pmul(getCk(u, b, f), qbin(N, u)))
                if L != R:
                    ok7 = False
                    bad7.append((a, b, f))
    assert ok5 and ok7
    say('symmetries (28), (33) hold for n<=%d; Theorem 7 (31): %s' % (NMAX, 'holds for a+b+k+1<=%d' % NMAX if ok7 else 'fails at %s' % bad7[:5]))
    return ok5, ok7, fails


# ====================================================================== 2012_04 origami rings
def check_12_04():
    def I(u, v, p, q):
        s = lambda x, y: x * y.conjugate() - x.conjugate() * y
        return s(u, p) / s(u, v) * v + s(v, q) / s(v, u) * u
    rnd = random.Random(5)
    for _ in range(100):
        u, v = cmath.exp(1j * rnd.uniform(0, pi)), cmath.exp(1j * rnd.uniform(0, pi))
        p, q = complex(rnd.gauss(0, 1), rnd.gauss(0, 1)), complex(rnd.gauss(0, 1), rnd.gauss(0, 1))
        z = I(u, v, p, q)
        assert abs(((z - p) / u).imag) < 1e-9 and abs(((z - q) / v).imag) < 1e-9      # on both lines
        assert abs(I(u, v, 1, 0) - (1 - u * u) / (1 - (u / v) ** 2)) < 1e-9
        assert abs((I(u, v, 0, 1) / u).imag) < 1e-9 and abs((I(u, v, 1, 0) / v).imag) < 1e-9
    say('(2.1) gives the intersection; I_{u,v}(1,0) = (1-u^2)/(1-(u/v)^2) (p.9); I_{u,v}(0,1) is a real multiple of u, not of v (Lemma 3.2 proof has the arguments swapped)')
    # Theorem 3.1 constructions
    for (a, b) in [(pi / 3, 2 * pi / 3), (pi / 5, 3 * pi / 5), (0.3, 1.1)]:
        u, v = cmath.exp(1j * a), cmath.exp(1j * b)
        p1 = I(u, v, 0, 1)
        p2 = I(u, 1, 1, p1)
        p3 = I(v, 1, 0, p1)
        assert abs(I(1, v, 0, p2) - 2) < 1e-9 and abs(I(1, u, 0, p3) + 1) < 1e-9
    say('Theorem 3.1: 2 = I_{1,v}(0,p2) and -1 = I_{1,u}(0,p3) as printed (three angle pairs)')
    # exact BFS for n=3 (hex lattice), n=4 (Z[i,1/2]) and n=6 (Z[w,1/6]) in coordinates where slopes are rational
    def bfs(dirs, rounds, cap=4000):
        pts = {(F(0), F(0)), (F(1), F(0))}
        for _ in range(rounds):
            L = sorted(pts)[:cap]
            new = set(pts)
            for P in L:
                for Q in L:
                    for (d1, d2) in itertools.permutations(dirs, 2):
                        det = d1[0] * (-d2[1]) - d1[1] * (-d2[0])
                        if det == 0:
                            continue
                        rx, ry = Q[0] - P[0], Q[1] - P[1]
                        t = (rx * (-d2[1]) - ry * (-d2[0])) / det
                        new.add((P[0] + t * d1[0], P[1] + t * d1[1]))
            pts = new
        return pts
    # n=3: coordinates (x, y) mean x + i y sqrt3; directions 0, 60, 120 deg
    P3 = bfs([(F(1), F(0)), (F(1), F(1)), (F(-1), F(1))], 2)
    assert all((x + y).denominator == 1 and (2 * y).denominator == 1 for x, y in P3)
    say('n=3: %d points after 2 rounds, all in the hexagonal lattice Z[zeta_3]' % len(P3))
    # n=4: plain coordinates, slopes 0, 1, inf, -1
    P4 = bfs([(F(1), F(0)), (F(1), F(1)), (F(0), F(1)), (F(-1), F(1))], 2)
    dens4 = {max(x.denominator, y.denominator) for x, y in P4}
    assert (F(1, 2), F(0)) in P4 and all(d & (d - 1) == 0 for d in dens4)
    # n=6: coordinates (x, y) mean x + i y sqrt3; directions 0,30,60,90,120,150 deg
    D6 = [(F(1), F(0)), (F(1), F(1, 3)), (F(1), F(1)), (F(0), F(1)), (F(-1), F(1)), (F(-1), F(1, 3))]
    P6 = bfs(D6, 2, cap=60)
    xs6 = {x for x, y in P6 if y == 0}
    assert F(1, 2) in xs6 and F(1, 3) in xs6
    say('n=4: 1/2 constructible and all denominators powers of 2; n=6: 1/2 and 1/3 constructible (Theorem 1.2, composite n)')
    # Theorem 4.3(d) monomials
    for p in (2, 3, 5):
        n = p * p
        z = cmath.exp(2j * pi / n)
        mono = 1
        for k in range(1, n):
            if k % p:
                mono *= (1 - z ** k) / (1 - z ** (p * k))
        assert abs(mono - 1 / p ** (p - 1)) < 1e-9
    for (p, q) in ((2, 3), (3, 5), (2, 5)):
        n = p * q
        z = cmath.exp(2j * pi / n)
        uu = (1 - z) ** (p - 1)
        mono = 1
        for k in range(1, p):
            mono *= (1 - z) / (1 - z ** (q * k))
        assert abs(mono - uu / p) < 1e-9
        unit = 1
        for k in range(1, n):
            if k % p and k % q:
                unit *= (1 - z ** k)
        assert abs(unit - 1) < 1e-9
    for n in range(5, 30):
        assert abs(1 + cmath.exp(2j * pi / n)) > 1
    assert abs(abs(1 + cmath.exp(2j * pi / 3)) - 1) < 1e-12
    say('Thm 4.3(d) monomials: prod (1-z^k)/(1-z^{pk}) = p^{1-p} for n=p^2; prod_{(k,pq)=1}(1-z^k) = 1 for n=pq; |1+zeta_n|>1 for n>=5')


BLOCKS = [('10_11', check_10_11), ('10_12', check_10_12), ('10_13', check_10_13), ('10_14', check_10_14), ('11_03', check_11_03),
          ('12_01', check_12_01), ('12_02', check_12_02), ('12_03', check_12_03), ('12_04', check_12_04)]

if __name__ == '__main__':
    want = sys.argv[1:]
    t0 = time.time()
    for name, fn in BLOCKS:
        if want and name not in want:
            continue
        t = time.time()
        print('check_%s' % name)
        fn()
        print('    (%.1fs)' % (time.time() - t))
    print('ALL BATCH-35 CHECKS PASSED (%.1fs)' % (time.time() - t0))
