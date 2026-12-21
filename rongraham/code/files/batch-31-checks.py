#!/usr/bin/env python3
"""Batch 31 reader computations (2005-2006).  Plain python3, standard library only.

    python3 batch-31-checks.py            # all default blocks (about 40 s)
    python3 batch-31-checks.py 06_01      # one block
    python3 batch-31-checks.py heights    # optional: root quadruples by height to T=1600 (about 20 s more)

Blocks: check_05_03, check_06_01, check_06_02, check_06_03, check_06_04, check_06_06, check_06_07, check_06_08.
"""
import sys, math, itertools, random
from fractions import Fraction as Fr
from math import gcd, comb

FAIL = []
def report(name, ok, extra=""):
    print(("  ok   " if ok else "  FAIL ") + name + (("   -- " + str(extra)) if extra != "" else ""))
    if not ok: FAIL.append(name)
def section(t): print("\n== " + t)

# ---------- small exact linear algebra ----------
def mm(A, B): return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def tr(A): return [list(r) for r in zip(*A)]
def eye(n): return [[Fr(int(i == j)) for j in range(n)] for i in range(n)]
def eq(A, B): return all(Fr(a) == Fr(b) for ra, rb in zip(A, B) for a, b in zip(ra, rb))
def F(M): return [[Fr(x) for x in r] for r in M]

# ---------- Apollonian matrices (dimension 2) ----------
QD = F([[Fr(1, 2) if i == j else Fr(-1, 2) for j in range(4)] for i in range(4)])
QW = F([[0, -4, 0, 0], [-4, 0, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]])
QL = F([[-1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
J0 = [[Fr(x, 2) for x in r] for r in [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]]
def S(i):
    M = eye(4)
    M[i] = [Fr(2)] * 4; M[i][i] = Fr(-1)
    return M
def ST(i): return tr(S(i))
Dual = [[Fr(-1, 2) if i == j else Fr(1, 2) for j in range(4)] for i in range(4)]

# ---------------------------------------------------------------------------
# 2005_03  Graham, Lagarias, Mallows, Wilks, Yan: Apollonian circle packings I
# ---------------------------------------------------------------------------
def check_05_03():
    section("2005_03 Apollonian packings I: the Apollonian, dual and super-Apollonian groups")
    ok = all(eq(mm(mm(tr(M), QD), M), QD) for i in range(4) for M in (S(i), ST(i)))
    report("S_i and S_i^T = S_i^perp lie in Aut(Q_D) (4.4), (5.1)", ok)
    report("Q_D = J0^T Q_L J0 with J0 = J0^T = J0^{-1} (3.12)-(3.13)", eq(mm(mm(tr(J0), QL), J0), QD) and eq(mm(J0, J0), eye(4)))
    W0 = F([[2, 0, 0, 1], [2, 0, 0, -1], [0, 1, 1, 0], [0, 1, -1, 0]])
    A = mm(J0, W0)
    report("W0 (3.15) satisfies W^T Q_D W = Q_W; A = J0 W0 gives Q_W = A^T Q_L A (3.16); det W0 = +-8 (3.20)",
           eq(mm(mm(tr(W0), QD), W0), QW) and eq(mm(mm(tr(A), QL), A), QW) and abs(det(W0)) == 8)
    report("duality operator D = -Q_D is in Aut(Q_D), D^2 = I and D^T S_i D = S_i^T (Thm 5.2)",
           eq(Dual, [[-x for x in r] for r in QD]) and eq(mm(Dual, Dual), eye(4)) and eq(mm(mm(Dual, QD), Dual), QD)
           and all(eq(mm(mm(tr(Dual), S(i)), Dual), ST(i)) for i in range(4)))
    report("Coxeter relations (6.2): S_i S_j^T = S_j^T S_i for i != j", all(eq(mm(S(i), ST(j)), mm(ST(j), S(i))) for i in range(4) for j in range(4) if i != j))
    # normal-form words U_n ... U_1 (Thm 6.1): (i) U_k != U_{k-1}; (ii) U_k = S_j^T  =>  U_{k-1} not in {S_i : i != j}
    gens = [("S", i) for i in range(4)] + [("T", i) for i in range(4)]
    mat = {("S", i): [[int(x) for x in r] for r in S(i)] for i in range(4)}
    mat.update({("T", i): [[int(x) for x in r] for r in ST(i)] for i in range(4)})
    def imm(A, B): return [[sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    counts = []; layer = [((g,), mat[g]) for g in gens]; okf = all(sum(map(sum, M)) == 8 for _, M in layer)
    counts.append(len(layer))
    for n in range(2, 8):
        new = []
        for w, M in layer:
            last = w[-1]
            for g in gens:
                if g == last: continue
                if g[0] == "T" and last[0] == "S" and last[1] != g[1]: continue
                U = imm(mat[g], M)
                okf &= sum(map(sum, U)) > sum(map(sum, M))
                new.append((w + (g,), U))
        layer = new; counts.append(len(layer))
    report("Thm 6.1: number of normal-form words of length n is 9*5^(n-1) - 1 (n = 1..7), and the size f(U) = 1^T U 1 strictly increases along every normal-form word",
           counts == [9 * 5 ** (n - 1) - 1 for n in range(1, 8)] and okf, counts)
    report("Thm 4.1: stage-m partial packing has 2(3^m + 1) circles and 4*3^m lunes (4 + sum of 4*3^(n-1))",
           all(4 + sum(4 * 3 ** (n - 1) for n in range(1, m + 1)) == 2 * (3 ** m + 1) for m in range(12)))

def det(M):
    M = [[Fr(x) for x in r] for r in M]; n = len(M); d = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None: return Fr(0)
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return d

# ---------------------------------------------------------------------------
# 2006_01  Apollonian circle packings II: super-Apollonian group and integral packings
# ---------------------------------------------------------------------------
G_CAT = 0.915965594177219015   # Catalan's constant = L(2, chi_{-4})
def Nformula(n):     # 2003_02 Theorem 4.3 (n >= 2): primitive root quadruples (-n, b, c, d)
    ps = []; k = n; p = 2
    while p * p <= k:
        if k % p == 0:
            ps.append(p)
            while k % p == 0: k //= p
        p += 1
    if k > 1: ps.append(k)
    prod = Fr(n, 4)
    for p in ps: prod *= 1 - Fr(0 if p == 2 else (1 if p % 4 == 1 else -1), p)
    return prod + Fr(2) ** (len(ps) - (1 if n % 4 == 2 else 0) - 1)
def Nroot(m):        # brute force via reduced forms (2003_02 Thm 4.2), as in batch-29-checks.py
    cnt = 0; A = 1
    while 3 * A * A <= 4 * m * m:
        for B in range(0, A // 2 + 1):
            num = m * m + B * B
            if num % A: continue
            C = num // A
            if C < A: continue
            x, y = A + m, C + m; z = -m + x + y - 2 * B
            if gcd(gcd(m, x), gcd(y, z)) == 1: cnt += 1
        A += 1
    return cnt
def root_quadruples_by_height(T):
    cnt = 0; T2 = T * T
    for n in range(1, T + 1):
        if 4 * n * n > T2: break
        for A in range(1, T + 1):
            if (n + A) ** 2 + n * n > T2: break
            for B in range(0, A // 2 + 1):
                num = n * n + B * B
                if num % A: continue
                C = num // A
                if C < A: continue
                v = (-n, n + A, n + C, n + A + C - 2 * B)
                if sum(x * x for x in v) <= T2 and gcd(gcd(v[0], v[1]), gcd(v[2], v[3])) == 1: cnt += 1
    return cnt
def root_region_area(steps=20000):
    """area on S^2 of directions u with (1,u) = J0-image of an ordered root quadruple a<=0<=b<=c<=d, a+b+c>=d"""
    TWO_PI = 2 * math.pi
    def arcset(A, B, C):
        R = math.hypot(A, B)
        if R == 0: return [(0, TWO_PI)] if C >= 0 else []
        t = C / R
        if t >= 1: return [(0, TWO_PI)]
        if t <= -1: return []
        th = math.atan2(B, A); w = math.acos(t); lo = (th + w) % TWO_PI; hi = lo + TWO_PI - 2 * w
        return [(lo, hi)] if hi <= TWO_PI else [(lo, TWO_PI), (0, hi - TWO_PI)]
    def inter(P, Q):
        return [(max(a, c), min(b, d)) for a, b in P for c, d in Q if min(b, d) > max(a, c)]
    def L(z):
        r = math.sqrt(max(0.0, 1 - z * z)); Sx = [(0, TWO_PI)]
        # a<=0: X+Y+Z<=-1 ; b>=0: -X+Y+Z<=1 ; b<=c: X<=Y ; c<=d: Y<=Z ; a+b+c>=d: Z-X-Y<=1   (X = r cos, Y = r sin, Z = z)
        for A_, B_, C_ in ((r, r, -1 - z), (-r, r, 1 - z), (1, -1, 0), (0, r, z), (-r, -r, 1 - z)):
            Sx = inter(Sx, arcset(A_, B_, C_))
        return sum(b - a for a, b in Sx)
    h = math.pi / steps
    return sum(L(-math.cos((i + .5) * h)) * math.sin((i + .5) * h) * h for i in range(steps))

def check_06_01(heights=False):
    section("2006_01 Apollonian packings II: super-packings, strong and super-integrality, covolume")
    def At(m, n, g): return F([[Fr(2 * (n + 1), g), 0, 0, 1], [Fr(2 * (1 - n), g), 0, 0, -1], [Fr(m * m + n * n - 1, g), g, m, n], [Fr((m - 2) ** 2 + n * n - 1, g), g, m - 2, n]])
    def Bt(m, n, g): return F([[Fr(2 * (m + 1), g), 0, 1, 0], [Fr(2 * (1 - m), g), 0, -1, 0], [Fr(m * m + n * n - 1, g), g, m, n], [Fr(m * m + (n - 2) ** 2 - 1, g), g, m, n - 2]])
    ok = all(eq(mm(mm(tr(X(m, n, g)), QD), X(m, n, g)), QW) for X in (At, Bt) for m in range(-3, 4) for n in range(-3, 4) for g in (1, 2, 3, 4, 7))
    report("(5.2): the augmented matrices of A_{m,n}[g], B_{m,n}[g] satisfy W^T Q_D W = Q_W (m, n in -3..3, g in 1,2,3,4,7)", ok)
    # identities in the proof of Thm 5.2 (curvature-center 4x3 parts)
    def A3(m, n, g): return [r[1:] for r in At(m, n, g)]
    def B3(m, n, g): return [r[1:] for r in Bt(m, n, g)]
    def P(i, j):
        M = eye(4); M[i], M[j] = M[j], M[i]; return M
    ok = True
    for m in range(-2, 3):
        for n in range(-2, 3):
            ok &= eq(mm(mm(P(2, 3), S(2)), A3(m, n, 1)), A3(m - 2, n, 1)) and eq(mm(mm(P(2, 3), S(3)), A3(m, n, 1)), A3(m + 2, n, 1))
            ok &= eq(mm(mm(P(2, 3), S(2)), B3(m, n, 1)), B3(m, n - 2, 1)) and eq(mm(mm(P(2, 3), S(3)), B3(m, n, 1)), B3(m, n + 2, 1))
            ok &= eq(mm(mm(P(0, 1), ST(0)), A3(m, n, 1)), A3(m, n + 2, 1)) and eq(mm(mm(P(0, 1), ST(1)), A3(m, n, 1)), A3(m, n - 2, 1))
            ok &= eq(mm(mm(P(0, 1), ST(0)), B3(m, n, 1)), B3(m + 2, n, 1)) and eq(mm(mm(P(0, 1), ST(1)), B3(m, n, 1)), B3(m - 2, n, 1))
    report("proof of Thm 5.2: the eight reduction identities P(34)S3 A_{m,n} = A_{m-2,n}, ..., P(12)S2^T B_{m,n} = B_{m-2,n}", ok)
    # Thm 8.1 / Table 1: which reduced forms have integral augmented matrices
    integral = []
    for g in range(1, 13):
        for name, X in (("A", At), ("B", Bt)):
            for m in (0, 1):
                for n in (0, 1):
                    W = X(m, n, g)
                    if all(x.denominator == 1 for r in W for x in r):
                        colg = tuple(math.gcd(*[int(W[r][c]) for r in range(4)]) for c in range(4))
                        integral.append((g, name, m, n, colg))
    by_g = {g: sum(1 for t in integral if t[0] == g) for g in range(1, 13)}
    report("Thm 8.1/8.2: super-integral reduced forms exist only for g = 1, 2, 4 (8, 4, 2 of them): 14 geometric super-packings, 48*14 = 672 = 384(1+1/2+1/4) orbits",
           by_g == {1: 8, 2: 4, 3: 0, 4: 2, 5: 0, 6: 0, 7: 0, 8: 0, 9: 0, 10: 0, 11: 0, 12: 0} and 48 * len(integral) == 672 == 384 * Fr(7, 4))
    table1 = {(1, 1, 1, 1): 96, (2, 1, 1, 1): 96, (1, 1, 2, 1): 48, (1, 1, 1, 2): 48, (4, 1, 2, 1): 48, (4, 1, 1, 2): 48,
              (1, 2, 1, 1): 96, (2, 2, 2, 1): 48, (2, 2, 1, 2): 48, (1, 4, 2, 1): 48, (1, 4, 1, 2): 48}
    mine = {}
    for t in integral: mine[t[4]] = mine.get(t[4], 0) + 48
    report("Table 1 (column-gcd vectors and orbit counts) reproduced", mine == table1, sorted(mine.items()))
    J0S1J0 = mm(mm(J0, S(0)), J0)
    report("Lemma 7.5: J0 S1 J0 = [[2,-1,-1,-1],[1,0,-1,-1],[1,-1,0,-1],[1,-1,-1,0]], J0 P34 J0 = P34, J0 D J0 = diag(1,-1,-1,-1)",
           eq(J0S1J0, [[2, -1, -1, -1], [1, 0, -1, -1], [1, -1, 0, -1], [1, -1, -1, 0]]) and eq(mm(mm(J0, P(2, 3)), J0), P(2, 3))
           and eq(mm(mm(J0, Dual), J0), [[1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, -1]]))
    # Reader: Thm 6.3 + 2003_02 Thm 4.3 => circles of curvature n of the standard super-packing centred in the unit square
    # number N_root(n); hence sum_{n<=N} N_root(n) ~ N^2/(8G), G Catalan's constant.
    report("Thm 4.3 formula = brute force for 2 <= n <= 40 (as in batch 29)", all(Nformula(n) == Nroot(n) for n in range(2, 41)))
    for N in (500, 2000):
        s = 1 + sum(Nformula(n) for n in range(2, N + 1))      # n = 1: the single root quadruple (-1,2,2,3)
        report("reader: sum_{n<=%d} N_root(n) / (N^2/(8G)) = %.4f (-> 1; excess ~ 15/N)" % (N, s / (N * N / (8 * G_CAT))), abs(s / (N * N / (8 * G_CAT)) - 1) < 20.0 / N)
    area = root_region_area()
    c = 1.5 / G_CAT * area / (4 * math.pi) / 2
    report("reader: cone-measure prediction for primitive root quadruples of height <= T: c T^2 with c = (3/(2G)) * area/(8 pi) = %.6f" % c, abs(c - 0.005278) < 2e-5, "area %.6f" % area)
    cnt = root_quadruples_by_height(800)
    report("reader: count at T=800 is %d, count/T^2 = %.5f, within 3%% of c (scratch b31: 0.005365 at T=1600, 0.005315 at 3200, 217016 = 0.005298 T^2 at 6400 -- excess over c halves per doubling)" % (cnt, cnt / 800 ** 2),
           abs(cnt / 800 ** 2 / c - 1) < 0.03)
    if heights:
        cnt = root_quadruples_by_height(1600)
        report("reader: count at T=1600 is %d (= 13735 of the b31 scratch run), ratio %.5f" % (cnt, cnt / 1600 ** 2), cnt == 13735)

# ---------------------------------------------------------------------------
# 2006_02  Apollonian circle packings III: higher dimensions
# ---------------------------------------------------------------------------
def QDn(n): return [[Fr(int(i == j)) - Fr(1, n) for j in range(n + 2)] for i in range(n + 2)]
def Sn(n, j):
    M = eye(n + 2); M[j] = [Fr(2, n - 1)] * (n + 2); M[j][j] = Fr(-1); return M
def Sperp(n, j):
    M = eye(n + 2)
    for i in range(n + 2): M[i][j] = Fr(2)
    M[j][j] = Fr(-1); return M
def factor(n):
    f = {}; d = 2
    while d * d <= n:
        while n % d == 0: f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f
def sqfree(x):           # integer representative of the square class of a nonzero rational
    x = Fr(x); v = x.numerator * x.denominator; s = -1 if v < 0 else 1; v = abs(v); r = 1
    for p, e in factor(v).items():
        if e % 2: r *= p
    return s * r
def legendre(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)
def hilbert(a, b, p):
    if p == 0: return -1 if (a < 0 and b < 0) else 1
    al = be = 0
    while a % p == 0: a //= p; al += 1
    while b % p == 0: b //= p; be += 1
    if p == 2:
        e = lambda u: ((u - 1) // 2) % 2
        w = lambda u: ((u * u - 1) // 8) % 2
        return (-1) ** ((e(a) * e(b) + al * w(b) + be * w(a)) % 2)
    s = (-1) ** ((al * be * ((p - 1) // 2)) % 2)
    return s * (legendre(a, p) ** be) * (legendre(b, p) ** al)
def diag_ldl(M):
    M = [[Fr(x) for x in r] for r in M]; n = len(M); d = []
    for k in range(n):
        if M[k][k] == 0:
            j = next(j for j in range(k + 1, n) if M[k][j] != 0)   # make the pivot nonzero: x_k += x_j
            for r in range(n): M[r][k] += M[r][j]
            for c in range(n): M[k][c] += M[j][c]
        p = M[k][k]; d.append(p)
        for i in range(k + 1, n):
            f = M[i][k] / p
            for j in range(k, n): M[i][j] -= f * M[k][j]
        for j in range(k + 1, n): M[k][j] = Fr(0)
        for i in range(k + 1, n): M[i][k] = Fr(0)
    return d
def rat_equiv(d1, d2):
    a = [sqfree(x) for x in d1]; b = [sqfree(x) for x in d2]
    if len(a) != len(b) or sqfree(math.prod(a)) != sqfree(math.prod(b)): return False
    primes = {0, 2}
    for x in a + b: primes |= set(factor(abs(x)))
    for p in primes:
        h1 = math.prod(hilbert(a[i], a[j], p) for i in range(len(a)) for j in range(i + 1, len(a)))
        h2 = math.prod(hilbert(b[i], b[j], p) for i in range(len(b)) for j in range(i + 1, len(b)))
        if p == 0:
            if sum(1 for x in a if x < 0) != sum(1 for x in b if x < 0): return False
        elif h1 != h2: return False
    return True
def check_06_02():
    section("2006_02 Apollonian packings III: higher dimensions")
    ok = True
    for n in range(2, 9):
        Q = QDn(n)
        for j in range(n + 2):
            ok &= eq(mm(mm(tr(Sn(n, j)), Q), Sn(n, j)), Q) and eq(mm(mm(tr(Sperp(n, j)), Q), Sperp(n, j)), Q)
        ok &= all(eq(mm(Sn(n, j), Sperp(n, k)), mm(Sperp(n, k), Sn(n, j))) for j in range(n + 2) for k in range(n + 2) if j != k)
    report("(4.1)-(4.4): S_j and S_j^perp lie in Aut(Q_{D,n}) and S_j S_k^perp = S_k^perp S_j (j != k), n = 2..8", ok)
    M = mm(Sn(3, 0), Sn(3, 1)); M3 = mm(mm(M, M), M)
    report("Thm 5.1: in dimension 3, (S_j S_k)^3 = I", eq(M3, eye(5)) and all(eq(mm(mm(mm(Sn(3, j), Sn(3, k)), mm(Sn(3, j), Sn(3, k))), mm(Sn(3, j), Sn(3, k))), eye(5)) for j in range(5) for k in range(5) if j != k))
    ok = True
    for n in range(4, 9):
        M = mm(Sn(n, 0), Sn(n, 1)); t = sum(M[i][i] for i in range(n + 2))
        ok &= t == n + 2 * (2 * Fr(1, (n - 1) ** 2) - 1)       # trace = n + 2 cos(theta_n), cos(theta_n/2) = 1/(n-1)
        P = eye(n + 2)
        for k in range(1, 13):
            P = mm(P, M); ok &= not eq(P, eye(n + 2))
    report("Thm 4.1: for n = 4..8, S1 S2 has rotation angle theta_n with cos(theta_n/2) = 1/(n-1) (trace check) and (S1 S2)^k != I for k <= 12", ok)
    report("Lemma 6.4: det Q_{D,n} = -2/n (n = 2..12)", all(det(QDn(n)) == Fr(-2, n) for n in range(2, 13)))
    # Theorem 6.3 and the reader's completion of the open question in Section 8 (Hasse-Minkowski, independent diagonalisation)
    DW = []; WL = []; DL = []
    for n in range(2, 151):
        dD = diag_ldl(QDn(n)); dW = [-2] + [2] * (n + 1); dL = [-1] + [1] * (n + 1)
        if rat_equiv(dD, dW): DW.append(n)
        if rat_equiv(dW, dL): WL.append(n)
        if rat_equiv(dD, dL): DL.append(n)
    sq = {k * k for k in range(1, 20)}
    report("Thm 6.3 (independent Hasse-Minkowski check, n = 2..150): Q_D ~_Q Q_W iff n = 2k^2 or n an odd square",
           DW == [n for n in range(2, 151) if (n % 2 == 0 and n // 2 in sq) or (n % 2 == 1 and n in sq)], DW)
    report("reader (answers Sec. 8): Q_W ~_Q Q_L iff n even; Q_D ~_Q Q_L iff n = 2k^2 -- the paper's necessary conditions are sufficient",
           WL == [n for n in range(2, 151) if n % 2 == 0] and DL == [n for n in range(2, 151) if n % 2 == 0 and n // 2 in sq], DL)
    # explicit rational equivalence Q_W,n ~ Q_L,n for even n: blocks [[1,1],[1,-1]] (<1,1> -> <2,2>) and [[3/2,1/2],[1/2,3/2]] (<-1,1> -> <-2,2>)
    ok = True
    for n in (2, 4, 6, 8):
        m = n + 2; P = [[Fr(0)] * m for _ in range(m)]
        P[0][0], P[0][1], P[1][0], P[1][1] = Fr(3, 2), Fr(1, 2), Fr(1, 2), Fr(3, 2)
        for b in range(2, m, 2):
            P[b][b], P[b][b + 1], P[b + 1][b], P[b + 1][b + 1] = Fr(1), Fr(1), Fr(1), Fr(-1)
        L = [[Fr(0)] * m for _ in range(m)]
        for i in range(m): L[i][i] = Fr(-1 if i == 0 else 1)
        D2 = [[Fr(0)] * m for _ in range(m)]
        for i in range(m): D2[i][i] = Fr(-2 if i == 0 else 2)
        ok &= eq(mm(mm(tr(P), L), P), D2)
    report("reader: explicit rational P with P^T diag(-1,1,...,1) P = diag(-2,2,...,2) for n = 2,4,6,8 (so Q_W,n ~ Q_L,n)", ok)
    report("Sec. 3.1 slip: 'n = 2k^2 for even k' would exclude n = 2 (k = 1), where Q_D ~ Q_W holds (Part I)", 2 in DW)

# ---------------------------------------------------------------------------
# 2006_03  Graham, Solymosi: monochromatic equilateral right triangles on the integer grid
# ---------------------------------------------------------------------------
def corner_free_two_colouring(N):
    cells = [(x, y) for x in range(N) for y in range(N)]
    col = {}
    def bad(x, y):
        c = col[(x, y)]
        for d in range(1, N):
            for (a, b), (p, q) in ((((x - d, y), (x - d, y + d))), (((x, y - d), (x + d, y - d))), (((x + d, y), (x, y + d)))):
                if (a, b) in col and (p, q) in col and col[(a, b)] == c == col[(p, q)]: return True
        return False
    def rec(i):
        if i == len(cells): return True
        for c in (0, 1):
            col[cells[i]] = c
            if not bad(*cells[i]) and rec(i + 1): return True
            del col[cells[i]]
        return False
    return rec(0)
def check_06_03():
    section("2006_03 Graham-Solymosi: corners")
    ok = True
    for r in range(1, 6):
        N = (2 * r) ** (2 ** r); s = Fr(N, r); okab = True
        for i in range(1, r + 1):
            okab &= s >= Fr(N, 2 ** (2 ** (i - 1) - 1) * r ** (2 ** i - 1)) and s >= Fr(r, i)
            if i < r: s = s * (s - 1) / 2 / ((r - i) * N)
        ok &= okab and s >= 2
    report("Lemma 3: with N = (2r)^(2^r), s_1 = N/r and s_{i+1} = C(s_i,2)/((r-i)N), (a) and (b) hold and s_r >= 2 (r = 1..5)", ok)
    small = [N for N in range(1, 7) if not corner_free_two_colouring(N)]
    report("reader: least N such that every 2-colouring of the N x N grid has a monochromatic corner is %d" % small[0], small[0] == 5, "corner-free 2-colourings exist for N <= 4")
    random.seed(3); okp = True
    for _ in range(200):
        c = [random.randrange(3) for _ in range(40)]
        for x in range(-10, 10):
            for y in range(-10, 10):
                for d in range(1, 6):
                    f = lambda a, b: c[(a - b) % 40]
                    if f(x, y) == f(x + d, y) == f(x, y + d):
                        okp &= c[(x - y - d) % 40] == c[(x - y) % 40] == c[(x - y + d) % 40]
    report("Cor. 2: colouring (x,y) by colour(x-y) turns a monochromatic corner into a monochromatic 3-AP x-y-d, x-y, x-y+d", okp)

# ---------------------------------------------------------------------------
# 2006_04  Graham: on the growth of a van der Waerden-like function
# ---------------------------------------------------------------------------
def longest(k, blocks):
    """longest red/blue word with no red 3-AP and no blue k-AP (blocks=False) or no blue run of length k (blocks=True)"""
    best = [0]; red = []; blue = []
    def rec(n, run):
        best[0] = max(best[0], n)
        # colour position n (0-based)
        if all(not (2 * r - n >= 0 and (2 * r - n) in redset) for r in red):
            red.append(n); redset.add(n)
            rec(n + 1, 0)
            red.pop(); redset.discard(n)
        if blocks:
            if run + 1 < k: rec(n + 1, run + 1)
        else:
            blue.append(n); blueset.add(n)
            okb = True
            for d in range(1, n // (k - 1) + 1 if k > 1 else 1):
                if all((n - t * d) in blueset for t in range(k)): okb = False; break
            if okb: rec(n + 1, 0)
            blue.pop(); blueset.discard(n)
    redset = set(); blueset = set()
    rec(0, 0)
    return best[0] + 1
def W_r_3(r):        # least w such that every r-colouring of [w] has a monochromatic 3-AP (small r only)
    known = {1: 3, 2: 9, 3: 27, 4: 76}
    return known[r]
def r3(m):
    best = 0
    for mask in range(1 << m):
        S = [i for i in range(m) if mask >> i & 1]
        s = set(S)
        if all((a + b) % 2 or (a + b) // 2 not in s for a, b in itertools.combinations(S, 2)): best = max(best, len(S))
    return best
def check_06_04():
    section("2006_04 Graham: the van der Waerden-like function W-bar(3,k)")
    W = [longest(k, False) for k in (3, 4, 5)]
    report("W(3,k) for k = 3,4,5 by exhaustive search: %s; the paper's table prints W(3,3) = 6 (erratum), 18, 22" % W, W == [9, 18, 22])
    Wb = [longest(k, True) for k in range(1, 7)]
    report("reader: W-bar(3,k) for k = 1..6 by exhaustive search = %s (W-bar(3,k) >= W(3,k) = 9, 18, 22 at k = 3, 4, 5)" % Wb, Wb == [3, 9, 23, 34, 73, 113])
    okb = True
    for m in (1, 2):
        bound = 2 * m * (W_r_3(r3(m)) - 1)
        okb &= Wb[3 * m - 1] >= bound
    report("Theorem: W-bar(3,3m) >= 2m(W_{r3(m)}(3) - 1) at m = 1, 2 (bounds 4, 32 against 23, 113)", okb)
    # the construction itself, m = 2: S = {1,2} (r3(2)=2), 2-colouring of [8] with no monochromatic 3-AP
    chi = [0, 0, 1, 1, 0, 0, 1, 1]        # RRBBRRBB on [1..8]
    m = 2; S2 = [1, 2]; X = [2 * (k - 1) * m + S2[chi[k - 1]] for k in range(1, 9)]
    sx = set(X)
    no3 = all((a + b) % 2 or (a + b) // 2 not in sx for a, b in itertools.combinations(X, 2))
    gaps = max(b - a for a, b in zip([0] + X, X + [2 * m * 8 + 1]))
    report("construction for m = 2: X = %s is 3-AP-free with all blue runs < 3m = 6 on [32]" % X, no3 and gaps - 1 < 3 * m)

# ---------------------------------------------------------------------------
# 2006_06  Chung, Graham, Bhagwan, Savage, Voelker: maximizing data locality
# ---------------------------------------------------------------------------
def canonical(items, bins):
    """canonical packing: both sorted non-increasing, filled in order; returns list of bin-index sets per item"""
    hits = []; j = 0; room = bins[0]
    for s in items:
        h = set(); rem = s
        while rem > 0:
            h.add(j); t = min(rem, room); rem -= t; room -= t
            if room == 0 and j + 1 < len(bins): j += 1; room = bins[j]
        hits.append(h)
    return hits
def tau(items, bins):
    hits = canonical(items, bins); U = set(); t = 0
    for k, h in enumerate(hits, 1):
        U |= h; t = max(t, -(-len(U) // k))
    return t
def opt(items, bins):
    n = len(bins); m = len(items)
    subsets = [[S for S in range(1, 1 << n) if bin(S).count("1") <= t] for t in range(n + 1)]
    for t in range(1, n + 1):
        cand = subsets[t]
        for choice in itertools.product(cand, repeat=m):
            okk = True
            for X in range(1, 1 << m):      # Gale/Hall supply-demand condition
                need = sum(items[i] for i in range(m) if X >> i & 1); Nb = 0
                for i in range(m):
                    if X >> i & 1: Nb |= choice[i]
                if need > sum(bins[j] for j in range(n) if Nb >> j & 1): okk = False; break
            if okk: return t
def check_06_06():
    section("2006_06 locality-maximizing placement")
    report("Fig. 1 example: h = (3,3,4,6), h(I1..Ik) = 3,5,8,13, tau(k) = 3,3,3,4 (ceilings), tau = 4",
           [math.ceil(x / k) for k, x in enumerate([3, 5, 8, 13], 1)] == [3, 3, 3, 4] and 3 + 3 + 4 + 6 - 3 == 13)
    random.seed(5); gaps = {}; okl = True; ex = None
    for trial in range(300):
        m = random.choice([2, 3]); n = random.choice([3, 4, 5])
        bins = sorted([random.randint(1, 6) for _ in range(n)], reverse=True); tot = sum(bins)
        cuts = sorted(random.sample(range(1, tot), m - 1)) if tot > m else None
        if not cuts: continue
        items = sorted([b - a for a, b in zip([0] + cuts, cuts + [tot])], reverse=True)
        t = tau(items, bins); o = opt(items, bins)
        okl &= t <= o <= t + 2
        gaps[o - t] = gaps.get(o - t, 0) + 1
        if o - t == 1 and ex is None: ex = (items, bins, t, o)
    report("Claim 1 and the tau+2 guarantee: tau <= OPT <= tau + 2 on 300 random small instances; distribution of OPT - tau: %s" % dict(sorted(gaps.items())), okl, "example OPT = tau+1: %s" % (ex,))
    report("reader: items (2,2,2), bins (3,3): tau = 1 but OPT = 2 (no subset sums to 3)", tau([2, 2, 2], [3, 3]) == 1 and opt([2, 2, 2], [3, 3]) == 2)

# ---------------------------------------------------------------------------
# 2006_07  Hu, Zhu, Graham, Chen, Cheng: latency-aware low-power NoC synthesis
# ---------------------------------------------------------------------------
def check_06_07():
    section("2006_07 NoC synthesis: Tables 3 and 4")
    T3 = {3000: {"mesh": (4.34, 72.7, 315.2, 26.7), "torus": (3.74, 76.1, 284.7, 18.9), "cube": (3.23, 92.8, 299.8, 23.0), "optimal": (3.25, 71.1, 230.9, None)},
          7000: {"mesh": (4.25, 63.0, 267.9, 44.5), "torus": (3.37, 56.3, 189.6, 21.5), "cube": (3.04, 76.0, 231.2, 35.6), "optimal": (2.69, 55.4, 148.8, None)},
          11000: {"mesh": (4.22, 61.2, 258.3, 52.1), "torus": (3.33, 52.7, 175.3, 29.4), "cube": (2.76, 62.6, 173.1, 28.5), "optimal": (2.48, 49.8, 123.8, None)}}
    ok = True
    for a, rows in T3.items():
        o = rows["optimal"][2]
        for t, (L, P, PL, imp) in rows.items():
            ok &= abs(L * P - PL) / PL < 0.01
            if imp is not None: ok &= abs(100 * (1 - o / PL) - imp) < 0.06
    report("Table 3: P*L = L x P (to rounding) and Imp = 1 - (optimal P*L)/(P*L)", ok)
    report("maxima of Imp: mesh 52.1 (11000), torus 29.4 (11000), hypercube 35.6 (7000) as in the abstract; the text's '28.5% compared to hypercube (area = 7000um)' is the 11000 value",
           max(T3[a]["cube"][3] for a in T3) == 35.6 and T3[7000]["cube"][3] == 35.6 and T3[11000]["cube"][3] == 28.5)
    T4 = [(6611, 105, 6652, 11, 0.62, 9.55), (5389, 104, 5430, 11, 0.76, 9.45), (5193, 10, 5234, 12, 0.78, 0.83), (16830, 1496, 16955, 65, 0.74, 23.02),
          (13195, 1910, 13298, 29, 0.78, 65.86), (12580, 291, 12683, 29, 0.82, 10.03), (36860, 9963, 37156, 78, 0.80, 127.73),
          (28405, 15040, 28641, 46, 0.83, 325.96), (27464, 8280, 27689, 56, 0.82, 147.86)]
    bad = [r for r in T4 if abs(100 * (r[2] - r[0]) / r[0] - r[4]) > 0.011 or abs(r[1] / r[3] - r[5]) > 0.011]
    report("Table 4: Err = (col5-col3)/col3 and Imp = col4/col6 for all nine rows except 7x7/4104: 15040/46 = 326.96, printed 325.96", [r[0] for r in bad] == [28405], bad)
    report("Sec. 5.1: latency 2.41 -> 2.46 ns (+2.1%%) cuts power 63.2 -> 50.9 W, i.e. %.1f%%" % (100 * (63.2 - 50.9) / 63.2), abs(100 * (63.2 - 50.9) / 63.2 - 19.4) < 0.1)

# ---------------------------------------------------------------------------
# 2006_08  Chung, Graham, Mao, Varghese: parallelism versus memory allocation
# ---------------------------------------------------------------------------
def algA(W):
    """Algorithm A: greedy, maximum possible part of w_i into the live bin (one type, partially filled), rest into new bins"""
    bins = []   # each bin: [load, types]
    live = None
    for i, w in enumerate(W):
        rem = Fr(w)
        if live is not None:
            put = min(rem, 1 - bins[live][0]); bins[live][0] += put; bins[live][1].add(i); rem -= put; live = None
        while rem > 0:
            put = min(rem, Fr(1)); bins.append([put, {i}]); rem -= put
            if put < 1: live = len(bins) - 1
    return bins
def check_06_08():
    section("2006_08 two-type bin packing")
    ok = all(Fr(3, 8) < Fr(1, 2) + Fr(s, 2 * B) < Fr(3, 4) for B in range(8, 40) for s in range(B // 4 + 1, (B + 1) // 2) if Fr(B, 4) < s < Fr(B, 2))
    report("Thm 1 reduction: w_a = 1/2 + s(a)/(2B) lies in (3/8, 3/4) when B/4 < s(a) < B/2", ok)
    okt = True
    for k in range(1, 12):
        W = [Fr(k, k + 1)] * (2 * (k + 1)) + [Fr(1, k + 1)] * (2 * (k + 1))
        P = algA(W)
        okt &= len(P) == 3 * k + 1 and all(len(b[1]) <= 2 and b[0] <= 1 for b in P)
    report("tightness example: Algorithm A uses 3k+1 bins against OPT = 2(k+1), ratio 3/2 - 1/(k+1) (k = 1..11)", okt)
    random.seed(7); okc = True
    for _ in range(3000):
        W = [Fr(random.randint(1, 30), random.randint(1, 12)) for _ in range(random.randint(1, 8))]
        P = algA(W); w = sum(W); ws = sum(math.ceil(x) for x in W)
        okc &= all(len(b[1]) <= 2 for b in P) and len(P) <= (w + ws + 1) / 2
    report("Claim 2: Algorithm A's packing has at most (w + w* + 1)/2 bins (3000 random lists)", okc)
    # MAPLE remark: 16 random requests to 16 memories, P(some memory gets >= 3)
    n = 16; good = 0
    for j in range(0, n // 2 + 1):           # j memories get 2 requests, n-2j get 1, j get 0
        good += comb(n, j) * comb(n - j, n - 2 * j) * math.factorial(n) // (2 ** j)
    p = 1 - Fr(good, n ** n)
    report("Sec. 1: P(at least three of 16 random accesses hit one of 16 memories) = %.4f > 0.805" % float(p), p > Fr(805, 1000))
    report("Claim 5: three weights 1/2+e fit into 2 bins with <= 2 types per bin (A | A,B-part | B-rest,C), so 2m/3 is attained at m = 3",
           Fr(1, 2) + Fr(1, 100) + (Fr(1, 2) - Fr(1, 100)) == 1 and 2 * Fr(1, 100) + Fr(1, 2) + Fr(1, 100) <= 1)

BLOCKS = {"05_03": check_05_03, "06_01": check_06_01, "06_02": check_06_02, "06_03": check_06_03, "06_04": check_06_04,
          "06_06": check_06_06, "06_07": check_06_07, "06_08": check_06_08, "heights": lambda: check_06_01(heights=True)}
if __name__ == "__main__":
    args = sys.argv[1:] or [k for k in BLOCKS if k != "heights"]
    for a in args: BLOCKS[a]()
    print("\n" + ("all requested checks passed" if not FAIL else "FAILED: %s" % FAIL))
    sys.exit(1 if FAIL else 0)
