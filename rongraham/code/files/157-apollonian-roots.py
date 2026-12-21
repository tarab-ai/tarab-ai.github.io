#!/usr/bin/env python3
"""#157 -- integral Apollonian root quadruples by Euclidean height (Graham-Lagarias-Mallows-Wilks-Yan,
J. Number Theory 100 (2003), Sec. 8, question (3)).

Root quadruple (Def. 3.2): integer Descartes quadruple (a,b,c,d), a+b+c+d > 0, a <= 0 <= b <= c <= d,
a+b+c >= d.  Height H = (a^2+b^2+c^2+d^2)^(1/2).  N(T) = #primitive root quadruples with H <= T.

1. Counting.  Method A (Thm 4.1 of the paper): for a = -n < 0, root quadruples <-> (n, m, d1, d2) with
   n^2 + m^2 = d1 d2, 0 <= 2m <= d1 <= d2, via b = d1+n, c = d2+n, d = d1+d2+n-2m; primitive iff
   gcd(n,d1,d2) = 1.  We loop over d1, m and the residues n mod d1 with n^2 = -m^2 (mod d1).
   The only root quadruple with a = 0 is (0,0,1,1) (added by hand; it is checked in Method B).
   Method B (independent, small T): direct search over a, b, c with d from the Descartes equation.
2. Constant.  Writing W = (a+b+c+d)/2 and v_perp for the part of v orthogonal to (1,1,1,1), the Descartes
   form is 2(|v_perp|^2 - W^2), so the cone is round, H = sqrt2 W, and root quadruples are the lattice
   points whose direction omega = v_perp/W lies in a region Omega of S^2 cut out by five small circles.
   If primitive cone points are equidistributed in direction (Duke 1988; used by Sarnak 2007), then
   N(T) ~ (3/(2 L(2,chi_-4))) * area(Omega)/(8 pi) * T^2, using GLMWY Thm 2.2 for all primitive
   Descartes quadruples (both nappes).  area(Omega) is computed by integrating exact arc lengths over
   latitude, in two different orthonormal frames.
    --quick : counts to T = 3200 (B to 200), about 5 s;  default: T = 12800 (B to 300), about 25 s
"""
import sys, math, time
QUICK = "--quick" in sys.argv
T0 = time.time()

def count_A(T):
    """primitive and all root quadruples with H <= T, method A (+ (0,0,1,1) and its multiples)"""
    T2 = T * T; prim = 0; allq = 0
    k = 1
    while 2 * k * k <= T2: allq += 1; k += 1          # k(0,0,1,1)
    prim += 1                                          # (0,0,1,1)
    d1 = 1
    while 6 * d1 * d1 < T2:                            # H^2 >= 2 d1^2 + (2 d1)^2
        roots = {}
        for n0 in range(d1): roots.setdefault(n0 * n0 % d1, []).append(n0)
        for m in range(0, d1 // 2 + 1):
            for n0 in roots.get((-m * m) % d1, []):
                n = n0 if n0 > 0 else d1
                while True:
                    N = n * n + m * m; d2 = N // d1
                    if d2 >= d1:
                        b, c, d = d1 + n, d2 + n, d1 + d2 + n - 2 * m
                        if n * n + b * b + c * c + d * d > T2: break
                        allq += 1
                        if math.gcd(math.gcd(n, d1), d2) == 1: prim += 1
                    n += d1
        d1 += 1
    return prim, allq

def count_B(T):
    """direct: a = -n <= 0, b <= c, d = b + c - n - 2r, r^2 = bc - n(b+c) (Descartes equation solved for d,
    larger root excluded by d' >= d); conditions checked literally"""
    T2 = T * T; prim = allq = 0
    for n in range(0, T + 1):
        for b in range(n, T + 1):
            if n * n + b * b > T2: break
            for c in range(b, T + 1):
                if n * n + b * b + 2 * c * c > T2: break
                q = b * c - n * (b + c)
                if q < 0: continue
                r = math.isqrt(q)
                if r * r != q: continue
                for d in {b + c - n - 2 * r, b + c - n + 2 * r}:
                    a = -n
                    if not (c <= d and a + b + c >= d and a + b + c + d > 0): continue
                    if (a + b + c + d) ** 2 != 2 * (a * a + b * b + c * c + d * d): continue
                    if a * a + b * b + c * c + d * d > T2: continue
                    allq += 1
                    if math.gcd(math.gcd(n, b), math.gcd(c, d)) == 1: prim += 1
    return prim, allq

print("== 1. counts")
for T in ((50, 100, 200) if QUICK else (50, 100, 200, 300)):
    assert count_A(T) == count_B(T), T
print("   methods A and B agree for T <= %d" % (200 if QUICK else 300))
Ts = [100, 200, 400, 800, 1600, 3200] + ([] if QUICK else [6400, 12800])
counts = {}
for T in Ts:
    t = time.time(); counts[T] = count_A(T)
    print("   T = %5d: primitive %7d (N/T^2 = %.7f), all %7d (N/T^2 = %.7f)  [%.1fs]"
          % (T, counts[T][0], counts[T][0] / T ** 2, counts[T][1], counts[T][1] / T ** 2, time.time() - t))
known = {100: 65, 200: 241, 400: 895, 800: 3477, 1600: 13736, 3200: 54424, 6400: 217017, 12800: 866124}
for T in Ts: assert counts[T][0] == known[T]

print("== 2. the constant")
def constraints(frame):
    e0 = [0.5] * 4; out = []
    # n.v >= 0 on v = e0 + omega:  a <= 0, b >= 0, c >= b, d >= c, a+b+c >= d
    for nv in ((-1, 0, 0, 0), (0, 1, 0, 0), (0, -1, 1, 0), (0, 0, -1, 1), (1, 1, 1, -1)):
        alpha = sum(nv[i] * e0[i] for i in range(4))
        beta = [sum(nv[i] * frame[j][i] for i in range(4)) for j in range(3)]
        out.append((alpha, beta))                        # alpha + beta . omega >= 0
    return out

def arclen(cons, z):
    """length of {t : omega = (rho cos t, rho sin t, z) satisfies all constraints}"""
    tw = 2 * math.pi; rho = math.sqrt(max(0.0, 1 - z * z)); arcs = [(0.0, tw)]
    for alpha, (b1, b2, b3) in cons:
        A, B, C = b1 * rho, b2 * rho, -(alpha + b3 * z)   # A cos t + B sin t >= C
        R = math.hypot(A, B)
        if C <= -R: continue
        if C >= R: return 0.0
        psi, dl = math.atan2(B, A), math.acos(C / R)
        lo = (psi - dl) % tw; hi = lo + 2 * dl
        allowed = [(lo, min(hi, tw))] + ([(0.0, hi - tw)] if hi > tw else [])
        arcs = [(max(x, u), min(y, v)) for (x, y) in arcs for (u, v) in allowed if min(y, v) > max(x, u)]
        if not arcs: return 0.0
    return sum(y - x for x, y in arcs)

def gauss_legendre(k):
    xs, ws = [], []
    for i in range(1, k + 1):
        x = math.cos(math.pi * (i - 0.25) / (k + 0.5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for j in range(2, k + 1): p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
            dp = k * (x * p1 - p0) / (x * x - 1); dx = p1 / dp; x -= dx
            if abs(dx) < 1e-16: break
        xs.append(x); ws.append(2 / ((1 - x * x) * dp * dp))
    return xs, ws

def area(frame, k=60):
    """area = integral over z of arclen(z).  arclen is smooth between breakpoints: the z-extremes of each
    boundary circle and the z-coordinates of pairwise intersections of boundary circles.  On each piece
    substitute z = z0 + (z1-z0)(1-cos u)/2 (removes square-root endpoint behaviour) and use k-point
    Gauss-Legendre."""
    cons = constraints(frame); zs = {-1.0, 1.0}
    for alpha, beta in cons:
        nb = math.sqrt(sum(x * x for x in beta)); cz = -alpha * beta[2] / nb ** 2
        r = math.sqrt(max(0.0, 1 - alpha ** 2 / nb ** 2)); w = r * math.sqrt(max(0.0, 1 - (beta[2] / nb) ** 2))
        zs |= {cz - w, cz + w}
    for i in range(len(cons)):
        for j in range(i):
            (a1, b1), (a2, b2) = cons[i], cons[j]
            dvec = [b1[1] * b2[2] - b1[2] * b2[1], b1[2] * b2[0] - b1[0] * b2[2], b1[0] * b2[1] - b1[1] * b2[0]]
            dd = sum(x * x for x in dvec)
            if dd < 1e-18: continue
            # point p0 on both planes b1.p = -a1, b2.p = -a2, in span(b1, b2)
            g11 = sum(x * x for x in b1); g22 = sum(x * x for x in b2); g12 = sum(x * y for x, y in zip(b1, b2))
            det = g11 * g22 - g12 * g12; l1 = (-a1 * g22 + a2 * g12) / det; l2 = (-a2 * g11 + a1 * g12) / det
            p0 = [l1 * b1[t] + l2 * b2[t] for t in range(3)]; rest = 1 - sum(x * x for x in p0)
            if rest < 0: continue
            s = math.sqrt(rest / dd)
            zs |= {p0[2] + s * dvec[2], p0[2] - s * dvec[2]}
    zs = sorted(z for z in zs if -1 <= z <= 1)
    xs, ws = gauss_legendre(k); tot = 0.0
    for z0, z1 in zip(zs, zs[1:]):
        if z1 - z0 < 1e-15: continue
        for x, w in zip(xs, ws):
            u = math.pi * (x + 1) / 2
            z = z0 + (z1 - z0) * (1 - math.cos(u)) / 2
            tot += w * (math.pi / 2) * (z1 - z0) * math.sin(u) / 2 * arclen(cons, z)
    return tot

frame1 = [(0.5, 0.5, -0.5, -0.5), (0.5, -0.5, 0.5, -0.5), (0.5, -0.5, -0.5, 0.5)]
s2, s6, s12 = math.sqrt(2), math.sqrt(6), math.sqrt(12)
frame2 = [(1 / s2, -1 / s2, 0, 0), (1 / s6, 1 / s6, -2 / s6, 0), (1 / s12, 1 / s12, 1 / s12, -3 / s12)]
for F in (frame1, frame2):
    for i in range(3):
        assert abs(sum(F[i])) < 1e-12 and abs(sum(x * x for x in F[i]) - 1) < 1e-12
        for j in range(i): assert abs(sum(F[i][k] * F[j][k] for k in range(4))) < 1e-12
A1, A2 = area(frame1), area(frame2); A3 = area(frame1, 120)
assert abs(A1 - A2) < 1e-9 and abs(A1 - A3) < 1e-10 and abs(A1 - 0.0810010) < 1e-7
G = 0.915965594177219015054603514932                    # Catalan's constant = L(2, chi_-4)
c = 3 / (2 * G) * A1 / (8 * math.pi)
print("   area(Omega) = %.10f (frame 1), %.10f (frame 2);  c = %.9f;  zeta(2) c = %.9f" % (A1, A2, c, c * math.pi ** 2 / 6))
assert abs(c - 0.0052779) < 1e-7
# Monte Carlo sanity check of the area (independent of the latitude integration)
import random
rng = random.Random(157); hit = 0; M = 1000000 if QUICK else 4000000
for _ in range(M):
    x = [rng.gauss(0, 1) for _ in range(3)]; r = math.sqrt(sum(t * t for t in x)); om = [t / r for t in x]
    v = [0.5 + sum(om[j] * frame1[j][i] for j in range(3)) for i in range(4)]
    a, b, cc, d = v
    hit += (a <= 0 <= b <= cc <= d and a + b + cc >= d)
mc = 4 * math.pi * hit / M; err = 4 * math.pi * math.sqrt(hit) / M
print("   Monte Carlo area (%d points): %.5f +- %.5f" % (M, mc, err)); assert abs(mc - A1) < 4 * err
Tm = max(Ts); ex = counts[Tm][0] / Tm ** 2 - c
print("   excess N(T)/T^2 - c at T = %d: %.2e" % (Tm, ex))
print("PASS: #157 counts reproduced to T = %d; c = 0.0052779 (all: 0.0086818) (%.1fs)" % (Tm, time.time() - T0))
