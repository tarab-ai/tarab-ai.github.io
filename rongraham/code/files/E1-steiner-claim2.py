#!/usr/bin/env python3
"""E1 -- Chung-Graham 1985, "A new bound for Euclidean Steiner minimal trees", Claim 2.

The proof of Claim 2 (p.332) uses  s' = L_S({A,C,D}) = sqrt(a^2 + a m + m^2),  m = s + c + d.
We check:
  (1) sqrt(a^2+am+m^2) = |A E|, E = (0,-(c+d)) the equilateral point of C,D on the far side of S2;
      L_S(A,C,D) = |AE| iff every angle of triangle ACD is < 120 deg, and L_S(A,C,D) > |AE| otherwise.
  (2) an explicit 5-point Steiner minimal tree (a < b) in which angle ACD > 120 deg, the hypothesis of the
      Claim-2 argument holds for B-deletion AND for the mirror A-deletion (both savings < rho0), yet the
      conclusion m < f(b) fails (m = 2.81, f(b) = 0.94).  The tree is checked to be the shortest of the 15 full
      Steiner topologies on its 5 terminals (numerical convex minimisation of each topology).
  (3) the same configuration satisfies Pollak's condition (2) (Claim 3), Claim 4's conclusion, and the paper's
      final inequality (5) (slack about 0.19); so it is not a counterexample to the theorem.
  (4) the reader's a = b configuration (a=b=1/sqrt3, s=.6, c=.05, d=3): B-deletion fails, A-deletion succeeds.
stdlib only.  --quick: < 5 s.  Full: adds 20000 random frames for (1) and the reader-configuration SMT check.
"""
import sys, math, random, time

QUICK = '--quick' in sys.argv
T0 = time.time()
R3 = math.sqrt(3.0)

def ok(cond, msg):
    if not cond:
        print('FAIL:', msg); sys.exit(1)

# ---------------------------------------------------------------- rho0: root of P in (0.8, 1)
PC = [1, -4, -2, 40, -31, -72, 116, 16, -151, 80, 56, -64, 16]      # x^12 ... x^0, p.329
def P(x):
    v = 0
    for t in PC: v = v * x + t
    return v
lo, hi = 0.8, 0.85
ok(P(lo) * P(hi) < 0, 'sign change of P on [0.8,0.85]')
for _ in range(200):
    mid = (lo + hi) / 2
    if P(lo) * P(mid) <= 0: hi = mid
    else: lo = mid
RHO = (lo + hi) / 2
ok(abs(RHO - 0.82416874) < 5e-9, 'rho0 = 0.82416874...')

# ---------------------------------------------------------------- geometry
def dist(p, q): return math.hypot(p[0] - q[0], p[1] - q[1])
def angle(at, p, q):
    u = (p[0] - at[0], p[1] - at[1]); v = (q[0] - at[0], q[1] - at[1])
    c = (u[0] * v[0] + u[1] * v[1]) / (math.hypot(*u) * math.hypot(*v))
    return math.degrees(math.acos(max(-1.0, min(1.0, c))))

def frame(a, b, s, c, d):
    """Fig. 1 of the paper: S2 = origin, S1 = (0,s); all angles at S1, S2 are 120 deg."""
    S2 = (0.0, 0.0); S1 = (0.0, s)
    A = (-a * R3 / 2, s + a / 2); B = (b * R3 / 2, s + b / 2)
    C = (-c * R3 / 2, -c / 2);    D = (d * R3 / 2, -d / 2)
    return A, B, C, D, S1, S2

def smt3(X, Y, Z):
    """Exact Steiner minimal tree length of three points (Torricelli; degenerate case if an angle >= 120)."""
    for p, q, r in ((X, Y, Z), (Y, Z, X), (Z, X, Y)):
        if angle(p, q, r) >= 120.0:
            return dist(p, q) + dist(p, r), True
    a, b, c = dist(Y, Z), dist(X, Z), dist(X, Y)
    area = abs((Y[0] - X[0]) * (Z[1] - X[1]) - (Z[0] - X[0]) * (Y[1] - X[1])) / 2
    return math.sqrt((a * a + b * b + c * c) / 2 + 2 * R3 * area), False

def f_of(a, b):
    return (RHO - b) * (2 * a + b - RHO) / (a + 2 * b - 2 * RHO)

def a_of(b):          # a^2 + ab + b^2 = 1, i.e. d(A,B) = 1
    return (-b + math.sqrt(4 - 3 * b * b)) / 2

def pollak(a, b, s, c, d):   # inequality (2): AEB acute  <=>  this is >= 0
    return (2 * s + a + d) * (2 * s + b + c) - 3 * (a + d) * (b + c)

def ineq5_slack(a, b, s, c, d):
    A, B, C, D, S1, S2 = frame(a, b, s, c, d)
    w1 = max(dist(A, C), dist(A, S2)); w2 = max(dist(B, D), dist(B, S2))
    w = min(1 + w1, 1 + w2, w1 + w2)
    return a + b + c + d + s - dist(C, D) - RHO * w

# ---------------------------------------------------------------- (1) the formula is |AE|, exact only if no angle >= 120
print('rho0 = %.10f' % RHO)
rnd = random.Random(1985)
n_deg = n_non = 0
for _ in range(2000 if QUICK else 20000):
    b = rnd.uniform(0.5, 1.0); a = a_of(b)
    s, c, d = (rnd.uniform(0.005, 3.0) for _ in range(3))
    A, B, C, D, S1, S2 = frame(a, b, s, c, d)
    m = s + c + d
    E = (0.0, -(c + d))
    ok(abs(dist(E, C) - dist(C, D)) < 1e-12 and abs(dist(E, D) - dist(C, D)) < 1e-12, 'E equilateral on CD')
    ok(abs(dist(A, E) - math.sqrt(a * a + a * m + m * m)) < 1e-12, '|AE|^2 = a^2+am+m^2')
    L, degenerate = smt3(A, C, D)
    if degenerate:
        n_deg += 1; ok(L > dist(A, E) + 1e-12, 'strict inequality in the degenerate case')
    else:
        n_non += 1; ok(abs(L - dist(A, E)) < 1e-9, 'equality in the non-degenerate case')
print('(1) s\' formula = |AE|; equal to L_S(A,C,D) in all %d non-degenerate frames, strictly smaller in all %d '
      'frames with an angle >= 120 deg' % (n_non, n_deg))

# small-c limit: angle ACD -> 120 + angle(A S2 S1) > 120
for b in (0.6, 0.7, 0.75):
    a = a_of(b)
    A, B, C, D, S1, S2 = frame(a, b, 0.5, 1e-7, 1.0)
    ok(abs(angle(C, A, D) - (120 + angle(S2, A, S1))) < 1e-4 and angle(C, A, D) > 120, 'c->0 limit')
print('    as c -> 0, angle ACD -> 120 + angle(A S2 S1) > 120: the omitted case is not exceptional')

# ---------------------------------------------------------------- 5-point SMT by enumerating the 15 full topologies
def topologies5():
    out = []
    for mid in range(5):
        rest = [i for i in range(5) if i != mid]
        p = rest[0]
        for q in rest[1:]:
            o = [i for i in rest if i not in (p, q)]
            out.append(((p, q), mid, tuple(o)))
    return out

def min_topology(T, top):
    """min over 3 Steiner points of the tree length; convex in the Steiner points, so any local method converges
    to the global minimum of the topology.  Smoothed Weiszfeld with continuation in eps."""
    (p, q), mid, (r, t) = top
    nbr_t = {0: [T[p], T[q]], 1: [T[mid]], 2: [T[r], T[t]]}
    nbr_s = {0: [1], 1: [0, 2], 2: [1]}
    cx = sum(x for x, _ in T) / 5; cy = sum(y for _, y in T) / 5
    S = [[(T[p][0] + T[q][0] + cx) / 3, (T[p][1] + T[q][1] + cy) / 3], [cx, cy],
         [(T[r][0] + T[t][0] + cx) / 3, (T[r][1] + T[t][1] + cy) / 3]]
    for eps in (1e-2, 1e-4, 1e-6, 1e-8, 1e-10, 1e-12, 1e-14):
        for _ in range(400):
            for j in (0, 1, 2):
                nb = nbr_t[j] + [S[k] for k in nbr_s[j]]
                w = [1.0 / math.sqrt((S[j][0] - x) ** 2 + (S[j][1] - y) ** 2 + eps) for x, y in nb]
                sw = sum(w)
                S[j] = [sum(wi * x for wi, (x, _) in zip(w, nb)) / sw, sum(wi * y for wi, (_, y) in zip(w, nb)) / sw]
    L = sum(dist(S[j], x) for j in nbr_t for x in nbr_t[j]) + dist(S[0], S[1]) + dist(S[1], S[2])
    return L

def five_point(a, b, s, c, d, e=1.0):
    A, B, C, D, S1, S2 = frame(a, b, s, c, d)
    Pt = (D[0] + e * R3 / 2, D[1] + e / 2)       # D is a Steiner point with two further edges of length e
    Qt = (D[0], D[1] - e)
    T = [A, B, C, Pt, Qt]
    given = a + b + s + c + d + 2 * e
    res = sorted((min_topology(T, top), top) for top in topologies5())
    return T, given, res

def report(label, a, b, s, c, d, check_smt=True):
    A, B, C, D, S1, S2 = frame(a, b, s, c, d)
    m = s + c + d
    LACD, degACD = smt3(A, C, D); LBCD, degBCD = smt3(B, C, D)
    gB = m + a + b - LACD          # length saved by deleting B and reconnecting A, C, D optimally
    gA = m + a + b - LBCD          # mirror: delete A, reconnect B, C, D
    fb = f_of(a, b)
    print('%s: a=%.6f b=%.6f s=%.3f c=%.3f d=%.3f  (a^2+ab+b^2=%.12f)' % (label, a, b, s, c, d, a * a + a * b + b * b))
    print('    angle ACD = %.3f deg; L_S(A,C,D) = |AC|+|CD| = %.6f + %.6f = %.6f;  sqrt(a^2+am+m^2) = %.6f'
          % (angle(C, A, D), dist(A, C), dist(C, D), LACD, math.sqrt(a * a + a * m + m * m)))
    print('    saving(delete B) = %.6f, saving(delete A) = %.6f, rho0 = %.6f;  m = %.4f, f(b) = %.4f'
          % (gB, gA, RHO, m, fb))
    print('    Pollak (2) lhs-rhs = %.4f;  inequality (5) slack = %.4f' % (pollak(a, b, s, c, d), ineq5_slack(a, b, s, c, d)))
    out = dict(A=A, B=B, C=C, D=D, S1=S1, S2=S2, m=m, fb=fb, gA=gA, gB=gB, degACD=degACD, LACD=LACD)
    if check_smt:
        T, given, res = five_point(a, b, s, c, d)
        print('    5 terminals:', ', '.join('(%.6f, %.6f)' % t for t in T))
        print('    given tree length %.6f; best topology %.6f; runner-up %.6f (+%.4f)'
              % (given, res[0][0], res[1][0], res[1][0] - given))
        out.update(given=given, res=res, T=T)
    return out

# ---------------------------------------------------------------- (2) the a < b configuration
b = 0.65; a = a_of(b)
r = report('(2) a<b configuration', a, b, 0.8, 0.01, 2.0)
ok(r['degACD'] and angle(r['C'], r['A'], r['D']) > 120, 'angle ACD >= 120')
ok(r['LACD'] > math.sqrt(a * a + a * r['m'] + r['m'] ** 2) + 0.05, 'formula strictly below L_S')
ok(r['gB'] < RHO and r['gA'] < RHO, 'both single deletions save less than rho0')
ok(r['m'] > r['fb'] + 1.8, "Claim 2's conclusion m < f(b) fails")
# the formula, if it were true, would have given m < f(b):
ok((r['m'] + a + b - RHO) ** 2 >= a * a + a * r['m'] + r['m'] ** 2, 'the printed deduction step fails here')
ok(abs(r['given'] - r['res'][0][0]) < 1e-7 and r['res'][0][1] == ((0, 1), 2, (3, 4)), 'given tree is the SMT')
ok(r['res'][1][0] - r['given'] > 0.15, 'runner-up topology clearly longer')
# local optimality: 120 deg at S1, S2, D
A, B, C, D, S1, S2 = r['A'], r['B'], r['C'], r['D'], r['S1'], r['S2']
Pt, Qt = r['T'][3], r['T'][4]
for at, x, y in ((S1, A, B), (S1, B, S2), (S2, S1, C), (S2, C, D), (D, S2, Pt), (D, Pt, Qt)):
    ok(abs(angle(at, x, y) - 120) < 1e-9, '120 deg at Steiner points')
# (3) later claims do not exclude it
ok(pollak(a, b, 0.8, 0.01, 2.0) > 0, 'Pollak (2) holds (Claim 3)')
ok(b <= 0.7574 and a >= 0.3728, "Claim 4's conclusion holds")
ok(ineq5_slack(a, b, 0.8, 0.01, 2.0) > 0.15, 'inequality (5) holds')
# the B-saving does not grow with d (so m is unbounded in the omitted case); the mirror A-saving does grow,
# and exceeds rho0 at d = 100 for this (a,b,s,c)
for d in (2.0, 10.0, 100.0):
    A, B, C, D, S1, S2 = frame(a, b, 0.8, 0.01, d)
    gB = 0.8 + 0.01 + d + a + b - smt3(A, C, D)[0]; gA = 0.8 + 0.01 + d + a + b - smt3(B, C, D)[0]
    ok(gB < RHO, 'B-saving < rho0 for every d')
    print('    d = %6.1f: saving(delete B) = %.6f, saving(delete A) = %.6f' % (d, gB, gA))

# ---------------------------------------------------------------- (4) the reader's a = b configuration
a = b = 1 / R3
r2 = report('(4) a=b configuration', a, b, 0.6, 0.05, 3.0, check_smt=not QUICK)
ok(r2['gB'] < RHO < r2['gA'], 'a=b: B-deletion fails, mirror A-deletion succeeds')
ok(r2['m'] > r2['fb'], 'a=b: m > f(b)')
if not QUICK:
    ok(abs(r2['given'] - r2['res'][0][0]) < 1e-7 and r2['res'][1][0] - r2['given'] > 0.05, 'a=b config is an SMT')

print('\nPASS  E1: the s\' formula of Claim 2 is exact only when every angle of ACD is < 120 deg; an explicit SMT '
      'with a < b defeats both single-leaf deletions (%.1fs)' % (time.time() - T0))
