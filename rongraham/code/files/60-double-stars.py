#!/usr/bin/env python3
"""#60 -- two integral double stars with a common eigenvalue (Graham 1980, Europ. J. Combin. 1, p.111).

The double star S(m,n) (adjacent centres of degrees m+1 and n+1, all other vertices leaves) has
characteristic polynomial x^(m+n-2) (x^4 - (m+n+1) x^2 + mn); it is integral iff
m+n+1 = a^2+b^2, mn = a^2 b^2 (1) for integers 0 < a < b.  With A = b-a, B = b+a this is
(A^2-1)(B^2-1) = C^2 (2), and by Graham's theorem A = T_r(x), B = T_s(x) (Chebyshev).
"Non-trivial" = m != n, i.e. C != 0, i.e. A >= 2 (A = 1 gives m = n = a(a+1) for every a).

Checks:
  1. the pair a = 332640, b = 332695, b' = 333217: m, n integral and distinct; the Chebyshev form
     a = (T_3(55)-T_1(55))/2 = (T_4(17)-T_2(17))/2;
  2. the characteristic polynomial of S(m,n), exactly, for small m, n (Faddeev-LeVerrier);
  3. completeness of the Chebyshev description against brute force for 2 <= A < B <= LIM;
  4. all non-trivial solutions with b <= BMAX, grouped by a: exactly one a has two b's.
    --quick : LIM = 400, BMAX = 10^9      default: LIM = 1500, BMAX = 10^12
"""
import sys, time
from math import isqrt
from fractions import Fraction
QUICK = "--quick" in sys.argv
T0 = time.time()

def T(k, x):
    a, b = 1, x
    for _ in range(k): a, b = b, 2 * x * b - a
    return a

def mn_of(a, b):
    s = a * a + b * b - 1; disc = s * s - 4 * a * a * b * b
    if disc < 0: return None
    r = isqrt(disc)
    if r * r != disc or (s + r) % 2: return None
    return (s - r) // 2, (s + r) // 2

print("== 1. the coincidence a = 332640")
a, b, b2 = 332640, 332695, 333217
for bb in (b, b2):
    m, n = mn_of(a, bb)
    assert m + n + 1 == a * a + bb * bb and m * n == a * a * bb * bb and m != n
    print("   (a,b) = (%d,%d): (m,n) = (%d,%d), A = b-a = %d, B = b+a = %d" % (a, bb, m, n, bb - a, bb + a))
assert (b - a, b + a) == (T(1, 55), T(3, 55)) and (b2 - a, b2 + a) == (T(2, 17), T(4, 17))
assert a == 2 * 54 * 55 * 56 == 33 * 35 * 16 * 18 == 2**5 * 3**3 * 5 * 7 * 11
print("   A,B = T_1(55),T_3(55) and T_2(17),T_4(17);  a = 2(x-1)x(x+1)|x=55 = (2y-1)(2y+1)(y-1)(y+1)|y=17")

print("== 2. spectrum of S(m,n)")
def charpoly(M):
    """Faddeev-LeVerrier, exact"""
    n = len(M); c = [Fraction(1)]; Mk = [[Fraction(0)] * n for _ in range(n)]
    I = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        A = [[sum(M[i][l] * Mk[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        Mk = [[A[i][j] + c[-1] * I[i][j] for j in range(n)] for i in range(n)]
        AM = [[sum(M[i][l] * Mk[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        c.append(-sum(AM[i][i] for i in range(n)) / k)
    return [int(x) for x in c]          # coefficients of x^n, x^(n-1), ...
for m in range(0, 4):
    for n in range(max(m, 2 - m), 5):
        N = m + n + 2; M = [[0] * N for _ in range(N)]
        def e(u, v): M[u][v] = M[v][u] = 1
        e(0, 1)
        for i in range(m): e(0, 2 + i)
        for i in range(n): e(1, 2 + m + i)
        want = [0] * (N + 1); want[0] = 1; want[2] = -(m + n + 1); want[4] = m * n
        assert charpoly(M) == want
print("   x^(m+n-2)(x^4-(m+n+1)x^2+mn) confirmed exactly for 0 <= m <= 3, m <= n <= 4")

print("== 3. completeness of the Chebyshev description")
LIM = 400 if QUICK else 1500
orbit = {}
for x in range(2, LIM + 1):
    k, vals = 1, set()
    while T(k, x) <= LIM: vals.add(T(k, x)); k += 1
    orbit[x] = vals
brute = set()
for A in range(2, LIM + 1):
    for B in range(A + 1, LIM + 1):
        q = (A * A - 1) * (B * B - 1); r = isqrt(q)
        if r * r == q: brute.add((A, B))
both_cheb = {(A, B) for (A, B) in brute if any(A in orbit[x] and B in orbit[x] for x in range(2, A + 1))}
assert brute == both_cheb
print("   all %d solutions of (2) with 2 <= A < B <= %d are (T_i(x), T_j(x))" % (len(brute), LIM))

print("== 4. all non-trivial solutions with b <= BMAX")
BMAX = 10 ** 9 if QUICK else 10 ** 12
sols = {}
x = 2
while 2 * x * x - 1 <= 2 * BMAX:           # B >= T_2(x) since A >= 2 forces A = T_i(x), i >= 1, B = T_j(x), j > i
    vals = [1, x]
    while vals[-1] <= 2 * BMAX: vals.append(2 * x * vals[-1] - vals[-2])
    for i in range(1, len(vals)):
        A = vals[i]
        for j in range(i + 1, len(vals)):
            B = vals[j]
            if (A + B) % 2: continue
            aa, bb = (B - A) // 2, (B + A) // 2
            if bb > BMAX: break
            mn = mn_of(aa, bb); assert mn and mn[0] != mn[1]
            sols.setdefault(aa, set()).add(bb)
    x += 1
nsol = sum(len(v) for v in sols.values()); multi = {k: sorted(v) for k, v in sols.items() if len(v) > 1}
print("   %d non-trivial solutions (a,b), b <= %.0e; values of a with two b's: %s" % (nsol, BMAX, multi))
assert multi == {332640: [332695, 333217]}
if not QUICK: assert nsol == 513516
print("PASS: #60 a = 332640 is the only common eigenvalue for b <= %.0e (%.1fs)" % (BMAX, time.time() - T0))
