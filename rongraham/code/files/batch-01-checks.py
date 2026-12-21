#!/usr/bin/env python3
"""Reader computations behind the [reader-computation] tags in batch 01.

Pure standard library; runs in about a minute.  Each section prints what the
notes claim.  Nothing here is a proof of anything except the finite statements.
"""
import itertools, math, random
from decimal import Decimal as D, getcontext
from fractions import Fraction as Fr
from math import gcd, lcm


def subset_sum_string(terms, limit=None):
    """b[i] == '1' iff i is a sum of distinct terms (0 <= i <= limit)."""
    bits = 1
    for s in terms:
        if limit is None or s <= limit:
            bits |= bits << s
    b = bin(bits)[2:][::-1]
    return b if limit is None else b[:limit + 1]


# ---------------------------------------------------------------- 1963_02
print("== 1963_02 partitions with reciprocal sum 1")
ERRATA = {
    183: ([3, 6, 8, 11, 12, 16, 22, 24, 48], [3, 6, 8, 11, 12, 16, 22, 24, 33, 48]),
    231: ([3, 6, 8, 11, 20, 22, 30, 33, 40, 60], [3, 4, 8, 11, 20, 22, 30, 33, 40, 60]),
    237: ([3, 4, 11, 12, 14, 18, 22, 33, 36, 72], [3, 4, 11, 12, 14, 18, 22, 33, 36, 84]),
}
for n, (printed, fixed) in ERRATA.items():
    f = lambda row: (sum(row), sum(Fr(1, a) for a in row))
    print("  row %d: printed -> %s, corrected -> %s" % (n, f(printed), f(fixed)))
print("  1/3+1/7+1/78+1/91 =", Fr(1, 3) + Fr(1, 7) + Fr(1, 78) + Fr(1, 91), " 3+7+78+91 =", 3 + 7 + 78 + 91)


def representable(n):
    """n = sum of distinct integers >= 2 (or n = 1) with reciprocal sum 1; exhaustive, sound pruning only."""
    if n == 1:
        return True

    def rec(rem, minp, rs):
        if rem == 0:
            return rs == 1
        p = minp
        while p <= rem:
            nrs = rs + Fr(1, p)
            if nrs <= 1 and (rem == p or rem - p >= p + 1) and rec(rem - p, p + 1, nrs):
                return True
            p += 1
        return False

    return rec(n, 2, Fr(0))


rep = [n for n in range(1, 91) if representable(n)]
print("  representable n <= 90:", rep)
print("  77 representable?", 77 in rep)

# ---------------------------------------------------------------- 1963_03
print("== 1963_03 cyclic sums of r-th largest partial sums")
rth = lambda X, r: sorted(X, reverse=True)[r - 1] if r <= len(X) else 0
pos = lambda v: max(v, 0)


def partial(x):
    out, s = [], 0
    for v in x:
        s += v
        out.append(s)
    return out


def cyc_lhs(x, r, p, q):
    tot = 0
    for c in range(len(x)):
        s = partial(x[c:] + x[:c])
        tot += pos(rth(s[:p], r)) - (pos(rth(s[:q], r)) if q > 0 else 0)
    return tot


random.seed(3)
ok1 = ok2 = True
for _ in range(3000):
    n = random.randint(1, 7)
    x = [random.randint(-6, 6) for _ in range(n)]
    for r in range(1, n + 1):
        ok1 &= cyc_lhs(x, r, n, n - 1) == pos(sum(x))
    # Theorem 2 with the erratum (m_u, m_{u-1})
    t, u = random.randint(1, 5), random.randint(1, 5)
    y = [random.randint(-3, 6) for _ in range(t + u)]
    if all(sum(y[k:k + u]) >= 0 for k in range(1, t + 1)):
        for r in range(1, u + 1):
            m = lambda j, k: rth(partial(y[k:k + j]), r) if j > 0 else 0
            lhs = sum(pos(m(u, k)) - pos(m(u - 1, k)) for k in range(1, t + 1))
            ok2 &= lhs == m(u, t) - m(u, 0) + sum(y[:t])
print("  Theorem 1 holds on random tests:", ok1, "| Theorem 2 (corrected) holds:", ok2)
for x, m_, r, q, p in [([3, -3, 3, -3], 2, 2, 1, 3), ([0, 1], 1, 2, 0, 1)]:
    print("  Theorem 3 as printed, x=%s m=%d r=%d q=%d p=%d: lhs=%d rhs=%d"
          % (x, m_, r, q, p, cyc_lhs(x, r, p, q), (p - q) * pos(sum(x))))
bad_r1 = 0
for n in range(1, 6):
    for x in itertools.product(range(-3, 4), repeat=n):
        x = list(x)
        xx = x + x
        for m_ in range(1, n + 1):
            if all(sum(xx[i:i + m_]) >= 0 for i in range(n)):
                for q in range(m_ - 1, n + 1):
                    for p in range(q, n + 1):
                        bad_r1 += cyc_lhs(x, 1, p, q) != (p - q) * pos(sum(x))
print("  Theorem 3 with r=1: failures in exhaustive small cases:", bad_r1)

# ---------------------------------------------------------------- 1964_02
print("== 1964_02 floor(t*alpha^n) in the unit square")


def brown_complete(t, a, K=60):
    tot = 0
    for n in range(1, K + 1):
        x = math.floor(t * a ** n)
        if x == 0:
            continue
        if x > tot + 1:
            return False
        tot += x
        if tot > 1e12:
            break
    return True


def in_ABC(t, a):
    while t < 1 / a:
        t *= a
    for n in range(1, 60):
        A = t * a ** n < 2 ** (n - 1) + 1 and t * a ** (n + 1) >= 2 ** n + 1
        B = t * a ** (n + 1) < 2 ** n and t * a ** n >= 2 ** (n - 1) and t * a ** (n + 3) >= 2 ** (n + 2) - 1
        C = (t * a ** (n + 1) < 2 ** n and t * a ** (n + 3) < 2 ** (n + 2) - 1
             and t * a ** (n + 4) >= 2 ** (n + 3) - 3 and t * a ** n >= 2 ** (n - 1))
        if A or B or C:
            return True
    return False


random.seed(1)
NS, comp, mism, amin = 100000, 0, 0, 2.0
for _ in range(NS):
    t, a = random.random() or 0.5, 1 + random.random()
    c = brown_complete(t, a)
    comp += c
    mism += c == in_ABC(t, a)
    if not c:
        amin = min(amin, a)
print("  area of T ~ %.3f (%d points); disagreements Brown vs Theorem 5 regions: %d" % (comp / NS, NS, mism))
print("  smallest alpha seen with an incomplete S_t(alpha): %.4f ; 5^(1/3) = %.4f" % (amin, 5 ** (1 / 3)))
print("  floor((3/2)^n), n=1..15:", [(3 ** n) // (2 ** n) for n in range(1, 16)])

# ---------------------------------------------------------------- 1964_04
print("== 1964_04 thresholds lambda(f)")


def lam(terms, limit):
    return subset_sum_string(terms, limit).rfind("0")


print("  lambda((x^2+x)/2) =", lam([k * (k + 1) // 2 for k in range(1, 400)], 20000))
print("  lambda(x^2) =", lam([k * k for k in range(1, 400)], 20000))
print("  lambda(x^3) =", lam([k ** 3 for k in range(1, 200)], 400000))
print("  lambda(ax-a+1), a=2..8:", [(lam([a * k - a + 1 for k in range(1, 3000)], 5000), a * a * (a - 1) // 2) for a in range(2, 9)])
for e in (2, 3, 4):
    for h in range(2, 80):
        if any((n + 1) ** e > 2 * n ** e for n in range(h, h + 50)):
            continue
        k = h ** e + 1
        start = subset_sum_string([i ** e for i in range(1, h)]).find("1" * k)
        if start >= 0:
            print("  x^%d: sums of i^%d (i<%d) contain %d consecutive integers from %d on (Lemma 1+2 certificate)" % (e, e, h, k, start))
            break
print("  lambda(x^4) by direct table to 1.2e7 =", lam([k ** 4 for k in range(1, 80)], 12_000_000))

# ---------------------------------------------------------------- 1964_05
print("== 1964_05 perturbed Fibonacci sequence and deletions")
F = [0, 1]
for _ in range(40):
    F.append(F[-1] + F[-2])
S = [F[n] - (-1) ** n for n in range(1, 16)]
print("  S =", S)
print("  sum_{j<=n} s_j = s_{n+2} - eps_n:", all(sum(S[:n]) == S[n + 1] - (n % 2) for n in range(1, 13)))


def gaps_after_deletion(alpha, t, K, deleted):
    getcontext().prec = 60
    seq = [int((D(t) * alpha ** n).to_integral_value(rounding="ROUND_FLOOR")) for n in range(1, K + 1)]
    kept = [s for i, s in enumerate(seq, 1) if i not in deleted and s > 0]
    limit = sum(kept) // 3            # every term <= limit is present, so the table below limit is exact
    return subset_sum_string(kept, limit).count("0")


getcontext().prec = 60
phi = (1 + D(5).sqrt()) / 2
for a in ("1.3", "1.45", "1.55", "1.6"):
    K = 60 if a == "1.3" else 40
    print("  alpha=%s: gaps after deleting terms %s: %d" % (a, [K // 3, 2 * K // 3, K - 3], gaps_after_deletion(D(a), "1", K, {K // 3, 2 * K // 3, K - 3})))
for a, name in ((phi, "phi"), (D("1.63"), "1.63"), (D("1.7"), "1.7")):
    print("  alpha=%s, t=0.99: gaps with nothing deleted: %d; after deleting term 20: %d"
          % (name, gaps_after_deletion(a, "0.99", 34, set()), gaps_after_deletion(a, "0.99", 34, {20})))

# ---------------------------------------------------------------- 1964_06
print("== 1964_06 Fibonacci-like sequence of composites")
TAB = [(2, 3, 2), (3, 4, 1), (5, 5, 1), (7, 8, 3), (17, 9, 4), (11, 10, 2), (61, 15, 3), (47, 16, 7), (19, 18, 10),
       (41, 20, 10), (53, 27, 16), (109, 27, 7), (31, 30, 24), (2207, 32, 15), (5779, 54, 52), (2521, 60, 60),
       (1087, 64, 31), (4481, 64, 63)]


def rank(p):
    a, b, r = 0, 1, 0
    while True:
        a, b = b, (a + b) % p
        r += 1
        if a == 0:
            return r


isprime = lambda n: n > 1 and all(n % i for i in range(2, int(n ** .5) + 1))
L = lcm(*[r for _, r, _ in TAB])
print("  all a_n prime:", all(isprime(a) for a, _, _ in TAB), "| ranks correct:", all(rank(a) == r for a, r, _ in TAB),
      "| lcm of moduli:", L, "| uncovered residues:", sum(not any((x - b) % r == 0 for _, r, b in TAB) for x in range(L)))
M = 1786772701928802632268715130455793
N = 1059683225053915111058165141686995


def fib_mod(n, m):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, (a + b) % m
    return a


fails = [(a, (M % a, N % a), (fib_mod(r - b, a), fib_mod(r - b + 1, a))) for a, r, b in TAB
         if M % a != fib_mod(r - b, a) or N % a != fib_mod(r - b + 1, a)]
print("  printed M, N: digits %d, %d; gcd %d; congruences (2) violated at:" % (len(str(M)), len(str(N)), gcd(M, N)), fails)


def uncovered(x0, x1, count):
    out = []
    for x in range(count):
        if not any(x0 % a == 0 for a, _, _ in TAB):
            out.append(x)
        x0, x1 = x1, x0 + x1
    return out


u = uncovered(M, N, L)
print("  printed M, N: indices in one period with no divisor a_n: %d (first %s; all = 31 mod 64: %s)" % (len(u), u[:3], all(i % 64 == 31 for i in u)))
x, m = 0, 1
y = 0
for a, r, b in TAB:
    x += m * (((fib_mod(r - b, a) - x) * pow(m, -1, a)) % a)
    y += m * (((fib_mod(r - b + 1, a) - y) * pow(m, -1, a)) % a)
    m *= a
print("  least positive solution of (2): L0 = %d, L1 = %d, gcd %d, uncovered in one period: %d" % (x, y, gcd(x, y), len(uncovered(x, y, L))))

# ---------------------------------------------------------------- 1964_07
print("== 1964_07 reciprocals of n-th powers")
getcontext().prec = 60
print("  1/2 as squares:", sum(Fr(1, k * k) for k in (2, 3, 4, 5, 6, 15, 18, 36, 60, 180)),
      "| 1/3 as squares:", sum(Fr(1, k * k) for k in (2, 4, 10, 12, 20, 30, 60)))
cube = sum(Fr(1, k ** 3) for k in (2, 5, 10, 15, 16, 74, 111, 185, 240, 296, 444, 1480))  # denominators as printed on p.92
print("  5/37 example as printed:", cube, "=", float(cube), "vs 5/37 =", float(Fr(5, 37)))


def tail_ratio(n, k):
    """sum_{j>=1} (k/(k+j))^n, with an integral bound on the tail (upper bound)."""
    s, j = D(0), 1
    while True:
        term = (D(k) / D(k + j)) ** n
        s += term
        if term < D(10) ** -40 or j > 200000:
            break
        j += 1
    if n > 1:
        s += D(k) ** n * D(k + j) ** (1 - n) / (n - 1)
    return s


def t_n(n):
    if n == 1:
        return 0
    k = int(n / math.log(2)) + 3
    while tail_ratio(n, k) >= 1:   # k^-n smoothly replaceable
        k -= 1
    return k


for n in (2, 3, 4, 5, 10, 100, 1000):
    print("  n=%d: t_n=%d, floor((2^(1/n)-1)^-1)=%d" % (n, t_n(n), math.floor(1 / (2 ** (1 / n) - 1))))


def x_n(n):
    f = lambda x: sum((D(1) + D(j) / x) ** (-n) for j in range(1, 40 * n + 2000)) - 1
    lo, hi = D(n) / D(2).ln() - 5, D(n) / D(2).ln() + 5
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if f(mid) > 0 else (mid, hi)
    return lo


for n in (10, 100):
    print("  n=%d: x_n - n/ln2 = %.5f (footnote 2 says -1/2 + c1/n)" % (n, x_n(n) - D(n) / D(2).ln()))
