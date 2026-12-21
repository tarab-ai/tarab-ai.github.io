#!/usr/bin/env python3
"""Batch 10 reader computations (papers 1976_09 ... 1977_06).

Run:  python3 batch-10-checks.py          (standard library only; about a minute)
      python3 batch-10-checks.py heavy    (larger ranges; several minutes)

Every [reader-computation] tag in the batch-10 notes refers to a section of this file.
"""
import sys, time, random
from math import comb, log, exp, sqrt, isqrt, gcd, factorial, pi
from fractions import Fraction as Fr
from itertools import permutations, combinations

HEAVY = len(sys.argv) > 1 and sys.argv[1] in ("heavy", "slow", "--heavy")
FAILS = []
T0 = time.time()

def section(title):
    print("\n=== %s   [t=%.1fs]" % (title, time.time() - T0))

def report(label, ok, detail=""):
    print("   [%s] %s%s" % ("ok" if ok else "FAIL", label, ("  -> " + str(detail)) if detail != "" else ""))
    if not ok:
        FAILS.append(label)

# ---------------------------------------------------------------------------
# 1976_09  Erdos & Graham, On the prime factors of C(n,k)
# ---------------------------------------------------------------------------
def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b'\0\0'
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]

def vp_fact_table(p, n):
    """t[m] = exponent of p in m!, m = 0..n"""
    t = [0] * (n + 1)
    for m in range(1, n + 1):
        e, x = 0, m
        while x % p == 0:
            x //= p; e += 1
        t[m] = t[m - 1] + e
    return t

def check_76_09():
    section("1976_09  prime factors of C(n,k): u_n(k), v_n(k)")
    NMAX = 200
    PR = primes_upto(NMAX)
    VT = {p: vp_fact_table(p, NMAX) for p in PR}

    def uv(n, k):
        u = v = 1
        for p in PR:
            if p > n: break
            e = VT[p][n] - VT[p][k] - VT[p][n - k]
            if e:
                if p < k: u *= p ** e
                else: v *= p ** e
        return u, v
    for n in (7, 10, 30):
        for k in range(0, n + 1):
            u, v = uv(n, k); assert u * v == comb(n, k)

    # Table 1: k*(n) = least k maximising v_n(k)
    def kstar(n):
        best, bk = -1, None
        for k in range(1, n + 1):
            v = uv(n, k)[1]
            if v > best: best, bk = v, k
        return bk
    printed = [1, 1, 2, 2, 2, 3, 4, 2, 2, 3, 6, 4, 4, 5, 6, 7, 8, 9, 10]
    got = [kstar(n) for n in range(2, 21)]
    report("Table 1, k*(n) for n=2..20", got == printed, got)
    extra = {50: 22, 100: 42, 200: 100}
    gx = {n: kstar(n) for n in extra}
    report("Table 1, k*(50), k*(100), k*(200)", gx == extra, gx)
    half = [n for n in range(2, 201, 2) if kstar(n) == n // 2]
    print("   even n <= 200 with k*(n) = n/2:", half)

    # v_7 increases on 0..3; no n > 7 has v_n increasing on 0 <= k <= n/2
    v7 = [uv(7, k)[1] for k in range(4)]
    mono = [n for n in range(2, 201) if all(uv(n, k)[1] < uv(n, k + 1)[1] for k in range(n // 2))]
    report("v_7(0)<v_7(1)<v_7(2)<v_7(3)", v7 == sorted(set(v7)) and len(v7) == 4, v7)
    report("largest n<=200 with v_n strictly increasing on [0,n/2] is 7", max(mono) == 7, mono)
    # u_n(k)=1 for all k <= n/2
    allone = [n for n in range(1, 201) if all(uv(n, k)[0] == 1 for k in range(1, n // 2 + 1))]
    report("largest n<=200 with u_n(k)=1 for all k<=n/2 is 7", max(allone) == 7, allone)

    # Table 2: n*(k) = least n with u_n(i) = 1 for 1 <= i <= k.  Use Lucas: p does not divide
    # C(n,i) iff every base-p digit of i is <= the digit of n.
    def u_is_one(n, i):
        for p in SMALLP:
            if p >= i: break
            a, b = n, i
            while b:
                if b % p > a % p: return False
                a //= p; b //= p
        return True
    SMALLP = primes_upto(40)
    def nstar(k, limit):
        n = k
        while n <= limit:
            if all(u_is_one(n, i) for i in range(1, k + 1)): return n
            n += 1
        return None
    t2 = [nstar(k, 10 ** 5) for k in range(1, 7)]
    report("Table 2, n*(k) for k=1..6 = 1,2,3,7,23,71", t2 == [1, 2, 3, 7, 23, 71], t2)
    # g(n) = least k with u_n(k) > 1 (Theorem 2: g(n) <= (2+o(1)) log n; examples with (1/2+o(1)) log n)
    rec, out = 0, []
    for n in range(2, 200001 if HEAVY else 30001):
        k = 2
        while k <= n and u_is_one(n, k): k += 1
        if k <= n and k > rec:
            rec = k; out.append((n, k, round(k / log(n), 3)))
    print("   records of g(n) = least k with u_n(k)>1, as (n, g, g/log n):", out)
    print("   hence n*(k) continues: n*(7)=n*(8)=143, n*(9..12)=719, n*(13)=15119; n+1 = 24, 72, 144, 720, 15120")
    report("n*(7..13) from the records", [x[:2] for x in out[4:7]] == [(143, 9), (719, 13), (15119, 14)])
    report("g(n)/log n <= 2 at every record with n>=23", all(r <= 2 for n, g, r in out if n >= 23))

    # squarefree rows; f(n); the lcm identity
    N2 = 2000
    PR2 = primes_upto(N2 + 1)
    def maxpow_formula(n, p):          # floor(log_p(n+1)) - v_p(n+1)
        e, q = 0, p
        while q <= n + 1: q *= p; e += 1
        m, a = n + 1, 0
        while m % p == 0: m //= p; a += 1
        return e - a
    ok = True
    for n in range(1, 121):
        for p in primes_upto(n + 1):
            t = vp_fact_table(p, n)
            brute = max(t[n] - t[k] - t[n - k] for k in range(n + 1))
            if brute != maxpow_formula(n, p): ok = False
    report("max_k v_p(C(n,k)) = floor(log_p(n+1)) - v_p(n+1)  (n<=120, all p)", ok)
    def f(n):
        return max([maxpow_formula(n, p) for p in (2, 3, 5, 7, 11, 13)] + [1 if n >= 2 else 0])
    NB = 10 ** 6 if HEAVY else 10 ** 5
    sqfree_rows = [n for n in range(1, NB + 1) if all(maxpow_formula(n, p) <= 1 for p in (2, 3, 5, 7))
                   and all(maxpow_formula(n, p) <= 1 for p in primes_upto(int((n + 1) ** 0.5) + 1))]
    report("n<=%d with every C(n,k) squarefree = {1,2,3,5,7,11,23}" % NB, sqfree_rows == [1, 2, 3, 5, 7, 11, 23], sqfree_rows)
    worst = min((max(maxpow_formula(n, 2), maxpow_formula(n, 3)) - (log(n + 1) / log(6) - 1), n) for n in range(1, NB + 1))
    report("f(n) >= max over p in {2,3} > log_6(n+1) - 1 for all n<=%d" % NB, worst[0] > 0, "min margin %.4f at n=%d" % worst)
    ratios = min((max(maxpow_formula(n, 2), maxpow_formula(n, 3), maxpow_formula(n, 5)) / log(n + 1), n) for n in range(100, NB + 1))
    print("   min over 100<=n<=%d of max_{p<=5}(...)/log(n+1) = %.4f at n=%d   (1/log 6 = %.4f, 2/log 30 = %.4f)"
          % (NB, ratios[0], ratios[1], 1 / log(6), 2 / log(30)))

    # F(n) = min over 1<=k<n of the largest prime-power exponent in C(n,k)
    NF = 3000 if HEAVY else 1200
    PF = primes_upto(int(NF ** 0.5) + 1)
    VF = [vp_fact_table(p, NF) for p in PF]
    recs, cnt = [], {}
    for n in range(2, NF + 1):
        Fn = 99
        for k in range(1, n // 2 + 1):
            m = 1
            for t in VF:
                e = t[n] - t[k] - t[n - k]
                if e > m: m = e
            if m < Fn:
                Fn = m
                if Fn == 1: break
        cnt[Fn] = cnt.get(Fn, 0) + 1
        if not recs or Fn > recs[-1][1]: recs.append((n, Fn))
    print("   F(n) for n<=%d: distribution %s; records (n,F): %s" % (NF, sorted(cnt.items()), recs))

    # least prime factor p(C(n,k)) versus n/k for n > k^2  (Lucas: p | C(n,k) iff some digit of k exceeds n's)
    NP = 20000 if HEAVY else 4000
    PRS = primes_upto(NP)
    def least_prime(n, k):
        for p in PRS:
            a, b = n, k
            while b:
                if b % p > a % p: return p
                a //= p; b //= p
        return None
    exc, eq = [], []
    for k in range(2, 60):
        for n in range(k * k + 1, NP + 1):
            lp = least_prime(n, k)
            if lp * k > n: exc.append((n, k, lp))
            elif lp * k == n: eq.append((n, k, lp))
    report("p(C(n,k)) > n/k with n>k^2, 2<=k<60, n<=%d: only C(62,6), p=19 > 62/6" % NP, exc == [(62, 6, 19)], exc)
    assert comb(62, 6) == 19 * 29 * 31 * 59 * 61
    print("   equality p(C(n,k)) = n/k (so the printed strict '<' fails): %d cases, the first %s" % (len(eq), eq[:6]))
    # Ecklund: p(C(n,k)) <= n/2 for k>1 except C(7,3); equality occurs
    exc2, eq2 = [], []
    for n in range(4, 1500):
        for k in range(2, n // 2 + 1):
            lp = least_prime(n, k)
            if 2 * lp > n: exc2.append((n, k, lp))
            elif 2 * lp == n: eq2.append((n, k, lp))
    report("p(C(n,k)) > n/2 for 2<=k<=n/2, n<1500: only p(C(7,3))=5", exc2 == [(7, 3, 5)], exc2)
    print("   equality p(C(n,k)) = n/2: %d cases, the first %s" % (len(eq2), eq2[:6]))
    # F(2^m)
    for m in range(2, 15 if HEAVY else 13):
        n = 2 ** m
        PF2 = primes_upto(isqrt(n) + 1)
        VF2 = [vp_fact_table(p, n) for p in PF2]
        Fn = 99
        for k in range(1, n // 2 + 1):
            mm = 1
            for t in VF2:
                e = t[n] - t[k] - t[n - k]
                if e > mm: mm = e
            if mm < Fn: Fn = mm
        print("   F(2^%d) = %d" % (m, Fn), end=";")
    print()

    # Theorem 1 and Theorem 3 numerically
    for n in (1000, 4000) + ((16000,) if HEAVY else ()):
        P = primes_upto(n)
        lf = [0.0] * (n + 1)
        for m in range(2, n + 1): lf[m] = lf[m - 1] + log(m)
        logu = [0.0] * (n + 1); logv = [0.0] * (n + 1)
        for p in P:
            lp_ = log(p)
            # exponent of p in C(n,k) by Kummer (carries), computed via digit sums
            def s(m):
                t = 0
                while m: t += m % p; m //= p
                return t
            sn = s(n)
            if p * p > n:
                # exponent is 1 iff (k mod p) > (n mod p)
                r = n % p
                for k in range(n + 1):
                    if k % p > r:
                        if p < k: logu[k] += lp_
                        else: logv[k] += lp_
            else:
                ds = [0] * (n + 1)
                for m in range(1, n + 1): ds[m] = ds[m // p] + m % p
                for k in range(n + 1):
                    e = (ds[k] + ds[n - k] - sn) // (p - 1)
                    if e:
                        if p < k: logu[k] += e * lp_
                        else: logv[k] += e * lp_
        kv = max(range(1, n + 1), key=lambda k: logv[k]); ku = max(range(1, n + 1), key=lambda k: logu[k])
        print("   n=%d: max_k v_n(k)^(1/n) = %.4f at k=%d (e^(1/2)=1.6487);  max_k u_n(k)^(1/n) = %.4f at k=%d, k/n=%.4f (1+1/e=1.3679, e/(e+1)=0.7311)"
              % (n, exp(logv[kv] / n), kv, exp(logu[ku] / n), ku, ku / n))

# ---------------------------------------------------------------------------
# 1976_10  Graham & Hwang, A remark on Steiner minimal trees
# ---------------------------------------------------------------------------
def fermat_length(P):
    """length of the Steiner minimal tree of three points (any dimension)"""
    def d(a, b): return sqrt(sum((x - y) ** 2 for x, y in zip(a, b)))
    a, b, c = d(P[1], P[2]), d(P[0], P[2]), d(P[0], P[1])
    # if an angle is >= 120 degrees the tree is the two shorter sides
    for (x, y, z) in ((a, b, c), (b, c, a), (c, a, b)):      # x opposite the tested angle
        if (y * y + z * z - x * x) <= -y * z:                # cos(angle) <= -1/2
            return y + z
    s = (a + b + c) / 2
    area = sqrt(max(s * (s - a) * (s - b) * (s - c), 0.0))
    return sqrt((a * a + b * b + c * c) / 2 + 2 * sqrt(3) * area)

def check_76_10():
    section("1976_10  Steiner minimal trees: ratio constants")
    c1 = 1 / sqrt(3); c2 = sqrt(1.5) / (2 ** 1.5 - 1); c3 = (2 * sqrt(3) + 2 - sqrt(7 + 2 * sqrt(3))) / 3
    print("   1/sqrt3 = %.5f   (3/2)^(1/2)/(2^(3/2)-1) = %.5f   (2sqrt3+2-sqrt(7+2sqrt3))/3 = %.5f   sqrt3/2 = %.5f"
          % (c1, c2, c3, sqrt(3) / 2))
    report("printed .66984 and .74309", abs(c2 - .66984) < 6e-6 and abs(c3 - .74309) < 6e-6)
    report("1/sqrt3 = .57735 (the paper prints .5771)", abs(c1 - .57735) < 1e-5)
    # key step: 120 degrees at y, d(x1,y) >= d(x2,y)  =>  d(x1,x2) <= sqrt3 d(x1,y)
    rnd = random.Random(1)
    ok = True
    for _ in range(20000):
        a = rnd.random(); b = a * rnd.random()
        if sqrt(a * a + b * b + a * b) > sqrt(3) * a + 1e-12: ok = False
    report("d(x1,x2)^2 = a^2+b^2+ab <= 3a^2 for b<=a", ok)
    # three points: Steiner / spanning >= sqrt3/2 (plane and space), equality for the equilateral triangle
    worst = 9.0
    for _ in range(40000):
        dim = rnd.choice((2, 3, 5))
        P = [[rnd.gauss(0, 1) for _ in range(dim)] for _ in range(3)]
        def d(a, b): return sqrt(sum((x - y) ** 2 for x, y in zip(a, b)))
        e = sorted([d(P[0], P[1]), d(P[0], P[2]), d(P[1], P[2])])
        r = fermat_length(P) / (e[0] + e[1])
        worst = min(worst, r)
    eq = fermat_length([(0, 0), (1, 0), (.5, sqrt(3) / 2)]) / 2
    report("3 points: min ratio over 40000 random triangles >= sqrt3/2; equilateral = sqrt3/2",
           worst >= sqrt(3) / 2 - 1e-9 and abs(eq - sqrt(3) / 2) < 1e-12, "min %.5f" % worst)
    # regular simplex in E^n, unit edges: star through the centroid versus spanning tree
    for n in (2, 3, 5, 10, 100):
        star = (n + 1) * sqrt(n / (2.0 * (n + 1)))
        print("   regular simplex E^%d: centroid star / MST = %.5f" % (n, star / n), end=";")
    print("  -> 1/sqrt2 = %.5f (Chung-Gilbert reach .66984)" % (1 / sqrt(2)))
    # rectilinear metric, cross-polytope +-e_i: MST = 2(2n-1), star at the origin = 2n -> n/(2n-1)
    ok = True
    for n in range(2, 8):
        pts = []
        for i in range(n):
            for s in (1, -1):
                v = [0] * n; v[i] = s; pts.append(tuple(v))
        def l1(a, b): return sum(abs(x - y) for x, y in zip(a, b))
        # Prim
        m = len(pts); inT = [False] * m; dist = [10 ** 9] * m; dist[0] = 0; tot = 0
        for _ in range(m):
            j = min((i for i in range(m) if not inT[i]), key=lambda i: dist[i]); inT[j] = True; tot += dist[j]
            for i in range(m):
                if not inT[i]: dist[i] = min(dist[i], l1(pts[i], pts[j]))
        star = sum(l1(p, (0,) * n) for p in pts)
        if Fr(star, tot) != Fr(n, 2 * n - 1): ok = False
    report("rectilinear: the 2n points +-e_i give star/MST = n/(2n-1), n=2..7 (2/3 in the plane)", ok)

# ---------------------------------------------------------------------------
# 1976_11  Garey, Graham & Johnson, a number-theoretic bin packing conjecture
# ---------------------------------------------------------------------------
def dstar(alpha, maxlen=12):
    """modified greedy decomposition D*(alpha): list of denominators (truncated at maxlen terms)"""
    out = []; delta = Fr(alpha)
    while delta > 0 and len(out) < maxlen:
        p = max(2, -(-delta.denominator // delta.numerator))          # least p>=2 with 1/p <= delta
        if delta == Fr(1, p) and (not out or out[-1] == 2):
            out += [p + 1, p * (p + 1)]; delta = Fr(0); break
        out.append(p); delta -= Fr(1, p)
    return out, delta

def AS(D): return sum(Fr(1, p - 1) for p in D)

def first_fit(sizes, cap=1):
    bins = []
    for s in sizes:
        for i in range(len(bins)):
            if bins[i] + s <= cap:
                bins[i] += s; break
        else:
            bins.append(s)
    return len(bins)

def theorem3_list(D, K):
    """the list of Theorem 3 for a finite feasible decomposition D=(p_1<=...<=p_M); returns (list, bins of OPT)"""
    M = len(D); g = Fr(1, M * D[-1])
    a = {}
    for j in range(1, K + 2):
        for i in range(1, M + 1):
            base = Fr(1, D[i - 1])
            if i == M: a[i, j] = base + g ** (2 * j) if j % 2 else base - g ** (2 * j - 1)
            elif i == M - 1: a[i, j] = base - g ** (2 * j - 1) if j % 2 else base + g ** (2 * j)
            else: a[i, j] = base + g ** (2 * j)
    L = []
    for j in range(1, K + 1):                                  # b_M
        if j % 2: L.append(a[M, j])
        elif j <= K - 1: L.append(a[M, j + 2])
        else: L.append(a[M, K + 1])
    for j in range(1, K + 1):                                  # b_{M-1}
        if j % 2 == 0: L.append(a[M - 1, j])
        elif j <= K - 1: L.append(a[M - 1, j + 2])
        else: L.append(a[M - 1, K + 1])
    for i in range(M - 2, 0, -1):
        for j in range(1, K + 1): L.append(a[i, j])
    for j in range(1, M - 1): L.append(a[j, K + 1])            # b_0
    L.append(a[M - 1, 1]); L.append(a[M, 2])
    opt = [[a[i, j] for i in range(1, M + 1)] for j in range(1, K + 2)]
    assert sorted(L) == sorted(x for b in opt for x in b)
    return L, opt

def check_76_11():
    section("1976_11  first fit with bins of size 1 against an optimum with bins of size alpha")
    D1, r = dstar(1)
    report("D*(1) = (1/2,1/3,1/6), AS = 17/10", D1 == [2, 3, 6] and AS(D1) == Fr(17, 10))
    pi50 = Fr("3.14159265358979323846264338327950288419716939937510")
    Dp, r = dstar(pi50, 9)
    report("D*(pi) = (1/2 x6, 1/8, 1/61, 1/5020, ...)", Dp[:9] == [2] * 6 + [8, 61, 5020], Dp)
    # Theorem 4: alpha = K/2
    ok = all(dstar(Fr(K, 2))[0] == [2] * (K - 1) + [3, 6] and AS(dstar(Fr(K, 2))[0]) == K - Fr(3, 10) for K in range(1, 9))
    report("D*(K/2) = (1/2 x(K-1), 1/3, 1/6), W = K - 3/10, K=1..8", ok)
    # (2.2) tail inequality and termination for rationals
    rnd = random.Random(2); ok = True; ok2 = True; ok3 = True; bad22 = 0
    for _ in range(3000):
        al = Fr(rnd.randint(1, 60), rnd.randint(1, 40))
        D, rest = dstar(al, 400)
        if rest != 0 or sum(Fr(1, p) for p in D) != al: ok = False
        if sum(1 for p in D if p > 2) < 2 or D != sorted(D): ok = False
        for k in range(len(D)):
            tail = sum(Fr(1, p) for p in D[k:])
            if tail > Fr(1, D[k] - 1):
                if D[k] > 2 or al <= 1: ok2 = False
                else: bad22 += 1
        D2, _ = dstar(al + Fr(1, 2), 401)
        if D2 != [2] + D: ok3 = False
    report("D*(alpha) is finite, nondecreasing, feasible for 3000 random rationals", ok)
    report("(2.2): sum_{i>=k} 1/p*_i <= 1/(p*_k - 1) whenever alpha<=1 or p*_k>2", ok2,
           "as printed ('for alpha>1 and k>=1') it fails: %d (alpha,k) with p*_k=2, e.g. alpha=3/2, k=1" % bad22)
    report("D*(alpha+1/2) = (1/2) + D*(alpha), so W(alpha+1/2) = 1 + W(alpha)  [reader's inference]", ok3)
    # Theorem 2 by exhaustive search over decompositions with bounded denominators
    def best_AS(alpha, bound, maxlen):
        best = [Fr(-1), None]
        def rec(rem, pmin, D, val):
            if rem == 0:
                if sum(1 for p in D if p > 2) >= 2 and val > best[0]: best[0], best[1] = val, list(D)
                return
            if len(D) == maxlen: return
            p = max(pmin, -(-rem.denominator // rem.numerator))
            while p <= bound and Fr(maxlen - len(D), p) >= rem:
                D.append(p); rec(rem - Fr(1, p), p, D, val + Fr(1, p - 1)); D.pop(); p += 1
        rec(Fr(alpha), 2, [], Fr(0))
        return best
    ok = True; shown = []
    tests = [Fr(1), Fr(1, 2), Fr(3, 2), Fr(2, 3), Fr(5, 6), Fr(3, 4), Fr(7, 12), Fr(11, 12), Fr(4, 5), Fr(13, 30), Fr(5, 4), Fr(2)]
    for al in tests:
        b = best_AS(al, 60, 6)
        D, _ = dstar(al)
        if b[1] is None or b[0] > AS(D) or (len(D) <= 6 and max(D) <= 60 and b[0] != AS(D)): ok = False
        shown.append((str(al), D, str(AS(D))))
    report("Theorem 2: no decomposition with <=6 terms, denominators <=60 beats AS(D*(alpha)) (12 values of alpha)", ok)
    print("   alpha, D*(alpha), W(alpha):", shown)
    # the jump of W at 1/2 and at 1
    h = sum(Fr(1, x) for x in (1, 2, 6, 42, 1806, 3263442))
    for al in (Fr(1, 2) - Fr(1, 10 ** 9), Fr(1, 2), Fr(1, 2) + Fr(1, 10 ** 9), 1 - Fr(1, 10 ** 9), Fr(1), 1 + Fr(1, 10 ** 9)):
        D, rest = dstar(al, 30)
        print("   W(%s) = %.6f  D* = %s%s" % (float(al), float(AS(D)), D[:5], "..." if len(D) > 5 else ""))
    print("   h - 1 = 1/2+1/6+1/42+... = %.6f; h = %.6f; W(1/2) = 0.7; W(1) = 1.7" % (float(h - 1), float(h)))
    # Theorem 3: exact first-fit simulation
    for (D, alpha, K) in (([2, 3, 6], Fr(1), 10), ([2, 3, 6], Fr(1), 40), ([3, 6], Fr(1, 2), 20), ([2, 2, 3, 6], Fr(3, 2), 20),
                          ([3, 7, 42], Fr(1, 2), 60), ([2, 3, 7, 42], Fr(1), 60), ([4, 12], Fr(1, 3), 33), ([3, 4], Fr(7, 12), 30)):
        assert sum(Fr(1, p) for p in D) == alpha
        L, opt = theorem3_list(D, K)
        ff = first_fit(L, 1)
        okopt = all(sum(b) <= alpha for b in opt)
        lower = -(-sum(L) // alpha)                              # ceil(total/alpha) <= OPT
        target = AS(D) * K
        report("Theorem 3 list D=%s K=%d: FF=%d >= AS(D)K=%s, OPT=%d (packing checked, size bound %d)"
               % (D, K, ff, target, len(opt), lower), okopt and ff >= target and lower == len(opt))
    # Theorem 5 weighting function for D* = (1/q, 1/p)
    def fW(x, q, p):
        if x <= Fr(1, p): return Fr(p, p - 1) * x
        if x <= Fr(1, q): return (p * q * x - 1) / Fr((p - 1) * (q - 1))
        return Fr(1, q - 1) + (x - Fr(1, q)) * Fr(p, p - 1)
    ok = True
    for (q, p) in ((3, 6), (3, 7), (3, 10), (4, 12), (4, 15), (5, 20)):
        al = Fr(1, q) + Fr(1, p)
        assert dstar(al)[0] == [q, p], (q, p, dstar(al))
        N = 2 * p * q * (p - 1) * (q - 1) // gcd(2 * p * q, (p - 1) * (q - 1))
        N = p * q * 12
        cap = int(al * N)
        w = [fW(Fr(i, N), q, p) for i in range(cap + 1)]
        best = [Fr(0)] * (cap + 1)
        for c in range(1, cap + 1):
            b = best[c - 1]
            for i in range(1, c + 1):
                v = w[i] + best[c - i]
                if v > b: b = v
            best[c] = b
        if best[cap] != AS([q, p]) or w[cap] != AS([q, p]): ok = False
    report("Theorem 5: max total weight of pieces filling a bin of size alpha = 1/(q-1)+1/(p-1) (grid knapsack, 6 pairs)", ok)

# ---------------------------------------------------------------------------
# 1976_12  Erdos & Graham, On products of factorials
# ---------------------------------------------------------------------------
def spf_table(n):
    spf = list(range(n + 1))
    for i in range(2, isqrt(n) + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j: spf[j] = i
    return spf

def check_76_12():
    section("1976_12  products of factorials that are squares")
    # ---- (a) the introduction's conjecture on disjoint intervals of at least 3 integers
    fam = []
    for a in range(4, 3 * 10 ** 6):
        t = (a + 1) * (2 * a - 1)
        r = isqrt(t)
        if r * r == t: fam.append(a)
    ok = True
    for a in fam:
        b = 2 * a - 1
        prod = (a - 1) * a * (a + 1) * (b - 1) * b * (b + 1)
        r = isqrt(prod)
        if r * r != prod or b - 1 <= a + 1: ok = False
    report("(a-1)a(a+1) * (2a-2)(2a-1)(2a) is a square whenever (a+1)(2a-1) is: a = %s (<3*10^6)" % fam, ok and fam[0] == 74)
    print("   first: 73*74*75 * 146*147*148 = %d^2" % isqrt(73 * 74 * 75 * 146 * 147 * 148))
    # Pell recurrence for the family: X=4a+1, X^2 - 8m^2 = 9
    sols = []; X, m = 9, 3            # a=2
    for _ in range(12):
        X, m = 3 * X + 8 * m, X + 3 * m
        if X % 4 == 1: sols.append((X - 1) // 4)
    report("Pell family X^2-8m^2=9, X=4a+1 reproduces the list and continues", sols[:len(fam)] == fam, sols[:8])
    # all pairs of disjoint blocks of l consecutive integers with square product, blocks below NB
    NB = 5 * 10 ** 6 if HEAVY else 10 ** 6
    spf = spf_table(NB + 8)
    rnd = random.Random(12)
    rp = {}
    h = [0] * (NB + 9)
    for n in range(2, NB + 9):
        p = spf[n]
        if p not in rp: rp[p] = rnd.getrandbits(64)
        h[n] = h[n // p] ^ rp[p]
    for l in (3, 4, 5):
        seen = {}; hits = []
        for n in range(1, NB + 1):
            k = 0
            for i in range(l): k ^= h[n + i]
            seen.setdefault(k, []).append(n)
        for k, v in seen.items():
            if len(v) > 1:
                for i in range(len(v)):
                    for j in range(i + 1, len(v)):
                        if v[j] >= v[i] + l:
                            pr = 1
                            for t in range(l): pr *= (v[i] + t) * (v[j] + t)
                            r = isqrt(pr); assert r * r == pr
                            hits.append((v[i], v[j]))
        hits.sort(key=lambda x: (x[1], x[0]))
        print("   l=%d: %d pairs of disjoint blocks {n..n+l-1},{m..m+l-1}, m<=%d, with square product; first %s"
              % (l, len(hits), NB, hits[:8]))
        if l == 3:
            report("l=3: pairs exist, among them (5,14), (1,48), (73,146)", (5, 14) in hits and (1, 48) in hits and (73, 146) in hits)

    # ---- (b) D_3: n! a2! a3! a square, n not a square
    N = NB
    H = [0] * (N + 1)
    for m in range(2, N + 1): H[m] = H[m - 1] ^ h[m]
    first = {}
    for m in range(1, N + 1): first.setdefault(H[m], m)
    is_p = bytearray(N + 1)
    for m in range(2, N + 1):
        if spf[m] == m: is_p[m] = 1
    small_primes = [p for p in range(2, 2000) if is_p[p]]
    def exact3(n, a2, a3):
        par = {}
        for x in range(a2 + 1, n + 1):
            while x > 1:
                p = spf[x]; par[p] = par.get(p, 0) ^ 1; x //= p
        assert a3 < 2000
        for p in small_primes:
            if p > a3: break
            e, q = 0, p
            while q <= a3: e += a3 // q; q *= p
            if e & 1: par[p] = par.get(p, 0) ^ 1
        return not any(par.values())
    sols = []; P = 2
    for n in range(3, N + 1):
        if is_p[n]: P = n; continue
        Hn = H[n]
        for a2 in range(P, n):
            a3 = first.get(Hn ^ H[a2])
            if a3 is not None and a3 < a2:
                sols.append((n, a2, a3))
    okx = all(exact3(*s) for s in sols if s[2] > 1)
    report("every hash hit n! a2! a3! (a3>=2) is an exact square (%d triples, n<=%d)" % (sum(1 for s in sols if s[2] > 1), N), okx)
    sq = lambda n: isqrt(n) ** 2 == n
    D3 = sorted({s[0] for s in sols if not sq(s[0])})
    report("squares n have n!(n-1)! a square and nothing else needs two factorials", all(s[2] > 1 for s in sols if not sq(s[0])))
    far = [s for s in sols if s[1] <= s[0] - 3 and s[2] > 1 and not sq(s[0])]
    print("   triples (a1,a2,a3) with a2 <= a1-3 and a1 <= %d (least a3 shown; 4! and 3! have the same parity vector): %s" % (N, far))
    report("'Are there others?' with a2 = a1-3: yes - 352!349!13!, 442!439!18!, 2738!2735!26! besides 10!7!6!, 50!47!3!, 50!47!4!",
           far[:5] == [(10, 7, 6), (50, 47, 3), (352, 349, 13), (442, 439, 18), (2738, 2735, 26)])
    report("no triple with a3 < a2 <= a1-4 and a1 <= %d" % N, all(s_[1] == s_[0] - 3 for s_ in far))
    assert isqrt(352 * 351 * 350 * factorial(13)) ** 2 == 352 * 351 * 350 * factorial(13)
    assert isqrt(442 * 441 * 440 * factorial(18)) ** 2 == 442 * 441 * 440 * factorial(18)
    assert isqrt(2738 * 2737 * 2736 * factorial(26)) ** 2 == 2738 * 2737 * 2736 * factorial(26)
    cl1 = {s[0] for s in sols if s[1] == s[0] - 1 and not sq(s[0])}
    cl2 = {s[0] for s in sols if s[1] == s[0] - 2 and not sq(s[0])}
    print("   D_3 up to %d: %d elements; class 1 (a2=a1-1): %d; class 2 (a2=a1-2): %d; in neither class: %s"
          % (N, len(D3), len(cl1), len(cl2), sorted(set(D3) - cl1 - cl2)))
    print("   first elements of D_3:", D3[:30])
    print("   class 2 triples:", sorted(s for s in sols if s[1] == s[0] - 2 and not sq(s[0]))[:14])
    twop = [n for n in D3 if n % 2 == 0 and is_p[n // 2] and n > 4]
    report("elements of D_3 of the form 2p: only 6 and 10", twop == [6, 10], twop)
    # the constant in D_3(x) ~ c sqrt(x): c = sum over distinct squarefree parts s>1 of a!, of 1/sqrt(s)
    parts = set(); par = {}
    for a in range(2, 400):
        x = a
        while x > 1:
            p = spf[x]; par[p] = par.get(p, 0) ^ 1; x //= p
        s = 1
        for p, e in par.items():
            if e: s *= p
        if s > 1: parts.add(s)
    c = sum(1 / sqrt(s) for s in parts)
    for x in (10 ** 4, 10 ** 5, 10 ** 6, N)[:3 + (N > 10 ** 6)]:
        print("   D_3(%d) = %d,  D_3(x)/sqrt(x) = %.4f" % (x, sum(1 for n in D3 if n <= x), sum(1 for n in D3 if n <= x) / sqrt(x)), end=";")
    print("  predicted c = sum 1/sqrt(sqfree part of a!) = %.4f  [reader's sketch]" % c)

    # ---- (c) classification D_1..D_6 with exact parity vectors
    N6 = 2600 if HEAVY else 1300
    pidx = {}
    for p in range(2, N6 + 1):
        if is_p[p]: pidx[p] = len(pidx)
    mask = [0] * (N6 + 1)
    for m in range(2, N6 + 1):
        p = spf[m]; mask[m] = mask[m // p] ^ (1 << pidx[p])
    E = [0] * (N6 + 1)
    for m in range(2, N6 + 1): E[m] = E[m - 1] ^ mask[m]
    def is_square(A):
        x = 0
        for a in A: x ^= E[a]
        return x == 0
    # the paper's identities
    report("(i) n=a^2: n!(n-1)!", all(is_square([a * a, a * a - 1]) for a in range(2, 30)))
    report("(ii) n=a^2 b: n!(n-1)!b!(b-1)!", all(is_square([a * a * b, a * a * b - 1, b, b - 1]) for a in range(2, 9) for b in range(2, 15)))
    report("(iii) n=ab: n!(n-1)!a!(a-1)!b!(b-1)! (as a product; a square for all a,b)",
           all(E[a * b] ^ E[a * b - 1] ^ E[a] ^ E[a - 1] ^ E[b] ^ E[b - 1] == 0 for a in range(2, 30) for b in range(2, 30)))
    f7 = all(is_square([2 * m, 2 * m - 1, m, m - 1, 2]) and is_square([3 * m, 3 * m - 1, 2 * m, 2 * m - 1, 3])
             and is_square([5 * m, 5 * m - 1, m, m - 1, 6]) and is_square([7 * m, 7 * m - 1, 5 * m, 5 * m - 1, 7])
             and is_square([11 * m, 11 * m - 1, 7 * m, 7 * m - 1, 11]) for m in range(2, 100))
    report("Fact 7 (Straus): the five identities for p=2,3,5,7,11", f7)
    tableI = {221: [221, 220, 18, 11, 7], 247: [247, 246, 187, 186, 20], 299: [299, 298, 27, 22], 323: [323, 322, 20, 14, 6],
              377: [377, 376, 29, 23, 10], 391: [391, 389, 24, 21, 17], 403: [403, 402, 33, 30, 14], 437: [437, 436, 51, 49, 28],
              481: [481, 479, 38, 33, 22], 493: [493, 491, 205, 202, 7]}
    badrows = [n for n, A in tableI.items() if not is_square(A)]
    report("Table I as printed: nine rows are squares; the row 323! 322! 20! 14! 6! is not (3! or 4! in place of 6! is)",
           badrows == [323] and is_square([323, 322, 20, 14, 3]) and is_square([323, 322, 20, 14, 4]), badrows)
    report("examples 10!7!6!, 50!47!3!, 50!47!4!, 6!5!3!", all(is_square(A) for A in ([10, 7, 6], [50, 47, 3], [50, 47, 4], [6, 5, 3])))
    # search: least k with n in F_k
    single = {}
    for m in range(1, N6 + 1): single.setdefault(E[m], m)       # value -> least m (E[1]=0)
    pair = {}                                                    # E[a]^E[b] (b<a<Q) -> (a,b) with least a
    Qdone = 2
    level = {1: 1}; witness = {}
    P = 2; primes_list = [p for p in range(2, N6 + 1) if is_p[p]]
    for n in range(2, N6 + 1):
        if is_p[n]: P = n; continue
        Q = next(p for p in primes_list if 2 * p > n)            # least prime > n/2
        while Qdone < Q:                                         # add pairs (Qdone, b), b < Qdone
            a = Qdone; Ea = E[a]
            for b in range(1, a): pair.setdefault(Ea ^ E[b], (a, b))
            Qdone += 1
        En = E[n]; best = None
        if sq(n): best = (2, [n, n - 1])
        if best is None:                                         # three
            for a2 in range(P, n):
                a3 = single.get(En ^ E[a2])
                if a3 is not None and a3 < a2: best = (3, [n, a2, a3]); break
        if best is None:                                         # four
            for a2 in range(P, n):
                t = En ^ E[a2]
                for a3 in range(a2 - 1, 1, -1):
                    a4 = single.get(t ^ E[a3])
                    if a4 is not None and a4 < a3: best = (4, [n, a2, a3, a4]); break
                if best: break
        if best is None:                                         # five
            # the intervals [q_j, q_{j+1}) above n/2 (and [P, n)) must each hold an even number of elements
            gaps = []
            qs = [p for p in primes_list if Q <= p <= P]
            for i in range(len(qs)):
                lo = qs[i]; hi = qs[i + 1] if i + 1 < len(qs) else n
                gaps.append((lo, hi))
            for a2 in range(P, n):
                t = En ^ E[a2]
                for a3 in range(2, Q):                           # case: a3,a4,a5 all below Q
                    pr = pair.get(t ^ E[a3])
                    if pr is not None and pr[0] < a3: best = (5, [n, a2, a3, pr[0], pr[1]]); break
                if best: break
                for (lo, hi) in gaps:                            # case: a3,a4 in one interval, a5 below
                    top = min(hi, a2) if lo == P else hi
                    for a3 in range(lo + 1, top):
                        for a4 in range(lo, a3):
                            a5 = single.get(t ^ E[a3] ^ E[a4])
                            if a5 is not None and a5 < a4 and a5 < Q: best = (5, [n, a2, a3, a4, a5]); break
                        if best: break
                    if best: break
                if best: break
            if best is None:                                     # case: four elements in [P, n], one below
                for a2, a3, a4 in combinations(range(n - 1, P - 1, -1), 3):
                    a5 = single.get(En ^ E[a2] ^ E[a3] ^ E[a4])
                    if a5 is not None and a5 < a4: best = (5, [n, a2, a3, a4, a5]); break
        if best is None: best = (6, None)
        else: assert is_square(best[1]) and len(set(best[1])) == best[0]
        level[n] = best[0]; witness[n] = best[1]
    cnt = {k: sum(1 for v in level.values() if v == k) for k in range(1, 7)}
    D6 = sorted(n for n, v in level.items() if v == 6)
    D5 = sorted(n for n, v in level.items() if v == 5)
    report("Fact 14: the least element of D_6 is 527 = 17*31", D6[0] == 527, "D_6 up to %d: %s" % (N6, D6))
    print("   |D_k| for n<=%d, k=1..6: %s  (primes: %d)" % (N6, [cnt[k] for k in range(1, 7)], len(primes_list)))
    print("   first elements of D_5:", D5[:25])
    print("   least witnesses for Table I's n:", {n: witness[n] for n in tableI})
    lv = {n: level[n] for n in tableI}
    report("least number of factorials for Table I's n: 221 and 323 need 3, 299 and 377 need 4, the other six need 5",
           lv == {221: 3, 247: 5, 299: 4, 323: 3, 377: 4, 391: 5, 403: 5, 437: 5, 481: 5, 493: 5}, lv)
    report("Fact 2: D_2 = squares > 1; D_3 as in (b)", all((level[n] == 2) == sq(n) for n in level if n > 1)
           and sorted(n for n, v in level.items() if v == 3) == [n for n in D3 if n <= N6])
    d4 = [n for n, v in level.items() if v <= 4]
    print("   F_4 up to %d: %d numbers (density %.3f); squarefree elements of F_4 below 300: %s"
          % (N6, len(d4), len(d4) / N6, [n for n in sorted(d4) if n < 300 and n > 1 and all(n % (q * q) for q in range(2, 18))]))

    # ---- (d) m(n), the lower bound prod d_k, and b(n)
    S = {1}; ms = []
    top = 21 if HEAVY else 18
    for n in range(1, top + 1):
        f = factorial(n)
        S |= {x * f for x in S}
        ms.append(len(S))
    def prod_gaps(n):
        ps = [p for p in range(2, n + 1) if all(p % q for q in range(2, isqrt(p) + 1))]
        r = 1
        for i in range(1, len(ps)): r *= ps[i] - ps[i - 1]
        return r
    print("   m(n), n=1..%d: %s" % (top, ms))
    print("   prod d_k:        %s" % [prod_gaps(n) for n in range(1, top + 1)])
    report("m(n) >= prod_{k=2}^{pi(n)} d_k for n<=%d; 6!7! = 10!, 3!5! = 6!" % top,
           all(ms[n - 1] >= prod_gaps(n) for n in range(1, top + 1)) and factorial(6) * factorial(7) == factorial(10))
    def bmax(n):
        best = [0, None]
        elems = list(range(n, 1, -1))
        def rec(i, chosen, prods):
            if len(chosen) + (len(elems) - i) <= best[0]: return
            if i == len(elems):
                best[0], best[1] = len(chosen), list(chosen); return
            f = factorial(elems[i])
            new = {x * f for x in prods}
            if not (new & prods):
                chosen.append(elems[i]); rec(i + 1, chosen, prods | new); chosen.pop()
            rec(i + 1, chosen, prods)
        rec(0, [], {1})
        return best
    bs = [(n, bmax(n)[0], sum(1 for p in range(2, n + 1) if all(p % q for q in range(2, isqrt(p) + 1)))) for n in range(2, 17 if HEAVY else 15)]
    print("   (n, b(n), pi(n)):", bs)
    report("b(n) > pi(n) already for n=4 ({2,3,4})", bs[2] == (4, 3, 2))
    # (8): sum_{p_k<n} log d_k < n loglog n / log n
    NP = 10 ** 6
    ps = primes_upto(NP)
    worst = (0, 0); s = 0.0; okk = True
    for i in range(1, len(ps)):
        s += log(ps[i] - ps[i - 1])
        n = ps[i] + 1
        r = s / (n * log(log(n)) / log(n))
        if r > worst[0]: worst = (r, n)
        if r >= 1: okk = False
    report("(8): prod_{p_k<n} d_k < exp(n loglog n/log n) for all 3<=n<=10^6", okk, "max ratio of logs %.4f at n=%d; at 10^6: %.4f" % (worst[0], worst[1], r))

    # ---- (e) bad' numbers: P(n)^2 | n
    X = 10 ** 7 if HEAVY else 1300000
    spfX = spf if X <= NB + 8 else spf_table(X)
    Pm = [0] * (X + 1); Ex = bytearray(X + 1)
    for n in range(2, X + 1):
        p = spfX[n]; m = n // p
        if m == 1: Pm[n] = p; Ex[n] = 1
        else:
            Pm[n] = Pm[m]
            Ex[n] = Ex[m] + 1 if Pm[m] == p and Ex[m] < 200 else Ex[m]
    cntb = 0; run = 0; pairs = []; triples = []; x = 10
    for n in range(2, X + 1):
        if Ex[n] >= 2:
            cntb += 1; run += 1
            if run == 2: pairs.append(n - 1)
            if run == 3: triples.append(n - 2)
        else: run = 0
        if n == x:
            Lx = sqrt(log(x) * log(log(x)))
            print("   bad' numbers <= %d: %d;  -log(count/x)/sqrt(log x loglog x) = %.3f" % (x, cntb, -log(cntb / x) / Lx))
            x *= 10
    print("   n with n, n+1 both bad' (n<=%d): %d of them, the first %s" % (X, len(pairs), pairs[:12]))
    report("three consecutive bad' numbers: 1294298, 1294299, 1294300", triples[:1] == [1294298], triples)
    print("   minimise L + (log x / L) log(log x / L): L = sqrt(c log x loglog x) gives exponent (sqrt c + 1/(2 sqrt c)) sqrt(log x loglog x), least at c=1/2: sqrt 2  [reader's sketch]")

# ---------------------------------------------------------------------------
# 1977_01  Graham, Hoffman & Hosoya, distance matrix of a directed graph
# ---------------------------------------------------------------------------
def det_fr(M):
    """exact determinant (fraction-free Bareiss) of an integer or Fraction matrix"""
    n = len(M)
    if n == 0: return Fr(1)
    A = [[Fr(x) for x in row] for row in M]
    sign = 1; prev = Fr(1)
    for k in range(n - 1):
        if A[k][k] == 0:
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    A[k], A[i] = A[i], A[k]; sign = -sign; break
            else:
                return Fr(0)
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) / prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]

def cof_sum(M):
    """sum of all cofactors = det(M + J) - det(M)"""
    n = len(M)
    return det_fr([[M[i][j] + 1 for j in range(n)] for i in range(n)]) - det_fr(M)

def floyd(W):
    n = len(W); D = [row[:] for row in W]
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if D[i][k] + D[k][j] < D[i][j]: D[i][j] = D[i][k] + D[k][j]
    return D

def solve_fr(A, b):
    n = len(A); M = [[Fr(x) for x in A[i]] + [Fr(b[i])] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]

def check_77_01():
    section("1977_01  det and cofactor sum of distance matrices over blocks")
    rnd = random.Random(7701)
    # Lemma: cof(A) = det of the matrix obtained by subtracting row 1 and column 1 and deleting them;
    # cof(A) = d/dx det(A + xJ), and det(A + xJ) is linear in x
    ok = True
    for _ in range(60):
        n = rnd.randint(2, 6)
        A = [[rnd.randint(-5, 5) for _ in range(n)] for _ in range(n)]
        brute = Fr(0)
        for i in range(n):
            for j in range(n):
                minor = [[A[r][c] for c in range(n) if c != j] for r in range(n) if r != i]
                brute += (-1) ** (i + j) * det_fr(minor)
        T = [[A[i][j] - A[0][j] - A[i][0] + A[0][0] for j in range(1, n)] for i in range(1, n)]
        d0 = det_fr(A); d1 = det_fr([[x + 1 for x in r] for r in A]); d2 = det_fr([[x + 2 for x in r] for r in A])
        if not (brute == det_fr(T) == d1 - d0 and d2 - d1 == d1 - d0): ok = False
    report("Lemma: cof(A) = det(A~_11) = det(A+J)-det(A); det(A+xJ) linear in x (60 random matrices)", ok)
    # Theorem on random weighted digraphs glued from strongly connected blocks at cut vertices
    def random_block(m):
        W = [[0 if i == j else rnd.randint(1, 9) for j in range(m)] for i in range(m)]
        return floyd(W)
    ok = True; trials = 0
    for _ in range(40):
        r = rnd.randint(2, 4)
        blocks = [random_block(rnd.randint(2, 4)) for _ in range(r)]
        # global vertex names; block i>0 is attached at a random existing vertex
        names = [list(range(len(blocks[0])))]; nv = len(blocks[0])
        for i in range(1, r):
            at = rnd.randrange(nv)
            nm = [at] + list(range(nv, nv + len(blocks[i]) - 1)); nv += len(blocks[i]) - 1
            rnd.shuffle(nm); names.append(nm)
        INF = 10 ** 6
        W = [[0 if i == j else INF for j in range(nv)] for i in range(nv)]
        for B, nm in zip(blocks, names):
            for i in range(len(B)):
                for j in range(len(B)):
                    if i != j: W[nm[i]][nm[j]] = B[i][j]
        D = floyd(W)
        dets = [det_fr(B) for B in blocks]; cofs = [cof_sum(B) for B in blocks]
        pc = Fr(1)
        for c in cofs: pc *= c
        sd = Fr(0)
        for i in range(r):
            t = dets[i]
            for j in range(r):
                if j != i: t *= cofs[j]
            sd += t
        if cof_sum(D) != pc or det_fr(D) != sd: ok = False
        trials += 1
    report("Theorem: cof D(G) = prod cof D(G_i), det D(G) = sum det D(G_i) prod_{j!=i} cof D(G_j)  (%d random digraphs)" % trials, ok)
    # an edge, trees
    E2 = [[0, 1], [1, 0]]
    report("single edge: det = -1, cof = -2", det_fr(E2) == -1 and cof_sum(E2) == -2)
    ok = True
    for n in range(2, 10):
        par = [None] + [rnd.randrange(i) for i in range(1, n)]
        INF = 10 ** 6
        W = [[0 if i == j else INF for j in range(n)] for i in range(n)]
        for i in range(1, n): W[i][par[i]] = W[par[i]][i] = 1
        D = floyd(W)
        if det_fr(D) != (-1) ** (n - 1) * (n - 1) * 2 ** (n - 2) or cof_sum(D) != (-2) ** (n - 1): ok = False
    report("trees: det = (-1)^(n-1)(n-1)2^(n-2), cof = (-2)^(n-1)", ok)
    # cycles
    def cyc(n): return [[min((i - j) % n, (j - i) % n) for j in range(n)] for i in range(n)]
    def dcyc(n): return [[(j - i) % n for j in range(n)] for i in range(n)]
    rows = [(n, int(det_fr(cyc(n))), int(cof_sum(cyc(n)))) for n in range(3, 13)]
    print("   undirected cycles (n, det, cof):", rows)
    report("odd cycle C_(2k+1): det = k(k+1), cof = 2k+1; even cycle: det = 0, cof = 0",
           all((d == (n // 2) * (n // 2 + 1) and c == n) if n % 2 else (d == 0 and c == 0) for n, d, c in rows))
    rows = [(n, int(det_fr(dcyc(n))), int(cof_sum(dcyc(n)))) for n in range(2, 9)]
    print("   directed cycles (n, det, cof):", rows)
    report("directed cycle: det = (-1)^(n-1) n^(n-1)(n-1)/2, cof = (-1)^(n-1) n^(n-1)  [so det/cof = (n-1)/2]",
           all(d == (-1) ** (n - 1) * n ** (n - 1) * (n - 1) // 2 and c == (-1) ** (n - 1) * n ** (n - 1) for n, d, c in rows))
    # det/cof = 2 R^2 for the sqrt(d)-embedding (when the metric is of negative type), and it adds over blocks
    def two_R2(D):
        n = len(D)
        G = [[Fr(D[0][i] + D[0][j] - D[i][j], 2) for j in range(1, n)] for i in range(1, n)]
        c = solve_fr(G, [G[i][i] / 2 for i in range(n - 1)])       # centre in the coordinates of the Gram basis
        R2 = sum(c[i] * G[i][j] * c[j] for i in range(n - 1) for j in range(n - 1))
        return 2 * R2
    ok = True
    tests = [cyc(3), cyc(5), cyc(7), E2]
    # a tree with weighted edges and a cactus of a triangle, a pentagon and two edges
    INF = 10 ** 6
    def glue(parts):
        nv = 1; edges = []
        for (m, es) in parts:
            at = rnd.randrange(nv); nm = [at] + list(range(nv, nv + m - 1)); nv += m - 1
            edges += [(nm[a], nm[b], w) for a, b, w in es]
        W = [[0 if i == j else INF for j in range(nv)] for i in range(nv)]
        for a, b, w in edges: W[a][b] = W[b][a] = w
        return floyd(W)
    tri = (3, [(0, 1, 1), (1, 2, 1), (0, 2, 1)]); pent = (5, [(i, (i + 1) % 5, 1) for i in range(5)])
    for _ in range(6):
        tests.append(glue([tri, pent, (2, [(0, 1, 1)]), (2, [(0, 1, 3)])]))
        tests.append(glue([(2, [(0, 1, rnd.randint(1, 5))]) for _ in range(5)]))
    for D in tests:
        if two_R2(D) != det_fr(D) / cof_sum(D): ok = False
    report("det D / cof D = 2R^2 (circumradius of the sqrt-distance embedding): edges, odd cycles, weighted trees, cacti", ok)
    print("   2R^2: edge %s, triangle %s, pentagon %s; a cactus of triangle+pentagon+edge(1)+edge(3): %s = 1/2+2/3+6/5+3/2"
          % (two_R2(E2), two_R2(cyc(3)), two_R2(cyc(5)), two_R2(glue([tri, pent, (2, [(0, 1, 1)]), (2, [(0, 1, 3)])]))))
    # Hosoya-type formula for graphs whose blocks are edges and cycles
    D = glue([tri, pent, (2, [(0, 1, 1)]), (7, [(i, (i + 1) % 7, 1) for i in range(7)])])
    pred_cof = (-2) * 3 * 5 * 7; pred = pred_cof * (Fr(1, 2) + Fr(2, 3) + Fr(6, 5) + Fr(12, 7))
    report("blocks = e edges and odd cycles of lengths 2k_i+1: cof = (-2)^e prod(2k_i+1), det = cof * (e/2 + sum k_i(k_i+1)/(2k_i+1))",
           cof_sum(D) == pred_cof and det_fr(D) == pred, (int(det_fr(D)), int(cof_sum(D))))
    D = glue([tri, (4, [(i, (i + 1) % 4, 1) for i in range(4)]), (2, [(0, 1, 1)])])
    report("an even cycle among the blocks forces det D(G) = 0 and cof D(G) = 0", det_fr(D) == 0 and cof_sum(D) == 0)

# ---------------------------------------------------------------------------
# 1977_02  Garey, Graham & Johnson, complexity of Steiner minimal trees (constants)
# ---------------------------------------------------------------------------
def check_77_02():
    section("1977_02  the constants of the reduction")
    s3 = sqrt(3)
    for (n, t) in ((1, 1), (2, 3), (5, 40), (50, 1000)):
        eps = 1.0 / (200 * n * t); C = 9 * n * t
        L = dict(a1=(1 - eps) * s3, b1=s3, g1=1 + s3, a2=1 - eps, b2=1.0, g2=(1 + s3) / sqrt(2), g3=2.0, g4=1.0)
        ok6 = (L['b1'] - L['a1']) * C < 2 * L['g1'] / 3 - L['a1']
        chain = [L['a1'] / 2, L['b1'] / 2, L['g1'] / 3, L['g2'] / 2, L['a2'], L['b2']]
        ok12 = all(chain[i] < chain[i + 1] for i in range(5)) and L['b2'] == L['g4'] == L['g3'] / 2
        report("n=%d t=%d: (6) with C<=9nt [%.4f < %.4f] and the chain (12)" % (n, t, (L['b1'] - L['a1']) * C, 2 * L['g1'] / 3 - L['a1']), ok6 and ok12)
    report("9 sqrt3/200 = %.4f < (2/3)(1+sqrt3) - sqrt3 = %.4f" % (9 * s3 / 200, 2 * (1 + s3) / 3 - s3), 9 * s3 / 200 < 2 * (1 + s3) / 3 - s3)
    report("L(gamma_2) = (1+sqrt3)/sqrt2 = sqrt(2+sqrt3)", abs((1 + s3) / sqrt(2) - sqrt(2 + s3)) < 1e-12)
    report("Lemma 5: 1/sqrt2 - 1/sqrt3 = %.4f > 1/10" % (1 / sqrt(2) - 1 / s3), 1 / sqrt(2) - 1 / s3 > 0.1)
    # Steiner tree of the unit square: two Steiner points (x,1/2), (1-x,1/2)
    best = min((4 * sqrt(x * x + 0.25) + 1 - 2 * x, x) for x in [i / 200000 for i in range(100001)])
    report("unit square: min over x of 4 sqrt(x^2+1/4) + 1 - 2x = 1+sqrt3 = 2.7321 at x = 1/(2 sqrt3)",
           abs(best[0] - (1 + s3)) < 1e-9 and abs(best[1] - 1 / (2 * s3)) < 1e-4, "%.6f at x=%.5f" % best)
    print("   1977_03 prints (4/sqrt3)+1/2 = %.4f for this length; the middle segment is 1-1/sqrt3 = %.4f, not 1/2" % (4 / s3 + 0.5, 1 - 1 / s3))
    report("equilateral triangle of side s: Steiner length s*sqrt3 (three spokes s/sqrt3)", abs(fermat_length([(0, 0), (1, 0), (.5, s3 / 2)]) - s3) < 1e-12)

# ---------------------------------------------------------------------------
# 1977_03  Graham & Garey, The limits to computation (reader puzzles)
# ---------------------------------------------------------------------------
TSP_RED = [("Olympia","Salem",161),("Salem","Sacramento",540),("Sacramento","Carson City",137),("Carson City","Phoenix",702),
("Phoenix","Santa Fe",522),("Santa Fe","Denver",386),("Denver","Cheyenne",102),("Cheyenne","Lincoln",446),("Lincoln","Topeka",168),
("Topeka","Oklahoma City",294),("Oklahoma City","Austin",399),("Austin","Baton Rouge",445),("Baton Rouge","Little Rock",374),
("Little Rock","Jefferson City",355),("Jefferson City","Des Moines",246),("Des Moines","St. Paul",252),("St. Paul","Pierre",413),
("Pierre","Bismarck",211),("Bismarck","Helena",623),("Helena","Salt Lake City",485),("Salt Lake City","Boise",348),("Boise","Olympia",510)]
TSP_ORANGE = [("Olympia","Helena",613),("Salem","Boise",348),("Helena","Boise",486),("Helena","Pierre",726),("Helena","Cheyenne",699),
("Salem","Carson City",574),("Boise","Carson City",459),("Carson City","Salt Lake City",523),("Sacramento","Phoenix",769),
("Salt Lake City","Cheyenne",436),("Salt Lake City","Denver",504),("Salt Lake City","Santa Fe",610),("Salt Lake City","Phoenix",653),
("Phoenix","Denver",794),("Phoenix","Austin",985),("Bismarck","St. Paul",427),("Pierre","Cheyenne",467),("Pierre","Lincoln",415),
("Pierre","Des Moines",500),("St. Paul","Lincoln",389),("Lincoln","Des Moines",189),("Des Moines","Topeka",252),("Denver","Lincoln",489),
("Denver","Topeka",548),("Topeka","Jefferson City",195),("Jefferson City","Oklahoma City",426),("Denver","Oklahoma City",636),
("Santa Fe","Oklahoma City",535),("Santa Fe","Austin",731),("Oklahoma City","Little Rock",338),("Oklahoma City","Baton Rouge",593),
("Austin","Little Rock",477)]

def check_77_03():
    section("1977_03  The limits to computation: the reader's puzzles")
    edges = TSP_RED + TSP_ORANGE
    cities = sorted({c for e in edges for c in e[:2]})
    idx = {c: i for i, c in enumerate(cities)}; n = len(cities)
    adj = [[] for _ in range(n)]
    for a, b, w in edges:
        adj[idx[a]].append((w, idx[b])); adj[idx[b]].append((w, idx[a]))
    for l in adj: l.sort()
    report("22 capitals, 22 red + 32 other labelled roads; the red tour is 8,119 miles",
           n == 22 and len(TSP_RED) == 22 and len(TSP_ORANGE) == 32 and sum(w for _, _, w in TSP_RED) == 8119)
    # all Hamiltonian cycles of length <= 8119 on the drawn roads, by depth-first search with a degree bound
    minout = [l[0][0] for l in adj]
    start = idx["Baton Rouge"]
    found = []
    visited = [False] * n; visited[start] = True; path = [start]
    lb_rest = sum(minout) - minout[start]
    def dfs(v, cost, lb):
        if len(path) == n:
            for w, u in adj[v]:
                if u == start and cost + w <= 8119: found.append((cost + w, list(path)))
            return
        if cost + lb + minout[v] > 8119: return          # every vertex still to be left costs at least its cheapest road
        for w, u in adj[v]:
            if not visited[u]:
                visited[u] = True; path.append(u)
                dfs(u, cost + w, lb - minout[u])
                path.pop(); visited[u] = False
    dfs(start, 0, lb_rest)
    tours = {}
    for c, p in found:
        key = min(tuple(p), tuple([p[0]] + p[:0:-1]))
        tours[key] = c
    lens = sorted(tours.values())
    report("shortest tour on the drawn roads = 8,117 (unique); the red tour (8,119) is the second shortest",
           lens[:2] == [8117, 8119] and lens.count(8117) == 1, "tours of length <= 8119: %s" % lens)
    best = [k for k, c in tours.items() if c == 8117][0]
    print("   8,117:", " - ".join(cities[i] for i in best))
    # bin packing puzzles
    first = [4500, 4250, 3500, 2500, 2250, 2000]
    def fits(items, cap, k):
        items = sorted(items, reverse=True); bins = [0] * k
        def rec(i):
            if i == len(items): return True
            seen = set()
            for b in range(k):
                if bins[b] + items[i] <= cap and bins[b] not in seen:
                    seen.add(bins[b]); bins[b] += items[i]
                    if rec(i + 1): return True
                    bins[b] -= items[i]
            return False
        ok = rec(0)
        return ok
    report("six loads: 2 trucks of 10,000 suffice; with 9,500 three are needed", fits(first, 10000, 2) and not fits(first, 9500, 2) and fits(first, 9500, 3))
    loads = [5400, 3600, 1000, 2990, 3120, 3820, 2710, 2690, 3590, 4210, 4680]
    def packing(items, cap, k):
        items = sorted(items, reverse=True); bins = [[] for _ in range(k)]
        def rec(i):
            if i == len(items): return True
            seen = set()
            for b in bins:
                sb = sum(b)
                if sb + items[i] <= cap and sb not in seen:
                    seen.add(sb); b.append(items[i])
                    if rec(i + 1): return True
                    b.pop()
            return False
        return [list(b) for b in bins] if rec(0) else None
    p = packing(loads + [1800], 10000, 4)
    report("eleven loads plus the extra 1,800 lb (total %d) still fit four 10,000-lb trucks" % sum(loads + [1800]), p is not None, p)
    # the running-time table: 3^n steps at one microsecond each
    us = lambda n: 3 ** n / 1e6
    yr = 365.25 * 86400
    vals = (us(10), us(20) / 60, us(30) / yr, us(40) / yr / 100, us(50) / yr / 100, us(60) / yr / 100)
    report("3^n microseconds: .059 s, 58 min, 6.5 years, 3,855 centuries, 2x10^8 centuries, 1.3x10^13 centuries",
           abs(vals[0] - .059) < 1e-3 and round(vals[1]) == 58 and abs(vals[2] - 6.5) < .05 and abs(vals[3] - 3855) < 5
           and 2.2e8 < vals[4] < 2.3e8 and 1.3e13 < vals[5] < 1.4e13, ["%.4g" % v for v in vals])

# ---------------------------------------------------------------------------
# 1977_04  Diaconis & Graham, Spearman's footrule as a measure of disarray
# ---------------------------------------------------------------------------
def perm_stats(p):
    """p is a tuple, a permutation of 1..n.  Returns (T, I, D, S)."""
    n = len(p)
    D = S = 0
    for i, v in enumerate(p):
        d = v - i - 1; D += abs(d); S += d * d
    I = 0
    for i in range(n):
        pi = p[i]
        for j in range(i + 1, n):
            if p[j] < pi: I += 1
    seen = [False] * n; cyc = 0
    for i in range(n):
        if not seen[i]:
            cyc += 1; j = i
            while not seen[j]:
                seen[j] = True; j = p[j] - 1
    return n - cyc, I, D, S

def check_77_04():
    section("1977_04  Spearman's footrule D, and S, T, I on S_n")
    table2 = """1234 0 0 0 0; 1243 1 1 2 2; 1324 1 1 2 2; 1342 2 2 4 6; 1423 2 2 4 6; 1432 1 3 4 8; 2134 1 1 2 2; 2143 2 2 4 4;
    2314 2 2 4 6; 2341 3 3 6 12; 2413 3 3 6 10; 2431 2 4 6 14; 3124 2 2 4 6; 3142 3 3 6 10; 3214 1 3 4 8; 3241 2 4 6 14;
    3412 2 4 8 16; 3421 3 5 8 18; 4123 3 3 6 12; 4132 2 4 6 14; 4213 2 4 6 14; 4231 1 5 6 18; 4312 3 5 8 18; 4321 2 6 8 20"""
    bad = []
    for row in table2.replace("\n", " ").split(";"):
        w = row.split(); p = tuple(int(c) for c in w[0])
        if perm_stats(p) != tuple(int(x) for x in w[1:]): bad.append((w, perm_stats(p)))
    report("Table 2 (n=4): all 24 rows", not bad, bad)
    fib = [0, 1]
    while len(fib) < 40: fib.append(fib[-1] + fib[-2])
    top = 10 if HEAVY else 9
    shallow = []
    for n in range(1, top + 1):
        cnt = dict(thm2=True, d2i=0, low=0, it=0, ds=0, maxd=0, ref=True, ds_ineq=True, ti=True, rl=True, rl2=True)
        sD = sD2 = 0; maxD = n * n // 2
        for p in permutations(range(1, n + 1)):
            T, I, D, S = perm_stats(p)
            sD += D; sD2 += D * D
            if not (I + T <= D <= 2 * I): cnt['thm2'] = False
            if D == 2 * I: cnt['d2i'] += 1
            if D == I + T: cnt['low'] += 1
            if I == T: cnt['it'] += 1
            if D == S: cnt['ds'] += 1
            if D == maxD: cnt['maxd'] += 1
            if n > 1 and not (S <= (n - 1) * D and D <= S and D * D <= n * S): cnt['ref'] = False
            if 3 * n * S < 4 * I * (n + I): cnt['ds_ineq'] = False
            if T > I: cnt['ti'] = False
            # B = number of right-to-left maxima
            B = 0; m = 0
            for v in reversed(p):
                if v > m: m = v; B += 1
            if 2 * B > I + T + 2 * n: cnt['rl'] = False
        mean = Fr(sD, factorial(n)); var = Fr(sD2, factorial(n)) - mean * mean
        okmom = mean == Fr(n * n - 1, 3) and (n == 1 or var == Fr((n + 1) * (2 * n * n + 7), 45))
        cat = comb(2 * n, n) // (n + 1)
        okmax = cnt['maxd'] == (factorial(n // 2) ** 2 if n % 2 == 0 else n * factorial(n // 2) ** 2)
        shallow.append(cnt['low'])
        report("n=%d: I+T<=D<=2I; #(D=2I)=Catalan=%d; #(I=T)=F_(2n-1)=%d; #(D=S)=F_(n+1)=%d; E D=(n^2-1)/3, var D=(n+1)(2n^2+7)/45; "
               "#(D=max)=%d; S/(n-1)<=D<=min(S,sqrt(nS)); S>=(4/3)I(1+I/n); T<=I"
               % (n, cat, fib[2 * n - 1], fib[n + 1], cnt['maxd']),
               cnt['thm2'] and cnt['d2i'] == cat and cnt['it'] == fib[2 * n - 1] and cnt['ds'] == fib[n + 1] and okmom and okmax
               and cnt['ref'] and cnt['ds_ineq'] and cnt['ti'])
    print("   number of permutations with D = I + T (open problem 3), n=1..%d: %s" % (top, shallow))
    report("n=4: equality in the lower bound for 23 of 24 (all but 3412)", shallow[3] == 23 and perm_stats((3, 4, 1, 2))[:3] == (2, 4, 8))
    # leading terms of Theorem 1
    for n in (10, 100, 1000):
        print("   n=%d: E D/(n^2/3) = %.4f, var D/(2n^3/45) = %.4f" % (n, (n * n - 1) / 3 / (n * n / 3), (n + 1) * (2 * n * n + 7) / 45 / (2 * n ** 3 / 45)), end=";")
    print()
    # Knuth's B: the paper says "the number of right to left maxima"; the identity has one such maximum and I+T=0,
    # so 2B <= I+T fails literally.  With B = the number of times the running maximum changes in straight
    # selection sort (Knuth's Algorithm 5.2.3S, scanning right to left) the inequalities hold.
    def selB(p):
        a = list(p); n = len(a); B = 0
        for j in range(n - 1, 0, -1):
            m = j
            for i in range(j - 1, -1, -1):
                if a[i] > a[m]: m = i; B += 1
            a[m], a[j] = a[j], a[m]
        return B
    okB = True; maxB = []
    for n in range(1, 9):
        mx = 0
        for p in permutations(range(1, n + 1)):
            T, I, D, S = perm_stats(p); B = selB(p)
            if B > mx: mx = B
            if 2 * B > I + T: okB = False
        maxB.append(mx)
    report("selection-sort B: 2B <= I+T (hence 2B <= D) on S_n, n<=8; max B = [n^2/4]", okB and maxB == [n * n // 4 for n in range(1, 9)], maxB)
    rl = sum(1 for i, v in enumerate((1, 2, 3, 4)) if all(v > w for w in (1, 2, 3, 4)[i + 1:]))
    report("literal reading (B = number of right-to-left maxima) fails at the identity: B=1, I+T=0", rl == 1)
    # the example of Section 4
    maths = (7, 4, 3, 10, 6, 2, 9, 8, 1, 5); music = (5, 7, 3, 10, 1, 9, 6, 2, 8, 4)
    n = 10
    D = sum(abs(a - b) for a, b in zip(maths, music)); S = sum((a - b) ** 2 for a, b in zip(maths, music))
    inv = [0] * n
    for i, v in enumerate(maths): inv[v - 1] = i
    rel = tuple(music[inv[k]] for k in range(n))           # music ranks listed in the order of the maths ranks
    T, I, _, _ = perm_stats(rel)
    print("   maths/music example (n=10): D = %d, S = %d, I = %d, T = %d;  1-2D/[n^2/2] = %.3f, rho = 1-6S/(n^3-n) = %.3f, tau = 1-4I/(n^2-n) = %.3f"
          % (D, S, I, T, 1 - 2 * D / (n * n // 2), 1 - 6 * S / (n ** 3 - n), 1 - 4 * I / (n * n - n)))
    report("the example satisfies I+T <= D <= 2I", I + T <= D <= 2 * I)

# ---------------------------------------------------------------------------
# 1977_05  Graham, Spencer & Witsenhausen, extremal density theorems for linear forms
# ---------------------------------------------------------------------------
def max_free(elems, edges):
    """largest subset of elems (list) containing no edge (edges: list of tuples of indices) -- branch on a violated edge"""
    n = len(elems)
    best = [0]
    edge_masks = [sum(1 << i for i in e) for e in edges]
    def rec(mask, size):
        if size <= best[0]: return
        for em in edge_masks:
            if mask & em == em:
                # remove one element of this edge
                m = em
                while m:
                    b = m & -m; m ^= b
                    rec(mask & ~b, size - 1)
                return
        best[0] = size
    rec((1 << n) - 1, n)
    return best[0]

def smooth_numbers(primes, count):
    out = [1]; cand = set()
    while len(out) < count:
        for p in primes: cand.add(out[-1] * p)
        m = min(cand); cand.discard(m); out.append(m)
    return out

def f_23(k, d):
    """largest subset of {d_1..d_k} (3-smooth) with no {x,2x,3x}: transfer over the exponent a of 2, state = set of exponents b of 3"""
    top = d[k - 1]
    rows = []                                   # rows[a] = number of b with 2^a 3^b <= top
    a = 0
    while 2 ** a <= top:
        b = 0
        while 2 ** a * 3 ** (b + 1) <= top: b += 1
        rows.append(b + 1); a += 1
    nxt = None                                  # nxt[m] = best value of rows a+1.. given that row a+1 must avoid ... (subset-max table)
    for a in range(len(rows) - 1, -1, -1):
        L = rows[a]; size = 1 << L
        cur = [0] * size
        if nxt is None:
            for m in range(size): cur[m] = m.bit_count()
        else:
            L2 = len(nxt).bit_length() - 1; full2 = (1 << L2) - 1
            for m in range(size):
                forb = m & (m >> 1)             # b with (a,b),(a,b+1) both chosen -> (a+1,b) forbidden
                cur[m] = m.bit_count() + nxt[full2 & ~forb]
        # subset-max transform: g[mask] = max over m subset of mask
        g = cur
        for bit in range(L):
            bb = 1 << bit
            for m in range(size):
                if m & bb and g[m ^ bb] > g[m]: g[m] = g[m ^ bb]
        nxt = g
    return nxt[-1]

def check_77_05():
    section("1977_05  extremal densities for systems of linear forms")
    # Theorem 1: largest R in [1,N] without {a, a+d, ..., a+(n-1)d, d}
    ok = True
    for n in (2, 3, 4):
        for N in range(1, 19 if n == 2 else 17):
            edges = set()
            for dd in range(1, N + 1):
                for a in range(1, N + 1):
                    if a + (n - 1) * dd <= N:
                        edges.add(tuple(sorted({a + i * dd - 1 for i in range(n)} | {dd - 1})))
            if max_free(list(range(1, N + 1)), sorted(edges)) != N - N // n: ok = False
    report("Theorem 1: max |R| without an n-term AP together with its difference = N - [N/n]  (n=2,3,4, N<=16)", ok)
    # Section 4: {x,2x,3x} on the 3-smooth numbers
    K = 220 if HEAVY else 160
    d = smooth_numbers((2, 3), K + 1)
    table = [1, 2, 2, 3, 4, 5, 5, 6, 7, 7, 8, 8, 9, 10, 11, 11, 12, 13, 13, 14, 14, 15, 16, 17, 17, 18, 18, 19, 20, 20, 21, 22, 22, 23, 24, 25]
    f = [0] + [f_23(k, d) for k in range(1, K + 1)]
    okb = True                                   # cross-check the transfer computation by brute force
    for k in list(range(1, 27)) + [30, 31]:
        el = d[:k]; pos = {v: i for i, v in enumerate(el)}
        edges = [(pos[x], pos[2 * x], pos[3 * x]) for x in el if 2 * x in pos and 3 * x in pos]
        if max_free(el, edges) != f[k]: okb = False
    diff = [k for k in range(1, 37) if f[k] != table[k - 1]]
    W30 = [1, 2, 6, 8, 9, 12, 16, 27, 36, 48, 54, 64, 72, 96, 128, 162, 216, 243, 256, 288, 324]
    okW = len(W30) == 21 and set(W30) <= set(d[:30]) and not any(2 * x in W30 and 3 * x in W30 for x in W30)
    report("Table 1: f(k), k=1..36, agrees with the print except f(30) = 21 (printed 20); a 21-element free subset of {d_1..d_30} exhibited",
           diff == [30] and f[30] == 21 and okb and okW, f[1:37])
    Kset = [k for k in range(1, K + 1) if f[k] > f[k - 1]]
    printedK = [1, 2, 4, 5, 6, 8, 9, 11, 13, 14, 15, 17, 18, 20, 22, 23, 24, 26, 28, 29, 31, 32, 34, 35, 36]
    report("(13): K as printed except that 30 belongs to K and 31 does not",
           sorted(set(printedK) ^ set(k for k in Kset if k <= 36)) == [30, 31] and 30 in Kset)
    viol = [k for k in range(1, K + 1) if k % 3 and f[k] != 1 + 2 * k // 3]
    report("'f(k) = 1+[2k/3] for k not divisible by 3' holds for k<=41 and fails first at k=43 (f(43)=30)", viol[0] == 43 and f[43] == 30,
           "failures up to %d: %s" % (K, viol))
    # residue classes of a-b mod 3: every triple {x,2x,3x} meets each class once, so deleting the members of one
    # class that lie in some triple leaves a free set
    def cls(v):
        a = b = 0
        while v % 2 == 0: v //= 2; a += 1
        while v % 3 == 0: v //= 3; b += 1
        return (a - b) % 3
    viol2 = []
    for k in range(1, K + 1):
        S = set(d[:k]); inT = set()
        for x in d[:k]:
            if 2 * x in S and 3 * x in S: inT |= {x, 2 * x, 3 * x}
        c = [0, 0, 0]
        for x in inT: c[cls(x)] += 1
        if k - min(c) != f[k]: viol2.append((k, f[k], k - min(c)))
    report("'a maximum free set whose omitted elements lie in one class of a-b mod 3' holds for k<=44, fails first at k=45",
           viol2[0][0] == 45, "failures (k, f(k), best one-class set) up to %d: %s" % (K, viol2))
    print("   f(k) - 2k/3 for k = %d..%d: %s" % (K - 8, K, [str(f[k] - Fr(2 * k, 3)) for k in range(K - 8, K + 1)]))
    exc = [f[k] - Fr(2 * k, 3) for k in range(1, K + 1)]
    report("0 <= f(k) - 2k/3 <= 5/3 for all k <= %d" % K, min(exc) >= 0 and max(exc) <= Fr(5, 3),
           "values taken: %s; largest first reached at k = %d" % (sorted(set(str(e) for e in exc), key=lambda t: Fr(t)), 1 + exc.index(max(exc))))
    # delta = (1/3) sum_{k in K} 1/d_k
    part = sum(Fr(1, d[k - 1]) for k in Kset) / 3
    tail = (3 - sum(Fr(1, d[k - 1]) for k in range(1, K + 1))) / 3
    print("   delta({x,2x,3x}) in [%.6f, %.6f]  (K up to %d; tail of the 3-smooth reciprocals %.2e)" % (float(part), float(part + tail), K, float(tail)))
    # Section 6 closed forms through Theorem 2
    def delta_one_var(coeffs, primes, count):
        dd = smooth_numbers(primes, count)
        pos = {v: i for i, v in enumerate(dd)}
        fprev = 0; tot = Fr(0)
        for r in range(1, count + 1):
            el = dd[:r]
            edges = [tuple(pos[c * x] for c in coeffs) for x in el if all(c * x in pos and pos[c * x] < r for c in coeffs)]
            fr = max_free(el, edges)
            if fr > fprev: tot += Fr(1, dd[r - 1])
            fprev = fr
        pre = Fr(1)
        for q in primes: pre *= 1 - Fr(1, q)
        tailsum = Fr(1)
        for q in primes: tailsum *= Fr(q, q - 1)
        tailsum -= sum(Fr(1, v) for v in dd[:count])
        return pre * tot, pre * tailsum
    cases = [((1, 2), (2,), 30, Fr(2, 3)), ((1, 3), (3,), 20, Fr(3, 4)), ((1, 4), (2,), 30, Fr(4, 5)), ((1, 6), (2, 3), 34, Fr(6, 7)),
             ((2, 3), (2, 3), 34, Fr(3, 4)), ((1, 2, 4), (2,), 30, Fr(6, 7)), ((1, 3, 9), (3,), 20, Fr(24, 26)), ((1, 2, 8), (2,), 30, Fr(57, 62))]
    ok = True; out = []
    for coeffs, primes, count, want in cases:
        lo, tl = delta_one_var(coeffs, primes, count)
        out.append("%s: [%.6f, %.6f] vs %s = %.6f" % (coeffs, float(lo), float(lo + tl), want, float(want)))
        if not (lo <= want <= lo + tl): ok = False
    report("Section 6 values via Theorem 2: 2/3, n/(n+1), 3/4, (p^m-p)/(p^m-1), 57/62", ok)
    for o in out: print("     ", o)

# ---------------------------------------------------------------------------
# 1977_06  Davis, Entringer, Graham & Simmons, permutations with no long monotone APs
# ---------------------------------------------------------------------------
def count_M(nmax):
    """M(n) for n <= nmax by inserting n+1 into the 3-AP-free permutations of [1,n]"""
    M = [0, 1] + [0] * (nmax - 1)
    def slots(seq, m):
        """allowed insertion slots [lo, hi] for m+1 in seq (a permutation of 1..m without monotone 3-APs)"""
        pos = [0] * (m + 1)
        for i, v in enumerate(seq): pos[v] = i
        lo, hi = 0, m
        for a in range((m + 3) // 2, m + 1):
            y = 2 * a - m - 1
            if pos[y] < pos[a]:
                if pos[a] < hi: hi = pos[a]             # must go to the left of a
            else:
                if pos[a] + 1 > lo: lo = pos[a] + 1     # must go to the right of a
        return lo, hi
    def rec(seq, m):
        lo, hi = slots(seq, m)
        if hi < lo: return
        M[m + 1] += hi - lo + 1
        if m + 1 < nmax:
            for s in range(lo, hi + 1):
                seq.insert(s, m + 1); rec(seq, m + 1); del seq[s]
    rec([1], 1)
    return M

def has_monotone_ap(seq, k, limit=None):
    """does the sequence contain a monotone k-term AP as a subsequence?  returns one or None"""
    pos = {v: i for i, v in enumerate(seq)}
    vals = sorted(pos)
    vs = set(vals); top = vals[-1]
    for a in vals:
        dmax = (top - a) // (k - 1)
        for dd in range(1, dmax + 1):
            ok = True; inc = None; prev = pos[a]
            for j in range(1, k):
                v = a + j * dd
                if v not in vs: ok = False; break
                q = pos[v]
                if inc is None: inc = q > prev
                elif (q > prev) != inc: ok = False; break
                prev = q
            if ok: return [a + j * dd for j in range(k)]
    return None

def check_77_06():
    section("1977_06  permutations containing no long monotone arithmetic progressions")
    printed = [1, 2, 4, 10, 20, 48, 104, 282, 496, 1066, 2460, 6128, 12840, 29380, 74904, 212728, 368016, 659296, 1371056, 2937136]
    top = 20 if HEAVY else 16
    M = count_M(top)
    report("Table 1: M(n) for n<=%d" % top, M[1:top + 1] == printed[:top], M[1:top + 1])
    P = [0] + printed
    report("M(2n) >= 2M(n)^2, M(2n+1) >= 2M(n)M(n+1), M(n) >= 2^(n-1), M(n+1) <= [(n+3)/2] M(n) on the printed table",
           all(P[2 * n] >= 2 * P[n] ** 2 for n in range(1, 11)) and all(P[2 * n + 1] >= 2 * P[n] * P[n + 1] for n in range(1, 10))
           and all(P[n] >= 2 ** (n - 1) for n in range(1, 21)) and all(P[n + 1] <= ((n + 3) // 2) * P[n] for n in range(1, 20)))
    print("   (2 M(16))^(1/16) = %.4f (printed 2.248);  ratios M(n+1)/M(n), n=10..19: %s"
          % ((2 * P[16]) ** (1 / 16), ["%.2f" % (P[n + 1] / P[n]) for n in range(10, 20)]))
    # 3-AP-free arrangement of an interval by the doubling construction
    def free_perm(lo, hi):
        """arrangement of lo..hi with no monotone 3-term AP"""
        def base(n):
            A = [1]
            while len(A) < n: A = [2 * x for x in A] + [2 * x - 1 for x in A]
            return [x for x in A if x <= n]
        return [x + lo - 1 for x in base(hi - lo + 1)]
    report("doubling construction A -> (2A)(2A-1): no monotone 3-term AP for n = 1..200",
           all(has_monotone_ap(free_perm(1, n), 3) is None for n in range(1, 201)))
    # Fact 4: P = B0* A0* B1* A1* ... has no monotone 5-term AP
    blocks = []; a = 0
    for k in range(4 if HEAVY else 3):
        A = (a + 1, a + 10 ** k); B = (a + 10 ** k + 1, a + 2 * 10 ** k)
        blocks.append((B, A)); a += 2 * 10 ** k
    seq = []
    for B, A in blocks: seq += free_perm(*B) + free_perm(*A)
    report("Fact 4: the prefix of P through the blocks of size 10^%d (%d terms) has no monotone 5-term AP; it has 4-term ones, e.g. %s"
           % (len(blocks) - 1, len(seq), has_monotone_ap(seq, 4)), sorted(seq) == list(range(1, len(seq) + 1)) and has_monotone_ap(seq, 5) is None
           and has_monotone_ap(seq, 4) is not None)
    # Fact 6: ... B4 B2 B0 B1 B3 ... has no monotone 4-term AP
    Bs = [[1]]
    m = 11 if HEAVY else 10
    for i in range(1, m + 1):
        prev = Bs[-1]
        if i % 2: Bs.append([2 * x for x in prev][::-1] + [2 * x + 1 for x in prev][::-1])
        else: Bs.append([2 * x + 1 for x in prev][::-1] + [2 * x for x in prev][::-1])
    seq = []
    for i in range(m if m % 2 == 0 else m - 1, -1, -2): seq += Bs[i]
    for i in range(1, m + 1, 2): seq += Bs[i]
    i0 = seq.index(1)
    shown = seq[i0 - 8:i0 + 15]
    report("Fact 6: blocks B_0..B_3 as printed, except that the last printed term '5' is 15",
           shown == [28, 20, 24, 16, 7, 5, 6, 4, 1, 2, 3, 8, 12, 10, 14, 9, 13, 11, 15, 31, 23, 27, 19][:len(shown)] or
           shown[:19] == [28, 20, 24, 16, 7, 5, 6, 4, 1, 2, 3, 8, 12, 10, 14, 9, 13, 11, 15], shown[:19])
    report("Fact 6: ... B_4 B_2 B_0 B_1 B_3 ... through B_%d (%d terms) has no monotone 4-term AP (and each B_i none of 3 terms)"
           % (m, len(seq)), sorted(seq) == list(range(1, 2 ** (m + 1))) and has_monotone_ap(seq, 4) is None
           and all(has_monotone_ap(B, 3) is None for B in Bs[:9]))
    # Fact 3 on finite prefixes: a_1, the first later term a_i > a_1, and 2a_i - a_1
    # Proof 2 of Fact 5: the tree T
    def is_special(seq):
        idx = sorted(seq.index(v) for v in (1, 2, 3))
        blk = seq[idx[0]:idx[2] + 1]
        s = set(blk)
        for x in blk:
            for y in blk:
                if y > x and 2 * y - x in s and (x, y) != (1, 2): return True
        return False
    def children(seq):
        m = len(seq); pos = [0] * (m + 1)
        for i, v in enumerate(seq): pos[v] = i
        lo, hi = 0, m
        for a in range((m + 3) // 2, m + 1):
            y = 2 * a - m - 1
            if pos[y] < pos[a]: hi = min(hi, pos[a])
            else: lo = max(lo, pos[a] + 1)
        return [seq[:s] + [m + 1] + seq[s:] for s in range(lo, hi + 1)]
    level = [[1, 3, 2], [2, 1, 3], [2, 3, 1], [3, 1, 2]]
    stats = []; n = 3
    while level:
        sp = [v for v in level if is_special(v)]
        non = [v for v in level if not is_special(v)]
        nxt = []; term = 0
        for v in non:
            ch = children(v)
            if not ch: term += 1
            nxt += ch
        stats.append((n, len(level), len(sp), term))
        level = nxt; n += 1
        if n > 40: break
    print("   tree T of Proof 2: (n, vertices, special, terminal) per level:", stats)
    report("Proof 2 of Fact 5: T is finite; its deepest vertices are in M(20), i.e. 17 insertions below the roots (the paper: 'no vertices with n > 17')",
           stats[-1][0] == 20 and stats[-1][1] == stats[-1][2] + stats[-1][3], "total %d vertices" % sum(x[1] for x in stats))
    # independent check of the first levels with brute-force tests
    def brute_children(seq):
        m = len(seq)
        return [seq[:s_] + [m + 1] + seq[s_:] for s_ in range(m + 1) if has_monotone_ap(seq[:s_] + [m + 1] + seq[s_:], 3) is None]
    def brute_special(seq):
        i = sorted(seq.index(v) for v in (1, 2, 3)); blk = sorted(seq[i[0]:i[2] + 1])
        return any(b_ - a_ == c_ - b_ for a_, b_, c_ in combinations(blk, 3) if (a_, b_, c_) != (1, 2, 3))
    lev = [[1, 3, 2], [2, 1, 3], [2, 3, 1], [3, 1, 2]]; st2 = []
    for n_ in range(3, 12):
        sp = sum(1 for v in lev if brute_special(v)); nx = []; term = 0
        for v in lev:
            if not brute_special(v):
                ch = brute_children(v); term += not ch; nx += ch
        st2.append((n_, len(lev), sp, term)); lev = nx
    report("levels n=3..11 of T recomputed with brute-force tests", st2 == stats[:9])
    fig = {(1, 3, 4, 2): True, (1, 3, 2, 4): False, (4, 2, 1, 3): False, (2, 4, 1, 3): True, (2, 1, 4, 3): True, (4, 2, 3, 1): False,
           (2, 4, 3, 1): True, (3, 4, 1, 2): True, (3, 1, 4, 2): True, (3, 1, 2, 4): False}
    report("Fig. 1: the level n=4 and its special vertices", all(is_special(list(k)) == v for k, v in fig.items()) and stats[1][1] == 10 and stats[1][2] == 6)

def check_77_06_remarks():
    section("1977_06  concluding remarks: modular progressions, partitions into orderable sets, folding Fact 6")
    def base(n):
        A = [1]
        while len(A) < n: A = [2 * x for x in A] + [2 * x - 1 for x in A]
        return [x for x in A if x <= n]
    def free_perm(lo, hi): return [x + lo - 1 for x in base(hi - lo + 1)]
    # (a) remark 2: a monotone 5-term AP modulo n always contains a genuine 3-term AP in the same order
    ok = True
    for n in range(5, 61):
        for d in range(1, n):
            if any((k * d) % n == 0 for k in range(1, 5)): continue
            for a in range(1, n + 1):
                t = [((a + k * d - 1) % n) + 1 for k in range(5)]
                if not any(t[j] - t[i] == t[k] - t[j] for i in range(5) for j in range(i + 1, 5) for k in range(j + 1, 5)):
                    ok = False
    report("remark 2: any 5 terms a, a+d, ..., a+4d (mod n), reduced to [1,n], contain three terms in order forming a genuine AP  (n <= 60)", ok)
    bad4 = None
    for n in range(4, 30):
        for d in range(1, n):
            if any((k * d) % n == 0 for k in range(1, 4)): continue
            for a in range(1, n + 1):
                t = [((a + k * d - 1) % n) + 1 for k in range(4)]
                if not any(t[j] - t[i] == t[k] - t[j] for i in range(4) for j in range(i + 1, 4) for k in range(j + 1, 4)):
                    if bad4 is None: bad4 = (n, t)
    report("... but 4 terms need not (which is why the 4-term case is 'unclear'), e.g. n, terms = %s" % (bad4,), bad4 is not None)
    # (b) permutations of Z_n with no monotone t-term AP modulo n: exhaustive search
    def count_mod(n, t, cap=None):
        """number of arrangements of Z_n (first element fixed = 0, by translation) with no monotone t-term AP mod n"""
        ds = [d for d in range(1, n) if all((k * d) % n for k in range(1, t))]
        pos = [-1] * n; cnt = 0
        def rec(depth):
            nonlocal cnt
            if depth == n:
                cnt += 1; return
            for v in range(n):
                if pos[v] >= 0: continue
                good = True
                for d in ds:
                    q = depth; okd = True
                    for k in range(1, t):
                        p = pos[(v - k * d) % n]
                        if p < 0 or p > q: okd = False; break
                        q = p
                    if okd: good = False; break
                if good:
                    pos[v] = depth; rec(depth + 1); pos[v] = -1
                    if cap and cnt >= cap: return
        pos[0] = 0; rec(1)
        return cnt
    c3 = {n: count_mod(n, 3) for n in range(3, 13)}
    report("Nathanson (as quoted): a permutation of [1,n] with no monotone 3-term AP mod n exists iff n is a power of 2  (n = 3..12)",
           all((c3[n] > 0) == (n & (n - 1) == 0) for n in c3), c3)
    top4 = 12 if HEAVY else 11
    c4 = {n: count_mod(n, 4) for n in range(4, top4 + 1)}
    known4 = {4: 4, 5: 8, 6: 78, 7: 66, 8: 540, 9: 6378, 10: 6744, 11: 5550, 12: 1070316}
    report("monotone 4-term APs mod n are avoidable for every n = 4..%d (number of arrangements of Z_n with first term 0 and none)" % top4,
           all(c4[n] > 0 and c4[n] == known4[n] for n in c4), c4)
    # (c) remark 3: three classes of intervals, |A_{k+1}| = [3|A_k|/2]
    nb = 9 if HEAVY else 6
    sizes = [100]
    while len(sizes) < 40: sizes.append(3 * sizes[-1] // 2)
    starts = [1]
    for s in sizes: starts.append(starts[-1] + s)
    cls = [[], [], []]
    for k in range(nb): cls[k % 3] += free_perm(starts[k], starts[k + 1] - 1)
    report("remark 3: the three classes A1*A4*A7*.., A2*A5*.., A3*A6*.. (first %d intervals) contain no monotone 3-term AP" % nb,
           all(has_monotone_ap(c, 3) is None for c in cls))
    # densities of one class: just after one of its blocks and just before the next
    k = 36; num = sum(sizes[i] for i in range(0, k + 1, 3)); tot_after = starts[k + 1] - 1; tot_before = starts[k + 3] - 1
    report("remark 4 from this construction: a class has upper density 9/19 and lower density 4/19",
           abs(num / tot_after - 9 / 19) < 1e-4 and abs(num / tot_before - 4 / 19) < 1e-4, "%.5f, %.5f" % (num / tot_after, num / tot_before))
    # geometric interval constructions with ratio r and 3 classes need sqrt2 <= r <= golden ratio; with 2 classes they are impossible:
    L = 50
    two = []
    for k in range(0, 6, 2): two += free_perm(k * L + 1, (k + 1) * L)
    report("two classes of consecutive intervals: equal lengths are forced, and then L, 3L, 5L is an increasing AP with one term per block (L=50)",
           has_monotone_ap(two, 3) is not None, has_monotone_ap(two, 3))
    # (d) folding the two-sided permutation of Fact 6 into B0 B1 B2 B3 ... gives monotone 4-term APs
    Bs = [[1]]
    for i in range(1, 9):
        prev = Bs[-1]
        if i % 2: Bs.append([2 * x for x in prev][::-1] + [2 * x + 1 for x in prev][::-1])
        else: Bs.append([2 * x + 1 for x in prev][::-1] + [2 * x for x in prev][::-1])
    seq = [x for B in Bs for x in B]
    ap = has_monotone_ap(seq, 4)
    report("Fact 6 folded to one side, B0 B1 B2 ...: contains a monotone 4-term AP, e.g. %s" % ap, ap is not None)

if __name__ == "__main__":
    check_76_09()
    check_76_10()
    check_76_11()
    check_76_12()
    check_77_01()
    check_77_02()
    check_77_03()
    check_77_04()
    check_77_05()
    check_77_06()
    check_77_06_remarks()
    print("\n=== done in %.1fs; %s" % (time.time() - T0, "all checks passed" if not FAILS else "FAILED: %s" % FAILS))
    sys.exit(1 if FAILS else 0)
