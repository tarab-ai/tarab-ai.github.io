#!/usr/bin/env python3
"""Batch 39 reader computations (papers 2018_01 .. 2018_07). Plain python3, no dependencies.

    python3 batch-39-checks.py          # about 20 s
    python3 batch-39-checks.py --slow   # adds: minimal lcm N=68 for k=4 dice (~35 s), the exhaustive
                                        # n=17 / n=18 search for 2-resilient permutations (~80 s),
                                        # and the Kronecker range up to 10^7 (~6 s)
"""
import sys, math, itertools, cmath
from fractions import Fraction as F
from math import gcd
from collections import Counter
from decimal import Decimal, getcontext

SLOW = "--slow" in sys.argv


def sgn(x):
    return (x > 0) - (x < 0)


# ---------------------------------------------------------------- dice helpers (2018_01, 2018_05)
def conv(p, q):
    r = {}
    for a, x in p.items():
        for b, y in q.items():
            r[a + b] = r.get(a + b, 0) + x * y
    return r


def neg(p):
    return {-k: v for k, v in p.items()}


def tilt(p):  # Pr(X>0) - Pr(X<0)
    return sum(v for k, v in p.items() if k > 0) - sum(v for k, v in p.items() if k < 0)


def mom(p, k):
    return sum(v * x ** k for x, v in p.items())


def check_18_01_and_18_05_moser_dice():
    A = {2: F(1, 3), 6: F(1, 3), 7: F(1, 3)}
    B = {1: F(1, 3), 5: F(1, 3), 9: F(1, 3)}
    C = {3: F(1, 3), 4: F(1, 3), 8: F(1, 3)}
    U, V, W = conv(A, neg(B)), conv(B, neg(C)), conv(C, neg(A))
    assert U == V  # 2018_05 p.25: U(z)=A(z)B(1/z)=B(z)C(1/z)=V(z)
    res = {}
    Un, Wn = dict(U), dict(W)
    for n in range(1, 41):
        if n > 1:
            Un, Wn = conv(Un, U), conv(Wn, W)
        res[n] = (sgn(tilt(Un)), sgn(tilt(Wn)))
    # 2018_01 Figure 1: n=1,4 cyclic A>B>C>A ; n=2,5,8 reversed cycle ; n=3,6,7,9,... limit
    assert res[1] == res[4] == (1, 1) and res[2] == res[5] == res[8] == (-1, -1)
    assert all(res[n] == (1, -1) for n in [3, 6, 7] + list(range(9, 41)))
    # 2018_05 says "n0 = 8"; its own table has U: n0=9, W: n0=5.  n=8 is a reversed cycle -> n0 = 9.
    n0U = 1 + max(n for n in res if res[n][0] != 1)
    n0W = 1 + max(n for n in res if res[n][1] != -1)
    assert (n0U, n0W) == (9, 5)
    # L values: span 1, shift 0 -> L = -nu3/3.  U=A-B has the SMALL positive L, W=C-A the large negative one;
    # 2018_05 p.26 and its table attach them the other way round.
    LU = -float(mom(U, 3)) / 3 / float(mom(U, 2)) ** 1.5
    LW = -float(mom(W, 3)) / 3 / float(mom(W, 2)) ** 1.5
    assert abs(LU - 0.033310) < 1e-5 and abs(LW + 0.140283) < 1e-5
    print("[18_01/18_05] Moser dice: Figure 1 of 2018_01 correct; limit tournament from n=9 (not 8);"
          " L(A-B)=+0.03331, L(C-A)=-0.14028 (labels U/W swapped in 2018_05)")


def check_18_05_examples():
    X = {-3: F(1, 2), 1: F(1, 4), 5: F(1, 4)}
    cur = {0: F(1)}
    T = {}
    for n in range(1, 61):
        cur = conv(cur, X)
        T[n] = tilt(cur)
    assert T[1] == 0 and T[2] == 0
    sigma = math.sqrt(11)
    nu3 = 18 / 11 ** 1.5
    for c, Lp in ((0, -0.16446), (1, 0.43856), (2, -0.16446), (3, -0.76748)):
        L = (((-c) % 4) - (c % 4)) / sigma - nu3 / 3
        assert abs(L - Lp) < 1e-5
    n0 = {}
    for c in range(4):
        ns = [n for n in range(1, 61) if n % 4 == c]
        lim = sgn(T[ns[-1]])
        n0[c] = 1 + max([0] + [n for n in ns if sgn(T[n]) != lim])
        n0[c] = min(n for n in ns if n >= n0[c])
    # paper's table: n0 = 4, 5, 2, 3.  T_2 = 0 exactly (a tie), so class 2 arrives at n0 = 6.
    assert n0 == {0: 4, 1: 5, 2: 6, 3: 3}
    # Y = (9z^-8 + 1 + 8z^9)/18, asymptopia at n0 = 761 (paper), values near 760
    p = [0.5, 1 / 18, 8 / 18]
    cur = [1.0]
    val = {}
    for n in range(1, 801):
        new = [0.0] * (len(cur) + 17)
        for i, v in enumerate(cur):
            if v:
                new[i] += v * p[0]; new[i + 8] += v * p[1]; new[i + 17] += v * p[2]
        cur = new
        z = 8 * n
        val[n] = (sum(cur[z + 1:]) - sum(cur[:z])) * math.sqrt(2 * math.pi * n)
    assert max(n for n in val if val[n] >= 0) == 760
    assert abs(val[761] + 0.003066) < 1e-5 and abs(val[778] + 0.001415) < 2e-6
    print("[18_05] X examples: n0 = 4,5,6,3 (paper prints 2 for class 2; T_2 = 0 is a tie);"
          " Y: last nonnegative tilt at n=760, n0=761 confirmed to n=800")


def check_18_01_dice_constructions():
    # span-10 dice of Remark 5 (p.398)
    X = {2: F(16, 25), -8: F(7, 25), 12: F(2, 25)}
    Y = {-9: F(11, 50), 1: F(33, 50), 11: F(6, 50)}
    Z = {-11: F(6, 50), -1: F(33, 50), 9: F(11, 50)}
    for d in (X, Y, Z):
        assert sum(d.values()) == 1 and mom(d, 1) == 0 and mom(d, 3) == 0
    P = [conv(Y, neg(X)), conv(Z, neg(X)), conv(Z, neg(Y))]
    cur = [dict(q) for q in P]
    seen = {}
    for n in range(1, 31):
        if n > 1:
            cur = [conv(c, q) for c, q in zip(cur, P)]
        seen[n] = tuple(sgn(tilt(c)) for c in cur)
    good = [1, 2, 3, 4, 6, 7, 8, 9]
    assert len(set(seen[n] for n in good)) == 8
    assert all(seen[n] == seen[n - 10] for n in range(11, 31))
    # Theorem 4 die with shift 1, span 4: values 1, -7, 13 ; probabilities 13/16, 13/80, 1/40
    x = [1, -7, 13]
    v = [F(x[2] ** 2 - x[1] ** 2, x[0]), F(x[0] ** 2 - x[2] ** 2, x[1]), F(x[1] ** 2 - x[0] ** 2, x[2])]
    D = {xi: vi / sum(v) for xi, vi in zip(x, v)}
    assert mom(D, 1) == 0 and mom(D, 3) == 0 and D[1] == F(13, 16)
    cur = dict(D)
    bad = []
    for n in range(1, 61):
        if n > 1:
            cur = conv(cur, D)
        if n % 2 and sgn(tilt(cur)) != (1 if n % 4 == 1 else -1):
            bad.append(n)
    assert bad == [3, 5, 11, 13]
    # proof-of-Theorem-1 vector for k=5: numerators in lowest terms
    k = 5
    t = lambda i: i * (i + 1) // 2
    comps = [F(2 ** j - 2 ** i, 2 ** (t(k) - t(j))) for j in range(k) for i in range(j)]
    dens = sorted(c.denominator for c in comps)
    assert dens == [4, 8, 16, 32, 128, 256, 512, 2048, 4096, 16384]
    assert F(2 ** 2 - 2 ** 1, 2 ** 12) == F(1, 2 ** 11)  # printed as 2/2^11 on p.394
    print("[18_01] span-10 dice realise all 8 tournaments for n=1..4,6..9 (period 10);"
          " Theorem-4 die (1,-7,13) obeys Theorem 2 from n=15; k=5 denominators distinct powers of 2")


def S_half(num, den):
    r = num % den
    if r == 0 or 2 * r == den:
        return 0
    return 1 if 2 * r < den else -1


def lcm(*xs):
    L = 1
    for x in xs:
        L = L * x // gcd(L, x)
    return L


def saturates(a, b, need):
    pairs = list(itertools.combinations(range(len(a)), 2))
    g = [gcd(b[i], b[j]) for i, j in pairs]
    L = lcm(*g)
    seen = set()
    avail = L - 1
    for n in range(1, L):
        avail -= 1
        v = tuple(S_half(n * (a[j] - a[i]), gg) for (i, j), gg in zip(pairs, g))
        if 0 not in v:
            seen.add(v)
        if len(seen) + avail < need:
            return False
    return len(seen) == need


def min_N(k, Ns):
    need = 2 ** (k * (k - 1) // 2)
    for N in Ns:
        divs = [d for d in range(2, N + 1) if N % d == 0]
        for b in itertools.product(divs, repeat=k):
            if list(b) != sorted(b) or lcm(*b) != N:
                continue
            for a in itertools.product(*[range(bi) for bi in b[1:]]):
                if saturates((0,) + a, b, need):
                    return N, b, (0,) + a
    return None


def check_18_01_minimal_spans():
    r = min_N(3, range(2, 13))
    assert r[0] == 10
    msg = "[18_01] Remark 2: least lcm of spans for 3 maximally nontransitive dice = 10 (e.g. spans %s, shifts %s)" % (r[1], r[2])
    if SLOW:
        r4 = min_N(4, range(65, 69))
        assert r4[0] == 68
        msg += "; k=4: none for N=65,66,67, N=68 works (spans %s, shifts %s)" % (r4[1], r4[2])
    print(msg)


def check_18_01_edgeworth_sign():
    # sign of the mu3 term: Pr(X[n]<0) ~ 1/2 + (({na}-1/2)/sigma + mu3/(6 sigma^3))/sqrt(2 pi n)
    # (2018_01 eq.(2) prints -mu3/(6sigma^3); eq.(5) and 2018_05 have +).  Test on a skewed span-1 die.
    vals, probs = [-1, 0, 3], [0.6, 0.2, 0.2]  # mean 0, span 1, shift 0, mu3 = 4.8 > 0
    assert abs(sum(q * v for v, q in zip(vals, probs))) < 1e-12
    m2 = sum(q * v * v for v, q in zip(vals, probs)); m3 = sum(q * v ** 3 for v, q in zip(vals, probs))
    sigma = math.sqrt(m2)
    n = 2000
    cur = [1.0]
    lo = min(vals)
    for _ in range(n):
        new = [0.0] * (len(cur) + max(vals) - lo)
        for i, c in enumerate(cur):
            if c:
                for v, q in zip(vals, probs):
                    new[i + v - lo] += c * q
        cur = new
    pneg = sum(cur[:(-lo) * n])
    pred_plus = 0.5 + ((0 - 0.5) / sigma + m3 / (6 * sigma ** 3)) / math.sqrt(2 * math.pi * n)
    pred_minus = 0.5 + ((0 - 0.5) / sigma - m3 / (6 * sigma ** 3)) / math.sqrt(2 * math.pi * n)
    assert abs(pneg - pred_plus) < 0.1 * abs(pred_plus - pred_minus)
    print("[18_01] Edgeworth sign: Pr(X[2000]<0)=%.6f, '+mu3' prediction %.6f, '-mu3' (eq.(2)) %.6f"
          % (pneg, pred_plus, pred_minus))


# ---------------------------------------------------------------- 2018_02 dispersion
def split(m, d):
    parts = [0] * d
    k = 0
    while m:
        if m & 1:
            parts[k % d] |= 1 << (k // d)
        m >>= 1
        k += 1
    return parts


def check_18_02_scores():
    for d, beta, M in ((2, 6, 2 ** 9), (3, 28, 2 ** 9)):
        best = 0
        for m in range(M):
            for n in range(1, M):
                s = m + n
                r = max(i for i in range(s.bit_length()) if (s >> i) & 1 and not (m >> i) & 1)
                i = r % d
                delta = split(s, d)[i] - split(m, d)[i]
                assert delta > 0
                best = max(best, F(delta ** d, n))
        assert best <= beta
    # extremal family D_r for d=2: Delta^2/n = 3(2^{r+2}-1)^2 / (2(4^{r+1}-1)) -> 6
    vals = [F(3 * (2 ** (r + 2) - 1) ** 2, 2 * (4 ** (r + 1) - 1)) for r in range(1, 30)]
    assert all(v < 6 for v in vals) and 6 - vals[-1] < F(1, 10 ** 8)
    print("[18_02] Theorem 3/5: digit-split score <= 6 (d=2), <= 28 (d=3) for m,n < 512; family D_r -> 6")


def check_18_02_sequences():
    Fib = [0, 1]
    while len(Fib) < 64:
        Fib.append(Fib[-1] + Fib[-2])
    alpha1 = 1 / (1 + sum(1 / Fib[2 * k] for k in range(1, 30)))
    assert abs(alpha1 - 0.39441967) < 1e-8

    def f(n):
        tot = 0.0
        for k in range(30, 0, -1):
            q = n // Fib[2 * k]
            if q:
                assert q <= 2
                tot += q / Fib[2 * k]
                n -= q * Fib[2 * k]
        return alpha1 * tot
    N = 2048
    fv = [f(n) for n in range(N + 1)]
    mn1 = min(n * abs(fv[m] - fv[m + n]) for n in range(1, 200) for m in range(0, N - n))
    assert mn1 >= alpha1 - 1e-9
    z = [(fv[split(k, 2)[0]], fv[split(k, 2)[1]]) for k in range(1, 2049)]
    mn2 = min(math.sqrt(n) * (abs(z[m][0] - z[m + n][0]) + abs(z[m][1] - z[m + n][1]))
              for n in range(1, 200) for m in range(0, len(z) - n))
    assert mn2 >= alpha1 / math.sqrt(6) - 1e-9
    print("[18_02] even-Fibonacci f: n|f(m)-f(m+n)| >= alpha1 (n<200); 2-D sequence: min sqrt(n)||.||_1 = %.4f"
          " >= alpha1/sqrt6 = %.4f" % (mn2, alpha1 / math.sqrt(6)))


def phi_pair(p, s):
    n = len(p)
    pp = {v: i for i, v in enumerate(p)}
    ps = {v: i for i, v in enumerate(s)}
    best = 0.0
    for dp in (1, -1):
        for ds in (1, -1):
            order = sorted(range(1, n + 1), key=lambda v: dp * pp[v])
            val = {}
            for v in order:
                b = 0.0
                for u in order:
                    if u == v:
                        break
                    if ds * (ps[v] - ps[u]) > 0:
                        b = max(b, val[u] + abs(u - v) ** -0.5)
                val[v] = b
                best = max(best, b)
    return best


def check_18_02_permutations():
    assert abs(phi_pair([6, 4, 2, 3, 1, 5, 7], [2, 7, 1, 3, 5, 6, 4]) - (1 + 2 ** -.5 + 6 ** -.5)) < 1e-12
    assert abs(phi_pair([10, 3, 6, 8, 1, 4, 5, 9, 2, 7], [1, 8, 5, 3, 10, 7, 6, 2, 9, 4]) - (2 ** -.5 + 3 ** -.5)) < 1e-12
    pi = [6, 62, 83, 32, 74, 39, 21, 43, 52, 68, 79, 70, 44, 28, 50, 75, 15, 60, 36, 56, 9, 25, 76, 46, 30, 67, 53, 38, 49, 3,
          72, 18, 59, 84, 85, 33, 66, 34, 12, 63, 23, 81, 40, 29, 8, 48, 77, 51, 69, 20, 64, 14, 35, 86, 55, 26, 61, 4, 58, 41,
          80, 17, 65, 37, 47, 73, 19, 78, 42, 54, 11, 22, 7, 27, 13, 24, 82, 1, 5, 31, 10, 57, 2, 45, 16, 71]
    si = [20, 64, 86, 48, 77, 35, 1, 8, 59, 84, 14, 55, 26, 18, 50, 75, 33, 66, 40, 28, 56, 43, 68, 83, 23, 21, 62, 5, 61, 31,
          78, 81, 10, 57, 19, 51, 42, 69, 29, 16, 71, 24, 82, 45, 54, 3, 72, 63, 36, 79, 46, 52, 37, 73, 47, 12, 85, 6, 32, 74,
          15, 60, 39, 25, 76, 70, 17, 65, 34, 53, 41, 80, 9, 44, 30, 2, 13, 27, 58, 7, 22, 4, 67, 38, 11, 49]
    assert sorted(pi) == list(range(1, 87)) == sorted(si)
    assert abs(phi_pair(pi, si) - (5 / 3 + 6 ** -.5)) < 1e-12
    table = {}
    for n in range(2, 7):
        table[n] = min(phi_pair(p, s) for p in itertools.permutations(range(1, n + 1)) if p[0] < p[-1]
                       for s in itertools.permutations(range(1, n + 1)) if s[0] < s[-1])
    assert all(abs(table[n] - 1) < 1e-12 for n in (2, 3, 4))
    assert all(abs(table[n] - (0.5 + 3 ** -.5)) < 1e-12 for n in (5, 6))
    print("[18_02] phi examples (S7, S10, S86) reproduced; phi(n) table confirmed for n<=6")


def check_18_02_kronecker():
    getcontext().prec = 50
    th = Decimal("1.3")
    for _ in range(60):
        th = th - (th ** 3 - th - 1) / (3 * th ** 2 - 1)
    a, b = float(th % 1), float((th * th) % 1)
    R = 10 ** 7 if SLOW else 10 ** 6
    best, arg = 9.0, None
    for r in range(1, R + 1):
        x = r * a % 1.0
        y = r * b % 1.0
        v = math.sqrt(r) * (min(x, 1 - x) + min(y, 1 - y))
        if v < best:
            best, arg = v, r
    assert arg == 3 and best > 0.503
    print("[18_02] Kronecker sequence ({k th},{k th^2}), th^3=th+1: sqrt(n)*||z_m - z_m+n||_1 >= %.4f for all n <= %d"
          " (minimum at n=3); 2018_02 Theorem 1 gives 0.1610" % (best, R))


# ---------------------------------------------------------------- 2018_03 sum sequences
def pair_counts(S, n, aug=False):
    c = [0] * n
    for i in range(len(S)):
        for j in range(i if aug else i + 1, len(S)):
            c[(S[i] + S[j]) % n] += 1
    return c


def is_sum(S, n, aug=False):
    return len(set(pair_counts(S, n, aug))) == 1


def from_coefs(c):
    S = []
    for i, a in enumerate(c):
        S += [i] * a
    return S


def check_18_03():
    for S, n in (((0,), 1), ((0, 1, 2), 3), ((0, 1, 2, 4), 6), ((0, 0, 1, 2, 3, 4), 5),
                 ((0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3), 4)):
        assert is_sum(list(S), n)
    lst = [([6, 3, 4, 3], 4), ([2, 1, 1, 1, 1], 5), ([1, 1, 1, 0, 1, 0], 6), ([2, 1, 2, 1, 2, 1], 6),
           ([4, 2, 3, 2, 3, 2], 6), ([2, 2, 3, 2, 2, 1, 3, 1], 8), ([2, 2, 1, 2, 1, 2, 1, 2, 1, 2], 10)]
    assert all(is_sum(from_coefs(c), n) for c, n in lst)
    small = sorted((sum(v), v) for v in itertools.product(range(17), repeat=4)
                   if 1 < sum(v) <= 16 and is_sum(from_coefs(list(v)), 4))
    assert small[0][0] == 16
    q = lambda x, y: x ** 4 - (4 * y + 1) * x ** 3 + (6 * y * y + y + 2) * x ** 2 - (4 * y ** 3 - y * y + y) * x + y ** 4 - y ** 3
    assert all(q(x, y) == 0 for x, y in ((3, 4), (18, 21), (60, 66)))
    assert all(q((t ** 4 - t * t) // 4, (t ** 4 + t * t - 2 * t) // 4) == 0 for t in range(-30, 31))
    # lambda = 1 (simple) sum sequences, multisets allowed: only n=3 and n=6 (d<=7)
    for d in range(3, 8):
        n = d * (d - 1) // 2
        sols = [S for S in itertools.combinations_with_replacement(range(n), d) if S[0] == 0 and is_sum(S, n)]
        assert (len(sols) > 0) == (d in (3, 4))
    # sum sequences without repetition, n <= 14: Z_n for odd n, and {0,1,2,4} mod 6 (with shifts)
    for n in range(2, 15):
        for k in range(2, n + 1):
            if k * (k - 1) // 2 % n:
                continue
            for S in itertools.combinations(range(n), k):
                if S[0] == 0 and is_sum(S, n):
                    assert (k == n and n % 2 == 1) or (n == 6 and k == 4), (n, S)
    # Theorem 6 (augmented sequences), n < 8, d < 15
    for n in range(2, 8):
        for d in range(1, 15):
            if d * (d + 1) // 2 % n:
                continue
            for S in itertools.combinations_with_replacement(range(n), d):
                if is_sum(S, n, aug=True):
                    c = sorted(Counter(S)[i] for i in range(n))
                    assert n % 2 == 1 and c[-1] - c[0] <= 1 and (c[0] == c[-1] or c.count(c[0]) == 1)
    # Z2 x Z2 family and the S3 example of Section 10
    els = [(0, 0), (0, 1), (1, 0), (1, 1)]
    for t in range(1, 5):
        m = {e: (4 * t * t + 5 * t + 1) if e == (0, 0) else 4 * t * t + t for e in els}
        c = Counter()
        for a, b in itertools.combinations_with_replacement(els, 2):
            s = ((a[0] + b[0]) % 2, (a[1] + b[1]) % 2)
            c[s] += m[a] * (m[a] - 1) // 2 if a == b else m[a] * m[b]
        assert len(set(c.values())) == 1
    comp = lambda p, q: tuple(p[q[i]] for i in range(3))
    S3 = [(0, 1, 2), (1, 0, 2), (1, 2, 0), (2, 0, 1)]
    assert len({comp(S3[i], S3[j]) for i in range(4) for j in range(i + 1, 4)}) == 6
    r = cmath.sqrt(-3 / 5)
    Q = lambda x: 0.5 * x ** 4 - 0.5 * r * (x ** 3 - x ** 2 - x + 1)
    assert all(abs(Q(l) ** 2 + Q(l ** 2)) < 1e-9 for l in [cmath.exp(2j * cmath.pi * k / 5) for k in range(1, 5)])
    print("[18_03] all listed sum sequences balanced; smallest mod 4 has d=16; quartic family OK;"
          " lambda=1 only mod 3 and 6 (d<=7); set-type only Z_n (n odd) and {0,1,2,4} mod 6 (n<=14);"
          " Theorem 6 OK (n<8); Z2xZ2 family, S3 example, mod-5 irrational example OK")


# ---------------------------------------------------------------- 2018_04 drop polynomial
def falling(z, k):
    r = F(1)
    for i in range(k):
        r *= (z - i)
    return r


def rising(z, k):
    r = F(1)
    for i in range(k):
        r *= (z + i)
    return r


def binom(z, n):
    return falling(z, n) / math.factorial(n)


def partial_perms(n):
    for s in range(n + 1):
        for U in itertools.combinations(range(n), s):
            for img in itertools.permutations(range(n), s):
                yield tuple(zip(U, img))


def ncyc(S):
    m = dict(S)
    c = 0
    done = set()
    for u in m:
        if u in done:
            continue
        v, trail = u, []
        while v in m and v not in done and v not in trail:
            trail.append(v)
            v = m[v]
        if v in trail:
            c += 1
        done.update(trail)
    return c


def B13(n, W, x, y):
    tot = F(0)
    for S in partial_perms(n):
        tot += binom(x + sum(W.get(e, 0) for e in S), n) * falling(1 - y, n - len(S)) * y ** ncyc(S)
    return tot


def B9(n, E, W, x, y):
    tot = F(0)
    for p in itertools.permutations(range(n)):
        Ep = [(u, p[u]) for u in range(n) if (u, p[u]) in E]
        cyc_sets, seen = [], set()
        for u in range(n):
            if u in seen:
                continue
            cyc, v = [], u
            while v not in seen:
                seen.add(v)
                cyc.append((v, p[v]))
                v = p[v]
            if all(e in E for e in cyc):
                cyc_sets.append(cyc)
        ce = set(e for c in cyc_sets for e in c)
        P = [e for e in Ep if e not in ce]
        CE = sorted(ce)
        for k in range(len(CE) + 1):
            for T in itertools.combinations(CE, k):
                Sx = P + list(T)
                cs = sum(1 for c in cyc_sets if all(e in T for e in c))
                tot += (-1) ** (len(Ep) - len(Sx)) * binom(x + sum(W[e] for e in Sx), n) * (y - 1) ** (len(cyc_sets) - cs) * y ** cs
    return tot


def Ccov(n, W, x, y):
    tot = F(0)
    for S in partial_perms(n):
        if all(e in W for e in S):
            pr = F(1)
            for e in S:
                pr *= W[e]
            tot += falling(x, n - len(S)) * y ** ncyc(S) * pr
    return tot


def check_18_04():
    import random
    random.seed(39)
    pts = [(F(random.randint(-9, 9), random.randint(1, 5)), F(random.randint(-9, 9), random.randint(1, 5))) for _ in range(3)]
    n = 3
    for _ in range(4):
        E = set(e for e in itertools.product(range(n), repeat=2) if random.random() < 0.6)
        W = {e: F(random.randint(-3, 3), random.randint(1, 3)) for e in E}
        for x, y in pts:
            assert B9(n, E, W, x, y) == B13(n, W, x, y)                                   # Theorem 2
            Jw = {e: 1 - W.get(e, 0) for e in itertools.product(range(n), repeat=2)}
            assert B13(n, Jw, x, y) == (-1) ** n * B13(n, W, -x - y, y)                    # Theorem 5
            Ws = {e: F(1) for e in E}
            assert B13(n, Ws, x, y) == Ccov(n, Ws, x, y)                                   # Theorem 4
    for n in range(1, 6):
        assert B13(n, {}, F(7, 3), F(5, 2)) == falling(F(7, 3), n)
        if n <= 4:
            J = {e: F(1) for e in itertools.product(range(n), repeat=2)}
            assert B13(n, J, F(7, 3), F(5, 2)) == rising(F(7, 3) + F(5, 2), n)            # Corollary 3 (rising)
        for y in (F(0), F(2), F(-3, 2)):
            assert sum(falling(1 - y, n - len(S)) * y ** ncyc(S) for S in partial_perms(n)) == math.factorial(n)  # Cor 2
    assert sum(0 ** ncyc(S) for S in partial_perms(2)) == 3   # with an ordinary power Cor 2 would fail
    a, b, g, d = F(2), F(7), F(-3), F(5)
    W = {(0, 0): a, (1, 1): b, (0, 1): g, (1, 0): d}
    for x, y in pts:
        assert B13(2, W, x, y) - Ccov(2, W, x, y) == F(1, 2) * ((a * (a - 1) + b * (b - 1)) * y + g * (g - 1) + d * (d - 1))
    W = {(0, 0): F(2, 5), (1, 1): F(6, 5), (0, 1): F(-1, 5), (1, 0): F(3, 5)}
    assert all(B13(2, W, x, y) == Ccov(2, W, x, y) for x, y in pts)
    # Theorem 3(i) on e=(0,1) in a complete weighted digraph on 3 vertices
    W = {e: F(random.randint(-3, 3), 2) for e in itertools.product(range(3), repeat=2)}
    W1 = dict(W); W1[(0, 1)] -= 1
    W2 = {}
    for (p, q), w in W.items():   # contract u=0,v=1 into vertex 1; vertex 2 -> 0
        if p == 2 and q == 2: W2[(0, 0)] = w
        elif p == 2 and q == 0: W2[(0, 1)] = w
        elif p == 1 and q == 2: W2[(1, 0)] = w
        elif p == 1 and q == 0: W2[(1, 1)] = w
    for x, y in pts:
        assert B13(3, W, x, y) == B13(3, W1, x, y) + B13(2, W2, x + W[(0, 1)] - 1, y)
    # N_n(s,c): the paper's s-cycle formulas, and the reader's Lah-number formula
    def stir1(j, c):
        if j == 0:
            return 1 if c == 0 else 0
        if c == 0:
            return 0
        return stir1(j - 1, c - 1) + (j - 1) * stir1(j - 1, c)

    def lah(m, p):
        if m == 0:
            return 1 if p == 0 else 0
        if p == 0:
            return 0
        return math.comb(m - 1, p - 1) * math.factorial(m) // math.factorial(p)
    for n in range(1, 6):
        N = Counter((len(S), ncyc(S)) for S in partial_perms(n))
        for s in range(1, n):
            assert N[(s, 0)] == math.comb(n, s) * falling(n - 1, s)
            assert N[(s, 1)] == math.comb(n, s) * falling(n - 1, s) * sum(F(1, k) for k in range(n - s, n))
        for (s, c), val in N.items():
            assert val == sum(math.comb(n, j) * stir1(j, c) * lah(n - j, n - s) for j in range(n + 1))
    print("[18_04] Theorems 2,3(i),4,5 and Cor 2 (falling power), Cor 3 (= rising (x+y)^n) checked;"
          " 2-vertex B-C formula OK; N_n(s,0), N_n(s,1) OK; N_n(s,c) = sum_j C(n,j)[j,c] L(n-j,n-s) (n<=5)")


# ---------------------------------------------------------------- 2018_06 resilient permutations
def girth_at_least(n, bottom, g):
    edges = [(i, i + 1) for i in range(1, n)] + list(zip(bottom, bottom[1:]))
    inc = {v: [] for v in range(1, n + 1)}
    for k, (a, b) in enumerate(edges):
        inc[a].append((b, k)); inc[b].append((a, k))
    best = 10 ** 9
    for s in inc:
        dist, par, q = {s: 0}, {s: -1}, [s]
        for u in q:
            for w, k in inc[u]:
                if k == par[u]:
                    continue
                if w in dist:
                    best = min(best, dist[u] + dist[w] + 1)
                else:
                    dist[w] = dist[u] + 1; par[w] = k; q.append(w)
    return best >= g


def resilient_by_definition(sigma, d):
    """sigma is d-resilient iff no two deletion patterns give the same (tau, beta) under different bijections."""
    n = len(sigma)
    seen = {}
    for kt in range(d + 1):
        for T in itertools.combinations(range(1, n + 1), kt):
            for kb in range(d + 1):
                for Bd in itertools.combinations([v for v in range(1, n + 1) if v not in T], kb):
                    key = (tuple(v for v in range(1, n + 1) if v not in T), tuple(v for v in sigma if v not in Bd))
                    seen.setdefault((len(key[0]), len(key[1])), []).append(key)
    for lst in seen.values():
        for (t1, b1), (t2, b2) in itertools.combinations(lst, 2):
            psi, ok = {}, True
            for x, y in zip(t1, t2):
                psi[x] = y
            for x, y in zip(b1, b2):
                if psi.get(x, y) != y:
                    ok = False
                    break
                psi[x] = y
            if ok and len(psi) == n and len(set(psi.values())) == n and any(psi[x] != x for x in psi):
                return False
    return True


def min_resilient_search(n, g=5):
    adj = [set() for _ in range(n + 2)]
    for i in range(1, n):
        adj[i].add(i + 1); adj[i + 1].add(i)

    def close(a, b, maxd):
        if b in adj[a]:
            return True
        front, seen = {a}, {a}
        for _ in range(maxd):
            nf = set()
            for u in front:
                for w in adj[u]:
                    if w == b:
                        return True
                    if w not in seen:
                        seen.add(w); nf.add(w)
            front = nf
        return False
    used = [False] * (n + 2)
    path = []

    def rec():
        if len(path) == n:
            return True
        last = path[-1]
        for v in range(1, n + 1):
            if used[v] or close(last, v, g - 2):
                continue
            adj[last].add(v); adj[v].add(last); used[v] = True; path.append(v)
            if rec():
                return True
            path.pop(); used[v] = False; adj[last].discard(v); adj[v].discard(last)
        return False
    for s in range(1, (n + 1) // 2 + 1):   # reflection i -> n+1-i
        used[s] = True; path.append(s)
        if rec():
            return list(path)
        path.pop(); used[s] = False
    return None


def check_18_06():
    sigma = [7, 4, 1, 8, 5, 2, 9, 6, 3]
    n = 9

    def sols(tau, beta, d=2):
        out = set()
        for kt in range(d + 1):
            if n - kt != len(tau):
                continue
            for T in itertools.combinations(range(1, n + 1), kt):
                for kb in range(d + 1):
                    if n - kb != len(beta):
                        continue
                    for Bd in itertools.combinations(range(1, n + 1), kb):
                        if set(T) & set(Bd):
                            continue
                        phi, ok = {}, True
                        for v, ch in zip([v for v in range(1, n + 1) if v not in T], tau):
                            phi[v] = ch
                        for v, ch in zip([v for v in sigma if v not in Bd], beta):
                            if phi.get(v, ch) != ch:
                                ok = False
                                break
                            phi[v] = ch
                        if ok and len(phi) == n and len(set(phi.values())) == n:
                            out.add(tuple(phi[v] for v in range(1, n + 1)))
        return out
    assert len(sols("BDEFGHI", "GDAHBFC")) == 1 and len(sols("ABCEGHI", "DAHEBIF")) == 2
    for m in range(2, 8):
        for p in itertools.permutations(range(1, m + 1)):
            assert resilient_by_definition(list(p), 1) == girth_at_least(m, list(p), 3)
    counts = [sum(1 for p in itertools.permutations(range(1, m + 1)) if girth_at_least(m, list(p), 3)) for m in range(1, 9)]
    assert counts == [1, 0, 0, 2, 14, 90, 646, 5242]    # Hertzsprung's problem, OEIS A002464
    ex = [6, 16, 9, 1, 5, 11, 15, 2, 7, 12, 17, 4, 8, 14, 18, 10, 3, 13]
    assert girth_at_least(18, ex, 5) and not girth_at_least(18, ex, 6)
    top = 17 if SLOW else 16
    for m in range(10, top + 1):
        assert min_resilient_search(m) is None
    msg = ("[18_06] Examples 1-2 (1 and 2 bijections); d=1: definition == girth>=3 for all n<=7;"
           " 1-resilient counts 1,0,0,2,14,90,646,5242 (A002464); eq.(1) union has girth 5;"
           " no 2-resilient permutation for n<=%d" % top)
    if SLOW:
        r = min_resilient_search(18)
        assert r is not None and girth_at_least(18, r, 5)
        msg += "; n=18 found: %s" % r
    print(msg)


# ---------------------------------------------------------------- 2018_07 floorplans
def check_18_07():
    def baxter(m):
        return sum(math.comb(m + 1, k - 1) * math.comb(m + 1, k) * math.comb(m + 1, k + 1) for k in range(1, m + 1)) \
            // (math.comb(m + 1, 1) * math.comb(m + 1, 2))
    assert [baxter(m) for m in range(1, 10)] == [1, 2, 6, 22, 92, 422, 2074, 10754, 58202]
    for k in (2, 3, 4):
        for m in range(1, 12):
            a = F(math.comb(k * m + 1, m), k * m + 1)
            assert a == F(math.comb(k * m, m), (k - 1) * m + 1) == F(math.comb(k * m, m - 1), m)
    # asymptotic (3) for k=4: ratio -> 1
    m = 400
    log_exact = math.log(math.comb(4 * m, m)) - math.log(3 * m + 1)
    log_approx = 0.5 * math.log(4 / (2 * math.pi)) - 1.5 * math.log(3 * m) + m * math.log(4 ** 4 / 3 ** 3)
    assert abs(log_exact - log_approx) < 0.01
    print("[18_07] Baxter formula (1) gives 1,2,6,22,92,...; Fuss-Catalan identities (2) and asymptotic (3) OK")


if __name__ == "__main__":
    check_18_01_and_18_05_moser_dice()
    check_18_05_examples()
    check_18_01_dice_constructions()
    check_18_01_minimal_spans()
    check_18_01_edgeworth_sign()
    check_18_02_scores()
    check_18_02_sequences()
    check_18_02_permutations()
    check_18_02_kronecker()
    check_18_03()
    check_18_04()
    check_18_06()
    check_18_07()
    print("batch-39-checks: ALL PASSED" + (" (with --slow)" if SLOW else ""))
