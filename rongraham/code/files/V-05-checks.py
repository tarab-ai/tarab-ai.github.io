#!/usr/bin/env python3
"""V-05 verification checks (stdlib only).
Claims: #118 (1992_04 codes), #119 (1992_07 exactness threshold), #125 (1967_01 vs 1995_01),
#128 (1995_04 drop polynomials), #129/#133 (1996_05 powers), #130 (Graver vs knapsack walk),
#134/#28 (unit square: corpus-only consistency; nothing computable beyond V-01).
Default run < 1 min.  --slow widens the #119 formula range and the #133 search range."""
import sys, itertools, math, time
from math import comb, sqrt
from fractions import Fraction
SLOW = '--slow' in sys.argv
T0 = time.time()

# ---------------------------------------------------------------- GF(2) helpers
def rank2(rows):
    piv = {}; r = 0
    for v in rows:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; r += 1; break
    return r
def span_basis(rows):
    piv = {}
    for v in rows:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; break
    return list(piv.values())
def weight_dist(basis, N):
    A = [0] * (N + 1); v = 0; A[0] = 1
    k = len(basis)
    for i in range(1, 1 << k):          # Gray code
        b = (i & -i).bit_length() - 1
        v ^= basis[b]; A[bin(v).count('1')] += 1
    return A

# ================================================================ #118
def check_118():
    print('#118  1992_04 binomial coefficient codes')
    for r in range(0, 8):
        N = 1 << r
        # Lucas: binom(j,i) odd iff bits(i) subset bits(j)  -> W_i is the monomial x^{bits(i)}
        for i in range(N):
            for j in range(N):
                assert (comb(j, i) % 2 == 1) == (i & j == i)
    def row(i, r):
        N = 1 << r; v = 0
        for j in range(N):
            if comb(j, i) % 2: v |= 1 << j
        return v
    def code(d, r): return [row(i, r) for i in range(d)]
    # dual: C_d^perp = C_{2^r-d}  (r<=6, every 0<=d<=2^r)
    for r in range(0, 7):
        N = 1 << r
        for d in range(0, N + 1):
            C, Dl = code(d, r), code(N - d, r)
            assert rank2(C) == d and rank2(Dl) == N - d
            for u in C:
                for w in Dl:
                    assert bin(u & w).count('1') % 2 == 0
    print('  C_d^perp = C_{2^r-d} for all r<=6, 0<=d<=2^r (orthogonality + dimensions); generators are monomials (Lucas)')
    # which C_d are Reed-Muller codes RM(m,r) (index set {i: popcount(i)<=m} must be {0..d-1})
    rm = []
    for r in range(1, 8):
        N = 1 << r
        for m in range(0, r + 1):
            S = sorted(i for i in range(N) if bin(i).count('1') <= m)
            if S == list(range(len(S))): rm.append((r, m, len(S)))
    assert all(d in (1, (1 << r) - 1, 1 << r) for r, m, d in rm)
    print('  C_d is itself an RM code only for d in {1, 2^r-1, 2^r}: the family is "decreasing monomial", not RM')
    # Theorem 1 recurrences vs direct enumeration; MacWilliams; parity
    def poly_mul(p, q):
        out = [0] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            if a:
                for j, b in enumerate(q): out[i + j] += a * b
        return out
    def poly_pow(p, e):
        out = [1]
        for _ in range(e): out = poly_mul(out, p)
        return out
    def padd(p, q):
        n = max(len(p), len(q)); return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]
    def psub(p, q): return padd(p, [-c for c in q])
    Dp = {1: [1, 1]}
    for d in range(2, 65):
        if d % 2 == 0: Dp[d] = poly_mul(Dp[d // 2], Dp[d // 2])
        else:
            m = (d - 1) // 2
            if m & (m - 1) == 0:   # d = 2^(s+1)+1: (4) with length 2m
                Dp[d] = padd(poly_pow([1, 0, 1], 2 * m), [0] * (2 * m) + [2 ** (2 * m)])
            else:
                diff = psub(Dp[m + 1], Dp[m] + [0] * (len(Dp[m + 1]) - len(Dp[m])))
                Dp[d] = padd(Dp[2 * m], poly_mul(diff, diff))
    for dd in range(3, 65):
        if dd & (dd - 1): assert all(c == 0 for c in Dp[dd][1::2]), dd   # Theorem 1 itself: no odd weights
    def strip(p):
        p = list(p)
        while len(p) > 1 and p[-1] == 0: p.pop()
        return p
    def macw(A, N, dimC):
        # weight distribution of dual
        B = [Fraction(0)] * (N + 1)
        for w, a in enumerate(A):
            if not a: continue
            # (1-y)^w (1+y)^(N-w)
            p = poly_mul(poly_pow([1, -1], w), poly_pow([1, 1], N - w))
            for i, c in enumerate(p): B[i] += a * c
        B = [b / (2 ** dimC) for b in B]
        assert all(b.denominator == 1 for b in B)
        return [int(b) for b in B]
    nmw = 0
    for r in range(1, 6):
        N = 1 << r
        for d in range((N >> 1) + 1, N + 1):
            dual_dim = N - d
            if d <= 16:
                A = weight_dist(span_basis(code(d, r)), N)
                assert strip(A) == strip(Dp[d]), (r, d)
            Bd = weight_dist(span_basis(code(dual_dim, r)), N) if dual_dim <= 16 else None
            if Bd is not None:
                A2 = macw(Bd, N, dual_dim)       # weight distribution of C_d via MacWilliams
                assert strip(A2) == strip(Dp[d]), (r, d)
                nmw += 1
                if d < N: assert all(a == 0 for a in A2[1::2]), 'odd weight'
                if d < N: assert A2[3] == 0
    print(f'  Theorem 1 recurrences reproduce the enumerators; MacWilliams(C_{{2^r-d}}) = D_d in {nmw} cases (r<=5, all d>2^(r-1));'
          ' all weights even for d<2^r (all-ones word W_0 lies in the dual), so no weight-3 words')
    # Theorem 2: |S_d| = C(2^s,2) 2^(r-s), s = leading ones of d, 2^(r-1)<d<2^r
    for r in range(2, 6):
        N = 1 << r
        for d in range((N >> 1) + 1, N):
            s = len(bin(d)[2:]) - len(bin(d)[2:].lstrip('1'))
            A = strip(Dp[d]) + [0] * 3
            assert A[2] == comb(2 ** s, 2) * 2 ** (r - s), (r, d, A[2])
    print('  Theorem 2 count |S_d| = C(2^s,2)2^(r-s) confirmed for r<=5')

# ================================================================ #119
def Dl(n, i): return comb(n, i) - (comb(n, i - 1) if i > 0 else 0)
def wilson(s, r, n):
    """mod-2 rank of inclusion matrix (s-sets vs r-sets) for any 0<=s<=r<=n; Wilson (paper's Thm 4) when
    s<=n-r, else via complementation X -> V\\X (W_{s,r} ~ W_{n-r,n-s}^T)."""
    if r > n or s < 0: return 0
    if s > n - r: s, r = n - r, n - s
    return sum(Dl(n, i) for i in range(s + 1) if comb(r - i, s - i) % 2)
def incl_rank(s, r, n):
    if r > n or s < 0: return 0
    rs = list(itertools.combinations(range(n), r)); idx = {c: i for i, c in enumerate(rs)}
    rows = []
    for S in itertools.combinations(range(n), s):
        rest = [x for x in range(n) if x not in S]; v = 0
        for T in itertools.combinations(rest, r - s): v |= 1 << idx[tuple(sorted(S + T))]
        rows.append(v)
    return rank2(rows)
def coh_gap(n, k, a, rk=wilson):
    ker = comb(n, k) - rk(k, k + a, n)
    im = rk(k - a, k, n) if k >= a else 0
    return ker - im
def check_119():
    print('#119  1992_07 exactness of delta^(a) on k-graphs')
    cnt = 0
    for n in range(1, 12):
        for s in range(0, n + 1):
            for r in range(s, n + 1):
                if comb(n, s) * comb(n, r) > 600000: continue
                assert incl_rank(s, r, n) == wilson(s, r, n), (s, r, n); cnt += 1
    print(f'  rank formula (Wilson + complementation) = brute-force GF(2) rank in {cnt} cases, n<=11')
    # brute-force direct: selected (n,k,a)
    for (n, k, a, g) in [(8, 5, 2, 0), (9, 5, 2, 16), (11, 5, 2, 32), (12, 5, 2, 0), (10, 6, 2, 0), (11, 6, 2, 32),
                         (8, 6, 4, 0), (9, 6, 4, 48), (15, 6, 4, 1912), (16, 6, 4, None), (9, 3, 4, 48), (10, 3, 4, 0)]:
        if g is None: continue
        assert coh_gap(n, k, a, incl_rank) == g == coh_gap(n, k, a), (n, k, a)
    print('  brute force: (n,k,a)=(8,5,2),(10,6,2),(8,6,4) exact although n<2k+a; (9,5,2),(11,5,2),(11,6,2),(9,6,4) not')
    # the window theorem: for a=2^t>=2, exact iff not 2k-a < n < 2k+a (n>=k);   a=1 always exact
    kmax = 160 if SLOW else 70
    tot = 0
    for t in range(1, 7):
        a = 1 << t
        for k in range(0, kmax + 1):
            for n in range(max(k, 1), 2 * k + a + 6):
                g = coh_gap(n, k, a); tot += 1
                assert g >= 0
                assert (g == 0) == (not (2 * k - a < n < 2 * k + a)), (a, k, n, g)
    assert all(coh_gap(n, k, 1) == 0 for k in range(0, 60) for n in range(max(k, 1), 3 * k + 4))
    # a=2: gap at n=2k+1 equals 2^k
    assert all(coh_gap(2 * k + 1, k, 2) == 2 ** k for k in range(1, 60))
    print(f'  exact <=> n<=2k-a or n>=2k+a  for a=2..64, k<={kmax} ({tot} triples, exact rank formula); a=1 exact for all n;'
          ' (k+1)a = 2k+a only for a=2 (or k=0)')
    # algebraic identity behind n>=2k+a (and n<=2k-a): both sums run over i with bit t of (k-i) set
    for t in range(1, 6):
        a = 1 << t
        for k in range(0, 40):
            L = [i for i in range(k + 1) if comb(k + a - i, a) % 2 == 0]
            R = [i for i in range(k - a + 1) if comb(k - i, a) % 2 == 1]
            assert L == R
    print('  index sets {i<=k: C(k+a-i,a) even} = {i<=k-a: C(k-i,a) odd}  (proof of sufficiency from Thm 4 alone)')

# ================================================================ #125
def check_125():
    print('#125  1967_01 partitions d_n vs 1995_01 packings d(n)')
    s3 = sqrt(3)
    d = {1: 1, 2: 1, 3: 1 / s3, 4: .5, 5: .5, 6: 1 / (1 + s3), 7: 1 / (1 + s3),
         8: 2 / (1 + s3 + sqrt(6 * s3)), 9: 1 / 3, 10: 1 / (2 * s3),
         11: 3 / (3 * s3 + sqrt(24 + 6 * s3)),                # text p.404-405
         12: 1 / (2 + s3), 13: 3 / (3 + 3 * s3 + sqrt(24 - 6 * s3)), 15: 1 / (1 + 2 * s3)}
    table_I_11 = 1 / (3 * s3 + sqrt(24 + 6 * s3))               # as printed in Table I, p.408
    assert abs(d[11] - 0.2712) < 1e-4 and abs(table_I_11 - 0.0904) < 1e-4
    # packing values d(n): printed in 1995_01 (15 digits) or exact triangular-number values (Oler)
    pk = {2: 1, 3: 1, 4: 0.577350269189626, 6: .5, 7: 0.366025403784439, 8: 0.343070330817254, 10: 1 / 3,
          11: 0.275255128608411, 12: 0.267949192431123, 13: 0.251813236653061, 15: .25}
    eq, strict = [], []
    for n in sorted(d):
        if n + 1 in pk:
            assert d[n] >= pk[n + 1] - 1e-12, n
            (eq if abs(d[n] - pk[n + 1]) < 1e-12 else strict).append(n)
    assert eq == [1, 2, 3, 5, 6, 9] and table_I_11 < pk[12]
    print(f'  d_n >= d(n+1) holds for every n with both values known; equality at n={eq}, strict at n={strict}')
    print('  Table I entry d_11 = 1/(3*sqrt3+sqrt(24+6sqrt3)) = 0.0904 would violate d_11 >= d(12) = 0.2679: misprint (text: 3/(...) = 0.2712)')
    oler = lambda n: 2 / (-3 + sqrt(8 * n + 1))
    print(f'  new-looking bounds: d(14) <= d_13 = {d[13]:.5f} (Oler {oler(14):.5f}; d(14) >= d(15) = 0.25);'
          f' d(16) <= d_15 = {d[15]:.5f} (Oler {oler(16):.5f})')
    # asymptotics: packing d(n) ~ 1/sqrt(2n) (Oler + triangular numbers): rigorous.
    # partition: 2/sqrt(6n) only conjectural; 1967 p.407: d_n <= 4/(sqrt(24n+3)-3sqrt3), Lenz d_n > sqrt(sqrt3/(n pi))
    lo, hi = sqrt(2 * s3 / math.pi), 2 / s3
    for n in (10 ** 4, 10 ** 6):
        ub = 4 / (sqrt(24 * n + 3) - 3 * s3); assert ub * sqrt(6 * n) / 2 > 1
    print(f'  rigorous: {lo:.4f} <= liminf d_n/d(n+1) <= limsup <= 2/sqrt3 = {hi:.4f}; '
          'limit 2/sqrt3 <=> 1967 hexagon conjecture d_n ~ 2/sqrt(6n) (left open, p.407)')

# ================================================================ #128
def stable_partition_counts(n, adj):
    indep = [all(not (S >> u & 1 and adj[u] & S) for u in range(n)) for S in range(1 << n)]
    memo = {0: [1]}
    def P(S):
        if S in memo: return memo[S]
        low = S & -S; rest = S ^ low; res = [0] * (n + 1); T = rest
        while True:
            B = T | low
            if indep[B]:
                for i, c in enumerate(P(S ^ B)):
                    if c: res[i + 1] += c
            if T == 0: break
            T = (T - 1) & rest
        memo[S] = res; return res
    return P((1 << n) - 1)
def rook_vec(n, f):
    r = [0] * (n + 1)
    for S, c in f.items(): r[bin(S).count('1')] += c
    return r
def add_row(f, R):
    g = dict(f)
    for S, c in f.items():
        free = R & ~S
        while free:
            b = free & -free; free ^= b; g[S | b] = g.get(S | b, 0) + c
    return g
def board_search(n, target):
    """exists n x n board with rook vector target?  Search only doubly-lexical boards (rows and columns
    lexicographically non-increasing; every 0-1 matrix has such an ordering, Lubiw 1987)."""
    cells = target[1]
    def rec(i, prev, f, nc, cs):
        if i == n: return rook_vec(n, f) == list(target)
        rem = n - i
        for R in range(prev, -1, -1):
            if nc + rem * R.bit_length() < cells: break
            pc = bin(R).count('1')
            if nc + pc > cells or nc + pc + (rem - 1) * R.bit_length() < cells: continue
            ns = cs; ok = True
            for j in range(n - 1):
                if not (cs >> j) & 1:
                    x = (R >> (n - 1 - j)) & 1; y = (R >> (n - 2 - j)) & 1
                    if y > x: ok = False; break
                    if x > y: ns |= 1 << j
            if not ok: continue
            g = add_row(f, R)
            if any(a > b for a, b in zip(rook_vec(n, g), target)): continue
            if rec(i + 1, R, g, nc + pc, ns): return True
        return False
    return rec(0, (1 << n) - 1, {0: 1}, 0, 0)
def check_128():
    print('#128  1995_04 chromatic polynomials that are not drop polynomials')
    for n in (2, 3, 4):     # restricted search sees every rook vector
        allr = set()
        for m in range(1 << (n * n)):
            f = {0: 1}
            for i in range(n): f = add_row(f, (m >> (n * i)) & ((1 << n) - 1))
            allr.add(tuple(rook_vec(n, f)))
        assert all(board_search(n, r) for r in allr)
    print('  doubly-lexical search finds all rook vectors of all n x n boards, n<=4 (6, 24, 142 vectors)')
    res = {}
    for n in range(1, 7):
        pairs = list(itertools.combinations(range(n), 2)); vecs = {}
        for m in range(1 << len(pairs)):
            adj = [0] * n; E = []
            for b, (u, v) in enumerate(pairs):
                if m >> b & 1: adj[u] |= 1 << v; adj[v] |= 1 << u; E.append((u, v))
            a = tuple(stable_partition_counts(n, adj))
            vecs.setdefault(a, E)
        # Delta(D;x) = C(D;x,1) = sum_i r_B(n-i) x^(i falling);  chi(G;x) = sum_i a_i x^(i falling)
        fails = [(E, [a[n - k] for k in range(n + 1)]) for a, E in vecs.items()
                 if not board_search(n, [a[n - k] for k in range(n + 1)])]
        res[n] = (len(vecs), fails)
    assert [res[n][0] for n in range(1, 7)] == [1, 2, 4, 9, 23, 73]
    assert all(not res[n][1] for n in range(1, 6))
    F = res[6][1]
    assert sorted(tuple(t) for _, t in F) == sorted([(1, 9, 20, 10, 1, 0, 0), (1, 7, 11, 2, 0, 0, 0), (1, 6, 8, 1, 0, 0, 0)])
    print('  distinct chromatic polynomials n=1..6: 1,2,4,9,23,73; non-drop: none for n<=5, exactly 3 at n=6:')
    for E, t in F: print(f'     {len(E)} edges {E}  needed rook vector {t}')

# ================================================================ #129 / #133
def pow_terms(A, s, X):
    t = []
    for a in A:
        p = a ** s
        while p <= X: t.append(p); p *= a
    return sorted(t)
def missing(A, s, X):
    bits = 1
    for x in pow_terms(A, s, X): bits |= bits << x
    return [n for n in range(X + 1) if not (bits >> n) & 1]
def sweep_certificate(A, s, L, B):
    """Prove every n >= L is a sum of distinct terms of Pow(A;s), assuming delta = sum 1/(a-1) - 1 > 0.
    Invariant: subset sums of the first j terms contain [L, S_j - L]. Base checked by bitset on terms <= B.
    Step: t_{j+1} <= S_j - 2L + 1 keeps the invariant.  Beyond T0 = (C + 2L - 1)/delta it holds automatically,
    since S_j >= sum_{a} (t - a^s)/(a-1) = (1+delta) t - C  (C = sum a^s/(a-1))."""
    delta = sum(Fraction(1, a - 1) for a in A) - 1
    assert delta > 0
    C = sum(Fraction(a ** s, a - 1) for a in A)
    T0 = (C + 2 * L - 1) / delta
    base = [x for x in pow_terms(A, s, B)]
    bits = 1
    for x in base: bits |= bits << x
    S = sum(base)
    assert S - L >= L and all((bits >> n) & 1 for n in range(L, S - L + 1)), 'base interval'
    terms = pow_terms(A, s, int(T0) * 4 + 10 * B)
    rest = terms[len(base):]
    for t in rest:
        if t > T0: break
        assert t <= S - 2 * L + 1, ('sweep fails', t)
        S += t
    return float(T0)
def check_129_133():
    print('#133  1996_05 largest missing integers (p.137)')
    X = 10 ** 6 if SLOW else 2 * 10 ** 5
    printed = {(3, 4, 7): 581, (3, 5, 7, 13): 111, (3, 6, 7, 13, 21): 16, (3, 4, 5): 78}
    for A, p in printed.items():
        m = missing(A, 1, X)
        rep_printed = p not in m
        print(f'  {A}: sum 1/(a-1) = {sum(Fraction(1, a - 1) for a in A)}, largest missing <= {X}: {m[-1]}'
              f' (printed {p}; printed value representable: {rep_printed})')
    assert missing((3, 5, 7, 13), 1, 200)[-1] == 112 and 111 not in missing((3, 5, 7, 13), 1, 200)
    assert missing((3, 6, 7, 13, 21), 1, 200)[-1] == 17 and 16 not in missing((3, 6, 7, 13, 21), 1, 200)
    assert missing((3, 4, 5), 1, 200)[-1] == 79 and 78 not in missing((3, 4, 5), 1, 200)
    assert missing((3, 4, 7), 1, 5000)[-1] == 581
    print('#129  sweep certificates (sum 1/(a-1) > 1 only)')
    for A, s, B in [((3, 4, 5), 1, 10 ** 4), ((3, 4, 5), 2, 10 ** 6), ((2, 3, 5), 2, 10 ** 4)]:
        m = missing(A, s, B)
        L = m[-1] + 1
        T0 = sweep_certificate(A, s, L, B)
        print(f'  Pow({A};{s}) complete; largest missing = {m[-1]} (sweep closed by T0 = {T0:.0f})')

# ================================================================ #130
def check_130():
    print('#130  knapsack fibres a=(3,4,5): two-term moves g_ij vs Graver basis')
    a = (3, 4, 5); n = 3; A = sum(a)
    # Graver basis: conformally minimal nonzero kernel vectors (box |x_i| <= max a)
    M = max(a)
    ker = [v for v in itertools.product(range(-M, M + 1), repeat=n) if any(v) and sum(x * y for x, y in zip(v, a)) == 0]
    def conf_le(u, v): return all((x == 0 or (x * y > 0 and abs(x) <= abs(y))) for x, y in zip(u, v))
    G = [v for v in ker if not any(u != v and conf_le(u, v) for u in ker)]
    K = []
    for i in range(n):
        for j in range(n):
            if i != j:
                g = [0] * n; g[i] = a[j]; g[j] = -a[i]
                gg = math.gcd(a[i], a[j]); K.append(tuple(x for x in g))
    def fibre(T): return [v for v in itertools.product(*[range(T // x + 1) for x in a]) if sum(p * q for p, q in zip(v, a)) == T]
    def connected(F, moves):
        Fs = set(F); seen = {F[0]}; st = [F[0]]
        while st:
            v = st.pop()
            for g in moves:
                w = tuple(x + y for x, y in zip(v, g))
                if w in Fs and w not in seen: seen.add(w); st.append(w)
        return len(seen) == len(F)
    discK = [T for T in range(1, 2 * A * M + 1) if len(fibre(T)) > 1 and not connected(fibre(T), K)]
    assert all(connected(fibre(T), G) for T in range(1, 2 * A * M + 1) if fibre(T))
    print(f'  primitive kernel vectors in the box |x_i|<=5: {len(G)} (max 1-norm {max(sum(map(abs, g)) for g in G)}); connects every fibre T<=120;'
          f' g_ij moves disconnect {len(discK)} fibres, largest T = {max(discK)} (paper needs T > 2A max a = 120)')

if __name__ == '__main__':
    check_118(); check_119(); check_125(); check_128(); check_129_133(); check_130()
    print(f'V-05 checks: ALL PASSED ({time.time() - T0:.1f} s{", slow" if SLOW else ""})')
