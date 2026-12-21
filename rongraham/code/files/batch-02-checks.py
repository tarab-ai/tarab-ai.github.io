#!/usr/bin/env python3
"""Reader computations behind the [reader-computation] tags in batch 02.

Pure standard library.  Each section prints what the notes claim.  Nothing here
is a proof of anything except the finite statements.  Run all sections with

    python3 batch-02-checks.py

or selected ones with e.g.  python3 batch-02-checks.py TM 1966_01
(section names: TM 1965_01 1966_01 1966_02 1966_03 1966_04 1967_01 1967_02 1968_01 1968_02).
The whole file takes about 80 seconds.  One slow extra: `1966_01 1966_01_long` extends the
count of non-admissible multiplicity vectors to m = 18 (about two more minutes).
"""
import itertools, math, random, sys
from fractions import Fraction as Fr
from math import comb, factorial, gcd, sqrt

WANT = set(sys.argv[1:])


def section(name):
    return not WANT or name in WANT


# =============================================================== TM_transpositions
def tm_A(n, _cache={}):
    """A_n as a list of length n!, from the recursive definition on memo p.6."""
    if n in _cache:
        return _cache[n]
    if n == 3:
        A = [1 if k % 2 else 2 for k in range(6)]
    else:
        m = n - 1                      # the memo's formula gives A_{m+1} from A_m
        Am, fm, fm1 = tm_A(m), factorial(m), factorial(m - 1)
        star = fm + fm1
        A = []
        for k in range(factorial(n)):
            ks = (k - m) % star
            q = (k - m) // star        # floor
            if ks == 0 or ks == fm:
                A.append(m)
            elif ks < fm:
                A.append(Am[(fm1 * q + m - ks) % fm])
            else:
                A.append(Am[(fm1 * q + m + ks) % fm])
    _cache[n] = A
    return A


def tm_B(n):
    """The arrangements B_n(0), B_n(1), ... obtained from A_n, plus the closing one."""
    cur = list(range(1, n + 1))
    out = [tuple(cur)]
    for a in tm_A(n):
        cur[a - 1], cur[a] = cur[a], cur[a - 1]
        out.append(tuple(cur))
    return out


if section("TM"):
    print("== TM_transpositions (Goldstein-Graham memo, 9 June 1964)")
    A4 = [2,3,2,3,2,1,2,1,2,3,2,3,2,1,2,1,2,3,2,3,2,1,2,1]
    A5 = [2,3,2,3,4,3,2,3,2,1,2,1,2,3,2,3,2,1,2,1,
          2,3,2,3,2,1,2,1,4,1,2,1,2,3,4,3,2,1,2,1,
          2,3,2,3,2,1,2,1,2,3,2,3,2,1,2,1,2,3,4,3,
          2,1,2,1,4,1,2,1,2,3,2,3,2,1,2,1,2,3,2,3,
          2,1,2,1,2,3,2,3,4,3,2,3,2,1,4,1,2,3,2,3,
          2,1,2,1,2,3,2,3,2,1,2,1,2,3,2,3,2,1,4,1]
    print("  formula reproduces printed A_4:", tm_A(4) == A4, "  printed A_5:", tm_A(5) == A5)
    print("  A_5(97) =", tm_A(5)[97], " A_4(19) =", tm_A(4)[19])
    for n in range(3, 9):
        B = tm_B(n)
        ok = len(set(B[:-1])) == factorial(n) and B[-1] == B[0]
        A = tm_A(n)
        print("  n=%d: all %d arrangements once and cycle closes: %s; occurrences of position j=1..%d: %s"
              % (n, factorial(n), ok, n - 1, [A.count(j) for j in range(1, n)]))
    # the splice points r = n + j(n-1)!, 0 <= j < n
    for n in range(4, 8):
        A, B, f1 = tm_A(n), tm_B(n), factorial(n - 1)
        rs = [(n + j * f1) % factorial(n) for j in range(n)]
        cond = all(A[r] < n - 1 and B[r][-1] == B[r + 1][-1] for r in rs)
        finals = sorted(B[r][-1] for r in rs)
        print("  n=%d: splice points r=n+j(n-1)!: A_n(r)<n-1 and same final symbol: %s; final symbols %s"
              % (n, cond, finals))

    # Which reading of 'applying the A_n sequence backwards' closes the detour?
    def detour(n, r, start_shift):
        """Insert n+1 before the last symbol of B_n(r), then apply A_n(r-start_shift-j), j=0..n!-2."""
        A, B, f = tm_A(n), tm_B(n), factorial(n)
        cur = list(B[r][:-1]) + [n + 1, B[r][-1]]
        seen = {tuple(cur)}
        for j in range(f - 1):
            a = A[(r - start_shift - j) % f]
            cur[a - 1], cur[a] = cur[a], cur[a - 1]
            seen.add(tuple(cur))
        want = list(B[(r + 1) % f][:-1]) + [n + 1, B[(r + 1) % f][-1]]
        return cur == want, len(seen) == f
    for n in (3, 4, 5):
        f1 = factorial(n - 1)
        r = (n + f1) % factorial(n)
        print("  n=%d, r=%d: detour as worded on p.3 (start with A_n(r)) ends at j_1..j_{n-1}(n+1)k: %s;"
              " starting with A_n(r-1) instead: %s (all n! arrangements visited: %s)"
              % (n, r, detour(n, r, 0)[0], detour(n, r, 1)[0], detour(n, r, 1)[1]))

    # block structure claimed on p.4 for A_n: (Y_1, n-1, X, n-1, Y_2, n-1, X, ..., n-1, Y_n)
    def blocks(n):
        A = tm_A(n)
        pos = [i for i, a in enumerate(A) if a == n - 1]
        lens = [pos[0]] + [pos[i + 1] - pos[i] - 1 for i in range(len(pos) - 1)] + [len(A) - 1 - pos[-1]]
        return pos, lens
    for n in (4, 5, 6, 7):
        pos, lens = blocks(n)
        print("  n=%d: %d entries equal n-1; block lengths between them: %s  (claimed |X|=%d, |Y|=%d, |Y_1|+|Y_n|=%d)"
              % (n, len(pos), lens, factorial(n - 1) - 1, factorial(n - 2) - 1, factorial(n - 2) - 1))

    # comparison with plain changes (Steinhaus-Johnson-Trotter)
    def sjt(n):
        perm, dirs, out = list(range(1, n + 1)), [-1] * n, []
        while True:
            mob = -1
            for i in range(n):
                j = i + dirs[i]
                if 0 <= j < n and perm[j] < perm[i] and (mob < 0 or perm[i] > perm[mob]):
                    mob = i
            if mob < 0:
                return out
            j = mob + dirs[mob]
            v = perm[mob]
            perm[mob], perm[j] = perm[j], perm[mob]
            dirs[mob], dirs[j] = dirs[j], dirs[mob]
            out.append(min(mob, j) + 1)
            for i in range(n):
                if perm[i] > v:
                    dirs[i] = -dirs[i]
    for n in (4, 5, 6):
        s = sjt(n)
        print("  plain changes n=%d: occurrences of position j: %s" % (n, [s.count(j) for j in range(1, n)]))


# =============================================================== 1965_01 lattice-periodic
def rank_fr(rows):
    """Rank over Q of a list of integer/Fraction rows (exact)."""
    rows = [[Fr(x) for x in r] for r in rows]
    rk, ncol = 0, len(rows[0]) if rows else 0
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        pr = rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i][c] != 0:
                f = rows[i][c] / pr[c]
                rows[i] = [a - f * b for a, b in zip(rows[i], pr)]
        rk += 1
    return rk


def odd_part(a):
    while a % 2 == 0:
        a //= 2
    return a


if section("1965_01"):
    print("== 1965_01 lattice-periodic functions")

    def prim1(x, c, P):
        """One period (length P, with 2x | P) of the 1-D primitive function (-1)^a at z = a x + c."""
        return [(-1) ** ((z - c) // x) if (z - c) % x == 0 else 0 for z in range(P)]

    # dimension of the span of primitive functions of period dividing P, and of its period-p part
    for p in (2, 3, 4, 6, 8, 10, 12):
        P = 4 * p
        rows = [prim1(x, c, P) for x in range(1, P // 2 + 1) if P % (2 * x) == 0 for c in range(2 * x)]
        rkP = rank_fr(rows)
        # period-p functions inside the span: dim(span ∩ V_p) = rk(span) + p - rk(span + V_p)
        Vp = [[1 if z % p == j else 0 for z in range(P)] for j in range(p)]
        inter = rkP + p - rank_fr(rows + Vp)
        print("  period p=%2d: dim(G ∩ F_p) = %d (theorem: p - O(p) = %d);  span inside period %d has dim %d (= %d - O(%d) = %d)"
              % (p, inter, p - odd_part(p), P, rkP, P, P, P - odd_part(P)))
    # worked examples
    g = [0, 1, 2, -3]
    g1, g2, g3 = prim1(2, 0, 4), prim1(2, 1, 4), prim1(1, 0, 4)
    print("  g=(0,1,2,-3) = -g1+2g2+g3:", [-a + 2 * b + c for a, b, c in zip(g1, g2, g3)] == g)
    h = [1, 3, -2, -1, -3, 2]
    h1, h2, h3 = prim1(3, 0, 6), prim1(3, 1, 6), prim1(3, 2, 6)
    print("  h=(1,3,-2,-1,-3,2) = h1+3h2-2h3:", [a + 3 * b - 2 * c for a, b, c in zip(h1, h2, h3)] == h)
    P = 12
    rows = [prim1(x, c, P) for x in range(1, P // 2 + 1) if P % (2 * x) == 0 for c in range(2 * x)]
    bad = [1, -1, 0] * 4
    print("  (1,-1,0) periodic: in span of primitives of period | 12?", rank_fr(rows + [bad]) == rank_fr(rows))
    # the period-8 example of p.1199-1200 (pi kept symbolic as a second coordinate: value = a + b*pi)
    def hh(k, r):          # h((z-k)/r), h(z) = (-1)^z, as a period-8 vector
        return [(-1) ** ((z - k) // r) if (z - k) % r == 0 else 0 for z in range(8)]
    coef = [((Fr(1, 4), 0), hh(0, 4)), ((Fr(1, 2), Fr(1, 2)), hh(1, 4)), ((Fr(-11, 4), 0), hh(2, 4)),
            ((0, Fr(1, 2)), hh(3, 4)), ((Fr(3, 2), 0), hh(0, 2)), ((Fr(3, 4), Fr(-1, 2)), hh(1, 2)),
            ((Fr(-3, 4), 0), hh(0, 1))]
    tot = [(sum(c[0] * v[z] for c, v in coef), sum(c[1] * v[z] for c, v in coef)) for z in range(8)]
    target = [(1, 0), (2, 0), (-5, 0), (0, 1), (Fr(1, 2), 0), (1, -1), (Fr(1, 2), 0), (0, 0)]
    print("  period-8 example (1,2,-5,pi,1/2,1-pi,1/2,0) reproduced by the printed coefficients:", tot == target)

    # ----- n dimensions: Graham's basis for period 2e
    def Bmat(kappa, nu):
        k = nu - kappa + 1
        C = [[1 if (i == 0 or i != j) else -1 for j in range(k)] for i in range(k)]
        d = kappa - 1
        Dm = [[0 if i + j + 2 <= d else 1 for j in range(d)] for i in range(d)]
        rows = [[0] * d + C[i] for i in range(k)] + [Dm[i] + [0] * k for i in range(d)]
        return rows

    def lattice_fn(rows, nu, shift=None):
        """Values on {0,1}^nu of f(z) = (-1)^{sum a} if z - shift = sum a_i rows_i, else 0 (brute force over small a)."""
        shift = shift or (0,) * nu
        vals, R = {}, range(-3, 4)
        for a in itertools.product(R, repeat=nu):
            z = tuple(sum(a[i] * rows[i][j] for i in range(nu)) + shift[j] for j in range(nu))
            if all(0 <= t <= 1 for t in z):
                s = (-1) ** (sum(a) % 2)
                assert vals.get(z, s) == s, "not well defined"
                vals[z] = s
        return [vals.get(z, 0) for z in itertools.product((0, 1), repeat=nu)]

    for nu in (2, 3, 4):
        fam = []
        supp_ok = True
        for kappa in range(1, nu + 1):
            rows = Bmat(kappa, nu)
            f0 = lattice_fn(rows, nu)
            pts = [z for z, v in zip(itertools.product((0, 1), repeat=nu), f0) if v]
            supp_ok &= len(pts) == 2 ** kappa and all(len(set(z[kappa - 1:])) == 1 for z in pts)
            for dd in itertools.product((0, 1), repeat=nu - kappa):
                a = (0,) * kappa + dd
                fam.append(lattice_fn(rows, nu, a))
        gram_ok = all((sum(x * y for x, y in zip(fam[i], fam[j])) == 0) for i in range(len(fam)) for j in range(i))
        print("  nu=%d: %d functions f_{kappa,a}; supports have 2^kappa points (c_1..c_{kappa-1},c_0,..,c_0): %s; pairwise orthogonal: %s; all mean zero: %s"
              % (nu, len(fam), supp_ok, gram_ok, all(sum(f) == 0 for f in fam)))
    # KTaO3
    cube = list(itertools.product((0, 1), repeat=3))
    # Fig. 2 of the paper: +1 at (0,0,1), +5 at (1,1,0), -2 at (1,1,1), (1,0,0), (0,1,0), 0 elsewhere
    fig2 = {(0, 0, 1): 1, (1, 1, 0): 5, (1, 1, 1): -2, (1, 0, 0): -2, (0, 1, 0): -2}
    f = [fig2.get(z, 0) for z in cube]
    B1, B2, B3 = Bmat(1, 3), Bmat(2, 3), Bmat(3, 3)
    print("  B_1,B_2,B_3 (nu=3):", B1, B2, B3)
    terms = [(1, B1, (0, 0, 0)), (-1, B1, (1, 0, 0)), (-1, B1, (0, 1, 0)), (2, B1, (1, 1, 0)),
             (-2, B2, (0, 1, 0)), (-1, B3, (0, 0, 0))]
    tot = [0] * 8
    for c, B, a in terms:
        v = lattice_fn(B, 3, a)
        tot = [t + c * x for t, x in zip(tot, v)]
    print("  KTaO3: f = f1,(000) - f1,(100) - f1,(010) + 2 f1,(110) - 2 f2,(010) - f3,(000):", tot == f, " f =", f)

    # ----- 2-D check of the character reformulation: rank of primitives with period m
    def subgroups(m1, m2):
        els = [(a, b) for a in range(m1) for b in range(m2)]
        subs = set()
        for g1 in els:
            for g2 in els:
                H = {(0, 0)}
                frontier = [(0, 0)]
                while frontier:
                    x = frontier.pop()
                    for g in (g1, g2):
                        y = ((x[0] + g[0]) % m1, (x[1] + g[1]) % m2)
                        if y not in H:
                            H.add(y)
                            frontier.append(y)
                subs.add(frozenset(H))
        return subs

    def prim_rank_2d(m1, m2):
        els = [(a, b) for a in range(m1) for b in range(m2)]
        idx = {e: i for i, e in enumerate(els)}
        rows = []
        for H in subgroups(m1, m2):
            Hl = sorted(H)
            # index-2 subgroups K of H  <->  sign characters sigma
            for K in subgroups(m1, m2):
                if K < H and 2 * len(K) == len(H):
                    for a in els:
                        r = [0] * len(els)
                        for hh_ in Hl:
                            z = ((hh_[0] + a[0]) % m1, (hh_[1] + a[1]) % m2)
                            r[idx[z]] = 1 if hh_ in K else -1
                        rows.append(r)
        # dedupe
        rows = [list(t) for t in {tuple(r) for r in rows}]
        return rank_fr(rows) if rows else 0
    for m in ((2, 2), (2, 3), (4, 2), (3, 3), (6, 2), (4, 4), (6, 3)):
        pred = m[0] * m[1] - odd_part(m[0]) * odd_part(m[1])
        print("  m=%s: rank of primitive functions of period m = %d; theorem: prod m - prod O(m) = %d"
              % (m, prim_rank_2d(*m), pred))


# =============================================================== 1966_01 conjugate partitions
def gale_ryser(r, c):
    """Is there a 0/1 matrix with row sums r and column sums c?"""
    if sum(r) != sum(c):
        return False
    r = sorted(r, reverse=True)
    c = sorted(c, reverse=True)
    acc = 0
    for k in range(1, len(r) + 1):
        acc += r[k - 1]
        if acc > sum(min(cj, k) for cj in c):
            return False
    return True


def mult_vectors(m):
    """All (n_1..n_m) with 1 <= n_j <= floor(m/j), as lists of block sizes j*n_j."""
    return [tuple((j + 1) * a for j, a in enumerate(v))
            for v in itertools.product(*[range(1, m // j + 1) for j in range(1, m + 1)])]


def A_tri(m):
    return m * (m + 1) // 2


def J_fn(m):
    return sum(j * (m // j) for j in range(1, m + 1))


if section("1966_01"):
    print("== 1966_01 conjugate partitions of a finite set")
    # (a) straight from the definition, n <= 7
    def set_partitions(n):
        def rec(i, blocks):
            if i == n:
                yield [list(b) for b in blocks]
                return
            for b in blocks:
                b.append(i)
                yield from rec(i + 1, blocks)
                b.pop()
            blocks.append([i])
            yield from rec(i + 1, blocks)
            blocks.pop()
        yield from rec(0, [])
    for n in range(1, 8):
        sig = []
        for P in set_partitions(n):
            s = [0] * n
            for b in P:
                for x in b:
                    s[x] = len(b)
            sig.append(tuple(s))
        sig = list(set(sig))
        found = any(len(set(zip(a, b))) == n for a in sig for b in sig)
        print("  n=%d: conjugate pair exists (brute force over all pairs of set partitions): %s" % (n, found))
    # (b) matrix reformulation: a conjugate pair with largest block m  <=>  an m x m 0/1 matrix whose i-th row
    #     sum and i-th column sum are positive multiples of i.  Existence for each (m, n) by Gale-Ryser.
    reach = {}
    for m in range(1, 13):
        vecs = mult_vectors(m)
        bysum = {}
        for v in vecs:
            bysum.setdefault(sum(v), []).append(v)
        ok = set()
        for n, vs in bysum.items():
            if any(gale_ryser(r, c) for r in vs for c in vs):
                ok.add(n)
        reach[m] = ok
        full = set(range(A_tri(m), J_fn(m) + 1))
        print("  m=%2d: A(m)=%3d, J(m)=%3d; n in [A,J] with an admissible partition having largest block m: %s"
              % (m, A_tri(m), J_fn(m), "ALL" if ok == full else "missing %s" % sorted(full - ok)))
    alln = set().union(*reach.values())
    print("  n <= 78 with no conjugate partitions at all:", [n for n in range(1, 79) if n not in alln])
    print("  J(m), m=1..15:", [J_fn(m) for m in range(1, 16)], " pi^2/12*m^2 at m=15: %.1f" % (math.pi ** 2 / 12 * 225))
    # (c) the n=28 example: row sums (1,6,6,4,5,6)
    r = (1, 6, 6, 4, 5, 6)
    cands = [c for c in mult_vectors(6) if sum(c) == 28]
    print("  n=28, P with (n_1..n_6)=(1,3,2,1,1,1): admissible? %s  (column-sum candidates tried: %d)"
          % (any(gale_ryser(r, c) for c in cands), len(cands)))
    # how many multiplicity vectors with 1 <= n_j <= [m/j] are NOT admissible
    # m <= 17 takes a few seconds; add the argument 1966_01_long for m = 18 (about 2 minutes)
    for m in range(2, 19 if "1966_01_long" in WANT else 18):
        vecs = mult_vectors(m)
        bysum = {}
        for v in vecs:
            bysum.setdefault(sum(v), []).append(v)
        bad = [v for v in vecs if not gale_ryser(v, v) and not any(gale_ryser(v, c) for c in bysum[sum(v)])]
        print("  m=%2d: %d of %d multiplicity vectors (1 <= n_j <= [m/j]) are not admissible%s"
              % (m, len(bad), len(vecs),
                 "" if not bad else ": (n, (n_1..n_m)) = %s" % [(sum(b), tuple(x // (i + 1) for i, x in enumerate(b))) for b in bad]))
    # sanity check of the Gale-Ryser test: build an actual matrix (Ryser's greedy) and actual partitions
    def realize(r, c):
        rem = list(c)
        M = []
        for ri in r:
            cols = sorted(range(len(c)), key=lambda j: -rem[j])[:ri]
            row = [0] * len(c)
            for j in cols:
                row[j] = 1
                rem[j] -= 1
            M.append(row)
        return M if all(x == 0 for x in rem) else None
    v13 = next(v for v in mult_vectors(5) if sum(v) == 18 and gale_ryser(v, v))
    order = sorted(range(5), key=lambda i: -v13[i])
    M = realize([v13[i] for i in order], [v13[i] for i in order])
    cells = [(order[i] + 1, order[j] + 1) for i in range(5) for j in range(5) if M[i][j]]
    print("  example n=18, m=5, block-size totals %s: realised by %d cells with distinct (f,f') pairs; row i count divisible by i: %s"
          % (v13, len(set(cells)), all(sum(1 for a, b in cells if a == i) % i == 0 and sum(1 for a, b in cells if b == i) % i == 0 for i in range(1, 6))))
    # (d) larger m: symmetric search r = c (sufficient, not necessary)
    random.seed(1)
    for m in range(13, 41):
        need = set(range(A_tri(m), J_fn(m) + 1))
        caps = [m // j for j in range(1, m + 1)]
        got = set()
        # greedy families: raise multiplicities in a random order, test r=c at every step
        for trial in range(400):
            v = [1] * m
            order = [j for j in range(m) for _ in range(caps[j] - 1)]
            random.shuffle(order)
            if trial == 0:
                order.sort()
            if trial == 1:
                order.sort(reverse=True)
            for j in [None] + order:
                if j is not None:
                    v[j] += 1
                n = sum((i + 1) * a for i, a in enumerate(v))
                if n not in got:
                    r_ = [(i + 1) * a for i, a in enumerate(v)]
                    if gale_ryser(r_, r_):
                        got.add(n)
            if got >= need:
                break
        print("  m=%2d: [A,J]=[%d,%d]; covered by symmetric (r=c) examples: %s"
              % (m, A_tri(m), J_fn(m), "ALL" if got >= need else "missing %s" % sorted(need - got)[:12]))


# =============================================================== 1966_02 difference-set cyclic codes
def digits(u, p):
    out = []
    while u:
        out.append(u % p)
        u //= p
    return out


def binom_nonzero_mod_p(a, b, p):
    """Lucas: C(a,b) != 0 mod p iff every base-p digit of b is <= that of a."""
    while b:
        if b % p > a % p:
            return False
        a //= p
        b //= p
    return True


def gf_tables(p, e):
    """GF(p^e): exp/log tables for a primitive element, elements coded as integers in base p."""
    q = p ** e

    def add(a, b):
        s, mul = 0, 1
        while a or b:
            s += ((a % p + b % p) % p) * mul
            a //= p
            b //= p
            mul *= p
        return s
    for poly in itertools.product(range(p), repeat=e):     # x^e = sum poly[i] x^i
        if poly[0] == 0:
            continue
        exp, cur = [], [1] + [0] * (e - 1)
        seen = set()
        for _ in range(q - 1):
            code = sum(c * p ** i for i, c in enumerate(cur))
            if code in seen:
                break
            seen.add(code)
            exp.append(code)
            top = cur[-1]
            cur = [0] + cur[:-1]
            cur = [(c + top * poly[i]) % p for i, c in enumerate(cur)]
        if len(exp) == q - 1 and cur == [1] + [0] * (e - 1):
            log = {c: i for i, c in enumerate(exp)}
            return exp, log, add
    raise ValueError


def singer(p, s):
    """Singer difference set mod n = q^2+q+1, q = p^s: exponents i with Tr_{q^3/q}(nu^i) = 0."""
    q = p ** s
    n = q * q + q + 1
    exp, log, add = gf_tables(p, 3 * s)
    N = q ** 3 - 1
    D = []
    for i in range(n):
        t = add(add(exp[i], exp[(i * q) % N]), exp[(i * q * q) % N])
        if t == 0:
            D.append(i)
    return n, D


def rank_mod_p(rows, p):
    rows = [r[:] for r in rows]
    rk = 0
    ncol = len(rows[0])
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] % p), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][c], -1, p)
        rows[rk] = [(x * inv) % p for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c] % p:
                f = rows[i][c]
                rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk


if section("1966_02"):
    print("== 1966_02 difference-set cyclic codes (Graham-MacWilliams)")
    for p, s in ((2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (3, 1), (3, 2), (3, 3), (5, 1), (5, 2), (7, 1)):
        q = p ** s
        r = q - 1
        cnt = sum(1 for t in range(1, q * q + q + 1)
                  if any(binom_nonzero_mod_p(t * r, j * r, p) for j in range(1, t)))
        w = p - 1
        cnt2 = sum(1 for t in range(1, q * q + q + 1) if sum(digits(t * r, p)) == 2 * s * w)
        print("  p=%d s=%d: #t with some C(tr,jr)!=0 mod p: %d; #t with D(tr)=2s(p-1): %d; C(p+1,2)^s = %d"
              % (p, s, cnt, cnt2, comb(p + 1, 2) ** s))
    for p, s in ((2, 1), (3, 1), (2, 2), (5, 1), (7, 1), (2, 3), (3, 2), (2, 4)):
        n, D = singer(p, s)
        q = p ** s
        diffs = sorted((a - b) % n for a in D for b in D if a != b)
        isds = diffs == list(range(1, n))
        M = [[1 if (j - i) % n in D else 0 for j in range(n)] for i in range(n)]
        print("  q=%d: n=%d, |D|=%d, perfect difference set: %s; rank over GF(%d) of the circulant = %d; C(p+1,2)^s+1 = %d"
              % (q, n, len(D), isds, p, rank_mod_p(M, p), comb(p + 1, 2) ** s + 1))
    D = [3, 6, 7, 12, 14]
    print("  appendix: {3,6,7,12,14} mod 21 a difference set:",
          sorted((a - b) % 21 for a in D for b in D if a != b) == list(range(1, 21)))
    ts = [t for t in range(1, 21) if sum(digits(3 * t, 2)) == 4]
    print("  appendix: t < 21 with binary digit sum of 3t equal to 4:", ts, " rank of that circulant over GF(2):",
          rank_mod_p([[1 if (j - i) % 21 in D else 0 for j in range(21)] for i in range(21)], 2))
    # range of the digit sum D(tr) (Lemma 5: s(p-1) <= D(tr) <= 2s(p-1) for 1 <= t < n)
    for p, s in ((2, 3), (3, 2), (5, 1)):
        q = p ** s
        vals = sorted({sum(digits(t * (q - 1), p)) for t in range(1, q * q + q + 1)})
        print("  p=%d s=%d: values of D(tr), 1<=t<n: %s (s(p-1)=%d)" % (p, s, vals, s * (p - 1)))


# =============================================================== 1966_03 Graham-Riordan recurrence
def C(a, b):
    """Binomial coefficient with the paper's convention: 0 if a<0, b<0 or a<b."""
    return comb(a, b) if a >= 0 and 0 <= b <= a else 0


if section("1966_03"):
    print("== 1966_03 the recurrence x_nm = sum_k x_mk C(n+k,2m)")
    N = 14
    ok1 = all(C(n, m) ** 2 == sum(C(m, k) ** 2 * C(n + k, 2 * m) for k in range(m + 1))
              for n in range(N) for m in range(n + 1))
    ok2 = all(C(m, p) * C(n, q) == sum(C(n - m + p, p - k) * C(m - n + q, k) * C(n + k, p + q) for k in range(0, p + q + 2))
              for n in range(9) for m in range(9) for p in range(m + 1) for q in range(n + 1))
    print("  (1) Shoo/Turan identity:", ok1, "  (2) Nanjundiah, 0<=m,n<9 (paper's zero convention):", ok2)
    ok2b = all(C(m, p) * C(n, q) == sum(C(n - m + p, p - k) * C(m - n + q, k) * C(n + k, p + q) for k in range(0, p + q + 2))
               for n in range(9) for m in range(n + 1) for p in range(m + 1) for q in range(n + 1)
               if m - n + q >= 0)
    print("      ... restricted to m<=n and m-n+q>=0:", ok2b)

    def G(a, b):
        """Generalized binomial: a(a-1)...(a-b+1)/b! for b>=0 (any integer a), 0 for b<0."""
        if b < 0:
            return 0
        num = 1
        for i in range(b):
            num *= a - i
        return Fr(num, factorial(b))
    ok2c = all(G(m, p) * G(n, q) == sum(G(n - m + p, p - k) * G(m - n + q, k) * G(n + k, p + q) for k in range(0, p + q + 2))
               for n in range(9) for m in range(9) for p in range(m + 1) for q in range(n + 1))
    print("      ... all 0<=m,n<9 with generalized binomials (negative upper index allowed):", ok2c)

    def r_(n, m):
        return Fr(C(n, m) * C(n - 1, m), m + 1)
    print("  Runyon numbers r_nm = C(n,m)C(n-1,m)/(m+1), rows n=1..6:",
          [[int(r_(n, m)) for m in range(n)] for n in range(1, 7)])
    print("  printed first form C(n-m,m)C(n+1,m+1)/(n+1) equals it for all 1<=n<10?",
          all(Fr(C(n - m, m) * C(n + 1, m + 1), n + 1) == r_(n, m) for n in range(1, 10) for m in range(n)),
          "; with C(n-1,m) instead:",
          all(Fr(C(n - 1, m) * C(n + 1, m + 1), n + 1) == r_(n, m) for n in range(1, 10) for m in range(n)))
    print("  (3) r_nm = sum_k r_mk C(n+k,2m) (taking r_mm := delta_m0):",
          all(r_(n, m) == sum((r_(m, k) if k < m else (1 if m == 0 else 0)) * C(n + k, 2 * m) for k in range(m + 1))
              for n in range(1, N) for m in range(n)))
    # the theorem: solve the recurrence from a random diagonal and compare with (5)
    random.seed(2)
    diag = [Fr(random.randint(-9, 9), random.randint(1, 5)) for _ in range(N)]
    x = {}
    for n in range(N):
        x[n, n] = diag[n]
        for m in range(n):
            x[n, m] = sum(x[m, k] * C(n + k, 2 * m) for k in range(m + 1))
    ok5 = all(x[n, m] == sum(Fr(2 * k + 1, m + k + 1) * C(n + k, m + k) * C(n - 1 - k, m - k) * diag[k] for k in range(m + 1))
              for n in range(N) for m in range(n))
    print("  Theorem (5) against the recurrence with a random diagonal:", ok5)

    def solves(fn, dg):
        return all(fn(n, n) == dg(n) for n in range(N)) and \
            all(fn(n, m) == sum(fn(m, k) * C(n + k, 2 * m) for k in range(m + 1)) for n in range(N) for m in range(n))
    print("  C(n,m)^2 solves (4) with x_kk=1:", solves(lambda n, m: C(n, m) ** 2, lambda k: 1))
    print("  C(2n,2m)/(2m+1) solves (4) with x_kk=1/(2k+1):",
          solves(lambda n, m: Fr(C(2 * n, 2 * m), 2 * m + 1), lambda k: Fr(1, 2 * k + 1)))
    print("  C(2n,2m) = sum_k C(2m+1,2k+1) C(n+k,2m):",
          all(C(2 * n, 2 * m) == sum(C(2 * m + 1, 2 * k + 1) * C(n + k, 2 * m) for k in range(m + 1))
              for n in range(N) for m in range(n + 1)))
    print("  C(2n+1,2m) = sum_k C(2m+1,2k) C(n+k,2m)  [stated without proof]:",
          all(C(2 * n + 1, 2 * m) == sum(C(2 * m + 1, 2 * k) * C(n + k, 2 * m) for k in range(m + 1))
              for n in range(N) for m in range(n + 1)))
    print("  C(2n+1,2m) solves (4) with x_kk=2k+1:", solves(lambda n, m: C(2 * n + 1, 2 * m), lambda k: 2 * k + 1))
    print("  (C(2n+1,2m)-C(n,m)^2)/2 solves (4) with x_kk=k:",
          solves(lambda n, m: Fr(C(2 * n + 1, 2 * m) - C(n, m) ** 2, 2), lambda k: k))
    print("  C(n,m)^2 = sum_k (2k+1)/(m+k+1) C(n-1-k,m-k) C(n+k,m+k), m<n:",
          all(C(n, m) ** 2 == sum(Fr(2 * k + 1, m + k + 1) * C(n - 1 - k, m - k) * C(n + k, m + k) for k in range(m + 1))
              for n in range(N) for m in range(n)))
    # kernel X_k(n,m): first values, and X_0 = Runyon/Narayana
    def X(k, n, m):
        return Fr(2 * k + 1, m + k + 1) * C(n + k, m + k) * C(n - 1 - k, m - k)
    print("  X_0(n,m) = r_nm:", all(X(0, n, m) == r_(n, m) for n in range(1, N) for m in range(n)),
          "; all X_k(n,m) integers for n<14:", all(X(k, n, m).denominator == 1 for n in range(N) for m in range(n) for k in range(m + 1)))
    print("  row sums of the Runyon triangle:", [int(sum(r_(n, m) for m in range(n))) for n in range(1, 10)])


# =============================================================== 1966_04 list scheduling
def list_schedule(mu, preds, L, n):
    """Graham's model: n identical processors, priority list L, precedence 'preds', times mu. Returns (omega, start)."""
    m = len(mu)
    start, finish = {}, {}
    busy_until = [Fr(0)] * n          # processor i is free from this time on
    t = Fr(0)
    while len(start) < m:
        for i in range(n):
            if busy_until[i] <= t:
                for T in L:
                    if T not in start and all(q in finish and finish[q] <= t for q in preds.get(T, ())):
                        start[T] = t
                        finish[T] = t + mu[T]
                        busy_until[i] = finish[T]
                        break
        future = [f for f in finish.values() if f > t]
        if len(start) < m:
            t = min(future)
    return max(finish.values()) if finish else Fr(0), start


if section("1966_04"):
    print("== 1966_04 multiprocessing anomalies")
    # Example 1 (edges as read from the figure: T1->T2, T1->T3, T4->T3, T3->T5, T6->T7->T8)
    mu = {1: 4, 2: 3, 3: 1, 4: 5, 5: 3, 6: 2, 7: 2, 8: 3}
    pr = {2: [1], 3: [1, 4], 5: [3], 7: [6], 8: [7]}
    print("  Example 1: omega =", list_schedule(mu, pr, [3, 1, 2, 4, 6, 5, 7, 8], 3)[0], "(paper: 9)")
    mu = {1: 4, 2: 5, 3: 1, 4: 3, 5: 4}
    pr = {2: [1], 3: [1], 4: [1], 5: [2, 3, 4]}
    print("  Example 2: omega over all 120 lists:", {int(list_schedule(mu, pr, list(L), 4)[0]) for L in itertools.permutations(range(1, 6))}, "(paper: 13, independent of L)")
    mu = {1: 1, 2: 1, 3: 1, 4: 1, 5: 1, 6: 1, 7: 3}
    print("  Example 3: omega =", list_schedule(mu, {}, [1, 2, 3, 4, 5, 6, 7], 3)[0], " omega' =", list_schedule(mu, {}, [1, 2, 7, 3, 4, 5, 6], 3)[0], "(paper: 5, 3)")
    mu = {1: 1, 2: 1, 3: 2}
    print("  Example 4: omega =", list_schedule(mu, {}, [1, 3, 2], 2)[0], " omega' =", list_schedule(mu, {}, [1, 2, 3], 2)[0], "(paper: 2, 3)")
    eps = Fr(1, 1000)
    for n in (2, 3, 4, 7):
        # Example 5: L varied
        mu = {i: 1 for i in range(1, n)}
        mu.update({i: n - 1 for i in range(n, 2 * n - 1)})
        mu[2 * n - 1] = n
        L = list(range(1, n)) + [2 * n - 1] + list(range(n, 2 * n - 1))
        L2 = [1] + list(range(n, 2 * n - 1)) + list(range(2, n)) + [2 * n - 1]
        w, w2 = list_schedule(mu, {}, L, n)[0], list_schedule(mu, {}, L2, n)[0]
        ex5 = (w, w2)
        # Example 6: mu decreased
        mu = {i: 2 * eps for i in range(1, n + 1)}
        mu.update({i: 1 for i in range(n + 1, 2 * n + 1)})
        mu.update({i: n - 1 for i in range(2 * n + 1, 3 * n + 1)})
        mu2 = dict(mu)
        mu2.update({i: eps for i in range(1, n)})
        pr = {j: list(range(1, n + 1)) for j in range(n + 1, 2 * n + 1)}
        pr[2 * n + 1] = list(range(n + 1, 2 * n + 1))
        L = list(range(1, 3 * n + 1))
        ex6 = (list_schedule(mu, pr, L, n)[0], list_schedule(mu2, pr, L, n)[0])
        # Example 7: order relaxed
        last = n * (n - 1) + 2
        mu = {1: eps}
        mu.update({i: 1 for i in range(2, last)})
        mu[last] = n
        pr = {i: [1] for i in range(2, last)}
        L = list(range(1, last + 1))
        ex7 = (list_schedule(mu, pr, L, n)[0], list_schedule(mu, {}, L, n)[0])
        # Example 8, case 1: n -> n' = n + 2
        n2 = n + 2
        last = n * n2 - n2 + n + 2
        mu = {i: eps for i in range(1, n + 2)}
        mu.update({i: 1 for i in range(n + 2, last)})
        mu[last] = n2
        pr = {i: [n + 1] for i in range(n + 2, last)}
        pr[last] = [1]
        L = list(range(1, last + 1))
        ex8 = (list_schedule(mu, pr, L, n)[0], list_schedule(mu, pr, L, n2)[0])
        print("  n=%d: Ex.5 (omega,omega')=(%s,%s) [n, 2n-1];  Ex.6 = (%s,%s) [n+2e, 2n-1+e];  Ex.7 = (%s,%s) [n+e, 2n-1];"
              "  Ex.8 n'=%d: (%s,%s) [n'+2e, n'+n-1+e]"
              % (n, ex5[0], ex5[1], ex6[0] - 2 * eps, "%s+e" % (ex6[1] - eps), "%s+e" % (ex7[0] - eps), ex7[1],
                 n2, "%s+2e" % (ex8[0] - 2 * eps), "%s+e" % (ex8[1] - eps)))
    # Example 6 remark (p.1576): "omega' >= 2n-1+eps for any list L' which may be used"
    def ex6_prime(n):
        mu2 = {i: eps for i in range(1, n)}
        mu2[n] = 2 * eps
        mu2.update({i: 1 for i in range(n + 1, 2 * n + 1)})
        mu2.update({i: n - 1 for i in range(2 * n + 1, 3 * n + 1)})
        pr = {j: list(range(1, n + 1)) for j in range(n + 1, 2 * n + 1)}
        pr[2 * n + 1] = list(range(n + 1, 2 * n + 1))
        return mu2, pr
    mu2, pr = ex6_prime(2)
    ws = {list_schedule(mu2, pr, list(L), 2)[0] for L in itertools.permutations(range(1, 7))}
    print("  Example 6, n=2: set of omega' over all 720 lists:", sorted(map(str, ws)), " (2n-1+e = %s)" % (3 + eps))
    mu2, pr = ex6_prime(3)
    Lgood = [3, 8, 1, 2, 4, 5, 6, 7, 9]
    print("  Example 6, n=3: list (T3,T8,T1,T2,T4,T5,T6,T7,T9) gives omega' = %s, below 2n-1+e = %s"
          % (list_schedule(mu2, pr, Lgood, 3)[0], 5 + eps))
    random.seed(5)
    for n in (3, 4, 5):
        mu2, pr = ex6_prime(n)
        tasks = list(range(1, 3 * n + 1))
        best = min(list_schedule(mu2, pr, random.sample(tasks, len(tasks)), n)[0] for _ in range(3000))
        print("    n=%d: least omega' over 3000 random lists: %s  (2n-1+e = %s, n+1+2e = %s)" % (n, best, 2 * n - 1 + eps, n + 1 + 2 * eps))
    # random test of the Theorem and of the 'consolation' remark
    random.seed(3)
    worst, viol, consol_fail, start_order_fail, trials = Fr(0), 0, 0, 0, 0
    for _ in range(3000):
        m = random.randint(2, 7)
        mu = {i: Fr(random.randint(1, 9)) for i in range(m)}
        edges = [(i, j) for i in range(m) for j in range(i + 1, m) if random.random() < 0.3]
        pr = {}
        for i, j in edges:
            pr.setdefault(j, []).append(i)
        mu2 = {i: mu[i] - random.randint(0, int(mu[i]) - 1) * (random.random() < 0.5) for i in range(m)}
        pr2 = {}
        for i, j in edges:
            if random.random() < 0.6:
                pr2.setdefault(j, []).append(i)
        n, n2 = random.randint(1, 4), random.randint(1, 4)
        L, L2 = random.sample(range(m), m), random.sample(range(m), m)
        w, st = list_schedule(mu, pr, L, n)
        w2 = list_schedule(mu2, pr2, L2, n2)[0]
        ratio = w2 / w
        if ratio > 1 + Fr(n - 1, n2):
            viol += 1
        worst = max(worst, ratio / (1 + Fr(n - 1, n2)))
        if m <= 6 and n2 >= n:
            trials += 1
            best = min(list_schedule(mu, pr, list(Lp), n2)[0] for Lp in itertools.permutations(range(m)))
            consol_fail += best > w
            Ls = sorted(range(m), key=lambda T: (st[T], L.index(T)))
            start_order_fail += list_schedule(mu, pr, Ls, n2)[0] > w
    print("  3000 random instances: violations of omega'/omega <= 1+(n-1)/n': %d; max of ratio/bound: %.3f" % (viol, float(worst)))
    print("  'consolation' (n<=n', same mu and order): some list L' with omega'<=omega missing in %d of %d cases;"
          " the list 'tasks by start time in the old schedule' fails in %d" % (consol_fail, trials, start_order_fail))
    # the two bounds announced for later: longest-task-first with empty order, 4/3 - 1/(3n)
    random.seed(4)
    worst = {}
    for _ in range(4000):
        n = random.randint(2, 4)
        m = random.randint(n + 1, 8)
        mu = {i: Fr(random.randint(1, 12)) for i in range(m)}
        Ld = sorted(range(m), key=lambda T: -mu[T])
        w = list_schedule(mu, {}, Ld, n)[0]
        # optimum by brute force over assignments
        best = None
        for assign in itertools.product(range(n), repeat=m - 1):
            loads = [Fr(0)] * n
            loads[0] += mu[0]
            for T, pi in enumerate(assign, start=1):
                loads[pi] += mu[T]
            mk = max(loads)
            best = mk if best is None or mk < best else best
        worst[n] = max(worst.get(n, Fr(0)), w / best)
    print("  decreasing list, empty order, random instances: worst omega*/omega_0 found per n:",
          {n: "%.4f (bound 4/3-1/(3n) = %.4f)" % (float(v), 4 / 3 - 1 / (3 * n)) for n, v in sorted(worst.items())})
    for n in (2, 3, 4):
        # the classical tight instance: sizes 2n-1, 2n-1, 2n-2, 2n-2, ..., n+1, n+1, n, n, n
        sizes = [x for k in range(2 * n - 1, n, -1) for x in (k, k)] + [n, n, n]
        mu = {i: Fr(x) for i, x in enumerate(sizes)}
        w = list_schedule(mu, {}, list(range(len(sizes))), n)[0]
        print("    n=%d: sizes %s: decreasing list gives %s, optimum is %d, ratio %s = 4/3 - 1/(3n): %s"
              % (n, sizes, w, 3 * n, w / (3 * n), w / (3 * n) == Fr(4, 3) - Fr(1, 3 * n)))


# =============================================================== 1967_01 partitions of a triangle
if section("1967_01"):
    print("== 1967_01 partitions of an equilateral triangle")
    R3 = sqrt(3)
    APEX, VL, VR = (0.5, R3 / 2), (0.0, 0.0), (1.0, 0.0)

    def boundary(d):
        """Pieces of the boundary of T(d), counter-clockwise from the midpoint of the top arc.
        Each piece is (length, function s -> point)."""
        def seg(P, Q):
            L = math.dist(P, Q)
            return (L, lambda s, P=P, Q=Q, L=L: (P[0] + (Q[0] - P[0]) * s / L, P[1] + (Q[1] - P[1]) * s / L))

        def arc(Cn, a0, a1):          # centre Cn, radius d, from angle a0 to a1 (counter-clockwise about the triangle)
            L = abs(a1 - a0) * d
            sg = 1 if a1 > a0 else -1
            return (L, lambda s, Cn=Cn, a0=a0, sg=sg: (Cn[0] + d * math.cos(a0 + sg * s / d), Cn[1] + d * math.sin(a0 + sg * s / d)))
        pt = lambda V, ang: (V[0] + d * math.cos(ang), V[1] + d * math.sin(ang))
        r = math.radians
        pieces = [
            arc(APEX, r(270), r(240)),                 # half of the top arc, towards the left side
            seg(pt(APEX, r(240)), pt(VL, r(60))),      # left side
            arc(VL, r(60), r(0)),                      # arc at the left base vertex
            seg(pt(VL, 0.0), pt(VR, r(180))),          # base
            arc(VR, r(180), r(120)),                   # arc at the right base vertex
            seg(pt(VR, r(120)), pt(APEX, r(300))),     # right side
            arc(APEX, r(300), r(270)),                 # other half of the top arc
        ]
        return pieces

    def point(pieces, u):
        for L, f in pieces:
            if u <= L:
                return f(u)
            u -= L
        return pieces[-1][1](pieces[-1][0])

    def chain_gap(d, m, u0=0.0):
        """Start at arclength u0, mark off m chords of length d along the boundary; return perimeter - (arclength used)."""
        pieces = boundary(d)
        per = sum(L for L, _ in pieces)
        u = u0
        for _ in range(m):
            P = point(pieces, u % per)
            lo = u
            hi = u + d / 200
            while math.dist(point(pieces, hi % per), P) < d:
                lo, hi = hi, hi + d / 200
            for _ in range(60):
                mid = (lo + hi) / 2
                if math.dist(point(pieces, mid % per), P) < d:
                    lo = mid
                else:
                    hi = mid
            u = hi
        return per - (u - u0)

    def closing_d(m, lo, hi):
        flo = chain_gap(lo, m)
        for _ in range(60):
            mid = (lo + hi) / 2
            if (chain_gap(mid, m) > 0) == (flo > 0):
                lo = mid
            else:
                hi = mid
        return (lo + hi) / 2

    table = {
        1: 1.0, 2: 1.0, 3: 1 / R3, 4: 0.5, 5: 0.5, 6: 1 / (1 + R3), 7: 1 / (1 + R3),
        8: 2 / (1 + R3 + sqrt(6 * R3)), 9: 1 / 3, 10: 1 / (2 * R3),
        11: 3 / (3 * R3 + sqrt(24 + 6 * R3)), 12: 1 / (2 + R3),
        13: 3 / (3 + 3 * R3 + sqrt(24 - 6 * R3)), 15: 1 / (1 + 2 * R3),
    }
    for m, n in ((6, 10), (7, 11), (8, 13), (9, 15)):
        dd = closing_d(m, table[n] - 0.01, table[n] + 0.01)
        print("  inscribed %d-gon from an arc bisector closes at d = %.10f;  table d_%d = %.10f" % (m, dd, n, table[n]))
    print("  Table I as printed for n=11: 1/{3*sqrt3+sqrt(24+6*sqrt3)} = %.4f; text p.404-405: 3/{...} = %.4f (0.2712...)"
          % (1 / (3 * R3 + sqrt(24 + 6 * R3)), table[11]))
    # inscribed polygon lemma: for d = d_11, 7 chords starting off the arc bisector do not get around
    d11 = table[11]
    offs = [0.0, 0.002, 0.005, 0.01, 0.02, 0.04, 0.08, 0.12]
    print("  d=d_11: perimeter minus arclength covered by 7 chords of length d, start moved by x along the top arc:",
          ["x=%.3f: %.2e" % (x, chain_gap(d11, 7, x)) for x in offs])
    print("  n: d_n | 2/sqrt(6n) | hexagon bound 4/(sqrt(24n+3)-3sqrt3) | Lenz lower sqrt(sqrt3/(n pi)) | Lenz upper sqrt2/[sqrt n]")
    for n in sorted(table):
        hexb = 4 / (sqrt(24 * n + 3) - 3 * R3) if n > 1 else float("inf")
        print("   %2d: %.4f | %.4f | %.4f | %.4f | %.4f" % (n, table[n], 2 / sqrt(6 * n), hexb,
                                                         sqrt(R3 / (n * math.pi)), sqrt(2) / math.isqrt(n)))
    print("  d_n > 2/sqrt(6n) for all tabulated n:", all(table[n] > 2 / sqrt(6 * n) for n in table),
          "; ratio d_n*sqrt(6n)/2:", ["%d: %.3f" % (n, table[n] * sqrt(6 * n) / 2) for n in sorted(table)])
    print("  d_6 = d_7: 1-d = sqrt3*d  ->", 1 / (1 + R3), "; d_12 = 2 - sqrt3 =", 2 - R3, "= 1/(2+sqrt3) =", 1 / (2 + R3))
    print("  area of a regular hexagon of diameter 1 = 3*sqrt3/8 = %.4f; pi/4 = %.4f; printed 'average area (1/2)sqrt6' = %.4f; sqrt6/4 = %.4f"
          % (3 * R3 / 8, math.pi / 4, sqrt(6) / 2, sqrt(6) / 4))


# =============================================================== 1967_02 Sheffer functions
if section("1967_02"):
    print("== 1967_02 n-valued functionally complete functions")

    def partitions_of(n):
        """All set partitions of range(n) as lists of blocks."""
        def rec(i, blocks):
            if i == n:
                yield [tuple(b) for b in blocks]
                return
            for b in blocks:
                b.append(i)
                yield from rec(i + 1, blocks)
                b.pop()
            blocks.append([i])
            yield from rec(i + 1, blocks)
            blocks.pop()
        yield from rec(0, [])

    def obstructions(n):
        subsets = [A for k in range(1, n) for A in itertools.combinations(range(n), k)]
        perms = [s for s in itertools.permutations(range(n)) if s != tuple(range(n))]
        congs = []
        for P in partitions_of(n):
            if 1 < len(P) < n:
                cls = [0] * n
                for bi, b in enumerate(P):
                    for x in b:
                        cls[x] = bi
                congs.append(cls)
        return subsets, perms, congs

    def rousseau_ok(F, n, obs):
        """No proper subalgebra, no non-identity automorphism, no proper congruence. F[a*n+b] = F(a,b)."""
        subsets, perms, congs = obs
        for A in subsets:
            if all(F[a * n + b] in A for a in A for b in A):
                return False
        for s in perms:
            if all(F[s[a] * n + s[b]] == s[F[a * n + b]] for a in range(n) for b in range(n)):
                return False
        for cls in congs:
            if all(cls[F[a * n + b]] == cls[F[a2 * n + b2]]
                   for a in range(n) for a2 in range(n) if cls[a] == cls[a2]
                   for b in range(n) for b2 in range(n) if cls[b] == cls[b2]):
                return False
        return True

    def two_point_hypothesis(F, n):
        """Graham's closing conjecture: for any two truth-table positions and any distinct a,b some G in P(F)
        takes the value a at the first and b at the second.  The attainable pairs form the subalgebra of FxF
        generated by the two projections."""
        pos = [(p, q) for p in range(n) for q in range(n)]
        for i in range(len(pos)):
            for j in range(i + 1, len(pos)):
                gen = {(pos[i][0], pos[j][0]), (pos[i][1], pos[j][1])}
                cl = set(gen)
                frontier = list(gen)
                while frontier:
                    x = frontier.pop()
                    for y in list(cl):
                        for u, v in ((x, y), (y, x)):
                            z = (F[u[0] * n + v[0]], F[u[1] * n + v[1]])
                            if z not in cl:
                                cl.add(z)
                                frontier.append(z)
                if sum(1 for (a, b) in cl if a != b) < n * (n - 1):
                    return False
        return True

    def closure_size(F, n):
        """|P(F)| by brute force (only for n=2)."""
        N = n * n
        p = tuple(a for a in range(n) for b in range(n))
        q = tuple(b for a in range(n) for b in range(n))
        cl = {p, q}
        frontier = [p, q]
        while frontier:
            x = frontier.pop()
            for y in list(cl):
                for u, v in ((x, y), (y, x)):
                    z = tuple(F[u[i] * n + v[i]] for i in range(N))
                    if z not in cl:
                        cl.add(z)
                        frontier.append(z)
        return len(cl)

    def graham_family(n):
        """All F_{sigma,pi} for every choice of the distinguished element z."""
        out = set()
        cyc = [s for s in itertools.permutations(range(n))
               if all(len({(lambda a: [a := s[a] for _ in range(k)][-1])(x) for k in range(1, n + 1)}) == n for x in range(n))]
        for z in range(n):
            others = [a for a in range(n) if a != z]
            pis = []
            for vals in itertools.product(range(n), repeat=n - 1):
                pi = dict(zip(others, vals))
                good = True
                for a in others:
                    x, steps = a, 0
                    while x != z and steps <= n:
                        x, steps = pi[x], steps + 1
                    good &= x == z
                if good:
                    pis.append(pi)
            free = [(a, b) for a in range(n) for b in range(n) if a != b and a != z and b != z]
            for s in cyc:
                for pi in pis:
                    base = {}
                    for a in range(n):
                        base[a, a] = s[a]
                    for a in others:
                        base[a, z] = pi[a]
                        base[z, a] = z
                    for vals in itertools.product(range(n), repeat=len(free)):
                        d = dict(base)
                        d.update(zip(free, vals))
                        out.add(tuple(d[a, b] for a in range(n) for b in range(n)))
        return out

    # n = 2
    obs2 = obstructions(2)
    allF2 = list(itertools.product(range(2), repeat=4))
    sheffer2 = [F for F in allF2 if closure_size(F, 2) == 16]
    hyp2 = [F for F in allF2 if two_point_hypothesis(F, 2)]
    print("  n=2: Sheffer functions (brute-force closure):", sheffer2, " = Graham family:", sorted(graham_family(2)) == sorted(sheffer2))
    print("  n=2: functions satisfying the two-point hypothesis of the closing conjecture:", hyp2,
          " |P(F)| for each:", [closure_size(F, 2) for F in hyp2])
    # n = 3
    obs3 = obstructions(3)
    allF3 = list(itertools.product(range(3), repeat=9))
    rous3 = {F for F in allF3 if rousseau_ok(F, 3, obs3)}
    fam3 = graham_family(3)
    hyp3 = {F for F in allF3 if two_point_hypothesis(F, 3)}
    print("  n=3: functions with no proper subalgebra, automorphism or congruence: %d (T(3) = 3774 cited from Martin, Foxley)" % len(rous3))
    print("  n=3: Graham family has %d members (n^(n^2-2n) n! = %d); all of them in that set: %s"
          % (len(fam3), 3 ** 3 * 6, fam3 <= rous3))
    print("  n=3: functions satisfying the two-point hypothesis: %d; same set: %s" % (len(hyp3), hyp3 == rous3))
    print("  n=3: bounds n^(n^2-2n) n! = %d <= T(3) = 3774 <= (n-1)^n n^(n^2-n) = %d; T(3)/3^9 = %.4f, (1-1/n)^n = %.4f, 1/e = %.4f"
          % (162, 8 * 3 ** 6, 3774 / 3 ** 9, (2 / 3) ** 3, math.exp(-1)))
    diag_ok = sum(1 for F in allF3 if all(F[a * 3 + a] != a for a in range(3)))
    print("  n=3: functions with F(a,a) != a for all a: %d; of these Sheffer: %.3f" % (diag_ok, 3774 / diag_ok))
    # n = 4: random members of Graham's family against the three obstructions
    random.seed(6)
    obs4 = obstructions(4)
    n = 4
    cyc4 = [s for s in itertools.permutations(range(4)) if all(s[a] != a for a in range(4)) and s[s[0]] != 0 and s[s[1]] != 1]
    okc = 0
    for _ in range(400):
        z = random.randrange(4)
        others = [a for a in range(4) if a != z]
        while True:
            pi = {a: random.randrange(4) for a in others}
            if all((lambda a: [a := pi.get(a, z) for _ in range(4)][-1])(x) == z for x in others):
                break
        s = random.choice(cyc4)
        d = {(a, b): random.randrange(4) for a in range(4) for b in range(4)}
        for a in range(4):
            d[a, a] = s[a]
        for a in others:
            d[a, z] = pi[a]
            d[z, a] = z
        F = tuple(d[a, b] for a in range(4) for b in range(4))
        okc += rousseau_ok(F, 4, obs4) and two_point_hypothesis(F, 4)
    print("  n=4: %d of 400 random members of Graham's family have none of the three obstructions and satisfy the two-point hypothesis" % okc)
    random.seed(7)
    cnt = agree = 0
    for _ in range(3000):
        F = tuple(random.randrange(4) for _ in range(16))
        a, b = rousseau_ok(F, 4, obs4), two_point_hypothesis(F, 4)
        cnt += a
        agree += a == b
    print("  n=4: 3000 random functions: %d without obstructions; two-point hypothesis agrees with that in %d of 3000" % (cnt, agree))


# =============================================================== 1968_01 n*theta mod 1
def cf_expand(num, den, terms):
    out = []
    for _ in range(terms):
        a = num // den
        out.append(a)
        num, den = den, num - a * den
        if den == 0:
            break
    return out


def convergents(b):
    h, k = [1, b[0]], [0, 1]        # h_{-1}, h_0 ; k_{-1}, k_0
    for i in range(1, len(b)):
        h.append(b[i] * h[-1] + h[-2])
        k.append(b[i] * k[-1] + k[-2])
    return h[1:], k[1:]             # h_0.., k_0..


def quad_irr(a, bsq, c, digits=120):
    """(a + sqrt(bsq)) / c as a rational with ~digits correct digits."""
    S = 10 ** digits
    return Fr(a * S + math.isqrt(bsq * S * S), c * S)


if section("1968_01"):
    print("== 1968_01 distribution of n*theta mod 1 (Graham-van Lint)")
    import bisect
    PHI, SILVER = quad_irr(1, 5, 2), quad_irr(1, 2, 1)
    # e as a rational: sum 1/k!
    E = sum(Fr(1, factorial(k)) for k in range(90))
    thetas = {"(1+sqrt5)/2": PHI, "1+sqrt2": SILVER, "sqrt3": quad_irr(0, 3, 1), "(3+sqrt13)/2": quad_irr(3, 13, 2),
              "sqrt7": quad_irr(0, 7, 1), "e": E}

    def brute_d(theta, N):
        """d_theta(n) for n = 1..N by maintaining the sorted points; also the max number of distinct gaps seen."""
        num, den = theta.numerator, theta.denominator
        pts = [0, den]
        out, maxdistinct = [None], 0
        for l in range(1, N + 1):
            bisect.insort(pts, (l * num) % den)
            gaps = [pts[i + 1] - pts[i] for i in range(len(pts) - 1)]
            out.append(Fr(max(gaps), den))
            maxdistinct = max(maxdistinct, len(set(gaps)))
        return out, maxdistinct

    def lemma1_d(theta, b, h, k, m):
        """d_theta(m) from Lemma 1, or None if m is below the first range."""
        for n in range(len(k) - 2):
            for al in range(b[n + 2]):
                if k[n] + (al + 1) * k[n + 1] - 1 <= m <= k[n] + (al + 2) * k[n + 1] - 2:
                    return abs(k[n] * theta - h[n] + al * (k[n + 1] * theta - h[n + 1]))
        return None

    for name, th in thetas.items():
        b = cf_expand(th.numerator, th.denominator, 26)
        h, k = convergents(b)
        N = 1500
        dd, maxdistinct = brute_d(th, N)
        mism = [m for m in range(k[0] + k[1] - 1, N + 1) if lemma1_d(th, b, h, k, m) != dd[m]]
        mism = [m for m in mism if m >= 1]
        print("  theta=%-12s cf=%s...: Lemma 1 agrees with brute force for all m<=%d: %s; distinct gap lengths never exceed %d"
              % (name, b[:9], N, not mism, maxdistinct))

    def extremes(th, terms, skip=6):
        """inf and sup of m*d(m) over the ranges of Lemma 1 with n >= skip (d is constant on each range)."""
        b = cf_expand(th.numerator, th.denominator, terms)
        h, k = convergents(b)
        lo, hi = None, None
        for n in range(skip, len(k) - 2):
            for al in range(b[n + 2]):
                dval = abs(k[n] * th - h[n] + al * (k[n + 1] * th - h[n + 1]))
                m1, m2 = k[n] + (al + 1) * k[n + 1] - 1, k[n] + (al + 2) * k[n + 1] - 2
                if m2 < m1:
                    continue
                lo = m1 * dval if lo is None else min(lo, m1 * dval)
                hi = m2 * dval if hi is None else max(hi, m2 * dval)
        return float(lo), float(hi)
    print("  constants: (1+sqrt2)/2 = %.6f, 1+2sqrt5/5 = %.6f" % ((1 + sqrt(2)) / 2, 1 + 2 * sqrt(5) / 5))
    print("  golden ratio: (1+x)/(x+y) at x=phi, y=1/phi is phi^2/sqrt5 = %.6f" % (((1 + sqrt(5)) / 2) ** 2 / sqrt(5)))
    for name in ("(1+sqrt5)/2", "1+sqrt2", "sqrt3", "(3+sqrt13)/2", "sqrt7"):
        lo, hi = extremes(thetas[name], 70, skip=40)
        print("  theta=%-12s: liminf n d(n) ~ %.6f, limsup n d(n) ~ %.6f" % (name, lo, hi))
    lo, hi = extremes(E, 40, skip=3)
    print("  theta=e (unbounded partial quotients): over the first 40 partial quotients n d(n) ranges in [%.4f, %.4f]" % (lo, hi))
    # search over eventually periodic continued fractions with small partial quotients
    best_lo, best_hi = (0, None), (99, None)
    for period in range(1, 5):
        for pat in itertools.product(range(1, 5), repeat=period):
            b = [1] + list(pat) * (96 // period)
            # value of the continued fraction as a rational (long enough to act as the irrational)
            num, den = 1, 0
            for a in reversed(b):
                num, den = a * num + den, num
            lo, hi = extremes(Fr(num, den), 56, skip=36)
            if lo > best_lo[0] + 1e-9:
                best_lo = (lo, pat)
            if hi < best_hi[0] - 1e-9:
                best_hi = (hi, pat)
    print("  periodic cf, partial quotients <=4, period <=4: largest liminf %.6f at period %s; smallest limsup %.6f at period %s"
          % (best_lo[0], best_lo[1], best_hi[0], best_hi[1]))


# =============================================================== 1968_02 maximal subsemigroups
class Sgp:
    def __init__(self, n, mul):
        self.n, self.mul = n, mul       # mul[a][b]

    def gen(self, X):
        X = set(X)
        frontier = list(X)
        while frontier:
            x = frontier.pop()
            for y in list(X):
                for z in (self.mul[x][y], self.mul[y][x]):
                    if z not in X:
                        X.add(z)
                        frontier.append(z)
        return frozenset(X)

    def all_subsemigroups(self, limit=200000):
        seen = {frozenset()}
        stack = [frozenset()]
        while stack:
            M = stack.pop()
            for x in range(self.n):
                if x not in M:
                    N = self.gen(M | {x})
                    if N not in seen:
                        seen.add(N)
                        stack.append(N)
                        if len(seen) > limit:
                            raise RuntimeError("too many subsemigroups")
        return seen

    def green(self):
        n, mul = self.n, self.mul
        Lid = [frozenset([a] + [mul[s][a] for s in range(n)]) for a in range(n)]
        Rid = [frozenset([a] + [mul[a][s] for s in range(n)]) for a in range(n)]
        Jid = [frozenset(set(Lid[a]) | set(Rid[a]) | {mul[mul[s][a]][t] for s in range(n) for t in range(n)}) for a in range(n)]
        return Lid, Rid, Jid


def check_ggr(S, label, verbose=True):
    """Check parts (1)-(3) of the Proposition and the 'rectangle' shape of Case 2 on every maximal subsemigroup."""
    subs = S.all_subsemigroups()
    full = frozenset(range(S.n))
    Lid, Rid, Jid = S.green()
    Hcls = {}
    for a in range(S.n):
        Hcls.setdefault((Lid[a], Rid[a]), set()).add(a)
    Jcls = {}
    for a in range(S.n):
        Jcls.setdefault(Jid[a], set()).add(a)
    idem = {a for a in range(S.n) if S.mul[a][a] == a}
    maxi = [M for M in subs if M and M != full and all(S.gen(M | {x}) == full for x in full - M)]
    ok1 = ok2 = ok3 = ok4 = True
    kinds = {}
    for M in maxi:
        comp = full - M
        js = {Jid[a] for a in comp}
        ok1 &= len(js) == 1
        J = Jcls[next(iter(js))]
        meets_all = all(H & M for H in Hcls.values())
        union = all(H <= M or not (H & M) for H in Hcls.values())
        ok2 &= meets_all or union
        regular = bool(J & idem)
        if not regular:
            ok3 &= not (J & M)
        if not (J & M):
            kind = "M = S - J, J non-regular" if not regular else "M = S - J, J regular"
        elif meets_all:
            sizes = {len(H & M) for key, H in Hcls.items() if H <= J}
            ok4 &= len(sizes) == 1
            kind = "case 1 (meets every H-class)"
        else:
            # H-classes of J missing from M must form a rectangle A' x B'
            missing = [(key[1], key[0]) for key, H in Hcls.items() if H <= J and not (H & M)]
            Rs, Ls = {r for r, l in missing}, {l for r, l in missing}
            ok4 &= len(missing) == len(Rs) * len(Ls)
            allR = {key[1] for key, H in Hcls.items() if H <= J}
            allL = {key[0] for key, H in Hcls.items() if H <= J}
            kind = "case 2" + ("(a/b: full rows or columns)" if Rs == allR or Ls == allL else "(c: proper rectangle)")
        kinds[kind] = kinds.get(kind, 0) + 1
    if verbose:
        print("  %s: |S|=%d, %d subsemigroups (with the empty one), %d maximal; (1) %s (2) %s (3) %s shape in (4) %s; %s"
              % (label, S.n, len(subs), len(maxi), ok1, ok2, ok3, ok4, kinds))
    return ok1 and ok2 and ok3 and ok4, maxi


def rees(G_order, A, B, Cm):
    """M^0(A,B,Z_g,C): elements 0 and (g,a,b); C[b][a] in Z_g or None (zero)."""
    els = [None] + [(g, a, b) for g in range(G_order) for a in range(A) for b in range(B)]
    idx = {e: i for i, e in enumerate(els)}
    n = len(els)
    mul = [[0] * n for _ in range(n)]
    for i, x in enumerate(els):
        for j, y in enumerate(els):
            if x is None or y is None or Cm[x[2]][y[1]] is None:
                mul[i][j] = 0
            else:
                mul[i][j] = idx[((x[0] + Cm[x[2]][y[1]] + y[0]) % G_order, x[1], y[2])]
    return Sgp(n, mul), els, idx


if section("1968_02"):
    print("== 1968_02 maximal subsemigroups (Graham-Graham-Rhodes)")
    # full transformation semigroup T_3
    maps = list(itertools.product(range(3), repeat=3))
    mi = {f: i for i, f in enumerate(maps)}
    mulT = [[mi[tuple(g[f[x]] for x in range(3))] for g in maps] for f in maps]      # f then g
    check_ggr(Sgp(27, mulT), "T_3 (all maps of a 3-set)")
    # binary relations on a 2-set (boolean 2x2 matrices)
    rels = list(itertools.product((0, 1), repeat=4))
    ri = {r: i for i, r in enumerate(rels)}

    def bm(x, y):
        return (int(x[0] and y[0] or x[1] and y[2]), int(x[0] and y[1] or x[1] and y[3]),
                int(x[2] and y[0] or x[3] and y[2]), int(x[2] and y[1] or x[3] and y[3]))
    check_ggr(Sgp(16, [[ri[bm(x, y)] for y in rels] for x in rels]), "B_2 (binary relations on a 2-set)")
    # all semigroups of order 3 (labelled)
    cnt = allok = 0
    for tab in itertools.product(range(3), repeat=9):
        mul = [list(tab[0:3]), list(tab[3:6]), list(tab[6:9])]
        if all(mul[mul[a][b]][c] == mul[a][mul[b][c]] for a in range(3) for b in range(3) for c in range(3)):
            cnt += 1
            allok += check_ggr(Sgp(3, mul), "", verbose=False)[0]
    print("  all %d associative tables on 3 elements: proposition (1)-(3) and shapes hold in %d" % (cnt, allok))
    # Remark 2: S = F(X_n) u {x_1..x_n, z}
    for nn in (2, 3):
        fs = list(itertools.product(range(nn), repeat=nn))
        els = [("f", f) for f in fs] + [("x", i) for i in range(nn)] + [("z",)]
        ix = {e: i for i, e in enumerate(els)}

        def prod(a, b):
            if a[0] == "f" and b[0] == "f":
                return ("f", tuple(a[1][b[1][x]] for x in range(nn)))    # (a.b)(x) = a(b(x))
            if a[0] == "f" and b[0] == "x":
                return ("x", a[1][b[1]])
            if a[0] == "x":
                return a if b[0] != "z" or True else a                   # x.y = x for all y (left zero), x.f = x
            if a[0] == "z":
                return ("z",)                                            # z.y = z, z.f = z
            return ("z",)                                                # f.z = z
        mul = [[ix[prod(a, b)] for b in els] for a in els]
        assoc = all(mul[mul[a][b]][c] == mul[a][mul[b][c]] for a in range(len(els)) for b in range(len(els)) for c in range(len(els)))
        S = Sgp(len(els), mul)
        M = frozenset(ix[e] for e in els if e[0] in ("f", "z"))
        ismax = S.gen(M) == M and all(S.gen(M | {ix[("x", i)]}) == frozenset(range(len(els))) for i in range(nn))
        Lid, Rid, Jid = S.green()
        Jz = {a for a in range(len(els)) if Jid[a] == Jid[ix[("z",)]]}
        # inside J^0 = J u {0}: is (M n J)^0 = {z,0} maximal?  J is a left-zero band, every subset is a subsemigroup
        print("  Remark 2, n=%d: associative %s; M = F(X_n) u {z} is a maximal subsemigroup: %s; J(M) = {x_1..x_n, z}: %s;"
              " J(M) is a left-zero band, so (M n J)^0 = {z,0} is maximal in J^0 only if |J| = 2: |J| = %d"
              % (nn, assoc, ismax, Jz == {ix[e] for e in els if e[0] in ("x", "z")}, len(Jz)))
    # Rees matrix semigroups: Remark 1
    random.seed(8)
    tested = good = 0
    summary = {}
    for g, A, B in ((1, 2, 2), (1, 2, 3), (1, 3, 3), (2, 2, 2), (2, 2, 3), (3, 2, 2), (2, 3, 3), (1, 3, 4)):
        for trial in range(6):
            while True:
                Cm = [[(random.randrange(g) if random.random() < 0.6 else None) for a in range(A)] for b in range(B)]
                if all(any(x is not None for x in row) for row in Cm) and all(any(Cm[b][a] is not None for b in range(B)) for a in range(A)):
                    break
            S, els, idx = rees(g, A, B, Cm)
            try:
                okp, maxi = check_ggr(S, "", verbose=False)
            except RuntimeError:
                continue
            tested += 1
            full = frozenset(range(S.n))
            ok = okp
            nozero = all(x is not None for row in Cm for x in row)
            for M in maxi:
                comp = full - M
                if comp == {0}:
                    kind = "S - {0}"
                    ok &= nozero
                elif 0 in M and all(any(idx[(gg, a, b)] in M for gg in range(g)) for a in range(A) for b in range(B)):
                    kind = "(1) G' x A x B"
                    sizes = {sum(idx[(gg, a, b)] in M for gg in range(g)) for a in range(A) for b in range(B)}
                    ok &= len(sizes) == 1 and g % next(iter(sizes)) == 0 and (g // next(iter(sizes))) in (2, 3, 5, 7)
                elif 0 in M:
                    miss = {(a, b) for a in range(A) for b in range(B) if idx[(0, a, b)] not in M}
                    As, Bs = {a for a, b in miss}, {b for a, b in miss}
                    ok &= miss == {(a, b) for a in As for b in Bs}
                    if len(As) == A and len(Bs) == 1:
                        kind = "(2) one L-class removed"
                        (b0,) = Bs
                        rest = [Cm[b] for b in range(B) if b != b0]
                        ok &= bool(rest) and all(any(x is not None for x in row) for row in rest) and all(any(row[a] is not None for row in rest) for a in range(A))
                    elif len(Bs) == B and len(As) == 1:
                        kind = "(3) one R-class removed"
                        (a0,) = As
                        ok &= A > 1 and all(any(Cm[b][a] is not None for a in range(A) if a != a0) for b in range(B)) \
                            and all(any(Cm[b][a] is not None for b in range(B)) for a in range(A) if a != a0)
                    else:
                        kind = "(4) complement of a rectangle"
                        Y, X = set(range(A)) - As, set(range(B)) - Bs        # zero rectangle X x Y of C
                        zero = all(Cm[b][a] is None for b in X for a in Y)
                        maximal = all(any(Cm[b][a] is not None for a in Y) for b in set(range(B)) - X) and \
                            all(any(Cm[b][a] is not None for b in X) for a in set(range(A)) - Y)
                        ok &= bool(X) and bool(Y) and zero and maximal
                else:
                    kind = "M misses 0 or all of J"
                    ok &= (A == B == 1)
                summary[kind] = summary.get(kind, 0) + 1
            # converse for form (4): every maximal zero rectangle gives a maximal subsemigroup
            for Xs in range(1, 2 ** B - 1):
                X = {b for b in range(B) if Xs >> b & 1}
                Y = {a for a in range(A) if all(Cm[b][a] is None for b in X)}
                if Y and len(Y) < A and {b for b in range(B) if all(Cm[b][a] is None for a in Y)} == X:
                    M = frozenset([0] + [idx[(gg, a, b)] for gg in range(g) for a in range(A) for b in range(B) if a in Y or b in X])
                    ok &= M in maxi
            good += ok
    print("  %d random regular Rees matrix semigroups over Z_1, Z_2, Z_3: Proposition and Remark 1 shapes hold in %d; maximal subsemigroups by type: %s"
          % (tested, good, summary))
    # Remark 1, degenerate case: S = G^0 (A = B = 1).  The remark says M n J(M) is empty iff S - {0} is Z_p.
    for g in (1, 2, 3, 4, 5):
        S, els, idx = rees(g, 1, 1, [[0]])
        subs = S.all_subsemigroups()
        full = frozenset(range(S.n))
        maxi = [M for M in subs if M and M != full and all(S.gen(M | {x}) == full for x in full - M)]
        desc = sorted(sorted("0" if els[i] is None else "g%d" % els[i][0] for i in M) for M in maxi)
        print("  Z_%d with zero adjoined: maximal subsemigroups %s; {0} maximal: %s" % (g, desc, frozenset([0]) in maxi))
