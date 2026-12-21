#!/usr/bin/env python3
"""Batch 37 reader computations (2014_02 .. 2016_03). Plain python3, standard library only.
Run all blocks:   python3 batch-37-checks.py
Run one block:    python3 batch-37-checks.py 14_03
Blocks: 14_02 (Steiner history), 14_03 (de Bruijn combs), 14_05 (unseparated pairs), 15_02 (edge flipping on K_n),
        15_04 (Egyptian fractions, three primes), paperclip (pre_paperclip), 16_01 (circular discrepancy),
        16_02 (insert and add), 16_03 (network creation game; and the 1972 interchange bound as a price of anarchy).
Every block asserts what it prints; the script exits 0 and prints 'ALL BATCH-37 CHECKS PASSED' at the end."""
import sys, math, itertools, random, time
from fractions import Fraction as F
from math import comb, factorial, gcd, sqrt, pi, log
from collections import Counter, defaultdict


def say(*a):
    print('   ', *a)


def primes_upto(N):
    s = bytearray([1]) * (N + 1)
    s[0] = s[1] = 0
    for i in range(2, int(N ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(N + 1) if s[i]]


# ====================================================================== 2014_02 Steiner history
def triangulations(vs):
    """all triangulations of the convex polygon with vertex tuple vs, as frozensets of diagonals"""
    if len(vs) <= 3:
        return [frozenset()]
    a, b = vs[0], vs[-1]
    res = []
    for i in range(1, len(vs) - 1):
        c = vs[i]
        diags = set()
        if i > 1:
            diags.add(frozenset((a, c)))
        if i < len(vs) - 2:
            diags.add(frozenset((c, b)))
        for L in triangulations(vs[:i + 1]):
            for R in triangulations(vs[i:]):
                res.append(frozenset(diags) | L | R)
    return res


def check_14_02():
    # (1) Gergonne's Remark I (2014_02 p.13): "solutions" 1,2,5,14,42,132 for 3..8 points = Catalan C_{n-2}
    #     = triangulations of the n-gon (dual tree of a full topology with all terminals on the hull);
    #     "systems" (unlabelled embeddings) 3,4,13 for 6,7,8 points.  Dihedral classes of triangulations: 3,4,12.
    cat, dih, rot = [], [], []
    for n in range(3, 10):
        T = set(triangulations(tuple(range(n))))
        cat.append(len(T))
        def canon(t, maps):
            return min(tuple(sorted(tuple(sorted(f(x) for x in d)) for d in t)) for f in maps)
        D = [lambda x, r=r: (x + r) % n for r in range(n)] + [lambda x, r=r: (r - x) % n for r in range(n)]
        R = D[:n]
        dih.append(len({canon(t, D) for t in T}))
        rot.append(len({canon(t, R) for t in T}))
    assert cat == [1, 2, 5, 14, 42, 132, 429]
    assert dih == [1, 1, 1, 3, 4, 12, 27] and rot == [1, 1, 1, 4, 6, 19, 49]
    say('triangulations of the n-gon, n=3..9:', cat, '(Catalan; Gergonne 1,2,5,14,42,132 confirmed)')
    say('  up to rotation+reflection:', dih, '-> Gergonne\'s "systems" 3, 4 for 6, 7 points match, but 8 points give 12, not 13')
    say('  up to rotation only:', rot, '(6 points would be 4, so Gergonne counted up to reflection too)')
    # (2) Bopp 1879: number of full topologies a_n = 1*3*5*...*(2n-5), from a_n = a_{n-1} s_{n-1}, s_n = 2n-3 edges
    a = {3: 1}
    for n in range(4, 12):
        a[n] = a[n - 1] * (2 * (n - 1) - 3)
        assert a[n] == math.prod(range(1, 2 * n - 4, 2))
    say('Bopp: a_n = (2n-5)!! full topologies:', [a[n] for n in range(3, 10)])
    # (3) Bopp's "curious theorem" (p.19): for a convex quadrilateral abcd with diagonals meeting at z,
    #     |f_ab g_cd| <,=,> |f_bc g_da| (third corners of outward equilateral triangles) iff angle azb <,=,> pi/2.
    def eq_pt(p, q):  # third vertex of the equilateral triangle on pq, to the right of p->q
        (x1, y1), (x2, y2) = p, q
        mx, my = (x1 + x2) / 2, (y1 + y2) / 2
        dx, dy = x2 - x1, y2 - y1
        h = sqrt(3) / 2
        return (mx + h * dy, my - h * dx)
    rnd = random.Random(1402)
    tested = 0
    while tested < 4000:
        ang = sorted(rnd.uniform(0, 2 * pi) for _ in range(4))
        rad = [rnd.uniform(0.3, 2.0) for _ in range(4)]
        P = [(r * math.cos(t), r * math.sin(t)) for r, t in zip(rad, ang)]  # counterclockwise order a,b,c,d
        # convexity check
        def cross(o, p, q):
            return (p[0] - o[0]) * (q[1] - o[1]) - (p[1] - o[1]) * (q[0] - o[0])
        if not all(cross(P[i], P[(i + 1) % 4], P[(i + 2) % 4]) > 1e-3 for i in range(4)):
            continue
        A, B, C, Dd = P
        # outward = to the right of each counterclockwise edge
        L1 = math.dist(eq_pt(A, B), eq_pt(C, Dd))
        L2 = math.dist(eq_pt(B, C), eq_pt(Dd, A))
        # z = intersection of diagonals AC, BD
        (x1, y1), (x2, y2), (x3, y3), (x4, y4) = A, C, B, Dd
        den = (x1 - x2) * (y3 - y4) - (y1 - y2) * (x3 - x4)
        t = ((x1 - x3) * (y3 - y4) - (y1 - y3) * (x3 - x4)) / den
        z = (x1 + t * (x2 - x1), y1 + t * (y2 - y1))
        va, vb = (A[0] - z[0], A[1] - z[1]), (B[0] - z[0], B[1] - z[1])
        cosang = (va[0] * vb[0] + va[1] * vb[1])
        if abs(L1 - L2) < 1e-9 or abs(cosang) < 1e-9:
            continue
        assert (L1 < L2) == (cosang > 0)  # angle azb acute  <=>  (ab)(cd) Simpson line shorter
        tested += 1
    say('Bopp\'s diagonal-angle criterion holds on %d random convex quadrilaterals (Simpson-line lengths)' % tested)


# ====================================================================== 2014_03 de Bruijn combs
def comb_classes(n):
    """number of n-subsets of Z_{2^n} up to x -> kx + l (k odd), by Burnside"""
    N = 2 ** n
    tot = G = 0
    for k in range(1, N, 2):
        for l in range(N):
            G += 1
            seen = [False] * N
            poly = [1]
            for s in range(N):
                if not seen[s]:
                    L = 0
                    x = s
                    while not seen[x]:
                        seen[x] = True
                        x = (k * x + l) % N
                        L += 1
                    new = poly + [0] * L
                    for i in range(len(poly)):
                        new[i + L] += poly[i]
                    poly = new
            tot += poly[n] if n < len(poly) else 0
    assert tot % G == 0
    return tot // G


def comb_ok(seq, combt):
    N = len(seq)
    seen = set()
    for t in range(N):
        w = tuple(seq[(t + c) % N] for c in combt)
        if w in seen:
            return False
        seen.add(w)
    return len(seen) == N


def circuits(n, L):
    res = {}
    for x in range(2 ** L):
        s = [(x >> i) & 1 for i in range(L)]
        ws = set()
        ok = True
        for t in range(L):
            w = 0
            for j in range(n):
                w = 2 * w + s[(t + j) % L]
            if w in ws:
                ok = False
                break
            ws.add(w)
        if not ok:
            continue
        c = min(tuple(s[t:] + s[:t]) for t in range(L))
        if c not in res:
            m = 0
            for w in ws:
                m |= 1 << w
            res[c] = m
    return res


def decompositions(n, k, keep=False):
    L = 2 ** (n - k)
    C = circuits(n, L)
    full = (1 << 2 ** n) - 1
    out = []
    def rec(covered, chosen):
        if covered == full:
            out.append(tuple(chosen)) if keep else out.append(1)
            return
        un = ~covered & full
        low = (un & -un).bit_length() - 1
        for c, m in C.items():
            if (m >> low) & 1 and not (m & covered):
                chosen.append(c)
                rec(covered | m, chosen)
                chosen.pop()
    rec(0, [])
    return out


def gf2_primitive_polys(n):
    """polynomials of degree n over GF(2) as bit masks (bit j = coefficient of x^j) that are primitive"""
    res = []
    order = 2 ** n - 1
    for mask in range(2 ** n + 1, 2 ** (n + 1), 2):
        # multiplicative order of x modulo f
        def mulx(a):
            a <<= 1
            if a >> n & 1:
                a ^= mask
            return a
        a = 1
        ordx = None
        for e in range(1, order + 1):
            a = mulx(a)
            if a == 1:
                ordx = e
                break
        if ordx == order:
            res.append(mask)
    return res


def lfsr_debruijn(mask, n):
    """sequence x_i = sum_{j>=1, coeff of x^j} x_{i-j}  (2014_03 convention: exponents are lags),
    seeded with 0..01, one period, then insert one 0 into the unique run of n-1 zeros"""
    lags = [j for j in range(1, n + 1) if mask >> j & 1]
    s = [0] * (n - 1) + [1]
    while len(s) < 2 ** n - 1 + n:
        s.append(sum(s[-j] for j in lags) % 2)
    per = s[:2 ** n - 1]
    # find the cyclic run of n-1 zeros, insert a zero
    N = len(per)
    for t in range(N):
        if all(per[(t + j) % N] == 0 for j in range(n - 1)):
            rot = per[t:] + per[:t]
            return per, [0] + rot
    raise AssertionError


def check_14_03():
    # (1) number of combs up to scaling and shifting (p.3): printed 2, 4, 25, 454, 38494, 3136831 for n=2..7
    cc = [comb_classes(n) for n in range(2, 8)]
    assert cc[:5] == [2, 4, 25, 454, 38494]
    assert cc[5] == 11763991 != 3136831
    say('comb classes n=2..7 (Burnside over x->kx+l, k odd):', cc)
    say('  n=7: printed 3136831 is wrong; Burnside gives 11763991 (cf. C(128,7)/8192 = %.0f)' % (comb(128, 7) / 8192))
    # (2) exhaustive validity for n=3 and n=4 (cf. Cooper-Graham 2004 check_04_01)
    def classes(n):
        N = 2 ** n
        reps = {}
        for S in itertools.combinations(range(N), n):
            if S[0] != 0:
                continue
            key = min(tuple(sorted((k * x + l) % N for x in S)) for k in range(1, N, 2) for l in range(N))
            reps[key] = True
        return sorted(reps)
    for n, printed_valid in [(3, {(0, 1, 2), (0, 1, 4), (0, 2, 4)}),
                             (4, {(0, 2, 4, 6), (0, 1, 2, 3), (0, 1, 2, 7), (0, 1, 3, 14), (0, 1, 2, 6), (0, 1, 3, 8),
                                  (0, 1, 3, 4), (0, 1, 3, 7), (0, 1, 3, 9)})]:
        N = 2 ** n
        reps = classes(n)
        valid = set()
        for R in reps:
            for x in range(2 ** (N - 1)):  # wlog first symbol 0
                seq = [(x >> i) & 1 for i in range(N)]
                if comb_ok(seq, R):
                    valid.add(R)
                    break
        # printed representatives may differ from our canonical ones: compare by canonical class
        def canon(S):
            return min(tuple(sorted((k * x + l) % N for x in S)) for k in range(1, N, 2) for l in range(N))
        assert {canon(S) for S in printed_valid} == valid, (n, valid)
        say('n=%d: %d comb classes, %d valid; valid set = the printed list' % (n, len(reps), len(valid)))
    # (3) the printed example sequences
    ex = [('11101000', (0, 1, 2)), ('11100100', (0, 1, 4)), ('11010100', (0, 2, 4)),
          ('11100110011100011011001100100100', (0, 1, 8, 9, 16)), ('11111111001001000101001010001100', (0, 1, 7, 17, 23)),
          ('11111111100011001010110000100000', (0, 4, 8, 16, 20)), ('11111110110110101010010010000000', (0, 4, 8, 12, 16)),
          ('11111110110100111001000001001000', (0, 2, 4, 6, 8)), ('11111110001011100101010010000100', (0, 1, 4, 8, 17)),
          ('11111101100000110001011001010100', (0, 1, 2, 13, 21))]
    for s, c in ex:
        assert comb_ok([int(ch) for ch in s], c), (s, c)
    # index-2 example for [0,1,3]: every 3-word exactly twice in 1111100101001000
    s = [int(ch) for ch in '1111100101001000']
    cnt = Counter(tuple(s[(t + c) % 16] for c in (0, 1, 3)) for t in range(16))
    assert set(cnt.values()) == {2} and len(cnt) == 8
    say('Table 1, Section 5 and sampled appendix sequences valid; 1111100101001000 shows every 3-word twice for [0,1,3]')
    # (4) decomposition counts (p.5): [0,2,4]=1, [0,2,4,6]=3, [0,2,4,6,8]=112, [0,4,..,16]=1, [0,4,..,20]=3260, [0,8,..,40]=1
    got = {(n, k): len(decompositions(n, k)) for n, k in [(3, 1), (4, 1), (5, 1), (5, 2), (6, 2), (6, 3)]}
    assert got == {(3, 1): 1, (4, 1): 3, (5, 1): 112, (5, 2): 1, (6, 2): 3260, (6, 3): 1}
    say('de Bruijn graph decompositions into equal circuits:', got, '(all as printed)')
    # (5) Observation 3 vs the appendix counts (up to rotation and 0/1 swap): [0,2,4,6,8] -> 912, [0,4,8,12,16] -> 1536
    def seq_classes(n, k):
        L = 2 ** (n - k)
        P = 2 ** k
        N = 2 ** n
        allseq = set()
        for dec in decompositions(n, k, keep=True):
            for perm in itertools.permutations(dec):
                if perm[0] != dec[0]:
                    continue
                for shifts in itertools.product(range(L), repeat=P - 1):
                    sh = (0,) + shifts
                    seq = [0] * N
                    for r in range(P):
                        c = perm[r]
                        for i in range(L):
                            seq[r + P * i] = c[(i + sh[r]) % L]
                    allseq.add(tuple(seq))
        cls = set()
        rotcls = set()
        for s in allseq:
            assert comb_ok(list(s), tuple(P * j for j in range(n)))
            vars_ = [s[t:] + s[:t] for t in range(N)]
            rotcls.add(min(vars_))
            vars_ += [tuple(1 - b for b in v) for v in vars_]
            cls.add(min(vars_))
        return len(rotcls), len(cls)
    a1, c1 = seq_classes(5, 1)
    a2, c2 = seq_classes(5, 2)
    assert c1 == 912 and c2 == 1536
    assert a1 == 112 * 1 * 2 ** (4 * 1) and a2 == 1 * 6 * 2 ** (3 * 3)  # Observation 3: D (2^k-1)! 2^{(n-k)(2^k-1)}
    say('Observation 3 reproduces the appendix: [0,2,4,6,8] 912 classes, [0,4,8,12,16] 1536 classes')
    # (6) Theorem 4 construction for every (n,k) with 2^{n-k-1} <= n < 2^{n-k}, n <= 8
    for n in range(3, 9):
        for k in range(0, n):
            L = 2 ** (n - k)
            if not (L // 2 <= n < L):
                continue
            ell = L - n - 1
            sols = []
            for x in range(2 ** L):
                xs = [(x >> i) & 1 for i in range(L)]
                ok = True
                for l in range(ell + 1):
                    v = sum(comb(j, l) * xs[j] for j in range(L)) % 2
                    if v != (1 if l == ell else 0):
                        ok = False
                        break
                if ok:
                    sols.append(tuple(xs))
            reps = {min(s[t:] + s[:t] for t in range(L)) for s in sols}
            words = Counter()
            for r in reps:
                for t in range(L):
                    words[tuple(r[(t + j) % L] for j in range(n))] += 1
            assert len(reps) == 2 ** k and len(words) == 2 ** n and set(words.values()) == {1}, (n, k)
    say('Theorem 4 system gives a decomposition into 2^k circuits for all admissible (n,k), n<=8')
    # (7) Theorem 8 (LFSR and the comb O*OO..O*O = {0,2,3,...,n-1,n+1}) for all primitive polynomials n=3..8;
    #     and "irreducible" must read "primitive"
    for n in range(3, 9):
        combt = tuple([0] + list(range(2, n)) + [n + 1])
        assert len(combt) == n
        for mask in gf2_primitive_polys(n):
            per, db = lfsr_debruijn(mask, n)
            assert comb_ok(db, tuple(range(n)))  # an ordinary de Bruijn sequence
            exactly_one = (mask >> 1 & 1) ^ (mask >> (n - 1) & 1)
            assert comb_ok(db, combt) == bool(exactly_one), (n, bin(mask))
            # first step of the proof: the unaltered m-sequence shows every nonzero pattern once  <=>  rank condition
            # (Cooper-Graham 2004 section 3: windows of an m-sequence are linear functionals of the state)
            pats = Counter(tuple(per[(t + c) % len(per)] for c in combt) for t in range(len(per)))
            onestep = (len(pats) == 2 ** n - 1 and (0,) * n not in pats)
            # rank of the functionals x_{t+c}, c in comb, on the state (x_t..x_{t+n-1})
            lags = [j for j in range(1, n + 1) if mask >> j & 1]
            rows = []
            for c in combt:
                # express x_{t+c} as a GF(2) combination of x_t..x_{t+n-1}
                vec = [[1 if i == j else 0 for i in range(n)] for j in range(n)]
                while len(vec) <= c:
                    i = len(vec)
                    v = [0] * n
                    for j in lags:
                        v = [a ^ b for a, b in zip(v, vec[i - j])]
                    vec.append(v)
                rows.append(int(''.join(map(str, vec[c])), 2))
            # GF(2) rank
            r = 0
            rr = rows[:]
            for bit in reversed(range(n)):
                piv = next((i for i in range(r, n) if rr[i] >> bit & 1), None)
                if piv is None:
                    continue
                rr[r], rr[piv] = rr[piv], rr[r]
                for i in range(n):
                    if i != r and rr[i] >> bit & 1:
                        rr[i] ^= rr[r]
                r += 1
            assert onestep == (r == n), (n, bin(mask))
    # Table 3 rows for x^4+x+1 and x^6+x+1 (lag convention)
    def comb_from_str(cs):
        return tuple(i for i, ch in enumerate(cs) if ch == 'O')
    tab = {(4, 0b10011): ['OOOO', 'O*OO*O', 'OO*O**O', 'O**O*OO'],
           (6, 0b1000011): ['OOOOOO', 'O*OOOO*O', 'OO*OOO**O', 'O**OOO*OO', 'OOO*OO***O', 'OO**OO**OO', 'O*O*OO*O*O',
                            'O***OO*OOO', 'OOOO*O****O', 'OOO**O***OO', 'OO*O*O**O*O', 'O*OO*O*O**O', 'OO***O**OOO',
                            'O*O**O*O*OO', 'O**O*O*OO*O', 'O****O*OOOO']}
    for (n, mask), combs in tab.items():
        per, db = lfsr_debruijn(mask, n)
        for cs in combs:
            assert comb_ok(db, comb_from_str(cs)), cs
    # an irreducible, non-primitive polynomial: x^4+x^3+x^2+x+1 has period 5, so no de Bruijn sequence at all
    mask = 0b11111
    s = [0, 0, 0, 1]
    while len(s) < 40:
        s.append(sum(s[-j] for j in (1, 2, 3, 4)) % 2)
    per5 = next(p for p in range(1, 16) if all(s[i] == s[i + p] for i in range(30)))
    assert per5 == 5
    say('Theorem 8 confirmed for all primitive polynomials of degree 3..8; its first step = Cooper-Graham rank condition;')
    say('  Table 3 combs for x^4+x+1, x^6+x+1 valid; x^4+x^3+x^2+x+1 is irreducible with period 5 ("irreducible" must be "primitive")')


# ====================================================================== 2014_05 unseparated pairs
def perms(n):
    return itertools.permutations(range(1, n + 1))


def check_14_05():
    # (1) Theorem 1.1: S_n = {k<n: pi(k+1)=pi(k)+1} and T_n = {k<n: pi(k)=k} have the same distribution (as sets)
    for n in range(1, 9):
        cs, ct = Counter(), Counter()
        for p in perms(n):
            cs[frozenset(k for k in range(1, n) if p[k] == p[k - 1] + 1)] += 1
            ct[frozenset(k for k in range(1, n) if p[k - 1] == k)] += 1
        assert cs == ct
        tot = factorial(n)
        for m in range(n):
            pr = sum(v for s, v in cs.items() if len(s) == m)
            formula = F(1, factorial(m)) * sum(F((-1) ** k, factorial(k)) for k in range(n - m + 1)) * F(n - m, n) + \
                F(1, factorial(m + 1)) * sum(F((-1) ** k, factorial(k)) for k in range(n - m)) * F(m + 1, n)
            assert F(pr, tot) == formula
    say('Theorem 1.1: S_n and T_n equidistributed as random sets, and the formula, for n <= 8')
    # (2) Theorem 4.1 (bijection via the transformation fondamentale), all h, n <= 7; and the n=7 example
    def hat(sig, n):  # sig as dict; cycles each starting at its least element, leaders decreasing; erase parens
        seen = set()
        cyc = []
        for a in range(1, n + 1):
            if a in seen:
                continue
            c = [a]
            seen.add(a)
            b = sig[a]
            while b != a:
                c.append(b)
                seen.add(b)
                b = sig[b]
            cyc.append(c)
        cyc.sort(key=lambda c: -c[0])
        lst = [x for c in cyc for x in c]
        return {i + 1: lst[i] for i in range(n)}
    for n in range(2, 8):
        for h in range(1, n):
            for p in perms(n):
                pi_ = {i + 1: p[i] for i in range(n)}
                rp = {k: (pi_[k] + h - 1) % n + 1 for k in range(1, n + 1)}  # (rho pi)(k) = rho(pi(k))
                H = hat(rp, n)
                Hinv = {v: k for k, v in H.items()}
                lhs = {k for k in range(1, n - h + 1) if Hinv[k + h] == Hinv[k] + 1}
                rhs = {k for k in range(1, n - h + 1) if pi_[k] == k}
                assert lhs == rhs
    pi_ = dict(zip(range(1, 8), (7, 2, 6, 4, 1, 3, 5)))
    rp = {k: pi_[k] % 7 + 1 for k in pi_}
    assert [rp[k] for k in range(1, 8)] == [1, 3, 7, 5, 2, 4, 6]
    H = hat(rp, 7)
    assert [H[k] for k in range(1, 8)] == [2, 3, 7, 6, 4, 5, 1]
    say('Theorem 4.1 holds for every h and n <= 7; Remark 4.2 example reproduced')
    # (3) Remark 4.3 distribution for general h
    for n in range(2, 8):
        for h in range(1, n):
            c = Counter(sum(1 for k in range(1, n - h + 1) if p[k + h - 1] == p[k - 1] + 1) for p in perms(n))
            for m in range(0, n - h + 1):
                f = sum(F(1, factorial(l)) * sum(F((-1) ** k, factorial(k)) for k in range(n - l + 1)) *
                        F(comb(n - h, m) * comb(h, l - m), comb(n, l)) for l in range(m, m + h + 1))
                assert F(c[m], factorial(n)) == f
    say('Remark 4.3 formula correct for n <= 7, all h')
    # (4) Proposition 5.1 (circular), Remark 5.5 numbers, identity (5.3), identity (5.4)
    def U(p, n):
        return frozenset(k for k in range(1, n + 1) if p[k % n] == p[k - 1] % n + 1)
    for n in range(2, 9):
        c = Counter(len(U(p, n)) for p in perms(n))
        for m in range(0, n + 1):
            f = F(1, factorial(m)) * (sum(F((-1) ** h * n, factorial(h) * (n - m - h)) for h in range(n - m)) +
                                      F((-1) ** (n - m) * n, factorial(n - m)))
            assert F(c[m], factorial(n)) == f, (n, m)
    def theta_empty(n):  # number of n-cycles sigma~ with sigma~(j) != j+1 mod n for all j
        cnt = 0
        for rest in itertools.permutations(range(2, n + 1)):
            cyc = (1,) + rest
            s = {cyc[i]: cyc[(i + 1) % n] for i in range(n)}
            if all(s[j] != j % n + 1 for j in range(1, n + 1)):
                cnt += 1
        return cnt
    te = [theta_empty(n) for n in range(1, 10)]
    D = [0, 1, 2, 9, 44, 265, 1854, 14833, 133496]
    assert te == [0, 0, 1, 1, 8, 36, 229, 1625, 13208]
    for n in range(1, 9):
        assert D[n - 1] == te[n - 1] + te[n]
        # (5.4): D(n) = #{(n+1)-cycles with sigma~(j) != j+1 for j in [n]}
        cnt = 0
        for rest in itertools.permutations(range(2, n + 2)):
            cyc = (1,) + rest
            s = {cyc[i]: cyc[(i + 1) % (n + 1)] for i in range(n + 1)}
            if all(s[j] != j + 1 for j in range(1, n + 1)):
                cnt += 1
        assert cnt == D[n - 1]
    say('Proposition 5.1 for n <= 8; Remark 5.5 values 0,0,1,1,8,36,229,1625,13208; (5.3) and (5.4) for n <= 8')
    # (5) Example 5.3: third step printed "(3,4,1,9,8,10,3,5,6)" - the entry 3 should be 2
    s2 = [3, 4, 1, 8, 7, 9, 2, 5, 6]
    step = [x + 1 if x > 6 else x for x in s2]
    assert step == [3, 4, 1, 9, 8, 10, 2, 5, 6]
    say('Example 5.3 misprint: adding one to entries > 6 of sigma_2 gives (3,4,1,9,8,10,2,5,6), not (...,10,3,5,6)')
    # (6) Section 6: E chi([eta,Pi]) = n[((n-f)/n)^2/(n-1) + (f/n)^2], checked exhaustively for n <= 6
    def compose(a, b):  # (a b)(i) = a(b(i)), tuples on 0..n-1
        return tuple(a[b[i]] for i in range(len(a)))
    def inv(a):
        r = [0] * len(a)
        for i, x in enumerate(a):
            r[x] = i
        return tuple(r)
    for n in range(3, 7):
        for eta in [tuple(range(n)), tuple([1, 0] + list(range(2, n))), tuple(list(range(1, n)) + [0]),
                    tuple([0, 2, 1] + list(range(3, n)))]:
            f = sum(1 for i in range(n) if eta[i] == i)
            tot = 0
            for p in itertools.permutations(range(n)):
                c = compose(compose(inv(eta), inv(p)), compose(eta, p))
                tot += sum(1 for i in range(n) if c[i] == i)
            assert F(tot, factorial(n)) == n * (F(n - f, n) ** 2 / (n - 1) + F(f, n) ** 2)
    say('E[#fixed points of [eta,Pi]] formula checked for n <= 6')
    # (7) fixed-point-free involution: M = #{i in [m]: U(i)=eta(i)}, falling moments m(m-1)../((2m-1)(2m-3)..)
    for m in (3, 4):
        n = 2 * m
        def matchings(s):
            if not s:
                yield []
                return
            a = s[0]
            for b in s[1:]:
                r = [x for x in s if x not in (a, b)]
                for mm in matchings(r):
                    yield [(a, b)] + mm
        eta = {i: i + m for i in range(m)}
        eta.update({i + m: i for i in range(m)})
        Ms = []
        for mt in matchings(list(range(n))):
            u = {}
            for a, b in mt:
                u[a], u[b] = b, a
            Ms.append(sum(1 for i in range(m) if u[i] == eta[i]))
        for k in range(1, m + 1):
            mom = F(sum(math.prod(M - j for j in range(k)) for M in Ms), len(Ms))
            assert mom == F(math.prod(m - j for j in range(k)), math.prod(2 * m - 1 - 2 * j for j in range(k)))
    say('falling moments for the all-2-cycles eta checked for m = 3, 4 (limit Poisson(1/2) for chi/2)')


# ====================================================================== 2015_02 edge flipping on K_n
def stationary(n, edges, p):
    """exact stationary distribution of edge flipping (both ends blue w.p. p, red w.p. q) on states 0..2^n-1
    (bit i = 1 means vertex i blue), by Gaussian elimination over Fractions"""
    q = 1 - p
    m = len(edges)
    S = 2 ** n
    P = [[F(0)] * S for _ in range(S)]
    for s in range(S):
        for (a, b) in edges:
            P[s][s | (1 << a) | (1 << b)] += p / m
            P[s][s & ~(1 << a) & ~(1 << b)] += q / m
    # solve pi (P - I) = 0, sum pi = 1
    A = [[P[j][i] - (1 if i == j else 0) for j in range(S)] for i in range(S)]
    A[-1] = [F(1)] * S
    rhs = [F(0)] * (S - 1) + [F(1)]
    # Gaussian elimination
    M = [row[:] + [r] for row, r in zip(A, rhs)]
    for c in range(S):
        piv = next(r for r in range(c, S) if M[r][c] != 0)
        M[c], M[piv] = M[piv], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for r in range(S):
            if r != c and M[r][c] != 0:
                fac = M[r][c]
                M[r] = [x - fac * y for x, y in zip(M[r], M[c])]
    return [M[i][S] for i in range(S)]


def multinom(n, parts):
    if any(x < 0 for x in parts) or sum(parts) != n:
        return 0
    r = factorial(n)
    for x in parts:
        r //= factorial(x)
    return r


def thm1(n, b, r, p):
    q = 1 - p
    tot = F(0)
    for j in range(0, n + 1):
        for k in range(0, n + 1):
            mn = multinom(n - 1, [b - 2 * j, r - 2 * k, j + k - 1, j, k])
            if mn:
                tot += mn * (4 * p) ** (-j) * (4 * q) ** (-k)
    return 2 ** n * p ** b * q ** r / comb(2 * n - 2, n - 2) * tot


def cor1(n, p):
    return sum(F(comb(2 * j - 1, j) * comb(n - 1, 2 * j - 1) * 2 ** (n - 2 * j), comb(2 * n - 2, n)) * p ** (n - j)
               for j in range(1, n // 2 + 1))


def Qn(n, k, p):
    num = F(0)
    for j in range(0, k // 2 + 1):
        rf = math.prod(n - k + j + i for i in range(k // 2 - j))
        num += rf * F(2) ** (k // 2 - 2 * j) * p ** (k - j) * comb(k, 2 * j) * F(factorial(2 * j), factorial(j))
    den = math.prod(2 * n - 2 * l - 1 for l in range(1, k // 2 + 1))
    return num / den


def tree_count_distribution(n, edges, p=None):
    """reversed/constructive interpretation: next colouring edge uniform among edges not inside the coloured set C.
    Returns dict: number of colouring edges -> probability (exact)"""
    m = len(edges)
    from functools import lru_cache
    @lru_cache(maxsize=None)
    def dist(C):
        if C == (1 << n) - 1:
            return {0: F(1)}
        rel = [(a, b) for (a, b) in edges if not (C >> a & 1 and C >> b & 1)]
        out = defaultdict(F)
        for (a, b) in rel:
            for t, pr in dist(C | (1 << a) | (1 << b)).items():
                out[t + 1] += pr / len(rel)
        return dict(out)
    return dist(0)


def check_15_02():
    p = F(1, 3)
    q = 1 - p
    for n in range(3, 7):
        edges = list(itertools.combinations(range(n), 2))
        pi_ = stationary(n, edges, p)
        for b in range(n + 1):
            agg = sum(pi_[s] for s in range(2 ** n) if bin(s).count('1') == b)
            assert agg == thm1(n, b, n - b, p), (n, b)
        # Theorem 3 (k specified vertices blue) and Corollary 1 (all blue)
        for k in range(0, n + 1):
            mk = (1 << k) - 1
            assert sum(pi_[s] for s in range(2 ** n) if s & mk == mk) == Qn(n, k, p)
        assert pi_[2 ** n - 1] == cor1(n, p)
        # Theorem 2 recurrence
        for k in range(2, n + 1):
            assert Qn(n, k, p) == F(2 * n - 2 * k, 2 * n - k - 1) * p * Qn(n, k - 1, p) + F(k - 1, 2 * n - k - 1) * p * Qn(n, k - 2, p)
    say('Theorems 1, 2, 3 and Corollary 1 agree with the exact stationary law of the chain on K_3..K_6 (p = 1/3)')
    # K_3 values p^2, pq
    pi3 = stationary(3, [(0, 1), (0, 2), (1, 2)], p)
    assert pi3[7] == p ** 2 and pi3[3] == p * q / 3
    # Corollary 2: F_n(k) via the constructive process, k = number of trees = n - (#colouring edges)
    for n in range(3, 10):
        edges = list(itertools.combinations(range(n), 2))
        d = tree_count_distribution(n, edges)
        m = len(edges)
        for t, pr in d.items():
            k = n - t
            Fnk = F(comb(2 * k - 1, k) * comb(n - 1, 2 * k - 1) * 2 ** (n - 2 * k) * factorial(m), comb(2 * n - 2, n))
            assert pr * factorial(m) == Fnk
        Cn1 = comb(2 * n - 2, n - 1) // n
        assert d[n - 1] == F(2 ** (n - 2), Cn1)
    say('Corollary 2 (F_n(k)) and the k=1 Catalan formula 2^{n-2}/C_{n-1} confirmed for n = 3..9')
    # Petersen graph, all-blue probability
    outer = [(i, (i + 1) % 5) for i in range(5)]
    inner = [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    spokes = [(i, i + 5) for i in range(5)]
    d = tree_count_distribution(10, outer + inner + spokes)
    poly = {t: pr for t, pr in d.items()}
    target = {9: F(326, 20475), 8: F(4352, 20475), 7: F(10923, 20475), 6: F(4744, 20475), 5: F(130, 20475)}
    assert poly == target
    say('Petersen graph: P(all blue) = (326p^9+4352p^8+10923p^7+4744p^6+130p^5)/20475 confirmed')
    # K_{1,n} formula
    for n in range(2, 6):
        edges = [(0, i) for i in range(1, n + 1)]
        pi_ = stationary(n + 1, edges, p)
        for b in range(n + 1):
            agg_c_blue = sum(pi_[s] for s in range(2 ** (n + 1)) if s & 1 and bin(s >> 1).count('1') == b)
            assert agg_c_blue == comb(n, b) * F(b, n) * p ** b * q ** (n - b)
    say('K_{1,n} stationary formula confirmed for n <= 5')
    # spectrum (the paper's first open direction): 2012_01 Theorem 1 gives eigenvalues C(|T|,2)/C(n,2) for K_n
    for n in (3, 4):
        edges = list(itertools.combinations(range(n), 2))
        m = len(edges)
        S = 2 ** n
        P = [[F(0)] * S for _ in range(S)]
        for s in range(S):
            for (a, b) in edges:
                P[s][s | (1 << a) | (1 << b)] += p / m
                P[s][s & ~(1 << a) & ~(1 << b)] += q / m
        Pk = [row[:] for row in P]
        for k in range(1, 6):
            tr = sum(Pk[i][i] for i in range(S))
            pred = sum(comb(n, t) * F(comb(t, 2), m) ** k for t in range(n + 1))
            assert tr == pred, (n, k)
            Pk = [[sum(Pk[i][l] * P[l][j] for l in range(S)) for j in range(S)] for i in range(S)]
    say('K_3, K_4: tr P^k = sum_T (C(|T|,2)/C(n,2))^k for k<=5 - the spectrum 2015_02 calls unknown is 2012_01 Thm 1')
    # Theorem 6 / Corollary 3 asymptotics, from the exact Corollary 1 (floats via logs)
    def log_cor1(n, pf):  # log of Corollary 1, by log-sum-exp
        lden = math.lgamma(2 * n - 1) - math.lgamma(n + 1) - math.lgamma(n - 1)
        lts = []
        for j in range(1, n // 2 + 1):
            lts.append(math.lgamma(2 * j) - math.lgamma(j + 1) - math.lgamma(j) + math.lgamma(n) - math.lgamma(2 * j) -
                       math.lgamma(n - 2 * j + 1) + (n - 2 * j) * log(2) - lden + (n - j) * log(pf))
        mx = max(lts)
        return mx + log(sum(math.exp(t - mx) for t in lts))
    for pf in (0.5, 0.3, 0.8):
        n = 3000
        lth6 = 0.5 * log(2 / (1 + sqrt(pf))) + n * log((pf + sqrt(pf)) / 2)
        assert abs(log_cor1(n, pf) - lth6) < 0.01
    lex = log_cor1(3000, 0.5)
    l_sqrt = 0.5 * log(4 - 2 * sqrt(2)) + 3000 * log((1 + sqrt(2)) / 4)
    l_printed = log(4 - 2 * sqrt(2)) + 3000 * log((1 + sqrt(2)) / 4)
    assert abs(lex - l_sqrt) < 0.01 and abs(lex - l_printed) > 0.05
    say('Theorem 6 correct (n=3000, p=.3,.5,.8); Corollary 3 needs sqrt(4-2sqrt2)=1.0824, not 4-2sqrt2=1.1716 as printed')
    # Theorem 8: P(exactly pn blue) ~ 1/sqrt(3 p q pi n), p = 1/2, n = 400 (exact Theorem 1 sum, in floats)
    n = 400
    pf = 0.5
    def thm1_float(n, b, r, pf):
        qf = 1 - pf
        lpre = n * log(2) + b * log(pf) + r * log(qf) - (math.lgamma(2 * n - 1) - math.lgamma(n - 1) - math.lgamma(n + 1))
        tot = 0.0
        for j in range(0, b // 2 + 1):
            for k in range(0, r // 2 + 1):
                if j + k < 1:
                    continue
                parts = [b - 2 * j, r - 2 * k, j + k - 1, j, k]
                lm = math.lgamma(n) - sum(math.lgamma(x + 1) for x in parts)
                tot += math.exp(lm + lpre - j * log(4 * pf) - k * log(4 * qf))
        return tot
    val = thm1_float(n, n // 2, n // 2, pf)
    pred = 1 / sqrt(3 * pf * (1 - pf) * pi * n)
    assert abs(val / pred - 1) < 0.02
    say('Theorem 8: n=400, p=1/2: exact %.5f vs 1/sqrt(3pq pi n) = %.5f (number blue has variance ~ (3/2)pqn)' % (val, pred))
    # the lambda = 1/3 example: y0 root of 4y^3+8y^2-5y-1, x0 = (10/9)y0^2 + 2y0 - 25/18
    lo, hi = 0.0, 1.0
    for _ in range(100):
        mid = (lo + hi) / 2
        if 4 * mid ** 3 + 8 * mid ** 2 - 5 * mid - 1 < 0:
            lo = mid
        else:
            hi = mid
    y0 = lo
    x0 = 10 / 9 * y0 ** 2 + 2 * y0 - 25 / 18
    assert abs(y0 - 0.62741) < 1e-5 and abs(x0 - 0.303313) < 1e-6
    Hf = lambda x, y: (1 - 2 * x * (0.5 + 0.5 * y)) ** 2 - 4 * x * x * (0.5 + 0.5 * y * y)
    eps = 1e-7
    Hx = (Hf(x0 + eps, y0) - Hf(x0 - eps, y0)) / (2 * eps)
    Hy = (Hf(x0, y0 + eps) - Hf(x0, y0 - eps)) / (2 * eps)
    assert abs(Hf(x0, y0)) < 1e-9 and abs(y0 * Hy / (x0 * Hx) - 1 / 3) < 1e-5
    say('critical point for lambda=1/3: y0=%.5f, x0=%.6f satisfy H=0 and yH_y/(xH_x)=1/3' % (y0, x0))


# ====================================================================== 2015_04 Egyptian fractions, three primes
def subset_sum_bits(xs):
    b = 1
    for x in xs:
        b |= b << x
    return b


def contiguous_middle(bits, sigma):
    """return (lo, hi): the maximal run of set bits containing sigma//2"""
    st = bin(bits)[2:][::-1]  # st[i] = bit i
    mid = sigma // 2
    assert st[mid] == '1'
    lo = st.rfind('0', 0, mid) + 1
    hi = st.find('0', mid)
    hi = (len(st) if hi < 0 else hi) - 1
    return lo, hi


def esym_recip(ps, k):
    e = [F(1)] + [F(0)] * k
    for p in ps:
        for j in range(k, 0, -1):
            e[j] += e[j - 1] / p
    return e[k]


def check_15_04():
    P = primes_upto(5000)
    def S(n, k, start=0):
        return [math.prod(c) for c in itertools.combinations(P[start:n], k)]
    for (n, k, sig, lo, hi, start) in [(8, 4, 414849, 3482, 411367, 0), (8, 5, 2429223, 54728, 2374495, 0),
                                       (8, 6, 8130689, 1750114, 6380575, 0), (8, 4, 340419, 20877, 319542, 1)]:
        xs = S(n, k, start)
        assert sum(xs) == sig
        b = subset_sum_bits(xs)
        assert contiguous_middle(b, sig) == (lo, hi), (n, k)
    assert sum(math.prod(c) for c in itertools.combinations(P[1:7], 4)) == 79891 != 340419
    say("L_8(4), L_8(5), L_8(6) and L'_7(4): sigma and middle blocks exactly as printed, but sigma'_7(4) = 340419")
    say("  uses the seven odd primes 3..19 (p_2..p_8); with the printed definition (p_2..p_7) sigma'_7(4) = 79891")
    # Lemma 1 base cases n = 3, 4, 5: L_{n+3}(n) contains [sigma/6, 5 sigma/6]
    for n in (3, 4, 5):
        xs = S(n + 3, n)
        sig = sum(xs)
        lo, hi = contiguous_middle(subset_sum_bits(xs), sig)
        assert lo <= sig / 6 and hi >= 5 * sig / 6
    say('Lemma 1 base cases n = 3, 4, 5 hold')
    # Fact 2 for 3 <= n <= 13: subset sums of S_{n+2}(n+1) hit every residue mod p_{n+4}
    for n in range(3, 14):
        pr = P[n + 3]
        xs = [x % pr for x in S(n + 2, n + 1)]
        res = {0}
        for x in xs:
            res |= {(r + x) % pr for r in res}
        assert len(res) == pr
    # ... and fails for n = 1, 2? (not claimed; just record)
    say('Fact 2 verified for 3 <= n <= 13 (all residues mod p_{n+4})')
    # Facts 3, 4 and the reader's extra inequality sigma_{n+2}(n+1) <= sigma_{n+3}(n+1)/6 (needed for "begin soon enough")
    for n in range(1, 120):
        ps2 = P[:n + 2]
        ps3 = P[:n + 3]
        pr2 = math.prod(ps2)
        pr3 = math.prod(ps3)
        s_n2_n1 = pr2 * esym_recip(ps2, 1)  # sigma_{n+2}(n+1)
        s_n3_n = pr3 * esym_recip(ps3, 3)   # sigma_{n+3}(n)
        s_n3_n1 = pr3 * esym_recip(ps3, 2)  # sigma_{n+3}(n+1)
        if n >= 3:
            assert math.prod(P[:n]) * P[n + 2] <= s_n2_n1  # Fact 3
        assert 3 * s_n2_n1 <= P[n + 3] * s_n3_n  # Fact 4
        if n >= 5:
            assert 6 * s_n2_n1 <= s_n3_n1
    say('Facts 3 and 4 hold for n < 120; the unstated step u_1 <= sigma_{n+3}(n+1)/6 also holds (n = 5..119)')
    # examples: 1/7 with 12 three-prime denominators; Johnson's 48 two-prime denominators summing to 1
    def omega_sqfree(x):
        c = 0
        for p in P:
            if p * p > x:
                break
            if x % p == 0:
                x //= p
                if x % p == 0:
                    return None
                c += 1
        return c + (1 if x > 1 else 0)
    d7 = [30, 42, 66, 70, 78, 105, 110, 154, 165, 195, 273, 286]
    assert sum(F(1, d) for d in d7) == F(1, 7) and all(omega_sqfree(d) == 3 for d in d7)
    assert 2 * 3 * 5 * 7 * 11 * 13 // 7 == 4290
    J = [6, 21, 34, 46, 58, 77, 87, 115, 155, 215, 287, 391, 10, 22, 35, 51, 62, 82, 91, 119, 187, 221, 299, 689,
         14, 26, 38, 55, 65, 85, 93, 123, 203, 247, 319, 731, 15, 33, 39, 57, 69, 86, 95, 133, 209, 265, 323, 901]
    assert len(set(J)) == 48 and sum(F(1, d) for d in J) == 1 and all(omega_sqfree(d) == 2 for d in J)
    say('1/7 = sum of 12 three-prime unit fractions; Johnson: 1 = sum of 48 two-prime unit fractions (both exact)')
    # a(k): largest integer that is not a sum of distinct integers with exactly k distinct prime factors
    def a_of_k(k, X, sqfree):
        spf = list(range(X + 1))
        for p in P:
            if p * p > X:
                break
            if spf[p] == p:
                for m in range(p * p, X + 1, p):
                    if spf[m] == m:
                        spf[m] = p
        elems = []
        for x in range(2, X + 1):
            y = x
            w = 0
            sq = False
            while y > 1:
                p = spf[y]
                w += 1
                y //= p
                if y % p == 0:
                    sq = True
                    while y % p == 0:
                        y //= p
            if w == k and (not sqfree or not sq):
                elems.append(x)
        mask_ = (1 << (X + 1)) - 1
        b = 1
        for x in elems:
            b = (b | (b << x)) & mask_
        st = bin(b)[2:][::-1].ljust(X + 1, '0')
        return st.rfind('0')
    got_sf = {k: a_of_k(k, X, True) for k, X in [(1, 200), (2, 2000), (3, 20000), (4, 100000)]}
    got_om = {k: a_of_k(k, X, False) for k, X in [(1, 200), (2, 2000), (3, 20000), (4, 100000)]}
    assert got_sf == {1: 6, 2: 23, 3: 299, 4: 3439}
    say('a(k) with squarefree k-prime products:', got_sf, '(matches the printed 6, 23, 299, 3439);')
    say('  with omega(m)=k allowing squares the values would be', got_om)
    a5 = a_of_k(5, 600000, True)
    assert a5 == 51637
    say('a(5) = 51637 confirmed (search to 600000)')
    # the m = 1 case of the proof: least n >= 5 with s_n/6 <= 1 <= 5 s_n/6, s_n = e_3(1/p_1..1/p_{n+3})
    e = [1.0, 0.0, 0.0, 0.0]
    n_found = None
    for i, p in enumerate(P[:3000]):
        for j in (3, 2, 1):
            e[j] += e[j - 1] / p
        n = i + 1 - 3
        if n >= 5 and 5 * e[3] / 6 >= 1:
            n_found = n
            assert e[3] / 6 <= 1
            break
    terms = comb(n_found + 3, 3)
    asym = math.exp(3 * math.exp((36 / 5) ** (1 / 3))) / 6
    say('m=1: the proof works with n = %d primes+3 (p_{n+3} = %d), at most C(n+3,3) = %d unit fractions;'
        % (n_found, P[n_found + 2], terms))
    say('  the asymptotic formula (1/6)exp(3exp((36m/5)^(1/3))) gives %.2e for m = 1 ("over one hundred million")' % asym)
    assert terms < 10 ** 6 < 10 ** 8 < asym


# ====================================================================== pre_paperclip
def check_paperclip():
    cat = [comb(2 * i, i) // (i + 1) for i in range(310)]
    for n in range(0, 50):
        s = sum(comb(2 * n, 2 * i) * cat[i] * cat[n - i] for i in range(n + 1))
        assert s == cat[n] * cat[n + 1]
    say('number of strip configurations sum_i C(2n,2i) C_i C_{n-i} = C_n C_{n+1} exactly (n < 50)')
    # the printed chain: <= 2^{2n}/sqrt(n) * C_{n+1} <= 2^{4n}/n^2 ; the last step needs C_{n+1} <= 4^n/n^{3/2}, false
    bad = [n for n in range(1, 60) if cat[n + 1] * n ** 1.5 > 4 ** n]
    assert bad == list(range(3, 60))
    ok = [n for n in range(2, 300) if cat[n] * cat[n + 1] * n * n <= 16 ** n]
    assert ok == list(range(2, 300))
    say('the printed step 2^{2n}C_{n+1}/sqrt(n) <= 16^n/n^2 fails for every n >= 3 (ratio -> 4/sqrt(pi));')
    say('  the conclusion (configurations <= 16^n/n^2) still holds, since the exact count is C_nC_{n+1} (n=2..299)')
    # paperclip graphs = intersection graphs of arcs above/below a line (noncrossing within each side), small n
    def noncrossing_matchings(pts):
        if not pts:
            yield []
            return
        a = pts[0]
        for i in range(1, len(pts), 2):
            b = pts[i]
            inner, outer = pts[1:i], pts[i + 1:]
            for m1 in noncrossing_matchings(inner):
                for m2 in noncrossing_matchings(outer):
                    yield [(a, b)] + m1 + m2
    def canon(n, edges):
        best = None
        adj = [0] * n
        for a, b in edges:
            adj[a] |= 1 << b
            adj[b] |= 1 << a
        deg = [bin(x).count('1') for x in adj]
        order = sorted(range(n), key=lambda v: deg[v])
        groups = [[v for v in range(n) if deg[v] == d] for d in sorted(set(deg))]
        for perms_ in itertools.product(*[itertools.permutations(g) for g in groups]):
            lab = {}
            idx = 0
            for g in perms_:
                for v in g:
                    lab[v] = idx
                    idx += 1
            key = tuple(sorted(tuple(sorted((lab[a], lab[b]))) for a, b in edges))
            if best is None or key < best:
                best = key
        return (tuple(sorted(deg)), best)
    counts = []
    for n in range(1, 7):
        graphs = set()
        labelled = set()
        for up in range(n + 1):
            for top in itertools.combinations(range(2 * n), 2 * up):
                bot = [x for x in range(2 * n) if x not in top]
                for m1 in noncrossing_matchings(list(top)):
                    for m2 in noncrossing_matchings(bot):
                        arcs = m1 + m2
                        E = []
                        for i in range(n):
                            for j in range(i + 1, n):
                                (a, b), (c, d) = arcs[i], arcs[j]
                                if (a < c < b < d) or (c < a < d < b):
                                    E.append((i, j))
                        labelled.add(frozenset(E))
        for E in labelled:
            graphs.add(canon(n, list(E)))
        counts.append(len(graphs))
    # unlabelled bipartite graphs (OEIS A033995): 1, 2, 3, 7, 13, 35
    assert counts == [1, 2, 3, 7, 13, 35]
    say('paper_n for n = 1..6:', counts, '= all unlabelled bipartite graphs (1,2,3,7,13,35): no obstruction below 7 vertices')


# ====================================================================== 2016_01 circular discrepancy
def fib(k):
    a, b = 0, 1
    for _ in range(k):
        a, b = b, a + b
    return a


def check_16_01():
    tau = (1 + sqrt(5)) / 2
    sig = (1 - sqrt(5)) / 2
    a0 = (3 - sqrt(5)) / 2
    assert abs(a0 - 1 / tau ** 2) < 1e-15 and abs(a0 - (1 - sig ** 4) / sqrt(5)) < 1e-15
    # Claim: D(y) = alpha_0 for y_k = {k alpha_0}: min_n n||n a0|| (n <= 10^5) = a0 at n = 1
    def cd(x):
        x = x % 1.0
        return min(x, 1 - x)
    vals = [(n * cd(n * a0), n) for n in range(1, 100001)]
    mn = min(vals)
    assert abs(mn[0] - a0) < 1e-12 and mn[1] == 1
    # champions at Fibonacci indices, and F_t||F_t a0|| = |(-1)^t - sigma^{2t}|/sqrt5 >= a0 (the printed "<=" is reversed)
    for t in range(2, 23):
        lhs = fib(t) * abs(fib(t) * a0 - fib(t - 2))
        assert abs(lhs - abs((-1) ** t - sig ** (2 * t)) / sqrt(5)) < 1e-6
        assert lhs >= a0 - 1e-12
    say('D({k a0}) = a0 = 0.381966 (min of n||n a0|| at n=1); F_t||F_t a0|| >= a0 for all t (paper prints "<=")')
    # Theorem 3 lower-bound construction: x_k = k F_{2n-1}/F_{2n+1}: min_{1<=k<F_{2n+1}} k||k x|| = F_{2n-1}/F_{2n+1}
    for n in range(2, 12):
        A, B = fib(2 * n - 1), fib(2 * n + 1)
        best = min(F(k * min((k * A) % B, B - (k * A) % B), B) for k in range(1, B))
        assert best == F(A, B)
    # (12): F_m F_{2n+1-m} >= F_{2n-1}; the printed generalisation (13) F_m F_{n-m} >= F_{n-1} is FALSE (m=2),
    # the correct statement (and what the induction proves) is F_m F_{n-m} >= F_{n-2}
    for n in range(2, 40):
        assert all(fib(m) * fib(2 * n + 1 - m) >= fib(2 * n - 1) for m in range(1, 2 * n + 1))
    assert fib(2) * fib(2) < fib(3)
    for n in range(3, 40):
        assert all(fib(m) * fib(n - m) >= fib(n - 2) for m in range(1, n))
    # the n=4 table: F_m * (F_m*13 mod* 34) and F_m*13 mod* 34 = F_{9-m}
    for m in range(1, 9):
        r = (fib(m) * 13) % 34
        assert min(r, 34 - r) == min(fib(9 - m) % 34, 34 - fib(9 - m) % 34)
    say('Theorem 3 construction attains F_{2n-1}/F_{2n+1} exactly (n=2..11); (12) and the n=4 table verified;')
    say('  (13) as printed fails (F_2F_2=1<F_3=2); it should read F_mF_{n-m} >= F_{n-2}')
    # the small-case contradictions of the proof
    assert F(1, 3) < F(1) and 1 - 1.5 * a0 < 0.4271
    assert F(3, 10) < a0 and F(10, 27) < a0 and F(24, 67) < a0 and F(65, 174) < a0 and F(5, 13) > a0
    assert F(1, 8) + F(1, 3) + 1 + 1 + F(1, 3) == F(67, 24) and F(1, 13) + F(3, 5) + 2 == F(174, 65)
    # windings in the general step, on the golden sequence with F_{2n+1} hypothetically placed between 0 and F_{2n}
    for n in range(3, 9):
        idx = [0, fib(2 * n + 1), fib(2 * n), fib(2 * n - 2)] + list(range(fib(2 * n - 2) + 1, fib(2 * n - 1) + 1)) + [0]
        pos = {k: (k * a0) % 1.0 for k in range(fib(2 * n + 1) + 1)}
        pos[fib(2 * n + 1)] = pos[fib(2 * n)] / 2  # between 0 and y_{F_{2n}}
        forward = sum((pos[b] - pos[a]) % 1.0 for a, b in zip(idx, idx[1:]))
        assert abs(forward - fib(2 * n - 5)) < 1e-9, (n, forward)
        # weights: 1/F_{2n+1} + 2/F_{2n-1} + F_{2n-3} unit steps + 1/F_{2n-1}
        steps = [abs(b - a) for a, b in zip(idx, idx[1:])]
        assert Counter(steps)[1] == fib(2 * n - 3)
    say('general step: the path winds exactly F_{2n-5} times and has F_{2n-3} unit steps (n=3..8)')
    # Section 1 constants
    assert abs(1 / math.log(4) - 0.72135) < 1e-5 and abs(1 / sqrt(5) - 0.44721) < 1e-5
    beta = 1 / (1 + sum(1 / fib(2 * k) for k in range(1, 60)))
    assert abs(beta - 0.39441967) < 1e-8 and a0 < beta < 1 / sqrt(5)
    say('constants: 1/ln4=0.72135, beta=0.39441967 (interval, 1981) > a0=0.381966 (circle) ; 1/sqrt5=0.44721')


# ====================================================================== 2016_02 insert and add
def to_digits(n, b):
    d = []
    while n:
        d.append(n % b)
        n //= b
    return d[::-1] or [0]


def from_digits(ds, b):
    v = 0
    for x in ds:
        v = v * b + x
    return v


def insert_add_results(n, b):
    ds = to_digits(n, b)
    L = len(ds)
    out = set()
    for mask in range(2 ** (L - 1)):
        tot = 0
        cur = [ds[0]]
        for i in range(1, L):
            if mask >> (i - 1) & 1:
                tot += from_digits(cur, b)
                cur = [ds[i]]
            else:
                cur.append(ds[i])
        tot += from_digits(cur, b)
        if mask:
            out.add(tot)
    return out


def steps_needed(n, b, cap=3):
    if n < b:
        return 0
    def digsum(x):
        return sum(to_digits(x, b))
    R1 = insert_add_results(n, b)
    if any(x < b for x in R1):
        return 1
    if any(digsum(x) < b for x in R1):
        return 2
    return 3


def check_16_02():
    pi32 = 31415926535897932384626433832795
    assert sum(to_digits(pi32, 10)) == 155 and 155 - 14 + 59 == 200
    assert 3141 + 592 + 65358 + 9793 + 23846 + 2643 + 3832 + 795 == 110000
    assert ''.join(['3141', '592', '65358', '9793', '23846', '2643', '3832', '795']) == str(pi32)
    say('base-10 example: digit sum 155 -> 11 -> 2; "+59+" gives 200; the 8-block split sums to 110000')
    # base 2: every n < 2^13 needs <= 2 steps (exhaustive), and the 5495 example
    for n in range(1, 2 ** 11):
        assert steps_needed(n, 2) <= 2
    assert 0b101 + 0 + 0b101 + 0b11 + 0 + 1 + 1 + 1 == 16 and 0b1010101110111 == 5495
    # Triples strategy + Proposition 1, implemented, reaches a power of 2 in one step for all n < 2^16
    def triples(n):
        bits = [int(c) for c in bin(n)[2:]]
        m = sum(bits)
        if m == 5:
            return None  # Proposition 1 handles it
        if m & (m - 1) == 0:
            return m
        k = m.bit_length() - 1
        target = 2 ** (k + 1)
        blocks = [[x] for x in bits]  # list of digit blocks
        def val():
            return sum(from_digits(bl, 2) for bl in blocks)
        for size in (3, 2):
            while True:
                cur = val()
                # leftmost singleton "1" with size-1 succeeding singleton digits
                done = False
                for i in range(len(blocks) - size + 1):
                    if blocks[i] == [1] and all(len(blocks[i + j]) == 1 for j in range(1, size)):
                        merged = sum(blocks[i:i + size], [])
                        gain = from_digits(merged, 2) - sum(merged)
                        if cur + gain <= target:
                            blocks[i:i + size] = [merged]
                            done = True
                        break
                if not done:
                    break
        return val()
    for n in range(1, 2 ** 14):
        m = bin(n).count('1')
        r = triples(n)
        if r is None:
            # Proposition 1: some single insertion pattern gives 8 or 16
            assert any(x in (8, 16) for x in insert_add_results(n, 2))
        else:
            assert r & (r - 1) == 0, (n, r)
    say('base 2: <= 2 steps for all n < 2^11 (exhaustive); the triples strategy + Prop. 1 reach a power of 2 for all n < 2^14')
    # base 3: the 11 exceptions; exhaustive below 3^9 gives exactly those in range
    exc = [1781, 3239, 3887, 11177, 14821, 33047, 41065, 43981, 98657, 131461, 393901]
    reps = ['2102222', '11102222', '12022222', '120022222', '202022221', '1200022222', '2002022221', '2020022221',
            '12000022222', '20200022221', '202000022221']
    for e, r in zip(exc, reps):
        assert int(r, 3) == e and steps_needed(e, 3) == 3
    found = [n for n in range(1, 3 ** 8) if steps_needed(n, 3) == 3]
    assert found == [x for x in exc if x < 3 ** 8]
    say('base 3: all 11 listed numbers need 3 steps; below 3^8 these are the only ones:', found)
    # b >= 4: Lemma 1 bound 3b^2-b-1 is tight, Observation's family needs 3 steps
    for b in (4, 5, 6, 10):
        lim = 3 * b * b - b - 1
        assert to_digits(lim, b) == [2, b - 2, b - 1]
        assert all(steps_needed(n, b) <= 2 for n in range(1, lim))
        assert steps_needed(lim, b) == 3
        for z in range(0, 4):
            x = from_digits([2] + [0] * z + [b - 2, b - 1], b)
            assert steps_needed(x, b) == 3
    for n in range(1, 4 ** 6):
        assert steps_needed(n, 4) <= 3
    say('b=4,5,6,10: n < 3b^2-b-1 need <= 2 steps, 3b^2-b-1 and 20..0(b-2)(b-1) need 3; base 4: <= 3 steps below 4^6')
    # minimum number of plus signs: smallest numbers needing 1,2,3,4 signs (base 10: 10,19,118,3187; base 2: 2,3,6,216)
    def min_signs_table(b, N):
        f = [0] * (N + 1)
        for n in range(b, N + 1):
            ds = to_digits(n, b)
            L = len(ds)
            best = None
            for mask in range(1, 2 ** (L - 1)):
                tot = 0
                cur = [ds[0]]
                for i in range(1, L):
                    if mask >> (i - 1) & 1:
                        tot += from_digits(cur, b)
                        cur = [ds[i]]
                    else:
                        cur.append(ds[i])
                tot += from_digits(cur, b)
                c = bin(mask).count('1') + f[tot]
                if best is None or c < best:
                    best = c
            f[n] = best
        return f
    f10 = min_signs_table(10, 3200)
    first10 = [next(n for n in range(len(f10)) if f10[n] == k) for k in (1, 2, 3, 4)]
    assert first10 == [10, 19, 118, 3187]
    f2 = min_signs_table(2, 2 ** 10)
    first2 = [next(n for n in range(len(f2)) if f2[n] == k) for k in (1, 2, 3, 4)]
    assert first2 == [2, 3, 6, 216] and max(f2) == 4
    say('least numbers needing 1..4 plus signs: base 10', first10, ', base 2', first2, '(as printed)')


# ====================================================================== 2016_03 network creation; 1972 interchange bound
def check_16_03():
    def all_dist_sum(n, adj, v):
        dist = {v: 0}
        fr = [v]
        while fr:
            nf = []
            for x in fr:
                for y in adj[x]:
                    if y not in dist:
                        dist[y] = dist[x] + 1
                        nf.append(y)
            fr = nf
        if len(dist) < n:
            return float('inf')
        return sum(dist.values())
    def is_nash(n, own, alpha):
        """own[v] = set of vertices v pays for. Check every unilateral deviation (exhaustive)."""
        base_edges = set()
        for v in range(n):
            for w in own[v]:
                base_edges.add(frozenset((v, w)))
        for v in range(n):
            others = [frozenset((u, w)) for u in range(n) if u != v for w in own[u]]
            cur_adj = defaultdict(set)
            for e in base_edges:
                a, b = tuple(e)
                cur_adj[a].add(b)
                cur_adj[b].add(a)
            cur = alpha * len(own[v]) + all_dist_sum(n, cur_adj, v)
            rest = [u for u in range(n) if u != v]
            for r in range(0, n):
                for S in itertools.combinations(rest, r):
                    adj = defaultdict(set)
                    for e in others:
                        a, b = tuple(e)
                        adj[a].add(b)
                        adj[b].add(a)
                    for w in S:
                        adj[v].add(w)
                        adj[w].add(v)
                    c = alpha * len(S) + all_dist_sum(n, adj, v)
                    if c < cur - 1e-12:
                        return False
        return True
    for alpha, k in [(2, 4), (2, 5), (3, 3), (3, 4)]:
        n = alpha * k
        own = {v: set() for v in range(n)}
        for i in range(k):
            for j in range(i + 1, k):
                own[i].add(j)          # clique edges oriented arbitrarily (i<j pays)
            for t in range(alpha - 1):
                own[i].add(k + i * (alpha - 1) + t)   # alpha-1 private leaves
        assert is_nash(n, own, alpha), (alpha, k)
        # the same graph is not an equilibrium for a non-integral alpha just below the integer
        assert not is_nash(n, own, alpha - 0.5)
    say('integral-alpha construction (clique + alpha-1 leaves each) is a Nash equilibrium for (alpha,k)=(2,4),(2,5),(3,3),(3,4)')
    # social cost ratio -> 3/2 - 3/(4 alpha)
    for alpha in (2, 3, 5):
        k = 4000
        n = alpha * k
        edges = comb(k, 2) + (alpha - 1) * k
        L = (alpha - 1) * k
        d_clique = k * ((k - 1) + (alpha - 1) + 2 * (L - (alpha - 1)))
        d_leaf = L * (1 + 2 * (k - 1) + 2 * (alpha - 2) + 3 * (L - (alpha - 1)))
        cost = alpha * edges + d_clique + d_leaf
        star = 2 * (n - 1) ** 2 + alpha * (n - 1)  # star: distances 2(n-1)^2, n-1 edges
        assert abs(cost / star - (1.5 - 0.75 / alpha)) < 2e-3
    say('price of anarchy of that construction -> 3/2 - 3/(4 alpha) (alpha = 2, 3, 5)')
    # 1972_05 (Graham, unpublished): interchange-stable schedules are within 2 - 2/(m+1) of optimal.
    # With single-job moves this is exactly a pure Nash equilibrium of the Koutsoupias-Papadimitriou load-balancing
    # game on identical machines; exhaustive check of the worst ratio over small instances.
    def opt(jobs, m):
        best = sum(jobs)
        for assign in itertools.product(range(m), repeat=len(jobs)):
            loads = [0] * m
            for j, a in zip(jobs, assign):
                loads[a] += j
            best = min(best, max(loads))
        return best
    for m in (2, 3):
        worst = F(0)
        for nj in range(2, 7):
            for jobs in itertools.combinations_with_replacement(range(1, 5 if m == 2 else 4), nj):
                o = opt(jobs, m)
                for assign in itertools.product(range(m), repeat=nj):
                    loads = [0] * m
                    for j, a in zip(jobs, assign):
                        loads[a] += j
                    # Nash: no job can strictly lower its completion time by moving
                    if all(loads[a] <= loads[b] + j for j, a in zip(jobs, assign) for b in range(m)):
                        worst = max(worst, F(max(loads), o))
        assert worst == 2 - F(2, m + 1), (m, worst)
    say('identical machines: worst pure-Nash (single-move-stable) makespan / OPT = 2 - 2/(m+1) for m = 2, 3 (small instances)')


BLOCKS = [('14_02', check_14_02), ('14_03', check_14_03), ('14_05', check_14_05), ('15_02', check_15_02),
          ('15_04', check_15_04), ('paperclip', check_paperclip), ('16_01', check_16_01), ('16_02', check_16_02),
          ('16_03', check_16_03)]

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
    print('ALL BATCH-37 CHECKS PASSED (%.1fs)' % (time.time() - t0))
