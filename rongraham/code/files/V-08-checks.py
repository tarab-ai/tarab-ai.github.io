#!/usr/bin/env python3
"""V-08 independent checks for FINDINGS #194 #195 #196 #199 #200 #201 #204 #205 #206 #208 #210.

Plain python3, standard library only.  Default run < 2 min; `--slow` extends some ranges
(Kronecker to n <= 10^7, sum-set search to larger n, horseshoe BFS to larger decks).
"""
import sys, itertools, math
from fractions import Fraction as F
from functools import lru_cache
from decimal import Decimal, getcontext

SLOW = '--slow' in sys.argv
def say(*a):
    print(*a, flush=True)

# ---------------------------------------------------------------- #194
def check_194():
    # OPT by DP over (sorted) load vectors
    def opt(jobs, m):
        states = {tuple([0] * m)}
        for j in sorted(jobs, reverse=True):
            new = set()
            for s in states:
                for i in range(m):
                    t = list(s); t[i] += j
                    new.add(tuple(sorted(t)))
            states = new
        return min(max(s) for s in states)

    def schedules(jobs, m):
        # all assignments with machine-symmetry broken (first job on machine 0, etc.)
        n = len(jobs)
        def rec(k, used, assign):
            if k == n:
                yield list(assign); return
            for i in range(min(used + 1, m)):
                assign.append(i)
                yield from rec(k + 1, max(used, i + 1), assign)
                assign.pop()
        yield from rec(0, 0, [])

    def loads_of(jobs, assign, m):
        L = [0] * m
        for j, a in zip(jobs, assign): L[a] += j
        return L

    def nash(jobs, assign, m):            # no job strictly gains by moving (= pair-max-decreasing move)
        L = loads_of(jobs, assign, m)
        return all(L[a] <= L[b] + j for j, a in zip(jobs, assign) for b in range(m) if b != a)

    def pair_swap_stable(jobs, assign, m):  # Nash + no swap lowering max of the two machines
        if not nash(jobs, assign, m): return False
        L = loads_of(jobs, assign, m)
        n = len(jobs)
        for x in range(n):
            for y in range(n):
                a, b = assign[x], assign[y]
                if a == b or jobs[x] == jobs[y]: continue
                na, nb = L[a] - jobs[x] + jobs[y], L[b] - jobs[y] + jobs[x]
                if max(na, nb) < max(L[a], L[b]): return False
        return True

    def literal_stable(jobs, assign, m):   # 1979 wording: no move / swap decreases C_max
        L = loads_of(jobs, assign, m); C = max(L); n = len(jobs)
        for x in range(n):
            for b in range(m):
                if b == assign[x]: continue
                L2 = L[:]; L2[assign[x]] -= jobs[x]; L2[b] += jobs[x]
                if max(L2) < C: return False
        for x in range(n):
            for y in range(x + 1, n):
                a, b = assign[x], assign[y]
                if a == b: continue
                L2 = L[:]; L2[a] += jobs[y] - jobs[x]; L2[b] += jobs[x] - jobs[y]
                if max(L2) < C: return False
        return True

    res = {}
    for m, sizes, nmax in [(2, 5, 7), (3, 4, 7)]:
        worst = {'nash': F(0), 'swap': F(0), 'lit': F(0)}
        for nj in range(1, nmax + 1):
            for jobs in itertools.combinations_with_replacement(range(1, sizes + 1), nj):
                o = opt(jobs, m)
                for a in schedules(jobs, m):
                    r = F(max(loads_of(jobs, a, m)), o)
                    if r <= worst['swap'] and r <= worst['nash'] and r <= worst['lit']:
                        continue
                    if r > worst['nash'] and nash(jobs, a, m): worst['nash'] = r
                    if r > worst['swap'] and pair_swap_stable(jobs, a, m): worst['swap'] = r
                    if r > worst['lit'] and literal_stable(jobs, a, m): worst['lit'] = r
        res[m] = worst
        assert worst['nash'] == 2 - F(2, m + 1), (m, worst)
        say(f'[194] m={m}: worst pure-Nash ratio = {worst["nash"]} (= 2-2/(m+1)); '
            f'moves+pair-swaps = {worst["swap"]}; literal C_max reading = {worst["lit"]}  (jobs<= {sizes}, n<= {nmax})')
    # extremal family is Nash and attains the bound for m = 2..6
    for m in range(2, 7):
        jobs = [m, m] + [1] * (m * (m - 1))
        assign = [0, 0] + [1 + i // m for i in range(m * (m - 1))]
        assert nash(jobs, assign, m) and opt(jobs, m) == m + 1
        assert F(max(loads_of(jobs, assign, m)), m + 1) == 2 - F(2, m + 1)
    say('[194] {m,m} + m(m-1) unit jobs is a pure Nash equilibrium with ratio 2m/(m+1) = 2-2/(m+1), m=2..6')
    # literal 1979 reading breaks the bound with ties for m >= 4
    for m in (4, 5, 6):
        k = 4
        jobs = [1] * (2 * k)
        assign = [0] * k + [1] * k
        assert literal_stable(jobs, assign, m)
        r = F(k, opt(jobs, m))
        assert r > 2 - F(2, m + 1)
        say(f'[194] literal "C_max cannot be decreased" reading, m={m}: two machines with {k} unit jobs, rest empty, '
            f'is stable, ratio {r} > 2-2/(m+1) = {2 - F(2, m + 1)}  (tie loophole)')
    return res

# ---------------------------------------------------------------- #195
def check_195():
    # edge flipping on K_n, state = subset of blue vertices; p = 1/3; Q = 3m P is integral
    for n in (3, 4, 5):
        edges = list(itertools.combinations(range(n), 2)); m = len(edges)
        N = 1 << n
        Q = [[0] * N for _ in range(N)]
        for s in range(N):
            for (u, v) in edges:
                mask = (1 << u) | (1 << v)
                Q[s][s | mask] += 1          # blue, prob p = 1/3 -> weight 1
                Q[s][s & ~mask] += 2         # red,  prob 2/3   -> weight 2
        lam = [3 * sum(1 for (u, v) in edges if (T >> u) & 1 and (T >> v) & 1) for T in range(N)]
        # traces of Q^k, k = 1..N, determine the spectrum (Newton identities)
        Pk = [row[:] for row in Q]
        for k in range(1, N + 1):
            tr = sum(Pk[i][i] for i in range(N))
            assert tr == sum(l ** k for l in lam), (n, k)
            if k < N:
                Pk = [[sum(Pk[i][t] * Q[t][j] for t in range(N) if Pk[i][t]) for j in range(N)] for i in range(N)]
        say(f'[195] K_{n}, p=1/3: tr(P^k) = sum_T (C(|T|,2)/C(n,2))^k for k=1..{N}; spectrum = 2012_01 Thm 1')

# ---------------------------------------------------------------- #196
def check_196():
    primes = [2, 3, 5, 7, 11, 13, 17, 19]
    N = math.prod(primes)
    D3 = [a * b * c for a, b, c in itertools.combinations(primes, 3)]
    coins = [N // d for d in D3]
    reach = 1
    for c in coins:
        reach |= reach << c
    def rep(fr):
        t = fr * N
        assert t.denominator == 1
        return (reach >> t.numerator) & 1 == 1
    # 2015_04 p.8 example
    ex = [30, 42, 66, 70, 78, 105, 110, 154, 165, 195, 273, 286]
    assert sum(F(1, d) for d in ex) == F(1, 7)
    ok = [b for b in range(2, 60) if N % b == 0 and rep(F(1, b))]
    bad = [b for b in range(2, 60) if N % b == 0 and not rep(F(1, b))]
    say(f'[196] 2015_04 example 1/7 = sum of 12 three-prime reciprocals confirmed')
    say(f'[196] with denominators from the first 8 primes: 1/b representable for b in {ok}; not (with these primes) for {bad}')
    # D3 is not of the form M(S): product of two distinct elements of D3 has >= 4 prime factors
    assert 30 * 1001 not in set(D3)
    say('[196] D3 (products of 3 distinct primes) is not multiplicatively closed, so it is no M(S): 1964 Thm 5 does not apply as stated')

# ---------------------------------------------------------------- #199
def check_199():
    nmax = 20 if SLOW else 15
    found = {}
    for n in range(1, nmax + 1):
        for d in range(2, n + 1):
            if (d * (d - 1) // 2) % n: continue
            lam = d * (d - 1) // 2 // n
            for rest in itertools.combinations(range(1, n), d - 1):
                S = (0,) + rest
                cnt = [0] * n
                for i in range(d):
                    for j in range(i + 1, d):
                        cnt[(S[i] + S[j]) % n] += 1
                if all(c == lam for c in cnt):
                    found.setdefault(n, []).append((S, lam))
    # up to translation: expected Z_n for odd n, and {0,1,2,4} mod 6
    for n, L in found.items():
        for S, lam in L:
            assert (n % 2 == 1 and len(S) == n) or (n == 6 and lam == 1), (n, S)
        assert n % 2 == 1 or n == 6
    for n in range(3, nmax + 1, 2):
        assert any(len(S) == n for S, _ in found.get(n, [])), n
    say(f'[199] repetition-free sum sequences mod n<= {nmax}: only Z_n (n odd) and translates of {{0,1,2,4}} mod 6 (2018 claim (b) holds)')
    simple = [(n, S) for n, L in found.items() for S, lam in L if lam == 1]
    say(f'[199]   of which lambda=1 (= harmonious labelings of K_k, n = C(k,2)): {sorted(set((n, len(S)) for n, S in simple))}')
    # Graham-Sloane Thm 5 directly: k-sets in Z_C(k,2) with distinct pair sums, k = 3..7 (8 with --slow)
    for k in range(3, (9 if SLOW else 8)):
        n = k * (k - 1) // 2
        hits = 0
        for rest in itertools.combinations(range(1, n), k - 1):
            S = (0,) + rest
            sums = {(S[i] + S[j]) % n for i in range(k) for j in range(i + 1, k)}
            if len(sums) == n:
                hits += 1
                if k > 4: break
        assert (hits > 0) == (k <= 4), k
        # parity count (G-S Thm 5 (i)) for even n: (c - l)^2 = k must be a square
        if n % 2 == 0:
            par_ok = any((c - (k - c)) ** 2 == k for c in range(k + 1))
            if not par_ok:
                assert hits == 0, k
    say('[199] K_k harmonious (perfect sum set mod C(k,2)) exactly for k=3,4 among k<= ' + ('8' if SLOW else '7') + ' (Graham-Sloane 1980 Thm 5/7)')
    # multisets with repeats can't have lambda = 1 once d >= 3 (x=y repeated gives x+z = y+z twice)
    say('[199] note: n=3 is an odd triangular number, so 2018 p.29 "n must be an even triangular number" is wrong for {0,1,2} mod 3')

# ---------------------------------------------------------------- #200
def check_200():
    P = 10 ** 40
    # theta: real root of x^3 = x + 1, as integer Theta ~ theta * P (Newton on integers)
    x = 13247 * 10 ** 36
    for _ in range(200):
        fx = x * x * x // (P * P) - x - P
        dfx = 3 * x * x // P - P
        nx = x - fx * P // dfx
        if nx == x: break
        x = nx
    T1 = x; T2 = x * x // P
    assert abs(T1 * T1 * T1 // (P * P) - T1 - P) < 10 ** 5
    Nmax = 10 ** 7 if SLOW else 3 * 10 ** 5
    best = 10.0; arg = None; records = []; tail = {}
    a = b = 0
    for n in range(1, Nmax + 1):
        a += T1; b += T2
        ra = a % P; rb = b % P
        da = min(ra, P - ra); db = min(rb, P - rb)
        v = math.sqrt(n) * (da + db) / P
        if v < best:
            best = v; arg = n; records.append((n, round(v, 5)))
        for lo_n in (10, 1000, 10 ** 5):
            if n >= lo_n and v < tail.get(lo_n, 9.0): tail[lo_n] = v
    say(f'[200] plastic Kronecker z_m=({{m th}},{{m th^2}}): min_n<= {Nmax} sqrt(n)(||n th||+||n th^2||) = {best:.5f} at n={arg}')
    say(f'[200]   record minima (n, value): {records[-6:]}')
    for lo_n in (10, 1000, 10 ** 5):
        if lo_n < Nmax: say(f'[200]   min over {lo_n} <= n <= {Nmax}: {tail[lo_n]:.5f}')
    assert best > 0.5 and best > 3 * 0.161
    # the minimum over m is actually attained (both coordinates short way) for the arg n: exhibit an m
    ra = (arg * T1) % P; rb = (arg * T2) % P
    for m in range(1, 10 ** 6):
        xm = (m * T1) % P; ym = (m * T2) % P
        dx = abs((xm + ra) % P - xm); dy = abs((ym + rb) % P - ym)
        if dx == min(ra, P - ra) and dy == min(rb, P - rb):
            say(f'[200]   attained at m={m}: so mu restricted to n<= {Nmax} equals {best:.5f} exactly (not just >=)')
            break

# ---------------------------------------------------------------- #201
def falling(z, k):
    r = 1
    for i in range(k): r *= (z - i)
    return r

def check_201():
    def partial_perms(n):
        for s in range(n + 1):
            for U in itertools.combinations(range(n), s):
                for img in itertools.permutations(range(n), s):
                    yield dict(zip(U, img))
    def ncyc(sig):
        seen = set(); c = 0
        for start in sig:
            if start in seen: continue
            path = []; x = start
            while x in sig and x not in seen and x not in path:
                path.append(x); x = sig[x]
            if x == start and len(path) > 0 and x not in seen:
                c += 1
            seen.update(path)
        return c
    def stir1(j, c):
        @lru_cache(None)
        def s(j, c):
            if j == 0: return 1 if c == 0 else 0
            if c == 0: return 0
            return s(j - 1, c - 1) + (j - 1) * s(j - 1, c)
        return s(j, c)
    def lah(m, p):
        if m == 0: return 1 if p == 0 else 0
        if p == 0: return 0
        return math.comb(m - 1, p - 1) * math.factorial(m) // math.factorial(p)
    for n in range(1, 6 + (1 if SLOW else 0)):
        N = {}
        tot = 0
        for sig in partial_perms(n):
            key = (len(sig), ncyc(sig)); N[key] = N.get(key, 0) + 1
        for (s, c), v in N.items():
            assert v == sum(math.comb(n, j) * stir1(j, c) * lah(n - j, n - s) for j in range(n + 1)), (n, s, c)
        for s in range(n + 1):
            assert sum(v for (ss, c), v in N.items() if ss == s) == math.comb(n, s) * falling(n, s)
            if s < n:
                assert N.get((s, 0), 0) == math.comb(n, s) * falling(n - 1, s)
                assert N.get((s, 1), 0) == math.comb(n, s) * falling(n - 1, s) * sum(F(1, k) for k in range(n - s, n))
        # Laguerre: sum N u^c v^(n-s) = n! L_n^{(u-1)}(-v) = sum_k C(n+u-1, n-k) n!/k! v^k  (integer u >= 1)
        for u in (1, 2, 3):
            for v in (1, 2, 5):
                lhs = sum(val * u ** c * v ** (n - s) for (s, c), val in N.items())
                rhs = sum(math.comb(n + u - 1, n - k) * math.factorial(n) // math.factorial(k) * v ** k for k in range(n + 1))
                assert lhs == rhs, (n, u, v)
        # Corollary 2 with falling factorial (1-y)_{n-s}; fails with ordinary power
        for y in (F(0), F(1, 3), F(5, 2), F(-2)):
            assert sum(val * falling(1 - y, n - s) * y ** c for (s, c), val in N.items()) == math.factorial(n)
        if n >= 2:
            assert sum(val * (1 - F(0)) ** (n - s) * (0 if c else 1) for (s, c), val in N.items()) != math.factorial(n)
    say('[201] N_n(s,c) = sum_j C(n,j)[j c] L(n-j,n-s) (Lah), EGF exp(v x/(1-x))(1-x)^(-u) = n! L_n^(u-1)(-v); paper s=0,1 formulas; '
        'Cor 2 holds with falling factorial (not with ordinary power), n<= ' + ('6' if SLOW else '5'))

# ---------------------------------------------------------------- #204 / #205
def horse_maps(H):
    n = H // 2
    out = [0] * H; inn = [0] * H
    for i in range(n):
        out[i] = 2 * i; out[H - 1 - i] = 2 * i + 1
        inn[i] = 2 * i + 1; inn[H - 1 - i] = 2 * i
    return out, inn            # position -> new position

def faro_maps(D):
    N = D // 2
    out = [0] * D; inn = [0] * D
    for i in range(N):
        out[i] = 2 * i; out[N + i] = 2 * i + 1
        inn[i] = 2 * i + 1; inn[N + i] = 2 * i
    return out, inn

def bfs_to_top(maps, size):
    # dist[p] = fewest shuffles moving the card at position p to position 0
    inv = [[0] * size for _ in maps]
    for k, mp in enumerate(maps):
        for x, y in enumerate(mp): inv[k][y] = x
    dist = {0: 0}; fr = [0]
    while fr:
        nf = []
        for y in fr:
            for k in range(len(maps)):
                x = inv[k][y]
                if x not in dist: dist[x] = dist[y] + 1; nf.append(x)
        fr = nf
    return dist

def elmsley_seq(D, p):
    r = (D - 1).bit_length()          # 2^(r-1) < D <= 2^r
    best = None
    lo = -(-(p << r) // D); hi = ((p + 1) << r) // D
    for t in range(lo, hi + 1):
        s = D * t - (p << r)
        if not (0 <= s < (1 << r)): continue
        u = t ^ s
        seq = [(u >> i) & 1 for i in range(r - 1, -1, -1)]
        while seq and seq[-1] == 0: seq.pop()
        if best is None or len(seq) < len(best): best = seq
    return best

def check_204_205():
    Hmax = 60 if SLOW else 40
    # pointwise identity: horseshoe on H cards = faro on 2H cards acting on centrally symmetric pairs
    for H in range(2, Hmax + 1, 2):
        D = 2 * H
        ho, hi = horse_maps(H); fo, fi = faro_maps(D)
        cls = lambda x: min(x, D - 1 - x)
        for j in range(H):
            for fmap, hmap in ((fo, ho), (fi, hi)):
                assert cls(fmap[j]) == hmap[j] and cls(fmap[D - 1 - j]) == hmap[j]
    say(f'[205] Horse(2n) = faro(4n) acting on stay-stack pairs, generator by generator, 2n<= {Hmax}')
    # Figure 7 of 2016_06 (10 cards)
    ho, hi = horse_maps(10)
    deck_out = [None] * 10; deck_in = [None] * 10
    for c in range(10): deck_out[ho[c]] = c; deck_in[hi[c]] = c
    assert deck_out == [0, 9, 1, 8, 2, 7, 3, 6, 4, 5] and deck_in == [9, 0, 8, 1, 7, 2, 6, 3, 5, 4]
    # shortest move-to-top: horseshoe(H) = min of faro(2H) for the two cards of the pair
    for H in range(2, Hmax + 1, 2):
        D = 2 * H
        dh = bfs_to_top(horse_maps(H), H); df = bfs_to_top(faro_maps(D), D)
        for i in range(H):
            assert dh[i] == min(df[i], df[D - 1 - i]), (H, i)
        # Elmsley/Diaconis-Graham 2007 formula (with the erratum choice of t) gives an optimal faro sequence
        fo, fi = faro_maps(D)
        for p in range(D):
            seq = elmsley_seq(D, p)
            x = p
            for bit in seq: x = fi[x] if bit else fo[x]
            assert x == 0 and len(seq) == df[p], (D, p, seq, df[p])
    say(f'[204] shortest horseshoe route of card i to top (2n<= {Hmax}) = min over {{i, 4n-1-i}} of the faro Elmsley distance in 4n cards;')
    say(f'[204]   the 2007_01 binary formula (MSB first, 1=in, trailing outs dropped) is optimal for every p in every faro deck 4n<= {2*Hmax}')
    # Table 2 of 2016_06 (10 cards): all shortest sequences
    ho, hi = horse_maps(10)
    table = {1: {'OIOI', 'OOII'}, 2: {'IOI', 'OII'}, 3: {'IOOI', 'IIII'}, 4: {'II'}, 5: {'OI'},
             6: {'OOOI', 'OIII'}, 7: {'OOI', 'III'}, 8: {'IIOI', 'IOII'}, 9: {'I'}}
    for i, seqs in table.items():
        L = len(next(iter(seqs)))
        good = set()
        for w in itertools.product('OI', repeat=L):
            x = i
            for c in w: x = hi[x] if c == 'I' else ho[x]
            if x == 0: good.add(''.join(w))
        assert good == seqs and bfs_to_top((ho, hi), 10)[i] == L, (i, good)
    say('[204] 2016_06 Table 2 (10 cards) reproduced exactly, as the complete list of shortest sequences')
    # group orders: Horse(2n) for 2n = 4, 6, 8, 12 by closure
    def order(gens):
        idt = tuple(range(len(gens[0])))
        seen = {idt}; fr = [idt]
        while fr:
            nf = []
            for g in fr:
                for h in gens:
                    gh = tuple(h[x] for x in g)
                    if gh not in seen: seen.add(gh); nf.append(gh)
            fr = nf
        return len(seen)
    expect = {4: 3 * 4, 6: 120, 8: 4 * 8, 12: 95040}
    for H, o in expect.items():
        assert order([tuple(m) for m in horse_maps(H)]) == o, H
    say('[205] |Horse(2n)| = 12, 120 (=|PGL(2,5)|), 32, 95040 (=|M12|) for 2n = 4, 6, 8, 12: the 1983_05 G-bar of decks 8, 12, 16, 24')

# ---------------------------------------------------------------- #206
def per(M):
    n = len(M)
    return sum(all(M[i][p[i]] for i in range(n)) for p in itertools.permutations(range(n)))

def check_206():
    import random
    rnd = random.Random(8)
    for trial in range(60):
        n = rnd.randint(1, 5)
        M = [[rnd.randint(0, 1) for _ in range(n)] for _ in range(n)]
        drops = [0] * (n + 1)
        for p in itertools.permutations(range(n)):
            drops[sum(M[i][p[i]] for i in range(n))] += 1
        # path/cycle covers: subsets of edges forming a partial permutation; paths = n - |S|
        cov = {}
        for s in range(n + 1):
            for U in itertools.combinations(range(n), s):
                for img in itertools.permutations(range(n), s):
                    if all(M[u][v] for u, v in zip(U, img)):
                        sig = dict(zip(U, img))
                        # count cycles
                        seen = set(); c = 0
                        for st in sig:
                            if st in seen: continue
                            x = st; path = []
                            while x in sig and x not in seen and x not in path:
                                path.append(x); x = sig[x]
                            if x == st: c += 1
                            seen.update(path)
                        key = (n - s, c); cov[key] = cov.get(key, 0) + 1
        for x in range(-2, n + 3):
            B = sum(F(drops[k]) * falling(x + k, n) / math.factorial(n) for k in range(n + 1))
            C = sum(v * falling(x, i) for (i, j), v in cov.items())     # C(D; x, 1)
            assert B == C, (M, x)
        assert sum(F(drops[k]) * falling(k, n) / math.factorial(n) for k in range(n + 1)) == per(M) == drops[n]
    say('[206] B_D(x) = C(D;x,1) (1995_04 eq. (7)) and B_D(0) = per(M_D), 60 random 0/1 matrices n<=5 (loops allowed: any 0/1 matrix)')
    # loopless case is no restriction: per [[0,A],[I,0]] = per A, and that matrix has zero diagonal
    for trial in range(20):
        n = rnd.randint(1, 4)
        A = [[rnd.randint(0, 1) for _ in range(n)] for _ in range(n)]
        Bm = [[0] * (2 * n) for _ in range(2 * n)]
        for i in range(n):
            for j in range(n): Bm[i][n + j] = A[i][j]
            Bm[n + i][i] = 1
        assert all(Bm[i][i] == 0 for i in range(2 * n)) and per(Bm) == per(A)
    say('[206] per of any 0/1 matrix = B_D(0) of a loopless simple digraph of twice the size ([[0,A],[I,0]])')

# ---------------------------------------------------------------- #208
def check_208():
    A = [0, 11, 24, 65, 90, 129, 173, 212, 237, 278, 291, 302]
    B = [3, 5, 30, 57, 104, 116, 186, 198, 245, 272, 297, 299]
    for j in range(0, 12):
        assert sum(a ** j for a in A) == sum(b ** j for b in B), j
    d12 = sum(a ** 12 for a in A) - sum(b ** 12 for b in B)
    assert d12 != 0
    getcontext().prec = 140
    N = Decimal(10 ** 6)
    SA = sum((N + a).sqrt() for a in A); SB = sum((N + b).sqrt() for b in B)
    gap = SA - SB
    # binomial expansion: sqrt(N+a) = sum_j C(1/2, j) a^j N^(1/2-j); first surviving term j = 12
    c12 = F(1)
    for i in range(12): c12 *= (F(1, 2) - i)
    c12 /= math.factorial(12)
    pred = Decimal(c12.numerator) / Decimal(c12.denominator) * Decimal(d12) * N.sqrt() / N ** 12
    ratio = gap / pred
    assert abs(ratio - 1) < Decimal('0.01')
    printed = Decimal('12000.9059482723022917534870728190449567268733681081168194090')
    assert abs(SA - printed) < Decimal('1e-55')            # printed value = A's sum to 55 decimals
    assert abs(SB - printed) > Decimal('1e-48')            # ... but B's sum differs from it at the 47th decimal
    a, b = str(SA), str(SB)
    agree = next(k for k in range(len(a)) if a[k] != b[k]) - 6
    assert agree == 46
    say(f'[208] A,B equal power sums j=0..11 (ideal PTE, degree 11); gap sum sqrt(1e6+a) - sum sqrt(1e6+b) = {float(gap):.4e}; '
        f'first-term prediction {float(pred):.4e}; ratio {float(ratio):.5f}; {"A" if gap > 0 else "B"} is larger; sums agree to {agree} decimals, the paper prints the A sum (55 decimals) for both')

# ---------------------------------------------------------------- #210
def check_210():
    from collections import Counter
    def cycles(p):
        n = len(p); seen = [False] * n; c = 0; lens = []
        for i in range(n):
            if not seen[i]:
                c += 1; L = 0; x = i
                while not seen[x]: seen[x] = True; x = p[x]; L += 1
                lens.append(L)
        return c, lens
    for n in range(1, 10 if SLOW else 9):
        # F_{inf,1}(n): sigma(i) <= i+1 (0-based), build by Pearson's sequential choice (it never gets stuck)
        perms = []
        def rec(i, used, p):
            if i == n: perms.append(tuple(p)); return
            for j in range(min(i + 2, n)):
                if j not in used:
                    used.add(j); p.append(j); rec(i + 1, used, p); p.pop(); used.discard(j)
        rec(0, set(), [])
        assert len(perms) == 2 ** (n - 1)
        cnt = Counter(cycles(p)[0] for p in perms)
        for c in range(1, n + 1):
            assert cnt[c] == math.comb(n - 1, c - 1), (n, c)
        # every cycle is (i, i+1, ..., i+k) on a block of consecutive integers
        for p in perms:
            seen = set()
            for i in range(n):
                if i in seen: continue
                cyc = [i]; x = p[i]
                while x != i: cyc.append(x); x = p[x]
                assert sorted(cyc) == list(range(min(cyc), max(cyc) + 1))
                seen.update(cyc)
    say('[210] F_{inf,1}(n) (sigma(i)<=i+1), n<= ' + ('9' if SLOW else '8') + ': 2^(n-1) perms, cycles on consecutive blocks, #cycles ~ 1+Bin(n-1,1/2) exactly')
    # Theorem 1 of pre_sequential needs parts up to t+1: cycle index of F_{t,1}(n) = compositions into parts <= t+1
    for t in (1, 2, 3):
        for n in range(1, 9):
            fam = Counter()
            for p in itertools.permutations(range(n)):
                if all(i - t <= p[i] <= i + 1 for i in range(n)):
                    fam[tuple(sorted(cycles(p)[1]))] += 1
            comp = Counter()
            def rc(rem, parts):
                if rem == 0: comp[tuple(sorted(parts))] += 1; return
                for k in range(1, min(t + 1, rem) + 1): rc(rem - k, parts + [k])
            rc(n, [])
            assert fam == comp, (t, n)
    say('[210] F_{t,1}(n) cycle type = compositions of n into parts <= t+1 (t=1,2,3, n<=8): printed Thm 1 (x_1..x_t) is off by one')
    # 2001_07 Cor 3.1(3): Ferrers board b_i >= i: sum x^C = prod (x + b_i - i)  -> at b_i=min(i+1,n): x(1+x)^(n-1)
    say('[210] 2001_07 Cor 3.1(3)/3.2(2) with b_i = min(i+1,n) gives x(1+x)^(n-1): the exact law is already printed there')

if __name__ == '__main__':
    check_194(); check_195(); check_196(); check_199(); check_200(); check_201()
    check_204_205(); check_206(); check_208(); check_210()
    say('V-08 checks: ALL PASSED' + (' (slow)' if SLOW else ''))
