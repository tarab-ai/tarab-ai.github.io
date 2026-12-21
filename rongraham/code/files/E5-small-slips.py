#!/usr/bin/env python3
"""E5 -- smaller slips in Graham's papers (one check per row of the table in 03-errata.md, Section 5).

  S1  1985_01 p.23   [12,5] code of example (c): printed "R = 4, norm 9"; norm is 8 (R = 4 correct).
  S2  1976_12 p.353  Table 1, row 323: 323! 322! 20! 14! 6! is not a square; 3! (or 4!) in place of 6! is.
  S3  1978_02 p.93   N(P_m,P_n) = m + [n/2] - 1 needs m >= n: N(P_3,P_5) = 5, formula gives 4.
  S4  1981_09 p.136  Appendix: N(3,3,3; 1,1,3) printed 48,284; the permanent is 48,384.
  S5  1999_03 p.93   Conjecture 1 "(k,k+1) is balanced for every prime k": (2,3) is not balanced; k = 3, 7, 11,
                     13 give no balanced pair even after the rescaling of Theorem 6; the reading "(q-1,q) for
                     prime q" holds for q <= 31 and fails at q = 37, 43, 61, 67.
  S6  2002_04 p.10   Table 2: f(24) printed 8; f(24) = 7 (all other entries k <= 25 agree).
  S7  2006_04 p.2    W(3,3) printed 6; W(3,3) = 9.
  S8  2010_08 p.128  Conjecture 1 (the algorithm's weight function is symmetric): fails for N = 192, k = 6.
  S9  2020_01 p.170  Conjecture 8.2 (D_l = U_l): 9 is in U_4 (u = 8) but not in D_4 for d_k <= NMAX;
                     17 in D_7 only at d = 9.  Computational evidence, not a disproof.
  S10 2004_05 p.114  second display prints sum_k delta_P(k) C(b+k,k) = chi_{G_P}(b); Theorem 12 (p.115) has
                     C(b+k,n).  With n the identity holds on every poset tried; with k it fails already for
                     the 2-element chain (b+2 against b^2).
stdlib only.  --quick < 20 s (S8 scan to N <= 60, S9 to n <= 20000, S10 posets n <= 4);
full: N <= 120, n <= 300000, S10 posets n <= 5.
"""
import sys, math, itertools, time
from fractions import Fraction

QUICK = '--quick' in sys.argv
T0 = time.time()

def ok(cond, msg):
    if not cond:
        print('FAIL:', msg); sys.exit(1)

def wt(x): return bin(x).count('1')

# ---------------------------------------------------------------- S1  [12,5] code, 1985_01 p.23
rows = ['111000011110', '000100010001', '000010001001', '000001000101', '000000100011']
G = [int(r, 2) for r in rows]
n = 12
code = {0}
for g in G: code |= {c ^ g for c in code}
ok(len(code) == 32, '[12,5]')
def dist_from(S):
    d = [-1] * (1 << n); Q = list(S)
    for s in Q: d[s] = 0
    for u in Q:
        for i in range(n):
            v = u ^ (1 << i)
            if d[v] < 0: d[v] = d[u] + 1; Q.append(v)
    return d
R = max(dist_from(code))
Ni = []
for i in range(n):
    C0 = [c for c in code if not (c >> i) & 1]; C1 = [c for c in code if (c >> i) & 1]
    ok(C1, 'coordinate %d not identically 0' % i)
    f0, f1 = dist_from(C0), dist_from(C1)
    Ni.append(max(a + b for a, b in zip(f0, f1)))
ok(R == 4 and Ni == [8] * 12, 'R = 4 and N^(i) = 8 at every coordinate')
ok(8 > 3 + 5 - 1 and R > 1 + 2, 'still violates (33) and Theorem 19(ii)')
print('S1  [12,5] code of 1985_01 p.23: R = %d, N^(i) = %s -> norm 8 (printed 9); 8 > 3+5-1 still violates (33)'
      % (R, sorted(set(Ni))))

# ---------------------------------------------------------------- S2  1976_12 Table 1
def primes_upto(m):
    s = bytearray([1]) * (m + 1); s[0:2] = b'\x00\x00'
    for p in range(2, int(m ** .5) + 1):
        if s[p]: s[p * p::p] = bytearray(len(s[p * p::p]))
    return [p for p in range(m + 1) if s[p]]
PR = primes_upto(600)
def vfact(m, p):
    e = 0
    while m: m //= p; e += m
    return e
def squarefree_part(facts):
    out = 1
    for p in PR:
        if sum(vfact(m, p) for m in facts) % 2: out *= p
    return out
table1 = {221: (221, 220, 18, 11, 7), 247: (247, 246, 187, 186, 20), 299: (299, 298, 27, 22),
          323: (323, 322, 20, 14, 6), 377: (377, 376, 29, 23, 10), 391: (391, 389, 24, 21, 17),
          403: (403, 402, 33, 30, 14), 437: (437, 436, 51, 49, 28), 481: (481, 479, 38, 33, 22),
          493: (493, 491, 205, 202, 7)}                                   # read from the page image
bad = {k: squarefree_part(v) for k, v in table1.items() if squarefree_part(v) != 1}
ok(bad == {323: 30}, 'only row 323 fails, squarefree part 30')
ok(squarefree_part((323, 322, 20, 14, 3)) == 1 and squarefree_part((323, 322, 20, 14, 4)) == 1, '3! or 4! fixes it')
print('S2  1976_12 Table 1: 9 rows are squares; 323!322!20!14!6! has squarefree part 30; with 3! (or 4!) it is a square')

# ---------------------------------------------------------------- S3  path Ramsey number N(P3,P5)
def has_path(V, E, k):
    """does the graph (V vertices, edge set E) contain a path on k vertices?"""
    adj = [[w for w in range(V) if (min(v, w), max(v, w)) in E] for v in range(V)]
    def ext(path, used):
        if len(path) == k: return True
        return any(ext(path + [w], used | {w}) for w in adj[path[-1]] if w not in used)
    return any(ext([v], {v}) for v in range(V))
def ramsey_paths_holds(V, m, nn):
    edges = list(itertools.combinations(range(V), 2))
    for mask in range(1 << len(edges)):
        red = {e for i, e in enumerate(edges) if mask >> i & 1}; blue = set(edges) - red
        if not has_path(V, red, m) and not has_path(V, blue, nn): return False
    return True
ok(not ramsey_paths_holds(4, 3, 5) and ramsey_paths_holds(5, 3, 5), 'N(P3,P5) = 5')
print('S3  N(P_3,P_5) = 5 (K_4: red perfect matching, blue C_4); printed formula m+[n/2]-1 gives 4; '
      'with m >= n, N(P_5,P_3) = 5+1-1 = 5')

# ---------------------------------------------------------------- S4  1981_09 appendix, permanents
def permanent(M):
    nn = len(M); tot = 0
    for S in range(1, 1 << nn):
        prod = 1
        for row in M:
            s = sum(row[j] for j in range(nn) if S >> j & 1)
            if not s: prod = 0; break
            prod *= s
        tot += (-1) ** (nn - wt(S)) * prod
    return tot
def N_ab(a, b):
    nn = sum(a); M = [[1] * nn for _ in range(nn)]; r0 = c0 = 0
    for ai, bi in zip(a, b):
        for r in range(r0, r0 + ai):
            for c in range(c0, c0 + bi): M[r][c] = 0
        r0 += ai; c0 += bi
    return permanent(M)
appendix = {'000': 362880, '001': 241920, '002': 151200, '003': 86400, '004': 43200, '005': 17280, '006': 4320,
            '011': 166320, '012': 108000, '013': 64800, '014': 34560, '015': 15120, '016': 4320, '022': 73440,
            '023': 46656, '024': 26784, '025': 12960, '045': 8640, '111': 116640, '112': 77760, '113': 48284,
            '114': 27216, '115': 12960, '116': 4320, '122': 53568, '123': 34776, '124': 20736, '125': 10800,
            '126': 4320, '133': 23760, '134': 15120, '135': 8640, '144': 10368, '222': 37584}   # p.136, page image
mism = {b: (v, N_ab((3, 3, 3), tuple(int(c) for c in b))) for b, v in appendix.items()
        if N_ab((3, 3, 3), tuple(int(c) for c in b)) != v}
ok(mism == {'113': (48284, 48384)}, mism)
ok(48384 % 216 == 0 and 48284 % 216 != 0, 'divisibility by 3!^3')
print('S4  1981_09 appendix (34 entries on p.136): only N(3,3,3;1,1,3) differs: printed 48,284, permanent 48,384 '
      '(= 216 * 224; 48,284 is not divisible by 3!^3)')

# ---------------------------------------------------------------- S5  1999_03 Conjecture 1
def balanced_betas(p, q):
    """(p,q) balanced at beta: sum_{i=1}^{2q} (2 beta - c_i) = 0, c_i = (p C(i,2) + 3 beta) mod q.
    Since 0 <= c_i < q the sum vanishes only for 0 <= beta <= (q-1)/2."""
    return [be for be in range(0, q + 1)
            if sum(2 * be - (p * math.comb(i, 2) + 3 * be) % q for i in range(1, 2 * q + 1)) == 0]
ok(balanced_betas(2, 3) == [] and balanced_betas(6, 9) != [], '(2,3) not balanced, (6,9) balanced')
scaled = {k: balanced_betas(math.gcd(k + 1, 6) * k, math.gcd(k + 1, 6) * (k + 1)) for k in (2, 3, 5, 7, 11, 13)}
ok([k for k, v in scaled.items() if v] == [2, 5], 'after Theorem 6 scaling only k = 2, 5')
pq = [q for q in primes_upto(70) if q >= 5]
fails = [q for q in pq if not balanced_betas(q - 1, q)]
ok(fails == [37, 43, 61, 67], fails)
print('S5  1999_03 Conj. 1: (2,3) not balanced (sum of c_i = 4, not a multiple of 4q = 12); with Theorem-6 '
      'scaling, k = 3,7,11,13 still fail; (q-1,q) balanced for primes 5..31, not for q =', fails)

# ---------------------------------------------------------------- S6  2002_04 Table 2, f(k)
smooth = sorted(2 ** i * 3 ** j for i in range(12) for j in range(8))[:30]
def f_hit(k):
    D = smooth[:k]; S = set(D)
    triples = [(x, 2 * x, 3 * x) for x in D if 2 * x in S and 3 * x in S]
    best = [len(D)]
    def rec(chosen, depth):
        if depth >= best[0]: return
        for t in triples:
            if not (chosen & set(t)):
                for y in t: rec(chosen | {y}, depth + 1)
                return
        best[0] = depth
    rec(frozenset(), 0)
    return best[0]
printed = [0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 6, 7, 7, 7, 8, 8]   # k = 1..25
vals = [f_hit(k) for k in range(1, 26)]
ok([k for k in range(1, 26) if vals[k - 1] != printed[k - 1]] == [24] and vals[23] == 7, 'only f(24) differs')
print('S6  2002_04 Table 2: f(k) recomputed for k <= 25; only f(24) differs (printed 8, value 7)')

# ---------------------------------------------------------------- S7  2006_04, W(3,3)
def no_mono_3ap(w):
    aps = [(a, a + d, a + 2 * d) for d in range(1, w) for a in range(w - 2 * d)]
    return any(all(not (all(c >> x & 1 for x in ap) or all(not c >> x & 1 for x in ap)) for ap in aps)
               for c in range(1 << w))
ok(no_mono_3ap(8) and not no_mono_3ap(9), 'W(3,3) = 9')
print('S7  2006_04: W(3,3) = 9 ([8] has a 2-colouring with no monochromatic 3-AP, [9] has none); printed 6')

# ---------------------------------------------------------------- S8  2010_08 Conjecture 1
def weight_alg(N, k):
    """Section 2.1: k x n array, cell (i,j) holds a = i + k j and b = a mod n; repeatedly take in every column j
    the lowest (smallest i) uncrossed cell, draw j -> b, give every cell on a directed cycle the current weight."""
    nn = N // k; phi = {}; w = 0
    while len(phi) < N:
        succ = {}
        for j in range(nn):
            for i in range(k):
                a = i + k * j
                if a not in phi: succ[j] = (a % nn, a); break
        on_cycle = set()
        for s in succ:
            path = []; x = s
            while x in succ and x not in path: path.append(x); x = succ[x][0]
            if x in path:
                for y in path[path.index(x):]: on_cycle.add(succ[y][1])
        for a in on_cycle: phi[a] = w
        w += 1
    return [phi[a] for a in range(N)]
def valid_weight(phi, N, k):
    nn = N // k
    return all(sorted(phi[l + i * nn] for i in range(k)) == [phi[k * l + i] for i in range(k)]
               and all(phi[k * l + i] < phi[k * l + i + 1] for i in range(k - 1)) for l in range(nn))
phi32 = weight_alg(32, 4)
levels = {}
for a, v in enumerate(phi32): levels.setdefault(v, set()).add(a)
ok(levels[0] == {0} and levels[1] == {1, 4, 16} and levels[2] == {2, 5, 8, 17, 20}
   and levels[3] == {3, 6, 9, 12, 18, 21, 24} and levels[4] == {7, 10, 13, 19, 22, 25, 28}, 'Appendix N=32,k=4')
Nmax = 60 if QUICK else 120
for N in range(2, Nmax + 1):
    for k in range(2, N + 1):
        if N % k: continue
        phi = weight_alg(N, k)
        ok(valid_weight(phi, N, k), ('valid', N, k))
        ok(len({phi[i] + phi[N - 1 - i] for i in range(N)}) == 1, ('symmetric', N, k))
phi = weight_alg(192, 6)
ok(valid_weight(phi, 192, 6), '192 valid')
sums = {}
for i in range(192): sums.setdefault(phi[i] + phi[191 - i], []).append(i)
ok(sorted(sums) == [13, 14] and sums[13] == [38, 76, 115, 153], sums.keys())
print('S8  2010_08 Conj. 1: algorithm reproduces the Appendix (N=32, k=4); symmetric for all N <= %d; for N=192, k=6 '
      'phi(i)+phi(191-i) = 14 except 13 at i = 38, 76, 115, 153' % Nmax)

# ---------------------------------------------------------------- S9  2020_01 Conjecture 8.2
NMAX = 20000 if QUICK else 300000
F = [0, 1, 1]
while F[-1] < 10 * NMAX: F.append(F[-1] + F[-2])
phi_g = (1 + 5 ** 0.5) / 2
def slow_next(nv):
    """all w_{s+1} over n-slow walks w_1 = x, w_2 = y >= 1, w_s = x F_{s-2} + y F_{s-1} = nv, s maximal."""
    for s in range(len(F) - 1, 2, -1):
        A, B = F[s - 2], F[s - 1]
        if A + B > nv: continue
        out = set()
        for x in range(1, nv // A + 1 if A else 1):
            r = nv - x * A
            if r < B: break
            if r % B == 0: out.add(nv + (x * F[s - 3] + (r // B) * F[s - 2]))   # w_{s+1} = w_s + w_{s-1}
        if out: return out
    return None
Dl, Ul = [], []
for nv in range(2, NMAX + 1):
    nxt = slow_next(nv)
    fl = (nv + math.isqrt(5 * nv * nv)) // 2          # floor(phi n), exact
    down, up = fl in nxt, fl + 1 in nxt
    ok(down != up, ('exactly one of down/up', nv))
    (Dl if down else Ul).append(nv)
ok(Dl[:12] == [2, 5, 7, 9, 10, 12, 13, 15, 18, 23, 26, 28] and Ul[:12] == [3, 4, 6, 8, 11, 14, 16, 17, 19, 20, 21, 22],
   'start of D and U')
def gapset(S, l): return {S[i + l] - S[i] for i in range(len(S) - l)}
ok(gapset(Dl, 3) == gapset(Ul, 3) == {3, 4, 5, 6, 7, 8, 10, 11, 13}, 'D_3 = U_3 as the paper suggests')
ok(9 in gapset(Ul, 4) and 9 not in gapset(Dl, 4), '9 in U_4 only')
ok([Ul[i] for i in range(len(Ul) - 4) if Ul[i + 4] - Ul[i] == 9] == [8], '9 in U_4 only from u = 8')
ok([Dl[i] for i in range(len(Dl) - 7) if Dl[i + 7] - Dl[i] == 17] == [9] and 17 not in gapset(Ul, 7), '17 in D_7')
print('S9  2020_01: D_3 = U_3 = {3,...,8,10,11,13}; 9 in U_4 (8,11,14,16,17) but not in D_4 for n <= %d; '
      '17 in D_7 only at d = 9 and not in U_7 (n <= %d)' % (NMAX, NMAX))

# ---------------------------------------------------------------- S10 2004_05 p.114 display (Theorem 12, p.115)
import random
def closure(n, rel):
    lt = [[False] * n for _ in range(n)]
    for a, b in rel: lt[a][b] = True
    for k in range(n):
        for i in range(n):
            if lt[i][k]:
                for j in range(n):
                    if lt[k][j]: lt[i][j] = True
    return lt
def drops(lt, n):
    d = [0] * (n + 1)
    for pi in itertools.permutations(range(n)):
        d[sum(1 for x in range(n) if lt[pi[x]][x])] += 1          # drop at x: pi(x) < x in P
    return d
def chrom(lt, n, b):
    E = [(i, j) for i in range(n) for j in range(i + 1, n) if not lt[i][j] and not lt[j][i]]
    return sum(1 for col in itertools.product(range(b), repeat=n) if all(col[i] != col[j] for i, j in E))
posets = [(2, []), (2, [(0, 1)]), (3, [(0, 1), (1, 2)]), (4, [(0, 2), (1, 3), (0, 3), (1, 2)]),   # chain, double chain
          (6, [(i, j) for i in range(6) for j in range(6) if i // 2 < j // 2])]                    # double chain, length 3
rng = random.Random(151)
for nn in range(3, (4 if QUICK else 5) + 1):
    for _ in range(6 if QUICK else 12):
        posets.append((nn, [(i, j) for i in range(nn) for j in range(i + 1, nn) if rng.random() < 0.4]))
n_cases, k_fail = 0, 0
for nn, rel in posets:
    lt = closure(nn, rel)
    d = drops(lt, nn)
    for b in range(0, 5):
        chi = chrom(lt, nn, b)
        ok(sum(d[k] * math.comb(b + k, nn) for k in range(nn + 1)) == chi, ('Theorem 12 with C(b+k,n)', nn, rel, b))
        if sum(d[k] * math.comb(b + k, k) for k in range(nn + 1)) != chi: k_fail += 1
        n_cases += 1
lt2 = closure(2, [(0, 1)]); d2 = drops(lt2, 2)
ok(d2 == [1, 1, 0] and all(sum(d2[k] * math.comb(b + k, k) for k in range(3)) == b + 2 for b in range(5)) and all(b + 2 != b * b for b in (0, 1, 3, 4)),
   'printed C(b+k,k) gives b+2, not b^2 (equal only at b = 2), for the 2-chain')
ok(k_fail >= n_cases // 2, 'printed form fails in most cases')
print('S10 2004_05: sum_k delta_P(k) C(b+k,n) = chi_{G_P}(b) in all %d cases (%d posets, b <= 4); the printed '
      'C(b+k,k) fails in %d of them (2-chain: b+2 against b^2)' % (n_cases, len(posets), k_fail))

print('\nPASS  E5: all ten slips reproduced (%.1fs)' % (time.time() - T0))
