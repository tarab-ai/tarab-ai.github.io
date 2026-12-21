#!/usr/bin/env python3
"""E3 -- Graham & Sloane, "On the covering radius of codes" (IEEE Trans. IT 31, 1985), two items.

(a) Example (a) of the extended direct sum: E_m = E(L,B), L = {0^7,1^7}, B = Hamming [7,4] with generator (78).
    E_m is a [7m, m+3] code.  We prove  R(E_{8q+r}) = 21q + (0,1,4,6,9,12,15,18)_r  for all q >= 0, 0 <= r <= 7:
      * dist(x, E_m) = min_c sum_i phi(x_i + r_c), phi(y) = min(wt y, 7 - wt y), r_c the 8 classes of B mod <1^7>;
      * upper bound: averaging + a q-independent finite check (r = 1..5);
      * lower bound: explicit vectors for m = 1..9, each checked against every codeword of the actual code,
        and +21 for every 8 extra blocks.
    In particular the [63,12] code (m = 9) has R = 22; table (79) gives "?" for its true R and 23 as the bound
    (77) and as the record upper bound on t[63,12].  Cross-check: direct coset BFS for m = 1..3 (m = 4 in full mode).
(b) Lemma 16 ("Let C0 be any code, a not in C0 ... covering radius of C0 u (a+C0) is at least [r/3]").
    In this paper [x] is the floor (cf. "R <= [N/2]", and Corollary 17's 3R+2).  The floor statement holds for
    every linear C0 of length <= 5 (6 in full mode); a ceiling reading would fail only at r = 1 (C = whole space).
    For non-linear C0 (outside the paper's standing assumption "all codes are linear", p.4) it fails:
    n=2k+1, C0={wt <= k}, a=1^n gives r=k+1, R(C)=0, so k >= 2 is a counterexample (n = 5 is the smallest of
    this family).  The ledger's example n=3, C0={000,001,011,101}, a=111 has r=2, R(C)=0: it contradicts only the
    ceiling reading and the proof's intermediate bound, not the printed floor statement.
stdlib only.  --quick < 15 s.
"""
import sys, itertools, time

QUICK = '--quick' in sys.argv
T0 = time.time()

def ok(cond, msg):
    if not cond:
        print('FAIL:', msg); sys.exit(1)

def wt(x): return bin(x).count('1')

def span(gens):
    S = {0}
    for g in gens:
        S |= {s ^ g for s in S}
    return S

# ================================================================ (a)
H = [int(r, 2) for r in ('1101000', '0110100', '0011010', '0001101')]     # generator (78), lower block
B = span(H); ONE = 0b1111111
ok(len(B) == 16 and ONE in B and min(wt(b) for b in B if b) == 3, 'B is the [7,4,3] Hamming code containing 1^7')

def gens_E(m):
    g = [ONE << (7 * i) for i in range(m - 1)]                  # m-1 rows of L-blocks, as in (78) for m = 3
    g += [sum(h << (7 * i) for i in range(m)) for h in H]       # B repeated in every block
    return g

def cov_radius_bfs(gens, n):
    """covering radius of the linear code spanned by gens: BFS over cosets (syndromes)."""
    basis = []
    for v in gens:
        for p, b in basis:
            if v >> p & 1: v ^= b
        if v:
            p = v.bit_length() - 1
            basis = [(q, b ^ v if b >> p & 1 else b) for q, b in basis] + [(p, v)]
    piv = {p for p, _ in basis}
    free = [i for i in range(n) if i not in piv]
    idx = {f: j for j, f in enumerate(free)}
    def syn(x):
        for p, b in basis:
            if x >> p & 1: x ^= b
        return sum(1 << idx[f] for f in free if x >> f & 1)
    unit = [syn(1 << i) for i in range(n)]
    N = 1 << len(free)
    seen = bytearray(N); seen[0] = 1
    frontier = [0]; d = 0
    while True:
        nxt = []
        for s in frontier:
            for u in unit:
                t = s ^ u
                if not seen[t]:
                    seen[t] = 1; nxt.append(t)
        if not nxt: return d, len(basis)
        d += 1; frontier = nxt

direct = {}
for m in (range(1, 4) if QUICK else range(1, 5)):
    R, k = cov_radius_bfs(gens_E(m), 7 * m)
    ok(k == m + 3, 'dimension m+3')
    direct[m] = R
print('(a) direct coset BFS:', ', '.join('R(E_%d) = %d' % kv for kv in direct.items()), ' [table (79): 1, 4, 6, 9]')
ok([direct[m] for m in sorted(direct)] == [1, 4, 6, 9][:len(direct)], 'BFS matches table (79)')

reps = sorted(b for b in B if b < b ^ ONE); ok(len(reps) == 8, '8 classes of B mod <1>')
def phi(y): w = wt(y); return min(w, 7 - w)
vec = {x: tuple(phi(x ^ rc) for rc in reps) for x in range(128)}
V = set(vec.values())
typeA = sorted(v for v in V if 0 in v); typeB = sorted(v for v in V if 0 not in v)
ok(len(V) == 64 and len(typeA) == 8 and len(typeB) == 56, '64 block vectors: 8 of type A, 56 of type B')
ok(all(sorted(v) == [0] + [3] * 7 for v in typeA), 'type A: one 0, seven 3s (sum 21)')
ok(all(sorted(v) == [1, 2, 2, 2, 3, 3, 3, 3] for v in typeB), 'type B: 1,2,2,2,3,3,3,3 (sum 19)')
ok(sorted(tuple(sorted(c)) for c in zip(*typeA)) == [tuple([0] + [3] * 7)] * 8, 'each class: one type-A zero')

# the block model agrees with brute force on random vectors (m = 2, 3)
import random
rnd = random.Random(79)
for m in (2, 3):
    code = span(gens_E(m))
    for _ in range(200):
        x = rnd.getrandbits(7 * m)
        blocks = [(x >> (7 * i)) & 127 for i in range(m)]
        model = min(sum(vec[bl][c] for bl in blocks) for c in range(8))
        ok(model == min(wt(x ^ c) for c in code), 'block model = brute-force distance')

FORM = (0, 1, 4, 6, 9, 12, 15, 18)
def formula(m): return 21 * (m // 8) + FORM[m % 8]

# upper bound for all q: target T = floor(21m/8) is unreachable for r = 1..5
for r in range(8):
    F = (21 * r) // 8
    bmax = (21 * r - 8 * F) // 2
    # beta = number of type-B blocks; beta <= bmax (<= 3) by averaging, for every q >= 0
    feasible_any = False
    for beta in range(0, bmax + 1):
        for combo in itertools.combinations_with_replacement(range(56), beta):
            g = [sum(typeB[i][c] for i in combo) for c in range(8)]
            # type-A blocks: n_c of them with their 0 in class c; need 3(alpha-n_c)+g_c >= T for all c.
            # With alpha = 8q+r-beta, T = 21q+F the caps are q + floor((3r-3beta-F+g_c)/3); sum >= alpha iff:
            if sum((3 * r - 3 * beta - F + g[c]) // 3 for c in range(8)) >= r - beta:
                feasible_any = True; break
        if feasible_any: break
    if 1 <= r <= 5:
        ok(not feasible_any, 'r=%d: floor(21m/8) unreachable for every q' % r)
        ok(formula(r) == F - 1, 'formula = floor(21r/8) - 1 for r=%d' % r)
    else:
        ok(formula(r) == F, 'formula = floor(21r/8) for r=%d' % r)
print('    upper bound R(E_{8q+r}) <= 21q + (0,1,4,6,9,12,15,18)_r for all q (finite, q-independent check)')

# lower bound: explicit vectors for m = 1..9, checked against every codeword of E_m
rep_of = {}
for x in range(128): rep_of.setdefault(vec[x], x)
def best_config(m, T):
    F = None
    for beta in range(0, m + 1):
        if 21 * m - 2 * beta < 8 * T: break
        alpha = m - beta
        for combo in itertools.combinations_with_replacement(range(56), beta):
            g = [sum(typeB[i][c] for i in combo) for c in range(8)]
            caps = [(3 * alpha + g[c] - T) // 3 for c in range(8)]
            if min(caps) < 0 or sum(caps) < alpha: continue
            n_c, left = [], alpha
            for cp in caps:
                n_c.append(min(cp, left)); left -= n_c[-1]
            blocks = [rep_of[typeB[i]] for i in combo]
            for c in range(8):
                vA = next(v for v in typeA if v[c] == 0)
                blocks += [rep_of[vA]] * n_c[c]
            return blocks
    return None
for m in range(1, 10):
    blocks = best_config(m, formula(m))
    ok(blocks is not None and len(blocks) == m, 'configuration for m=%d' % m)
    X = 0
    for bl in blocks: X = (X << 7) | bl
    code = span(gens_E(m))
    d = min(wt(X ^ c) for c in code)
    ok(d == formula(m), 'explicit vector at distance formula(m) for m=%d' % m)
    if m == 9:
        print('    deep hole of the [63,12] code (blocks of 7):', ' '.join(format(bl, '07b') for bl in blocks),
              ' distance', d, '(checked against all %d codewords)' % len(code))
ok([sum(col) for col in zip(*typeA)] == [21] * 8, 'the 8 type-A blocks add exactly 21 to every class')
print('    R(E_m) for m=1..9:', [formula(m) for m in range(1, 10)], ' (table (79): 1,4,6,9,"12 or 13",?,?,?,?)')

# ================================================================ (b) Lemma 16
def dist_to(S, n):
    d = [-1] * (1 << n); Q = list(S)
    for s in Q: d[s] = 0
    for u in Q:
        for i in range(n):
            v = u ^ (1 << i)
            if d[v] < 0: d[v] = d[u] + 1; Q.append(v)
    return d

def subspaces(n):
    seen = set(); out = []
    def rec(basis, start):
        S = frozenset(span(basis))
        if S in seen: return
        seen.add(S); out.append(S)
        for v in range(start, 1 << n):
            if v not in S: rec(basis + [v], v + 1)
    rec([], 1)
    return out

nmax = 5 if QUICK else 6
cnt = ceil_fail = 0
for n in range(1, nmax + 1):
    for C0 in subspaces(n):
        d0 = dist_to(C0, n); r = max(d0)
        for a in range(1 << n):
            if a in C0: continue
            C = set(C0) | {a ^ c for c in C0}
            RC = max(dist_to(C, n))
            ok(RC >= r // 3, 'Lemma 16 (floor reading) for linear C0')
            if RC < -(-r // 3):
                ok(r == 1 and RC == 0, 'ceiling reading fails only at r = 1, C = whole space')
                ceil_fail += 1
            cnt += 1
print('(b) Lemma 16 (floor) holds for all %d pairs (linear C0, a not in C0) with n <= %d; the ceiling reading fails '
      'in %d of them, all with r = 1 and C = F_2^n' % (cnt, nmax, ceil_fail))

def lemma16_case(n, C0, a):
    ok(a not in C0, 'a not in C0')
    r = max(dist_to(C0, n)); C = set(C0) | {a ^ c for c in C0}
    return r, max(dist_to(C, n)), len(C) == 1 << n
r, RC, full = lemma16_case(3, {0b000, 0b001, 0b011, 0b101}, 0b111)
ok(r == 2 and RC == 0 and full and RC >= r // 3, 'n=3 example')
print('    ledger example C0 = {000,001,011,101}, a = 111: r = %d, R(C) = %d  (= floor(r/3); below ceil(r/3) = 1 '
      'and below the proof\'s min_d max(ceil(d/2), r-d) = 1)' % (r, RC))
for k in range(1, 6):
    n = 2 * k + 1
    C0 = {x for x in range(1 << n) if wt(x) <= k}
    r, RC, full = lemma16_case(n, C0, (1 << n) - 1)
    ok(r == k + 1 and RC == 0 and full, 'family k=%d' % k)
    if k >= 2: ok(RC < (k + 1) // 3, 'family violates the floor statement for k >= 2')
print('    family n=2k+1, C0 = {wt <= k}, a = 1^n: r = k+1, R(C) = 0 (k = 1..5); violates R(C) >= floor(r/3) for k >= 2')

print('\nPASS  E3: R(E_{8q+r}) = 21q+(0,1,4,6,9,12,15,18)_r, [63,12] code R = 22; Lemma 16 (floor) holds for linear C0 '
      'and fails for non-linear C0 (n = 5) (%.1fs)' % (time.time() - T0))
