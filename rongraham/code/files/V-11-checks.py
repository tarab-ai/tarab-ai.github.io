#!/usr/bin/env python3
"""V-11 independent checks (standard library only).

Claims (FINDINGS.md rows): #159 2006_04_vdw (Wbar(3,k) blow-up; "is W(3,k) polynomial?"),
#209 pre_inflated -> 2013_01 / 2010_06 (restricted Eulerian numbers as inversion-sequence counts).

Default run about 1 min.  `--slow` adds W_3(3) = 27 by exhaustion, W(3,7) = 46, Wbar(3,7), and n = 9 for #209.
Every check is an assert; the script ends with a PASS line.
"""
import sys, itertools, time
from collections import Counter

SLOW = "--slow" in sys.argv
T0 = time.time()


def hdr(s):
    print("\n== " + s, flush=True)


# ---------------------------------------------------------------- #159 2006_04_vdw
hdr("#159 2006_04_vdw: Wbar(3,3m) >= 2m (W_{r3(m)}(3) - 1)")


def has3ap(X):
    S = set(X)
    L = sorted(S)
    for i, a in enumerate(L):
        for b in L[i + 1:]:
            if 2 * b - a in S:
                return True
    return False


def r3(m):
    best = []
    for size in range(m, 0, -1):
        for c in itertools.combinations(range(1, m + 1), size):
            if not has3ap(c):
                return size, list(c)
    return 0, []


def colouring_no_mono_3ap(r, w):
    """an r-colouring of [w] (list indexed 1..w) with no monochromatic 3-AP, by backtracking"""
    col = [None] * (w + 1)

    def ok(n, c):
        for d in range(1, (n - 1) // 2 + 1):
            if col[n - d] == c and col[n - 2 * d] == c:
                return False
        return True

    def rec(n):
        if n > w:
            return True
        top = max(col[1:n]) if n > 1 else -1
        for c in range(min(r, top + 2)):  # symmetry break: colours appear in order
            if ok(n, c):
                col[n] = c
                if rec(n + 1):
                    return True
                col[n] = None
        return False
    return col if rec(1) else None


def W_r3(r):
    """van der Waerden number W_r(3) for r <= 3 by search (9, 27)"""
    w = 1
    while colouring_no_mono_3ap(r, w) is not None:
        w += 1
    return w


assert [r3(m)[0] for m in range(1, 10)] == [1, 2, 2, 3, 4, 4, 4, 4, 5]
assert W_r3(2) == 9
assert colouring_no_mono_3ap(3, 26) is not None
if SLOW:
    assert colouring_no_mono_3ap(3, 27) is None
print("  r3(1..9) = 1,2,2,3,4,4,4,4,5; W_2(3) = 9; a 3-colouring of [26] without monochromatic 3-AP exists"
      " (W_3(3) = 27%s)" % (", re-checked" if SLOW else ", Chvatal 1970; re-checked with --slow"))
W3 = {1: 3, 2: 9, 3: 27}


def longest_blue_block(red, N):
    best, run = 0, 0
    for i in range(1, N + 1):
        run = 0 if i in red else run + 1
        best = max(best, run)
    return best


def longest_blue_ap(red, N):
    best = 0
    for d in range(1, N):
        for a in range(1, d + 1):
            run = 0
            for x in range(a, N + 1, d):
                run = 0 if x in red else run + 1
                best = max(best, run)
    return best


for m in (2, 3, 4):
    r, S = r3(m)
    w = W3[r] - 1
    chi = colouring_no_mono_3ap(r, w)
    X = [2 * (k - 1) * m + S[chi[k]] for k in range(1, w + 1)]
    N = 2 * m * w
    red = set(X)
    assert not has3ap(X), m
    blk = longest_blue_block(red, N)
    assert blk <= 3 * m - 2, (m, blk)
    bap = longest_blue_ap(red, N)
    # attack: the blown-up colouring has blue APs of length about w (difference 2m), so it says nothing on W(3,k)
    assert bap >= w, (m, bap)
    print("  m=%d: r3=%d, w=W_%d(3)-1=%d, N=2mw=%d: red set 3-AP-free, longest blue block %d < 3m=%d,"
          " but longest blue AP %d (>= w)" % (m, r, r, w, N, blk, 3 * m, bap))


def wbar_max(k):
    """largest N with a red 3-AP-free set in [N] and no k consecutive blue: returns N = Wbar(3,k) - 1"""
    best = [0]

    def rec(X, Sx):
        last = X[-1]
        best[0] = max(best[0], last + k - 1)
        for g in range(1, k + 1):
            y = last + g
            if any(2 * x - y in Sx for x in X if 2 * x - y > 0) or any((x + y) % 2 == 0 and (x + y) // 2 in Sx for x in X):
                continue
            X.append(y); Sx.add(y)
            rec(X, Sx)
            X.pop(); Sx.discard(y)
    for s in range(1, k + 1):
        rec([s], {s})
    return best[0]


ks = range(2, 8 if SLOW else 7)
wb = {k: wbar_max(k) + 1 for k in ks}
print("  Wbar(3,k) for k=%s: %s" % (list(ks), [wb[k] for k in ks]))


def w3k_max(k):
    """largest N with a red/blue colouring of [N]: no red 3-AP, no blue k-AP (N = W(3,k) - 1)"""
    col = {}
    best = [0]

    def ok(n, c):
        if c == 0:
            for d in range(1, (n - 1) // 2 + 1):
                if col[n - d] == 0 and col[n - 2 * d] == 0:
                    return False
            return True
        for d in range(1, (n - 1) // (k - 1) + 1):
            if all(col[n - j * d] == 1 for j in range(1, k)):
                return False
        return True

    def rec(n):
        best[0] = max(best[0], n - 1)
        for c in (1, 0):
            if ok(n, c):
                col[n] = c
                rec(n + 1)
                del col[n]
    rec(1)
    return best[0]


printed = {3: 6, 4: 18, 5: 22, 6: 32, 7: 46}
true = {**printed, 3: 9}                      # p.2 prints W(3,3) = 6; it is 9 (FINDINGS #161; 03-errata S7)
assert w3k_max(2) + 1 == 6                    # 6 is W(3,2)
for k in range(3, 8 if SLOW else 7):
    t = time.time()
    v = w3k_max(k) + 1
    assert v == true[k], (k, v)
    assert v <= wb.get(k, v), (k, v, wb.get(k))
    print("  W(3,%d) = %d %s (%.1fs); W(3,k) <= Wbar(3,k) holds" % (k, v, "as printed" if v == printed[k] else "(printed %d, which is W(3,2))" % printed[k], time.time() - t))

# Theorem lower bound against the exact values: m=1 gives Wbar(3,3) >= 2*(W_1(3)-1) = 4; m=2: 4*(9-1)=32 > Wbar(3,6)?
assert wb[3] >= 2 * 1 * (3 - 1)
assert wb[6] > 2 * 2 * (9 - 1)
print("  Theorem at m=1,2 is consistent with the exact values (Wbar(3,3)=%d >= 4, Wbar(3,6)=%d > 32)" % (wb[3], wb[6]))

# ---------------------------------------------------------------- #209 pre_inflated
hdr("#209 pre_inflated: T_n = Q_n^(1..n) makes restricted Eulerian numbers count inversion sequences")


def des(p):
    return sum(p[i] > p[i + 1] for i in range(len(p) - 1))


def phi(p):  # pre_inflated p.13 (after Cor. 17): e_i = #{j < i : p_j > p_i}
    return tuple(sum(p[j] > p[i] for j in range(i)) for i in range(len(p)))


def asc_s(e, s):  # Savage-Schuster ascents: i (1..n-1) with e_i/s_i < e_{i+1}/s_{i+1}; 0 is an ascent if e_1 > 0
    a = int(e[0] > 0)
    for i in range(len(e) - 1):
        if e[i] * s[i + 1] < e[i + 1] * s[i]:
            a += 1
    return a


def maxdrop(p):
    return max(i + 1 - p[i] for i in range(len(p)))


def bubble_pass(p):
    p = list(p)
    for i in range(len(p) - 1):
        if p[i] > p[i + 1]:
            p[i], p[i + 1] = p[i + 1], p[i]
    return tuple(p)


def value_table(p):  # b_v = #{elements larger than v to the left of v}, indexed by value (Knuth 5.1.1)
    pos = {v: i for i, v in enumerate(p)}
    return tuple(sum(p[j] > v for j in range(pos[v])) for v in range(1, len(p) + 1))


NMAX = 9 if SLOW else 8
for n in range(1, NMAX + 1):
    s = tuple(range(1, n + 1))
    perm_stats, inv_stats = Counter(), Counter()
    pointwise = True
    for p in itertools.permutations(range(1, n + 1)):
        e = phi(p)
        assert all(0 <= e[i] < s[i] for i in range(n))
        if des(p) != asc_s(e, s) or e[-1] != n - p[-1] or max(e) != maxdrop(p):
            pointwise = False
        perm_stats[(des(p), p[-1])] += 1
    for e in itertools.product(*[range(si) for si in s]):
        inv_stats[(asc_s(e, s), n - e[-1])] += 1
    assert pointwise, n
    assert perm_stats == inv_stats, n
print("  n<=%d: phi gives Des = Asc, e_n = n - pi_n and max e = maxdrop, pointwise;"
      " so <n i>^j = #{e in I_n : asc e = i, e_n = n - j}" % NMAX)

# 2013_01 Table 3, C_4 = restricted Eulerian numbers of S_5: C_k(i,j) = <k+1 i>^{j+1} (Thm 4.2)
C4 = [[0, 0, 0, 0, 1], [1, 2, 4, 8, 11], [11, 14, 16, 14, 11], [11, 8, 4, 2, 1], [1, 0, 0, 0, 0]]
cnt_des, cnt_asc = Counter(), Counter()
for p in itertools.permutations(range(1, 6)):
    cnt_des[(des(p), p[-1])] += 1
    cnt_asc[(4 - des(p), p[-1])] += 1
assert all(cnt_des[(i, j + 1)] == C4[i][j] for i in range(5) for j in range(5))
assert not all(cnt_asc[(i, j + 1)] == C4[i][j] for i in range(5) for j in range(5))
print("  2013_01 Table 3 (C_4) matches <5 i>^{j+1} with des = #{i: pi(i) > pi(i+1)};"
      " the p.2 wording 'descent at i if pi(i) < pi(i+1)' would not reproduce it")

# bounded maxdrop: B_{n,k} <-> inversion sequences with entries <= k; des <-> asc with the (1..n) ratios
for n in range(2, 8):
    for k in range(1, n):
        lhs = Counter(des(p) for p in itertools.permutations(range(1, n + 1)) if maxdrop(p) <= k)
        s = tuple(range(1, n + 1))
        rhs = Counter(asc_s(e, s) for e in itertools.product(*[range(min(i, k + 1)) for i in s]))
        assert lhs == rhs, (n, k)
        assert sum(lhs.values()) == (1 if k == 0 else __import__("math").factorial(k) * (k + 1) ** (n - k))
print("  n<=7: des over maxdrop<=k permutations = asc (ratios e_i/i) over inversion sequences bounded by k")
mism = []
for n in range(3, 8):
    for k in range(1, n - 1):
        s = tuple(range(1, n + 1)); sp = tuple(min(i, k + 1) for i in s)
        lhs = Counter(des(p) for p in itertools.permutations(range(1, n + 1)) if maxdrop(p) <= k)
        rhs2 = Counter(asc_s(e, sp) for e in itertools.product(*[range(x) for x in sp]))
        if lhs != rhs2:
            mism.append((n, k))
assert not mism, mism
print("  ... and it equals the s-Eulerian (lecture hall) polynomial for s = (1,2,..,k,k+1,..,k+1) for all 3<=n<=7, 1<=k<=n-2")

# bubble sort acts as entrywise decrement on the value-indexed table, not on phi (the table the lecture-hall model uses)
dec = lambda t: tuple(max(x - 1, 0) for x in t)
n = 6
ok_value = all(value_table(bubble_pass(p)) == dec(value_table(p)) for p in itertools.permutations(range(1, n + 1)))
ok_phi = all(phi(bubble_pass(p)) == dec(phi(p)) for p in itertools.permutations(range(1, n + 1)))
assert ok_value and not ok_phi
max_eq = all(max(phi(bubble_pass(p))) == max(max(phi(p)) - 1, 0) for p in itertools.permutations(range(1, n + 1)))
assert max_eq
print("  n=6: one bubble pass lowers every nonzero entry of the value-indexed table by 1 (Knuth), but not of phi;"
      " it does lower max(phi) = maxdrop by exactly 1")

# juggling map of 2010_06: t_i = k - i + pi_i, i.e. t_i = k - (i - pi_i) and the drop is i - pi_i; e_i is not a function of t_i
n, k = 5, 2
bad = False
for p in itertools.permutations(range(1, n + 1)):
    if maxdrop(p) <= k:
        t = [k - (i + 1) + p[i] for i in range(n)]
        e = phi(p)
        assert min(t) >= 0
for p, q in itertools.combinations([p for p in itertools.permutations(range(1, n + 1)) if maxdrop(p) <= k], 2):
    tp = [k - (i + 1) + p[i] for i in range(n)]; tq = [k - (i + 1) + q[i] for i in range(n)]
    for i in range(n):
        if tp[i] == tq[i] and phi(p)[i] != phi(q)[i]:
            bad = True
assert bad
print("  n=5, k=2: throws t_i = k - i + pi_i are all >= 0, but e_i = phi(pi)_i is not determined by t_i (no throw-wise reading)")

print("\nPASS: all V-11 checks passed%s (%.0fs)" % (" (with --slow)" if SLOW else "", time.time() - T0))
