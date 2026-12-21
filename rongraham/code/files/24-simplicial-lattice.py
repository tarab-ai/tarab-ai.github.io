#!/usr/bin/env python3
"""#24 -- three collinear unit-spaced points in the simplicial lattice (Erdos et al. 1973, p.542).

Coordinates: x = i_1 v_1 + ... + i_m v_m with |v_i| = 1, v_i.v_j = 1/2, so |x|^2 = Q(i) =
sum i_k^2 + sum_{k<l} i_k i_l.  K = three collinear points at mutual distance 1, so a copy of K in the
lattice is {x, x+d, x+2d} with Q(d) = 1.

Checks:
  1. the unit vectors are exactly the m(m+1) roots +-e_k, +-(e_k - e_l) (m = 2..5);
  2. exact maxima of K-free subsets: 3x3x3 window 16, 4x4x3 window 28, torus Z_3^3 14
     (branch and bound; the 28-point and 14-point sets are printed and re-verified);
  3. the averaging inequality |S| <= (7/12) n^3 + O(n^2) checked numerically on the window count;
  4. lower bounds: the Q(i) mod 3 colouring has no monochromatic K (proof in the note; tested on random
     triples for m = 3..6 and exhaustively on boxes); the 14-point torus set lifts to a K-free set of
     density 14/27 in S_{3,n} (checked on n = 12).
    --quick and default are the same (a few seconds).
"""
import sys, itertools, random, time
T0 = time.time()
def Q(x): return sum(a * a for a in x) + sum(x[i] * x[j] for i in range(len(x)) for j in range(i + 1, len(x)))

print("== 1. unit vectors")
for m in range(2, 6):
    R = [x for x in itertools.product(range(-2, 3), repeat=m) if Q(x) == 1]
    roots = set()
    for k in range(m):
        e = [0] * m; e[k] = 1; roots.add(tuple(e)); roots.add(tuple(-c for c in e))
        for l in range(m):
            if l != k:
                f = [0] * m; f[k] = 1; f[l] = -1; roots.add(tuple(f))
    assert set(R) == roots and len(R) == m * (m + 1)
print("   unit lattice vectors = the m(m+1) roots +-e_k, +-(e_k-e_l) for m = 2..5")
D3 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, -1, 0), (1, 0, -1), (0, 1, -1)]   # up to sign

def triples(dims, torus=False):
    pts = list(itertools.product(*[range(d) for d in dims])); ix = {p: i for i, p in enumerate(pts)}; Tr = set()
    for p in pts:
        for d in D3:
            q = [tuple(((p[k] + t * d[k]) % dims[k]) if torus else p[k] + t * d[k] for k in range(3)) for t in range(3)]
            if all(x in ix for x in q): Tr.add(frozenset(ix[x] for x in q))
    return pts, [tuple(t) for t in Tr]

def max_free(pts, Tr, dims):
    """exact maximum K-free subset; points ordered column by column along the 3rd axis (each column of
    3 points is itself a copy of K, so it holds at most 2): bound = current + 2 per untouched column"""
    order = sorted(range(len(pts)), key=lambda i: pts[i]); pos = {p: k for k, p in enumerate(order)}
    closing = {p: [] for p in order}
    for t in Tr: closing[max(t, key=lambda i: pos[i])].append(frozenset(t) - {max(t, key=lambda i: pos[i])})
    h = dims[2]; ncol = len(pts) // h; best = [0, None]
    def rec(k, S, cnt):
        if cnt > best[0]: best[0], best[1] = cnt, set(S)
        if k == len(order): return
        col, off = divmod(k, h)
        in_col = sum(1 for j in range(col * h, k) if order[j] in S)
        if cnt + min(2 - in_col, h - off) + 2 * (ncol - col - 1) <= best[0]: return
        p = order[k]
        if all(not (rest <= S) for rest in closing[p]):
            S.add(p); rec(k + 1, S, cnt + 1); S.discard(p)
        rec(k + 1, S, cnt)
    rec(0, set(), 0)
    return best[0], best[1]

def kfree(S, Tr): return all(not set(t) <= S for t in Tr)

print("== 2. exact maxima")
res = {}
for dims, torus, want in (((3, 3, 3), False, 16), ((4, 4, 3), False, 28), ((3, 3, 3), True, 14)):
    pts, Tr = triples(dims, torus); t = time.time()
    v, S = max_free(pts, Tr, dims); assert v == want and kfree(S, Tr)
    res[(dims, torus)] = (pts, S)
    print("   %s%s: %3d copies of K, max K-free subset = %d (%.1fs)" % ("x".join(map(str, dims)), " torus" if torus else " window", len(Tr), v, time.time() - t))
pts, S = res[((4, 4, 3), False)]
print("   a 28-point K-free subset of the 4x4x3 window:", sorted(pts[i] for i in S))
tp, TS = res[((3, 3, 3), True)]; S14 = {tp[i] for i in TS}
print("   a 14-point subset of Z_3^3 meeting no line of the 6 directions:", sorted(S14))

print("== 3. averaging over 4x4x3 windows")
# every point x with 4 <= x1,x2 <= n-3, 3 <= x3 <= n-2 lies in exactly 48 of the (n-3)^2(n-2) windows
# t + [0,3]^2 x [0,2]; the other n^3 - (n-6)^2(n-4) = 16n^2 - 84n + 144 points are counted crudely:
#   48 (|S| - 16n^2 + 84n - 144) <= 28 (n-3)^2 (n-2)
def ub(n): return 28 * (n - 3) ** 2 * (n - 2) / 48 + 16 * n * n - 84 * n + 144
for n in range(7, 3000):
    assert n ** 3 - (n - 6) ** 2 * (n - 4) == 16 * n * n - 84 * n + 144 and ub(n) <= 7 * n ** 3 / 12 + 16 * n * n
assert all(ub(n) < 2 * n ** 3 / 3 for n in range(192, 3000))
print("   |S| <= (7/12)(n-3)^2(n-2) + 16n^2 - 84n + 144 <= (7/12)n^3 + 16n^2; below (2/3)n^3 for all n >= 192")
print("== 4. lower bounds")
rng = random.Random(24)
for m in range(3, 7):
    R = [x for x in itertools.product(range(-1, 2), repeat=m) if Q(x) == 1]
    for _ in range(4000):
        x = [rng.randint(-50, 50) for _ in range(m)]; d = rng.choice(R)
        c = [Q([x[k] + t * d[k] for k in range(m)]) % 3 for t in range(3)]
        assert not (c[0] == c[1] == c[2])
for m in (3, 4):
    R = [x for x in itertools.product(range(-1, 2), repeat=m) if Q(x) == 1]
    for x in itertools.product(range(5), repeat=m):
        for d in R:
            assert len({Q([x[k] + t * d[k] for k in range(m)]) % 3 for t in range(3)}) > 1
print("   Q(i) mod 3: no monochromatic K (random m = 3..6; exhaustive on [0,4]^m, m = 3, 4) => density >= 1/3")
n = 12; lift = {p for p in itertools.product(range(n), repeat=3) if tuple(c % 3 for c in p) in S14}
assert len(lift) == 14 * 64
for p in lift:
    for d in D3:
        q1 = tuple(p[k] + d[k] for k in range(3)); q2 = tuple(p[k] + 2 * d[k] for k in range(3))
        assert not (q1 in lift and q2 in lift)
print("   periodic lift of the 14-point set: K-free in S_{3,12}, density 14/27")
print("PASS: #24 K-free density in S_{3,n} is in [14/27, 7/12]; in [1/3, 7/12] for every m >= 3 (%.1fs)" % (time.time() - T0))
