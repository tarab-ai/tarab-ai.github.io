#!/usr/bin/env python3
"""#91  Independence ratio of highly irregular trees (Alavi-Chartrand-Chung-Erdos-Graham-Oellermann 1987).

Claim.  Every highly irregular tree on n >= 2 vertices has  127*beta(T) <= 79*n - 22,
and the explicit trees T_m (n = 254m+100) have beta = 158m+62, so sup beta/n = 79/127, not attained.

Method (stdlib only, exact rationals).
  Upper bound: a branch potential W_s(k,p) (s = in/out of the independent set, k = degree of the branch root,
  p = degree of its parent, p = 0 meaning "no parent or parent degree > K") is computed as the least fixed point of
      W_in (k,p) = 1 - lam + top_{k-1} { W_out(d,k)            : 1<=d<=K, d != p }
      W_out(k,p) =   - lam + top_{k-1} { max(W_in,W_out)(d,k)   : 1<=d<=K, d != p }
  at lam = 79/127 with K = 9.  Degrees > K are handled by an explicit decreasing bound B(k) (see check_big).
  By induction on the height of a branch, |I cap branch| - lam*|branch| <= W (resp. B) for every branch of every
  highly irregular tree; rooting the tree at any vertex then gives beta - lam*n <= max root value = -22/127.
  Lower bound: the explicit family T_m below, checked for high irregularity and with exact tree MIS.
Usage:  python3 91-highly-irregular-trees.py [--quick]
"""
import sys, time
from fractions import Fraction as F

QUICK = '--quick' in sys.argv
T0 = time.time()
LAM = F(79, 127)


def top(vals, m):
    v = [x for x in vals if x is not None]
    if len(v) < m:
        return None
    v.sort(reverse=True)
    return sum(v[:m], F(0))


def mx(a, b):
    if a is None:
        return b
    if b is None:
        return a
    return max(a, b)


def lfp(lam, K, maxit=4000, cap=100):
    """Least fixed point by iteration from -infinity (None).  Returns (Win, Wout, iterations) or None if divergent."""
    T = [(k, p) for k in range(1, K + 1) for p in range(0, K + 1)]
    Wi = {t: None for t in T}
    Wo = dict(Wi)
    for it in range(maxit):
        ni, no = {}, {}
        for k, p in T:
            ds = [d for d in range(1, K + 1) if d != p]
            s = top([Wo[d, k] for d in ds], k - 1)
            ni[k, p] = None if s is None else 1 - lam + s
            s = top([mx(Wi[d, k], Wo[d, k]) for d in ds], k - 1)
            no[k, p] = None if s is None else -lam + s
        if ni == Wi and no == Wo:
            return Wi, Wo, it
        Wi, Wo = ni, no
        if any(v is not None and v > cap for v in list(Wi.values()) + list(Wo.values())):
            return None
    return None


def root_max(Wi, Wo, K):
    best = None
    for k in range(1, K + 1):
        a = top([Wo[d, k] for d in range(1, K + 1)], k)
        b = top([mx(Wi[d, k], Wo[d, k]) for d in range(1, K + 1)], k)
        for v in (1 - LAM + a, -LAM + b):
            best = v if best is None or v > best else best
    return best


def certify(K, bigmax=80):
    Wi, Wo, it = lfp(LAM, K)
    assert all(v is not None for v in list(Wi.values()) + list(Wo.values()))
    # fixed point (post-fixed point is all that the induction needs)
    # Big degrees k > K: children = all K small degrees (type (d,0)) + big degrees K+1..k-1.
    S_in = sum(Wo[d, 0] for d in range(1, K + 1))
    S_mx = sum(mx(Wi[d, 0], Wo[d, 0]) for d in range(1, K + 1))
    Bi, Bo, Bm = {}, {}, {}
    for k in range(K + 1, bigmax + 1):
        Bi[k] = 1 - LAM + S_in + sum((Bo[j] for j in range(K + 1, k)), F(0))
        Bo[k] = -LAM + S_mx + sum((Bm[j] for j in range(K + 1, k)), F(0))
        Bm[k] = max(Bi[k], Bo[k])
    bigtop = Bm[K + 1]
    # (1) B is negative and decreasing (B(k+1)-B(k) = B_out(k) or Bmax(k) < 0)
    assert bigtop < 0 and all(Bm[k + 1] < Bm[k] for k in range(K + 1, bigmax))
    # (2) every small child value of a big vertex is >= every big bound -> taking all small degrees is optimal
    assert bigtop <= min(Wo[d, 0] for d in range(1, K + 1)) and bigtop <= min(mx(Wi[d, 0], Wo[d, 0]) for d in range(1, K + 1))
    # (3) for every small type, a big child never beats the (k-1)-th best admissible small child (swap argument)
    for k in range(2, K + 1):
        for p in range(0, K + 1):
            ds = [d for d in range(1, K + 1) if d != p]
            assert bigtop <= sorted([Wo[d, k] for d in ds], reverse=True)[k - 2]
            assert bigtop <= sorted([mx(Wi[d, k], Wo[d, k]) for d in ds], reverse=True)[k - 2]
    # (4) roots of degree k <= K: same swap argument with the k-th best
    for k in range(1, K + 1):
        assert bigtop <= sorted([Wo[d, k] for d in range(1, K + 1)], reverse=True)[k - 1]
        assert bigtop <= sorted([mx(Wi[d, k], Wo[d, k]) for d in range(1, K + 1)], reverse=True)[k - 1]
    R = root_max(Wi, Wo, K)
    # (5) roots of degree k > K are bounded by Bmax(k+1) <= Bmax(K+2) < R
    assert Bm[K + 2] < R
    return R, it, Wi, Wo, float(bigtop)


# ------------------------------------------------------------------ explicit family T_m
GADGETS = {            # name: (degree, in?, children)   -- children are gadget names
    'I1':  (1, True,  []),
    'O2':  (2, False, ['I1']),
    'I2':  (2, True,  ['O2']),
    'O3':  (3, False, ['I1', 'I2']),
    'I3a': (3, True,  ['O3', 'O2']),
    'O4':  (4, False, ['I1', 'I2', 'I3a']),
    'O4b': (4, False, ['I1', 'I2', 'O4']),
    'I3':  (3, True,  ['O3', 'O4b']),
    'I4a': (4, True,  ['O4', 'O3', 'O2']),
    'O5':  (5, False, ['I1', 'I2', 'I3', 'I4a']),
    'O5b': (5, False, ['I1', 'I2', 'I3', 'O5']),
    'I4b': (4, True,  ['O4', 'O3', 'O5b']),
    'O6':  (6, False, ['I1', 'I2', 'I3', 'I4b', 'O5']),
}


def size(g):
    deg, inn, ch = GADGETS[g]
    n, i = 1, int(inn)
    for c in ch:
        a, b = size(c)
        n += a
        i += b
    return n, i


def build_T(m):
    """Backbone x_1 y_1 z_1 x_2 ... y_m z_m x_{m+1};  x in I (deg 4), y out (deg 6), z out (deg 5)."""
    adj, inI = [], []

    def new(flag):
        adj.append([])
        inI.append(flag)
        return len(adj) - 1

    def edge(u, v):
        adj[u].append(v)
        adj[v].append(u)

    def hang(g, parent):
        deg, inn, ch = GADGETS[g]
        v = new(inn)
        edge(parent, v)
        for c in ch:
            hang(c, v)

    x = new(True)
    for g in ('O4', 'O3', 'O5b'):
        hang(g, x)
    for i in range(m):
        y = new(False)
        edge(x, y)
        for g in ('I1', 'I2', 'I3', 'O6'):
            hang(g, y)
        z = new(False)
        edge(y, z)
        for g in ('I1', 'I2', 'I3'):
            hang(g, z)
        x = new(True)
        edge(z, x)
        for g in ('O4', 'O3'):
            hang(g, x)
    hang('O2', x)
    return adj, inI


def is_highly_irregular(adj):
    deg = [len(a) for a in adj]
    return all(len({deg[w] for w in a}) == len(a) for a in adj)


def is_tree(adj):
    n = len(adj)
    if sum(len(a) for a in adj) != 2 * (n - 1):
        return False
    seen, st = {0}, [0]
    while st:
        v = st.pop()
        for w in adj[v]:
            if w not in seen:
                seen.add(w)
                st.append(w)
    return len(seen) == n


def tree_mis(adj):
    n = len(adj)
    order, par, st, seen = [], [-1] * n, [0], [False] * n
    seen[0] = True
    while st:
        v = st.pop()
        order.append(v)
        for w in adj[v]:
            if not seen[w]:
                seen[w] = True
                par[w] = v
                st.append(w)
    a, b = [1] * n, [0] * n
    for v in reversed(order):
        for w in adj[v]:
            if w != par[v]:
                a[v] += b[w]
                b[v] += max(a[w], b[w])
    return max(a[0], b[0])


def exact_max_beta(N, K=6):
    """Independent check without lambda: exact maximum of beta over all highly irregular trees with n <= N vertices.
    For each branch type (root degree k, parent degree p, size s) keep the Pareto set of (a, b) = (largest
    independent set of the branch with the root in, with the root out).  N < 64 forces maximum degree <= 5."""
    import itertools as it

    def pareto(S):
        out, bestb = [], -1
        for a, b in sorted(set(S), reverse=True):
            if b > bestb:
                out.append((a, b))
                bestb = b
        return out
    B = {}

    def combos(D, k, total, final):
        res = []

        def rec(i, rem, a, b):
            if i == len(D):
                if rem == 0:
                    res.append(max(1 + a, b) if final else (1 + a, b))
                return
            for cs in range(1, rem - (len(D) - i - 1) + 1):
                for ca, cb in B.get((D[i], k, cs), []):
                    rec(i + 1, rem - cs, a + cb, b + max(ca, cb))
        rec(0, total, 0, 0)
        return res
    for size in range(1, N + 1):
        for k in range(1, K + 1):
            for p in range(1, K + 1):
                if k == 1:
                    if size == 1:
                        B[1, p, 1] = [(1, 0)]
                    continue
                res = []
                for D in it.combinations([d for d in range(1, K + 1) if d != p], k - 1):
                    res += combos(D, k, size - 1, False)
                if res:
                    B[k, p, size] = pareto(res)
    best = {}
    for n in range(2, N + 1):
        vals = []
        for k in range(1, K + 1):
            for D in it.combinations(range(1, K + 1), k):
                vals += combos(D, k, n - 1, True)
        if vals:
            best[n] = max(vals)
    return best


def main():
    print('#91  highly irregular trees, lambda = 79/127')
    # gadget table
    for g in GADGETS:
        n, i = size(g)
        print('   gadget %-4s deg %d %-3s children %-22s n=%3d |I|=%3d' % (g, GADGETS[g][0], 'in' if GADGETS[g][1] else 'out',
                                                                    ','.join(GADGETS[g][2]), n, i))
    # upper bound certificate
    for K in ((9,) if QUICK else (9, 10, 12)):
        R, it, Wi, Wo, bt = certify(K)
        assert R == F(-22, 127)
        print('   K=%d: least fixed point after %d rounds; big-degree bound Bmax(K+1)=%.3f; max root value %s' % (K, it, bt, R))
    print('   => every highly irregular tree with n>=2 has 127*beta <= 79n - 22')
    # print the K=6 part of the K=9 table (the part used by the extremal trees)
    R, it, Wi, Wo, bt = certify(9)
    print('   W_in/W_out (times 127) for k<=6, p=0 (no exclusion):',
          [(k, int(Wi[k, 0] * 127), int(Wo[k, 0] * 127)) for k in range(1, 7)])
    # explicit trees
    ms = (0, 1, 2, 3, 5) if QUICK else (0, 1, 2, 3, 5, 10, 40)
    for m in ms:
        adj, inI = build_T(m)
        n = len(adj)
        I = [v for v in range(n) if inI[v]]
        assert is_tree(adj) and is_highly_irregular(adj)
        assert all(not inI[w] for v in I for w in adj[v])            # I is independent
        beta = tree_mis(adj)
        assert n == 254 * m + 100 and len(I) == 158 * m + 62 == beta
        assert 127 * beta - 79 * n == -26
        assert max(len(a) for a in adj) == (6 if m else 5)
    print('   T_m, m in %s: highly irregular trees, max degree 6, n = 254m+100, beta = 158m+62 (exact tree MIS);' % (ms,))
    print('   127*beta - 79n = -26, so beta/n -> 79/127 from below')
    # exhaustive check without lambda for small orders
    N = 44 if QUICK else 60
    best = exact_max_beta(N)
    assert all(127 * b <= 79 * n - 22 for n, b in best.items())
    eq = [n for n, b in best.items() if 127 * b == 79 * n - 22]
    assert eq == [26] and best[26] == 16 and 127 * 16 - 79 * 26 == -22
    print('   exhaustive (no lambda): max beta over all highly irregular trees with n <= %d obeys the bound;' % N)
    print('   equality only at n = 26, beta = 16 (the order and independence number of the paper\'s tree A)')
    # degree-restricted suprema (exact DP with K = D; convergence = upper bound, divergence = ratios above)
    if not QUICK:
        for D, l in ((4, F(13, 21)), (5, F(23, 37)), (6, F(79, 127))):
            assert lfp(l, D, maxit=3000) is not None and lfp(l - F(1, 10**4), D, maxit=3000) is None
        print('   max degree <= 4, 5, 6: fixed point exists at 13/21, 23/37, 79/127 and not 1e-4 below')
    print('PASS  #91: beta <= (79n-22)/127 for all highly irregular trees; sup beta/n = 79/127, not attained  (%.1fs)'
          % (time.time() - T0))


if __name__ == '__main__':
    main()
