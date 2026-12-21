#!/usr/bin/env python3
"""#128 -- chromatic polynomials that are not drop polynomials (Chung-Graham 1995, JCTB 65, Sec. 8(b)).

For a digraph D on n vertices (loops allowed) with board B (its n x n 0-1 adjacency matrix),
Delta(D;x) = C(D;x,1) = sum_j r_{n-j}(B) x^(j)  (falling factorials; Fact 1 of the paper), and
chi(G;x) = sum_j a_j(G) x^(j), a_j = number of partitions of V(G) into j independent sets.
So chi(G;x) = Delta(D;x) for some D iff some n x n board has rook numbers r_k = a_{n-k} (k = 0..n).

Algorithm: for every graph on n vertices compute (a_j); for every distinct vector search for a board.
Boards are normalised (rows by non-increasing row sum; columns lexicographically non-increasing, which
for every prefix of rows means: columns equal on the rows so far carry non-increasing bits in the next
row).  Both normalisations are reachable simultaneously (sort rows by row sum, then sort columns), so the
search is exhaustive.  Rows are added one at a time; the rook numbers of the partial board never exceed
those of the full board, which prunes.
    --quick : n <= 6 as well (about 20 s); the default run adds a brute-force cross-check for n <= 3
"""
import sys, itertools, time
QUICK = "--quick" in sys.argv
T0 = time.time()

def set_partitions(elems):
    if not elems: yield []; return
    first, rest = elems[0], elems[1:]
    for p in set_partitions(rest):
        yield [[first]] + p
        for i in range(len(p)): yield p[:i] + [[first] + p[i]] + p[i + 1:]

def chrom_vectors(n):
    pairs = list(itertools.combinations(range(n), 2))
    parts = [[sum(1 << v for v in blk) for blk in p] for p in set_partitions(list(range(n)))]
    vec_graphs = {}
    for bits in range(1 << len(pairs)):
        E = [pairs[k] for k in range(len(pairs)) if bits >> k & 1]
        adjm = [0] * n
        for a, b in E: adjm[a] |= 1 << b; adjm[b] |= 1 << a
        indep = [all(not (adjm[v] & S) for v in range(n) if S >> v & 1) for S in range(1 << n)]
        a = [0] * (n + 1)
        for p in parts:
            if all(indep[S] for S in p): a[len(p)] += 1
        vec_graphs.setdefault(tuple(a), []).append(E)
    return vec_graphs

def find_board(n, target):
    """target r_0..r_n; returns a board (list of row masks) or None"""
    total = target[1]
    best = None
    def rows_with_sum(s): return [r for r in range(1 << n) if bin(r).count("1") == s]
    def rook(prev, row):
        new = dict(prev)
        for mask, c in prev.items():
            free = row & ~mask
            while free:
                b = free & -free; free ^= b
                new[mask | b] = new.get(mask | b, 0) + c
        return new
    def rvec(st):
        r = [0] * (n + 1)
        for mask, c in st.items(): r[bin(mask).count("1")] += c
        return r
    def ok_partial(st): return all(x <= y for x, y in zip(rvec(st), target))
    def rec(i, rows, st, smax, left, classes):
        nonlocal best
        if i == n:
            if left == 0 and rvec(st) == list(target): best = list(rows); return True
            return False
        for s in range(min(smax, left), -1, -1):
            if s * (n - i) < left: break                  # remaining rows have sum <= s
            for row in rows_with_sum(s):
                good = True                                # bits non-increasing inside each column class
                for cl in classes:
                    seen0 = False
                    for c in cl:
                        if row >> c & 1:
                            if seen0: good = False; break
                        else: seen0 = True
                    if not good: break
                if not good: continue
                st2 = rook(st, row)
                if not ok_partial(st2): continue
                ncl = []
                for cl in classes:
                    ones = [c for c in cl if row >> c & 1]; zeros = [c for c in cl if not row >> c & 1]
                    ncl += [x for x in (ones, zeros) if x]
                if rec(i + 1, rows + [row], st2, s, left - s, ncl): return True
        return False
    rec(0, [], {0: 1}, n, total, [list(range(n))])
    return best

def rooks_brute(n, rows):
    r = [0] * (n + 1)
    for k in range(n + 1):
        for R in itertools.combinations(range(n), k):
            for C in itertools.permutations(range(n), k):
                if all(rows[R[t]] >> C[t] & 1 for t in range(k)): r[k] += 1
    return r

def canon(n, E):
    return min(tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in E)) for p in itertools.permutations(range(n)))

if not QUICK:
    for n in (1, 2, 3):                                    # every rook vector of every board is found
        allvec = {tuple(rooks_brute(n, rows)) for rows in itertools.product(range(1 << n), repeat=n)}
        for v in allvec: assert find_board(n, v) is not None
    print("   search finds every rook vector of every n x n board, n <= 3")

for n in range(1, 7):
    t = time.time(); vg = chrom_vectors(n); bad = []
    for vec in sorted(vg):
        target = [vec[n - k] for k in range(n + 1)]
        B = find_board(n, target)
        if B is None: bad.append(vec)
        else: assert rooks_brute(n, B) == target if n <= 5 else True
    print("n = %d: %3d distinct chromatic polynomials, %d not drop polynomials (%.1fs)" % (n, len(vg), len(bad), time.time() - t))
    assert len(vg) == [1, 2, 4, 9, 23, 73][n - 1]
    if n < 6: assert not bad
    else:
        assert len(bad) == 3
        for vec in bad:
            classes = {canon(n, E) for E in vg[vec]}
            assert len(classes) == 1
            E = sorted(classes)[0]
            print("   rook vector needed %s: unique graph up to isomorphism, %d edges: %s" %
                  (tuple(vec[n - k] for k in range(n + 1)), len(E), " ".join("%d%d" % e for e in E)))
print("PASS: #128 exactly 3 of the 73 chromatic polynomials on 6 vertices are not drop polynomials, none for n <= 5 (%.1fs)" % (time.time() - T0))
