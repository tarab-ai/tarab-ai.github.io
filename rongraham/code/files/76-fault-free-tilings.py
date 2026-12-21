#!/usr/bin/env python3
"""#76 -- domino tilings of a p x q rectangle in which every fault line is broken by at least k dominoes
(Graham, "Fault-free tilings of rectangles", The Mathematical Gardner, 1981, p.126: "What if we require
each fault-line to be broken by at least 2 tiles?  At least n?").

Fault lines: the q-1 interior vertical and p-1 interior horizontal grid lines.  Each domino breaks exactly
one line.  Checks:
  1. parity rule: a line at distance t across a side of length d is broken = d t (mod 2) times
     (all tilings of five small rectangles);
  2. the counting condition (sum over lines of the least admissible number of breaks <= pq/2) equals
     the closed forms (p-4)(q-4) >= 8, (p-5)(q-4) >= 12 (k = 2) and (p-8)(q-8) >= 48, (p-7)(q-8) >= 40 (k = 3);
  3. transfer-matrix DP: reproduces Graham's k = 1 theorem (p <= 8, q <= 10 [p <= 6 with --quick]) and,
     for k = 2, existence <=> counting condition for p <= 9 [p <= 7 with --quick];
  4. minimal rectangles: k = 2: 6x8, 7x10, 9x8, 11x6; k = 3: nine (listed);
  5. stretch lemma: a line broken c times, k <= c <= p-k, can be widened by two columns, keeping every
     line broken >= k times; such a line exists whenever the counting condition holds (k = 2, 3, sides < 80);
  6. k = 2 base tilings (found by the DP) and the k = 3 tilings of 9x28, 10x27 (= 27x10), 10x32
     (embedded below, L/R = left/right half of a horizontal domino, U/D = top/bottom half of a vertical one)
     verified cell by cell and stretched in both directions;
  7. (added 2026-12-21) a depth-first search (dfs_tiling) tiles all nine minimal k = 3 rectangles in under a
     second, so for k = 3 the counting condition is also sufficient; each tiling is verified cell by cell and
     stretched in both directions, and the stretch inequality is checked for all sides (proof in the note).
     --search re-finds the first three k = 3 tilings with the DP (about 1-4 min).
"""
import sys, itertools, time
QUICK = "--quick" in sys.argv
T0 = time.time()

def all_tilings(p, q):
    g = [[None] * q for _ in range(p)]; out = []
    def rec(i, did):
        while i < p * q and g[i // q][i % q] is not None: i += 1
        if i == p * q: out.append([row[:] for row in g]); return
        r, c = divmod(i, q)
        if c + 1 < q and g[r][c + 1] is None:
            g[r][c] = g[r][c + 1] = did; rec(i + 1, did + 1); g[r][c] = g[r][c + 1] = None
        if r + 1 < p:
            g[r][c] = g[r + 1][c] = did; rec(i + 1, did + 1); g[r][c] = g[r + 1][c] = None
    rec(0, 0); return out

def breaks(g):
    p, q = len(g), len(g[0])
    v = [sum(g[r][c] == g[r][c + 1] for r in range(p)) for c in range(q - 1)]
    h = [sum(g[r][c] == g[r + 1][c] for c in range(q)) for r in range(p - 1)]
    return v, h

def valid_tiling(g):
    p, q = len(g), len(g[0]); cells = {}
    for r in range(p):
        for c in range(q): cells.setdefault(g[r][c], []).append((r, c))
    return all(len(cl) == 2 and abs(cl[0][0] - cl[1][0]) + abs(cl[0][1] - cl[1][1]) == 1 for cl in cells.values())

def decode(rows):
    p, q = len(rows), len(rows[0]); g = [[None] * q for _ in range(p)]; did = 0
    for r in range(p):
        for c in range(q):
            ch = rows[r][c]
            if ch == "L": assert rows[r][c + 1] == "R"; g[r][c] = g[r][c + 1] = did; did += 1
            elif ch == "U": assert rows[r + 1][c] == "D"; g[r][c] = g[r + 1][c] = did; did += 1
    assert all(x is not None for row in g for x in row)
    return g

def count_ok(p, q, k):
    """necessary: sum over lines of the least c >= k with c = (line length)(distance) mod 2 is <= pq/2"""
    if p * q % 2: return False
    need = sum(k + ((k - p * t) % 2) for t in range(1, q)) + sum(k + ((k - q * t) % 2) for t in range(1, p))
    return need <= p * q // 2 and k <= min(p, q)

def closed_form(p, q, k):
    if p * q % 2: return False
    if p % 2 == 0 and q % 2 == 0: return (p - 4) * (q - 4) >= 8 if k == 2 else (p - 8) * (q - 8) >= 48
    if p % 2 == 0: p, q = q, p
    return (p - 5) * (q - 4) >= 12 if k == 2 else (p - 7) * (q - 8) >= 40

def col_fills(rows, inmask):
    res = []
    def rec(r, out, vl):
        if r == rows: res.append((out, tuple(vl))); return
        if inmask >> r & 1: rec(r + 1, out, vl); return
        rec(r + 1, out | (1 << r), vl)
        if r + 1 < rows and not (inmask >> (r + 1) & 1): rec(r + 2, out, vl + [r])
    rec(0, 0, []); return res

def tiling(rows, cols, k, want=False):
    """column-by-column DP; state = (cells protruding into the next column, breaks of each horizontal line
    so far capped at k); a vertical line is broken by the horizontal dominoes protruding across it"""
    cache = {}; layer = {(0, (0,) * (rows - 1)): None}; hist = [layer]
    for c in range(cols):
        new = {}
        for (m, cnt) in layer:
            if m not in cache: cache[m] = col_fills(rows, m)
            for out, vl in cache[m]:
                if c == cols - 1:
                    if out: continue
                elif bin(out).count("1") < k: continue
                nc = list(cnt)
                for i in vl: nc[i] = min(k, nc[i] + 1)
                st = (out, tuple(nc))
                if st not in new: new[st] = ((m, cnt), vl, out)
        layer = new; hist.append(layer)
    fin = [st for st in layer if all(x >= k for x in st[1])]
    if not fin: return None
    if not want: return True
    st = fin[0]; info = []
    for c in range(cols, 0, -1):
        prev, vl, out = hist[c][st]; info.append((vl, out)); st = prev
    info.reverse(); g = [[None] * cols for _ in range(rows)]; did = 0
    for c, (vl, out) in enumerate(info):
        for i in vl: g[i][c] = g[i + 1][c] = did; did += 1
        for r in range(rows):
            if out >> r & 1: g[r][c] = g[r][c + 1] = did; did += 1
    return g

def stretch(g, k):
    """insert two columns at a vertical line broken c times, k <= c <= p-k: rows where a domino crosses get
    that domino plus a new horizontal domino, other rows one new horizontal domino across the middle.
    New lines are broken c, p-c, c times; all other lines are unchanged."""
    p, q = len(g), len(g[0])
    for c in range(q - 1):
        cut = [r for r in range(p) if g[r][c] == g[r][c + 1]]
        if k <= len(cut) <= p - k: break
    else: return None
    nid = max(max(r) for r in g) + 1; h = []
    for r in range(p):
        row = list(g[r][:c + 1]) + [None, None] + list(g[r][c + 1:])
        if r in cut: row[c + 1] = row[c]; row[c + 2] = row[c + 3] = nid
        else: row[c + 1] = row[c + 2] = nid
        nid += 1; h.append(row)
    return h

def dfs_tiling(rows, cols, k, limit=10**6):
    """column-by-column depth-first search for a tiling with every line broken >= k times (added 2026-12-21).
    Each line needs its least admissible count (>= k, right parity); the excess over all lines ("slack") is
    pq/2 minus the sum of these minima, and a branch is cut when its excess exceeds the slack or a horizontal
    line can no longer reach its minimum.  Fills that break the most-needed horizontal lines are tried first;
    dead states are memoised.  Returns (tiling, nodes) or None; the tiling is then verified cell by cell."""
    tv = [None] + [k + ((k - rows * t) % 2) for t in range(1, cols)]
    th = [k + ((k - cols * i) % 2) for i in range(1, rows)]
    slack = rows * cols // 2 - sum(tv[1:]) - sum(th)
    if slack < 0 or rows * cols % 2: return None
    cache, dead, cnt, sol = {}, set(), [0] * (rows - 1), []
    nodes = [0]
    def rec(c, m, used):
        nodes[0] += 1
        if nodes[0] > limit: raise RuntimeError("node limit")
        key = (c, m, used, tuple(cnt))
        if key in dead: return False
        if m not in cache: cache[m] = col_fills(rows, m)
        cands = []
        for out, vl in cache[m]:
            pc = bin(out).count("1")
            if c == cols - 1:
                if out: continue
                u2 = used
            else:
                if pc < tv[c + 1]: continue
                u2 = used + pc - tv[c + 1]
            s = 0
            for i in vl:
                if cnt[i] + 1 > th[i]: u2 += 1
                s += 8 * (th[i] - cnt[i]) if th[i] > cnt[i] else -3
            if u2 > slack: continue
            if any(th[i] - cnt[i] - (i in vl) > cols - 1 - c for i in range(rows - 1)): continue
            cands.append((-s, out, vl, u2))
        cands.sort()
        for _, out, vl, u2 in cands:
            for i in vl: cnt[i] += 1
            sol.append((vl, out))
            r = all(x >= k for x in cnt) if c == cols - 1 else rec(c + 1, out, u2)
            for i in vl: cnt[i] -= 1
            if r: return True
            sol.pop()
        dead.add(key); return False
    if not rec(0, 0, 0): return None
    g = [[None] * cols for _ in range(rows)]; did = 0
    for c, (vl, out) in enumerate(sol):
        for i in vl: g[i][c] = g[i + 1][c] = did; did += 1
        for r in range(rows):
            if out >> r & 1: g[r][c] = g[r][c + 1] = did; did += 1
    return g, nodes[0]

def transpose(g): return [list(x) for x in zip(*g)]
def ok(g, k):
    v, h = breaks(g); return valid_tiling(g) and min(v + h) >= k

print("== 1. parity rule")
n = 0
for p, q in [(3, 4), (4, 4), (4, 5), (5, 6), (3, 8)]:
    for g in all_tilings(p, q):
        v, h = breaks(g)
        assert all(v[c] % 2 == p * (c + 1) % 2 for c in range(q - 1)) and all(h[r] % 2 == q * (r + 1) % 2 for r in range(p - 1))
        n += 1
print("   holds on all %d tilings of 3x4, 4x4, 4x5, 5x6, 3x8" % n)

print("== 2. counting condition")
for k in (2, 3):
    for p in range(2, 80):
        for q in range(2, 80): assert count_ok(p, q, k) == closed_form(p, q, k), (k, p, q)
print("   equals the closed forms for k = 2, 3 and all sides < 80")

print("== 3. DP existence")
t = time.time(); P1 = 6 if QUICK else 8
for p in range(2, P1 + 1):
    for q in range(p, 11):
        assert (tiling(p, q, 1) is not None) == (p * q % 2 == 0 and p >= 5 and q >= 5 and (p, q) != (6, 6))
P2 = 7 if QUICK else 9
for p in range(2, P2 + 1):
    for q in range(p, 15 if p < 9 else 12):
        assert (tiling(p, q, 2) is not None) == closed_form(p, q, 2), (p, q)
print("   k = 1: Graham's theorem for p <= %d, q <= 10;  k = 2: existence <=> count for p <= %d (%.0fs)" % (P1, P2, time.time() - t))

print("== 4. minimal rectangles")
def minimal(k, P=80):
    S = {(p, q) for p in range(2, P) for q in range(2, P) if count_ok(p, q, k)}
    return sorted((p, q) for (p, q) in S if (p - 2, q) not in S and (p, q - 2) not in S
                  and (p % 2 == 1 or (q % 2 == 0 and p <= q)))
assert minimal(2) == [(6, 8), (7, 10), (9, 8), (11, 6)]
assert minimal(3) == [(9, 28), (10, 32), (11, 18), (12, 20), (13, 16), (14, 16), (15, 14), (17, 12), (27, 10)]
print("   k = 2:", minimal(2), "\n   k = 3:", minimal(3))

print("== 5. stretch lemma")
for k in (2, 3):
    for p in range(2, 80):
        for q in range(2, 80):
            if count_ok(p, q, k):
                # if every vertical line had > p-k breaks, total breaks >= (q-1)(p-k+1) + k(p-1) > pq/2
                assert (q - 1) * (p - k + 1) + k * (p - 1) > p * q / 2
                assert (p - 1) * (q - k + 1) + k * (q - 1) > p * q / 2
print("   a stretchable line exists in both directions whenever the count holds (k = 2, 3, sides < 80)")

print("== 6. base tilings")
for (p, q) in [(6, 8), (7, 10), (9, 8), (11, 6)]:
    g = tiling(min(p, q), max(p, q), 2, True) if min(p, q) <= 9 else None
    if p > q: g = transpose(g)
    assert ok(g, 2)
    for h in (stretch(g, 2), transpose(stretch(transpose(g), 2))): assert h and ok(h, 2)
    print("   k = 2: %dx%d tiling found, every line broken >= 2 times; both stretches keep this" % (p, q))
K3_TILINGS = {
    "9x28": [
        "LRLRLRLRLRLRLRLRLRLRLRLRUUUU",
        "LRLRULRLRLRLRLRLRLRLRUUUDDDD",
        "LRLRDLRLRLRLRLRLRUUUUDDDLRLR",
        "ULRLRLRLRLRLRLRUUDDDDLRLRLRU",
        "DLRLRLRLRLRUUUUDDLRLRLRLRLRD",
        "ULRLRULRLRUDDDDLRLRLRLRLRLRU",
        "DLRLRDUUUUDLRLRLRLRLRLRLRLRD",
        "UUUULRDDDDLRLRLRLRLRLRLRLRLR",
        "DDDDLRLRLRLRLRLRLRLRLRLRLRLR",
],
    "10x27": [
        "LRLRLRLRLRLRLRLRLRLRLRLRUUU",
        "LRLRLRLRLRLRLRLRLRLRUUUUDDD",
        "LRLRLRLRLRLRLRLRLRUUDDDDLRU",
        "LRLRLRLRLRLRLRUUUUDDLRLRLRD",
        "ULRLRLRLRLRLRUDDDDLRLRLRLRU",
        "DLRLRLRLRUUUUDLRLRLRLRLRLRD",
        "ULRLRLRUUDDDDLRLRLRLRLRLRLR",
        "DLRUUUUDDLRLRLRLRLRLRLRLRLR",
        "UUUDDDDLRLRLRLRLRLRLRLRLRLR",
        "DDDLRLRLRLRLRLRLRLRLRLRLRLR",
],
    "10x32": [
        "LRLRLRLRLRLRULRLRLRLRLRLRLRLRUUU",
        "LRLRLRLRLRLRDLRLRLRLRLRLRUUUUDDD",
        "LRLRULRLRLRLRLRLRLRLRLRUUDDDDLRU",
        "LRLRDLRLRLRLRLRLRLRUUUUDDLRLRLRD",
        "ULRLRLRLRLRLRULRLRUDDDDLRLRLRLRU",
        "DLRLRLRLRLRLRDUUUUDLRLRLRLRLRLRD",
        "ULRLRULRLRUULRDDDDLRLRLRLRLRLRLR",
        "DLRLRDUUUUDDLRLRLRLRLRLRLRLRLRLR",
        "UUUULRDDDDLRLRLRLRLRLRLRLRLRLRLR",
        "DDDDLRLRLRLRLRLRLRLRLRLRLRLRLRLR",
],
}
for name, rows in K3_TILINGS.items():
    g = decode(rows); assert ok(g, 3)
    v, h = breaks(g)
    for hh in (stretch(g, 3), transpose(stretch(transpose(g), 3))): assert hh and ok(hh, 3)
    print("   k = 3: %s verified (breaks: vertical %s, horizontal %s); both stretches keep >= 3" % (name, min(v), min(h)))
print("== 7. all nine minimal k = 3 rectangles")
t = time.time()
for (r, c) in [(9, 28), (10, 27), (10, 32), (11, 18), (13, 16), (14, 15), (12, 17), (12, 20), (14, 16)]:
    res = dfs_tiling(r, c, 3); assert res, (r, c)
    g, nodes = res; assert ok(g, 3) and len(g) == r and len(g[0]) == c
    for hh in (stretch(g, 3), transpose(stretch(transpose(g), 3))): assert hh and ok(hh, 3)
    v, h = breaks(g)
    print("   k = 3: %dx%d tiled (%d search nodes; least breaks: vertical %d, horizontal %d); both stretches keep >= 3"
          % (r, c, nodes, min(v), min(h)))
assert dfs_tiling(9, 26, 3) is None          # fails the count, as it must
for p in range(4, 200):                      # stretch inequality, k = 3, beyond the sides < 80 of section 5
    for q in range(4, 200):
        assert (q - 1) * (p - 2) + 3 * (p - 1) > p * q / 2
print("   k = 3: existence <=> counting condition ((p-8)(q-8) >= 48, resp. (p-7)(q-8) >= 40) (%.1fs)" % (time.time() - t))
if "--search" in sys.argv:
    for (r, c) in [(9, 28), (10, 27), (10, 32)]:
        t = time.time(); g = tiling(r, c, 3, True); assert g and ok(g, 3)
        print("   DP re-found a k = 3 tiling of %dx%d (%.0fs)" % (r, c, time.time() - t))
    assert tiling(9, 26, 3) is None
print("PASS: #76 k = 2 and k = 3 settled (count <=> existence); all nine minimal k = 3 rectangles tiled (%.1fs)" % (time.time() - T0))
