#!/usr/bin/env python3
"""#124  Chung-Graham-Taylor, "Graceful configurations in the plane", Math. Mag. 66 (1993) 96-104.

C_n (n = 2r+1) = the n lines extending the edges of a regular n-gon.  Claims:
  (a) the regions of C_n correspond to the empty set (centre) and the n(r+1) cyclic intervals of lengths 1..r+1
      of the lines (checked geometrically for r <= 6); C_n is in general position.
  (b) C_7 and C_9 are not graceful (exhaustive search over strict labellings; twisted ones are impossible by the
      paper's Theorem 1, since no point lies on 4 lines).  Controls: C_3 graceful, C_5 not (as in the paper).
  (c) the sum identity (3)=(4) of the paper has an integer solution x in the admissible range unless
      r = 6 (mod 8), i.e. it excludes exactly n = 13 (mod 16)  (proved in the note; checked here for r <= 10^5).
Search: fix the window minimum x (forced by (3)=(4) to give an integer total T = sum a_i), use the negation symmetry
(x >= -(R-1)/2) and rotation (a_0 = max a_i); assign a_0, a_1, ... and keep a bitmask of used values; every interval
sum ending at the newest position must be new and inside [x, x+R-1]; a_{n-1} = T - (a_0+...+a_{n-2}).
Usage:  python3 124-graceful-configurations.py [--quick]     (--quick skips C_9)
"""
import sys, time, math, itertools
from math import gcd

QUICK = '--quick' in sys.argv
T0 = time.time()


# ---------------------------------------------------------------- (a) geometry of the arrangement
def separating_sets(n):
    pts = [(math.cos(2 * math.pi * i / n), math.sin(2 * math.pi * i / n)) for i in range(n)]
    lines = []
    for i in range(n):                         # line i through vertices i, i+1:  a x + b y = c, centre has a*0+b*0 < c
        (x1, y1), (x2, y2) = pts[i], pts[(i + 1) % n]
        a, b = y2 - y1, x1 - x2
        c = a * x1 + b * y1
        if c < 0:
            a, b, c = -a, -b, -c
        lines.append((a, b, c))

    def sep(x, y):
        return frozenset(i for i, (a, b, c) in enumerate(lines) if a * x + b * y > c)
    S, verts = set(), []
    for i, j in itertools.combinations(range(n), 2):
        a1, b1, c1 = lines[i]
        a2, b2, c2 = lines[j]
        det = a1 * b2 - a2 * b1
        assert abs(det) > 1e-9                  # no two lines parallel
        x, y = (c1 * b2 - c2 * b1) / det, (a1 * c2 - a2 * c1) / det
        verts.append((x, y))
        u1 = (-b1 / math.hypot(a1, b1), a1 / math.hypot(a1, b1))
        u2 = (-b2 / math.hypot(a2, b2), a2 / math.hypot(a2, b2))
        for s1 in (-1, 1):                     # the four regions at each vertex (every region has a vertex)
            for s2 in (-1, 1):
                S.add(sep(x + 1e-6 * (s1 * u1[0] + s2 * u2[0]), y + 1e-6 * (s1 * u1[1] + s2 * u2[1])))
    # no three lines concurrent: all C(n,2) vertices distinct
    for (p, q) in itertools.combinations(verts, 2):
        assert math.hypot(p[0] - q[0], p[1] - q[1]) > 1e-6
    S.add(sep(0.0, 0.0))
    return S


def check_structure(r):
    n = 2 * r + 1
    S = separating_sets(n)
    intervals = {frozenset((i + t) % n for t in range(k)) for i in range(n) for k in range(1, r + 2)} | {frozenset()}
    R = 1 + (r + 1) * (2 * r + 1)
    return S == intervals and len(S) == R == 1 + n + n * (n - 1) // 2


# ---------------------------------------------------------------- (b) exhaustive search
def graceful(r):
    """all strict graceful labellings (up to rotation and negation), normalised with centre 0."""
    n = 2 * r + 1
    R = 1 + (r + 1) * (2 * r + 1)
    N = (r + 1) * (r + 2) // 2                 # each a_i lies in N of the interval sums
    sols, nodes = [], 0
    a = [0] * n
    for x in range(-(R - 1), 1):
        if 2 * x < -(R - 1):                    # negation symmetry
            continue
        num = R * x + R * (R - 1) // 2          # sum of the region values
        if num % N:
            continue
        T = num // N

        def close(used):
            # intervals not yet checked: those ending at position n-1 or wrapping around (st + k - 1 >= n - 1)
            for st in range(n):
                for k in range(1, r + 2):
                    if st + k - 1 >= n - 1:
                        o = sum(a[(st + t) % n] for t in range(k)) - x
                        if o < 0 or o >= R or (used >> o) & 1:
                            return False
                        used |= 1 << o
            return True

        def dfs(j, used, s):
            nonlocal nodes
            nodes += 1
            if j == n - 1:
                v = T - s
                if v == 0 or v >= a[0]:
                    return
                a[j] = v
                if close(used):
                    sols.append((x, tuple(a)))
                return
            for v in range(x, x + R):
                if v == 0:
                    continue
                if j > 0 and v >= a[0]:
                    break
                a[j] = v
                u, tot, ok = used, 0, True
                for st in range(j, max(-1, j - r - 1), -1):       # intervals a[st..j], length <= r+1
                    tot += a[st]
                    o = tot - x
                    if o < 0 or o >= R or (u >> o) & 1:
                        ok = False
                        break
                    u |= 1 << o
                if ok:
                    dfs(j + 1, u, s + v)
        dfs(0, 1 << (0 - x), 0)
    return sols, nodes


def verify_labelling(r, x, a):
    n = 2 * r + 1
    R = 1 + (r + 1) * (2 * r + 1)
    vals = [0] + [sum(a[(i + t) % n] for t in range(k)) for i in range(n) for k in range(1, r + 2)]
    return sorted(vals) == list(range(x, x + R))


# ---------------------------------------------------------------- (c) the sum identity
def sum_obstruction(r, brute=False):
    """True iff no x in [-(R-1), 0] makes (R x + C(R,2)) / C(r+2,2) an integer.
    x ranges over R >= N consecutive integers, so this is solvability of R x = -C(R,2) (mod N)."""
    R = 1 + (r + 1) * (2 * r + 1)
    N = (r + 1) * (r + 2) // 2
    if brute:
        return all((R * x + R * (R - 1) // 2) % N for x in range(-(R - 1), 1))
    return (R * (R - 1) // 2) % gcd(R, N) != 0


def main():
    for r in range(1, 7):
        assert check_structure(r)
    print('   regions of C_{2r+1} <-> {centre} + cyclic intervals of length 1..r+1, general position (r = 1..6)')
    s1, _ = graceful(1)
    assert s1 and all(verify_labelling(1, x, a) for x, a in s1)
    print('   C_3: graceful, e.g. x=%d, (a_0,a_1,a_2)=%s' % s1[0])
    s2, n2 = graceful(2)
    assert s2 == []
    print('   C_5: no labelling (%d search nodes) -- agrees with the paper' % n2)
    s3, n3 = graceful(3)
    assert s3 == []
    print('   C_7: no labelling (%d search nodes)' % n3)
    if not QUICK:
        s4, n4 = graceful(4)
        assert s4 == []
        print('   C_9: no labelling (%d search nodes)' % n4)
    assert all(sum_obstruction(r, True) == sum_obstruction(r) for r in range(1, 201))
    top = 10**5
    bad = [r for r in range(1, top + 1) if sum_obstruction(r)]
    assert bad == [r for r in range(1, top + 1) if r % 8 == 6]
    print('   sum identity is unsolvable exactly for r = 6 mod 8 (n = 13 mod 16), r <= %d' % top)
    print('PASS  #124: C_7%s not graceful; sum argument excludes exactly n = 13 mod 16  (%.1fs)'
          % ('' if QUICK else ', C_9', time.time() - T0))


if __name__ == '__main__':
    main()
