#!/usr/bin/env python3
"""#70  Chung-Graham-Cockayne-Miller, "On the minimum dominating pair number of a class of graphs",
Caribbean J. Math. 1 (1982) 73-76.

DP(G) = max_{u != v} |N[{u,v}]|;  f(l) = min DP(G) over graphs with 2l vertices and C(l,2) edges.
  (a) the printed F (K_{2,5} + three C_5 + the C_15) has 40 edges, degrees {2,4,5}, not 55 edges / 5-regular;
      adding the 15 edges  (3+j)~(8+j), (3+j)~(13+j), (3+j)~(18+j)  (j=0..4) gives a 5-regular graph with 55 edges
      and DP = 11.
  (b) lower bound  DP(G) >= (l+1)(7l-1)/(8l)  (proof in the note); exact check of the bound's arithmetic for
      l < 400 and a brute-force check of DP >= bound on random graphs; at l = 11 the bound is 114/11 > 10, so
      f(11) = 11.
  (c) random G(2l,1/4): DP/l close to 7/8 for large l (illustration of the upper bound 7l/8 + O(sqrt(l log l))).
  (d) quartic-residue Cayley graph on F_137 plus one vertex: 2l = 138, C(69,2) edges, DP/l < .954.
Usage:  python3 70-dominating-pair.py [--quick]
"""
import sys, time, random, itertools
from fractions import Fraction

QUICK = '--quick' in sys.argv
T0 = time.time()


def dp(n, edges):
    nb = [1 << v for v in range(n)]
    for a, b in edges:
        nb[a] |= 1 << b
        nb[b] |= 1 << a
    return max(bin(nb[u] | nb[v]).count('1') for u in range(n) for v in range(u + 1, n))


def printed_F():
    A2 = [3, 4, 5, 6, 7]
    E = [(a, b) for a in (1, 2) for b in A2]                                   # (i) K_{2,5}
    for i in (1, 2, 3):                                                        # (ii) C_5 on A_{i+2}
        blk = [3 + 5 * i + k for k in range(5)]
        E += [(blk[k], blk[(k + 1) % 5]) for k in range(5)]
    c15 = [8, 20, 17, 19, 11, 13, 10, 22, 9, 16, 18, 15, 12, 14, 21]            # (iii)
    E += [(c15[k], c15[(k + 1) % 15]) for k in range(15)]
    return [(a - 1, b - 1) for a, b in E]                                      # vertices 0..21


def lower_bound(l):
    return Fraction((l + 1) * (7 * l - 1), 8 * l)


def lower_bound_direct(n, e):
    """min over integer D >= ceil((2e/n)+1) of max(D, D + (2e+n-D^2)/n)  -- the bound before simplification"""
    best = None
    Dmin = -(-(2 * e + n) // n)
    for D in range(Dmin, n + 1):
        v = max(Fraction(D), D + Fraction(2 * e + n - D * D, n)) if 2 * e + n >= D * D else Fraction(D)
        best = v if best is None or v < best else best
    return best


def random_graph(n, p, rng):
    return [(a, b) for a in range(n) for b in range(a + 1, n) if rng.random() < p]


def main():
    E = printed_F()
    deg = [0] * 22
    for a, b in E:
        deg[a] += 1
        deg[b] += 1
    assert len(E) == 40 and sorted(set(deg)) == [2, 4, 5]
    print('   printed F: %d edges, degrees %s (paper: 55 edges, 5-regular)' % (len(E), sorted(set(deg))))
    extra = [(3 + j - 1, 8 + j - 1) for j in range(5)] + [(3 + j - 1, 13 + j - 1) for j in range(5)] + \
            [(3 + j - 1, 18 + j - 1) for j in range(5)]
    F = E + extra
    deg = [0] * 22
    for a, b in F:
        deg[a] += 1
        deg[b] += 1
    assert len(set(map(frozenset, F))) == 55 and set(deg) == {5} and dp(22, F) == 11
    print('   F + {(3+j)(8+j),(3+j)(13+j),(3+j)(18+j)}: 55 edges, 5-regular, DP = 11')
    for l in range(2, 400):
        lb = lower_bound(l)
        assert lower_bound_direct(2 * l, l * (l - 1) // 2) >= lb
    assert lower_bound(11) == Fraction(114, 11) and lower_bound(11) > 10
    print('   lower bound DP >= (l+1)(7l-1)/(8l) checked against the unsimplified bound for l < 400;'
          ' l = 11: 114/11 = 10.36 -> f(11) = 11')
    rng = random.Random(1)
    for trial in range(200 if QUICK else 2000):
        n = rng.randrange(4, 15)
        e = rng.randrange(0, n * (n - 1) // 2 + 1)
        G = rng.sample(list(itertools.combinations(range(n), 2)), e)
        assert dp(n, G) >= lower_bound_direct(n, e)
    print('   brute force: DP(G) >= the bound for random graphs with n <= 14 (all edge counts)')
    for l in ((200, 800) if QUICK else (200, 800, 1500)):
        G = random_graph(2 * l, 0.25, rng)
        print('   G(2l,1/4), l=%d: %d edges (C(l,2)=%d), DP/l = %.3f' % (l, len(G), l * (l - 1) // 2, dp(2 * l, G) / l))
    q, l = 137, 69
    Q4 = {pow(x, 4, q) for x in range(1, q)}
    assert len(Q4) == (q - 1) // 4 and (q - 1) in Q4                       # -1 is a quartic residue
    G = [(a, b) for a in range(q) for b in range(a + 1, q) if (b - a) % q in Q4]
    need = l * (l - 1) // 2 - len(G)
    G += [(x, q) for x in range(need)]                                     # extra vertex joined to 0..need-1
    d = dp(q + 1, G)
    assert len(G) == l * (l - 1) // 2 and d / l < 0.954
    print('   quartic-residue Cayley graph on F_137 + one vertex: 2l = 138, %d edges, DP = %d = %.3f l' % (len(G), d, d / l))
    print('PASS  #70: printed F lacks 15 edges; f(11) = 11; f(l) >= (l+1)(7l-1)/(8l)  (%.1fs)' % (time.time() - T0))


if __name__ == '__main__':
    main()
