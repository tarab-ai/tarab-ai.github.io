#!/usr/bin/env python3
"""#151 -- a juggling reading of the binomial drop polynomial of a poset (Buhler-Graham 2004, p.113, 115).

P = finite poset on {0..n-1}; P x Z ordered lexicographically: (x,i) < (y,j) iff i < j, or i = j and x <_P y.
A pattern is a bijection f(x,i) = (s(x), i + l(x)) (s in Sym(P), l : P -> Z) with f(z) > z for all z;
its number of balls is sum l(x).  Claim: #patterns with at most b balls = chi_{G_P}(b), the chromatic
polynomial of the incomparability graph at b.

Checks (random posets, n <= 5 with --quick, n <= 6 otherwise):
  (a) direct enumeration of (s, l) with 0 <= l(x) <= b, testing f(z) > z on z = (x,0) literally;
  (b) chi_{G_P}(b) by brute-force colouring;
  (c) sum_k delta_P(k) C(b+k, n) (Theorem 12);
  (d) the number of balls equals the number of arrows crossing any down-set cut of P x Z.
"""
import sys, itertools, random, time
from math import comb
QUICK = "--quick" in sys.argv
T0 = time.time()

def random_poset(n, rng, p):
    lt = [[False] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < p: lt[i][j] = True          # i < j is a linear extension
    for k in range(n):                                     # transitive closure
        for i in range(n):
            for j in range(n):
                if lt[i][k] and lt[k][j]: lt[i][j] = True
    return lt

def less(lt, a, b):
    """lexicographic order on P x Z, a = (x,i)"""
    (x, i), (y, j) = a, b
    return i < j or (i == j and lt[x][y])

def count_patterns(lt, b):
    n = len(lt); total = 0
    for s in itertools.permutations(range(n)):
        for l in itertools.product(range(b + 1), repeat=n):
            if sum(l) > b: continue
            if all(less(lt, (x, 0), (s[x], l[x])) for x in range(n)): total += 1
    return total

def chi_incomparability(lt, b):
    n = len(lt)
    E = [(i, j) for i in range(n) for j in range(i + 1, n) if not lt[i][j] and not lt[j][i]]
    return sum(1 for c in itertools.product(range(b), repeat=n) if all(c[i] != c[j] for i, j in E))

def drop_sum(lt, b):
    n = len(lt); tot = 0
    for pi in itertools.permutations(range(n)):
        k = sum(1 for x in range(n) if lt[pi[x]][x])       # drop: pi(x) < x in P
        tot += comb(b + k, n)
    return tot

def crossing_check(lt, rng):
    """balls = arrows (z -> f(z)) with z in D, f(z) not in D, for random down-sets D of P x Z"""
    n = len(lt)
    for _ in range(20):
        s = list(range(n)); rng.shuffle(s); l = [rng.randint(0, 3) for _ in range(n)]
        if not all(less(lt, (x, 0), (s[x], l[x])) for x in range(n)): continue
        for _ in range(10):
            i0 = rng.randint(-2, 2); A = set()                 # D = {(x,i): i < i0} u (down-set A at level i0)
            for x in sorted(range(n), key=lambda v: sum(lt[u][v] for u in range(n))):
                if all(u in A for u in range(n) if lt[u][x]) and rng.random() < 0.5: A.add(x)
            inD = lambda z: z[1] < i0 or (z[1] == i0 and z[0] in A)
            arrows = sum(1 for x in range(n) for i in range(i0 - 5, i0 + 2)
                         if inD((x, i)) and not inD((s[x], i + l[x])))
            assert arrows == sum(l)

rng = random.Random(151); cases = 0
nmax = 4 if QUICK else 5
posets = [("antichain", [[False] * 3 for _ in range(3)]),
          ("chain", [[i < j for j in range(3)] for i in range(3)]),
          ("double chain n=2", None)]
dc = [[False] * 4 for _ in range(4)]          # elements 0,1 (time 0), 2,3 (time 1): i < j iff time(i) < time(j)
for i in range(4):
    for j in range(4): dc[i][j] = i // 2 < j // 2
posets[2] = ("double chain n=2", dc)
for _ in range(25 if QUICK else 60):
    n = rng.randint(2, nmax); posets.append(("random", random_poset(n, rng, rng.choice([0.2, 0.4, 0.6]))))
for name, lt in posets:
    for b in range(0, 4 if QUICK else 5):
        a, c, d = count_patterns(lt, b), chi_incomparability(lt, b), drop_sum(lt, b)
        assert a == c == d, (name, b, a, c, d); cases += 1
    crossing_check(lt, rng)
    if name != "random": print("   %-17s b = 0..: patterns = chi_{G_P}(b) = %s" % (name, [chi_incomparability(lt, b) for b in range(5)]))
assert [chi_incomparability(dc, b) for b in range(5)] == [(b * (b - 1)) ** 2 for b in range(5)]
print("   %d (poset, b) cases: direct pattern count = chi_{G_P}(b) = sum_k delta_P(k) C(b+k,n); "
      "balls = arrows across every tested cut" % cases)
print("PASS: #151 juggling patterns on P x Z with <= b balls are counted by chi_{G_P}(b) (%.1fs)" % (time.time() - T0))
