#!/usr/bin/env python3
"""#133  Burr-Erdos-Graham-Li, "Complete sequences of sets of integer powers", Acta Arith. 77 (1996) 133-138, p.137.

Pow(A;1) = all powers a^k (a in A, k >= 1); Sigma = finite sums of distinct terms.  The paper prints the largest
integers not in Sigma(Pow(A;1)) as 581 ({3,4,7}), 111 ({3,5,7,13}), 16 ({3,6,7,13,21}), 78 ({3,4,5}).
  (a) 111 = 81+27+3, 16 = 13+3, 78 = 64+9+5 are representable, so they cannot be the largest missing integer.
  (b) 112, 17, 79 (and 581) are not representable.
  (c) Sweep lemma: if the subset sums of the terms p_1 < ... < p_j contain [L, S_j - L] (S_j = p_1+...+p_j) and
      p_{j+1} <= S_j - 2L + 1, the same holds for j+1.  Started from an exact bitset computation and run with exact
      integers through all terms up to 10^E, it shows that every integer in [L, 10^E] is representable.
  (d) For {3,4,5}, sum 1/(a-1) = 13/12 = 1 + delta: S_j >= (1+delta) p_{j+1} - C with C = sum a/(a-1), so the sweep
      condition holds automatically once p_{j+1} >= (C + 2L - 1)/delta.  Hence 79 is the largest missing integer.
      For the three sets with sum 1/(a-1) = 1 the sweep gives only a finite range (the tail needs lower bounds for
      |a^x - b^y|, as in the paper's appeal to Mignotte-Waldschmidt).
Usage:  python3 133-sums-of-distinct-powers.py [--quick]
"""
import sys, time
from fractions import Fraction

QUICK = '--quick' in sys.argv
T0 = time.time()

SETS = {(3, 4, 7): 581, (3, 5, 7, 13): 111, (3, 6, 7, 13, 21): 16, (3, 4, 5): 78}
CORRECT = {(3, 4, 7): 581, (3, 5, 7, 13): 112, (3, 6, 7, 13, 21): 17, (3, 4, 5): 79}


def terms(A, upto):
    out = []
    for a in A:
        x = a
        while x <= upto:
            out.append(x)
            x *= a
    out.sort()
    assert len(out) == len(set(out))          # no coincident powers in these sets
    return out


def subset_sums_bits(ts):
    b = 1
    for t in ts:
        b |= b << t
    return b


def representable(A, m):
    return (subset_sums_bits(terms(A, m)) >> m) & 1 == 1


def sweep(A, L, B, E):
    """bitset for terms <= B, then the sweep with exact integers through all terms <= 10^E.
    Returns the largest certified integer S - L (or None if the condition fails)."""
    ts = terms(A, B)
    bits = subset_sums_bits(ts)
    S = sum(ts)
    assert all((bits >> m) & 1 for m in range(L, S - L + 1))       # the invariant at the start
    nxt = []
    for a in A:
        x = a
        while x <= B:
            x *= a
        nxt.append([x, a])
    top = 10 ** E
    while True:
        nxt.sort()
        p, a = nxt[0]
        if p > top:
            return S - L
        if p > S - 2 * L + 1:
            return None
        S += p
        nxt[0][0] = p * a


def main():
    reps = {111: (81, 27, 3), 16: (13, 3), 78: (64, 9, 5)}
    owners = {111: (3, 5, 7, 13), 16: (3, 6, 7, 13, 21), 78: (3, 4, 5)}
    for m, r in reps.items():
        A = owners[m]
        assert sum(r) == m and len(set(r)) == len(r) and all(x in terms(A, m) for x in r)
    print('   printed values are representable: 111 = 81+27+3, 16 = 13+3, 78 = 64+9+5')
    B = 5000
    for A, val in CORRECT.items():
        bits = subset_sums_bits(terms(A, B))
        miss = [m for m in range(1, B + 1) if not (bits >> m) & 1]
        assert miss[-1] == val and not representable(A, val)
        print('   %-18s sum 1/(a-1) = %-5s printed %3d, largest missing <= %d: %d (%d missing integers in all)'
              % (A, Fraction(sum(Fraction(1, a - 1) for a in A)), SETS[A], B, val, len(miss)))
    E = 60 if QUICK else 10000
    for A, val in CORRECT.items():
        top = sweep(A, val + 1, B, E)
        assert top is not None and top >= 10 ** E
        print('   %-18s sweep certifies every integer in [%d, 10^%d] representable' % (A, val + 1, E))
    # {3,4,5}: the tail
    A, L = (3, 4, 5), 80
    delta = sum(Fraction(1, a - 1) for a in A) - 1
    C = sum(Fraction(a, a - 1) for a in A)
    P0 = (C + 2 * L - 1) / delta
    assert delta == Fraction(1, 12) and P0 == 1957 and 10 ** E > P0
    print('   {3,4,5}: delta = 1/12, C = 49/12; sweep condition automatic for p >= (C+2L-1)/delta = %s,' % P0)
    print('            so every integer >= 80 is representable and 79 is the largest missing integer (proof)')
    print('PASS  #133: correct values 581, 112, 17, 79 (79 proved; the others certified to 10^%d)  (%.1fs)'
          % (E, time.time() - T0))


if __name__ == '__main__':
    main()
