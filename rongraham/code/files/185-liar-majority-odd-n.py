#!/usr/bin/env python3
"""#185  Butler-Mao-Graham, "How to play the majority game with a liar" (2010), Theorem 6: in the oblivious game
with binary labels and at most t >= 1 lies, q* = ceil((t+1/2) n).  False for odd n.

Win condition (oblivious): Q fixes a query multigraph E in advance.  For an answer vector b in {same,diff}^E, the
consistent labellings are those c in {0,1}^n whose true answers differ from b in at most t queries.  Q wins on b if
(n odd) some element lies in the majority class of every consistent labelling; (n even) either every consistent
labelling is a tie, or none is and some element lies in the majority class of all of them.  E wins if Q wins on every
answer vector that has at least one consistent labelling.  (Labellings are taken up to complement.)

Checks:  n=3: the pair {0,1} asked 2t+1 times wins; every multigraph with 2t queries loses (t = 1,2,3).
         n=5, t=1: K_4 + an isolated element wins with 6 queries; all 2002 multigraphs with 5 queries lose.
         n=4, t=1: q* = 6 = Theorem 6 (even n is fine).
         odd n: element aside + the paper's even construction on n-1 wins: n=5,t=2 (10 queries, paper 13);
                n=7,t=1 (9 queries, paper 11).
Usage:  python3 185-liar-majority-odd-n.py [--quick]
"""
import sys, time, itertools
from math import ceil

QUICK = '--quick' in sys.argv
T0 = time.time()


def majority_set(c):
    n = len(c)
    ones = sum(c)
    if 2 * ones == n:
        return None                                  # tie
    lab = 1 if 2 * ones > n else 0
    return frozenset(i for i in range(n) if c[i] == lab)


def oblivious_wins(n, E, t):
    q = len(E)
    consistent = {}                                  # answer vector (bitmask) -> list of labellings
    flips = [0]
    for k in range(1, t + 1):
        for S in itertools.combinations(range(q), k):
            flips.append(sum(1 << i for i in S))
    for bits in range(1 << (n - 1)):                 # c_0 = 0 (complement gives the same answers and majority set)
        c = [0] + [(bits >> i) & 1 for i in range(n - 1)]
        truth = sum(1 << i for i, (a, b) in enumerate(E) if c[a] != c[b])
        for f in flips:
            consistent.setdefault(truth ^ f, []).append(c)
    for b, cs in consistent.items():
        ms = [majority_set(c) for c in cs]
        if any(m is None for m in ms):
            if all(m is None for m in ms):
                continue
            return False
        if not frozenset.intersection(*ms):
            return False
    return True


def multigraphs(n, q):
    return itertools.combinations_with_replacement(list(itertools.combinations(range(n), 2)), q)


def even_construction(n, t):
    """the paper's graph for even n >= 4: outer n-cycle with every edge repeated t times, plus the n/2 spokes."""
    E = []
    for i in range(n):
        E += [(min(i, (i + 1) % n), max(i, (i + 1) % n))] * t
    E += [(i, i + n // 2) for i in range(n // 2)]
    return E


def thm6(n, t):
    return ceil((t + 0.5) * n)


def main():
    for t in ((1, 2) if QUICK else (1, 2, 3)):
        assert oblivious_wins(3, [(0, 1)] * (2 * t + 1), t)
        assert not any(oblivious_wins(3, list(E), t) for E in multigraphs(3, 2 * t))
        print('   n=3, t=%d: q* = %d (Theorem 6: %d)' % (t, 2 * t + 1, thm6(3, t)))
    K4 = list(itertools.combinations(range(4), 2))
    assert oblivious_wins(5, K4, 1)
    cnt = 0
    for E in multigraphs(5, 5):
        cnt += 1
        assert not oblivious_wins(5, list(E), 1)
    assert cnt == 2002
    print('   n=5, t=1: K_4 + isolated vertex wins with 6 queries; all %d multigraphs with 5 queries lose: q* = 6 (Theorem 6: %d)'
          % (cnt, thm6(5, 1)))
    assert oblivious_wins(4, K4, 1) and not any(oblivious_wins(4, list(E), 1) for E in multigraphs(4, 5))
    print('   n=4, t=1: q* = 6 = Theorem 6')
    assert even_construction(4, 1) and sorted(even_construction(4, 1)) == sorted(K4)
    for n, t in ((5, 2), (7, 1)):
        E = even_construction(n - 1, t)
        assert len(E) == (2 * t + 1) * (n - 1) // 2 and oblivious_wins(n, E, t)
        print('   n=%d, t=%d: element aside + even construction on n-1 wins with %d queries (Theorem 6: %d)'
              % (n, t, len(E), thm6(n, t)))
    # the lower-bound proof: for odd n the other n-1 elements are split exactly evenly, so the low-degree vertex v
    # is a majority element whatever its label
    for n in (3, 5, 7, 9):
        for v in (0, 1):
            c = [v] + [0] * ((n - 1) // 2) + [1] * ((n - 1) // 2)
            assert 0 in majority_set(c)
    print('   lower-bound argument: with n odd and U,V balanced, v is in the majority for either label of v')
    print('PASS  #185: Theorem 6 fails for odd n (q*(3)=2t+1, q*(5)=6 at t=1)  (%.1fs)' % (time.time() - T0))


if __name__ == '__main__':
    main()
