#!/usr/bin/env python3
"""V-07 independent checks (verifier V-07).

Claims: FINDINGS #151 (+#171, #209), #152/#165, #153, #162, #163, #164,
#169/#186, #182 (+#183), #184, #185.

Plain python3, standard library only.  Default run < 2 minutes.
  python3 V-07-checks.py            # default
  python3 V-07-checks.py --slow     # adds: f_1 to n=19, de Bruijn AP search (2,7),(5,3),
                                    #       Q_6 4-cycle local search (300 s)
  python3 V-07-checks.py c151       # one block
Every block re-derives from the papers' definitions; none imports the readers' scripts.
"""
import sys, random, itertools, math, time
from fractions import Fraction
from functools import lru_cache
from collections import Counter

SLOW = '--slow' in sys.argv
ONLY = [a for a in sys.argv[1:] if not a.startswith('--')]
RESULTS = []


def block(fn):
    name = fn.__name__
    if ONLY and name not in ONLY:
        return fn
    t0 = time.perf_counter()
    fn()
    dt = time.perf_counter() - t0
    RESULTS.append(name)
    print(f"[ok] {name}  ({dt:.1f}s)", flush=True)
    return fn


# ---------------------------------------------------------------------------
# #151  P x Z juggling patterns vs chromatic polynomial of incomparability graph
# Independent method: linearise P x Z by a linear extension (time t = x + n*i),
# enumerate HEIGHT vectors h_x >= 1 (site-swap style), test bijectivity mod n and
# the poset condition f(z) > z directly, balls = sum(h)/n.  Chromatic polynomial by
# brute-force colourings.  (The reader enumerated (sigma, lap-vector) pairs.)
# ---------------------------------------------------------------------------
def random_poset(n, p, rng):
    less = [[False] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < p:
                less[i][j] = True
    for k in range(n):            # transitive closure (labels are a linear extension)
        for i in range(n):
            if less[i][k]:
                for j in range(n):
                    if less[k][j]:
                        less[i][j] = True
    return less


def chrom_incomp(less, b):
    n = len(less)
    inc = [(i, j) for i in range(n) for j in range(i + 1, n) if not less[i][j] and not less[j][i]]
    return sum(1 for col in itertools.product(range(b), repeat=n) if all(col[i] != col[j] for i, j in inc))


def count_PZ_patterns(less, b):
    """# bijections f of P x Z, period-1 in Z, f(z) > z strictly, with <= b balls."""
    n = len(less)
    cnt = 0
    used = [False] * n
    H = n * b                      # sum h <= n*b

    def rec(x, s):
        nonlocal cnt
        if x == n:
            cnt += 1
            return
        for h in range(1, H - s + 1):
            y, j = (x + h) % n, (x + h) // n
            if used[y]:
                continue
            if j == 0 and not less[x][y]:        # same period: need x <_P y
                continue
            used[y] = True
            rec(x + 1, s + h)
            used[y] = False
    rec(0, 0)
    return cnt


@block
def c151():
    rng = random.Random(151)
    tested = 0
    for trial in range(40):
        n = rng.randint(1, 5)
        less = random_poset(n, rng.choice([0.0, 0.3, 0.5, 0.8, 1.0]), rng)
        for b in range(0, 4):
            a, c = count_PZ_patterns(less, b), chrom_incomp(less, b)
            assert a == c, (n, less, b, a, c)
            tested += 1
    # double chain of length n: elements (t, A), (t, B); comparable iff different t
    for n in range(1, 4):
        pts = [(t, s) for t in range(n) for s in range(2)]
        less = [[pts[i][0] < pts[j][0] for j in range(2 * n)] for i in range(2 * n)]
        for b in range(0, 5):
            assert count_PZ_patterns(less, b) == b ** n * (b - 1) ** n
    # ball count is well defined: arrows crossing any down-set cut equal sum of laps
    # (checked on random patterns of a random poset)
    less = random_poset(4, 0.4, rng)
    n = 4
    for _ in range(200):
        sig = list(range(n)); rng.shuffle(sig)
        lap = [rng.randint(0, 3) for _ in range(n)]
        for x in range(n):
            if lap[x] == 0 and not less[x][sig[x]]:
                lap[x] = 1
        total = sum(lap)
        # down-sets U of P x Z of form P x {<0} union D x {0}, D a down-set of P
        for mask in range(1 << n):
            D = [x for x in range(n) if mask >> x & 1]
            if any(less[y][x] and not (mask >> y & 1) for x in D for y in range(n)):
                continue
            cross = 0
            for i in range(-6, 1):
                for x in range(n):
                    if i == 0 and x not in D:
                        continue
                    y, j = sig[x], i + lap[x]
                    inU = j < 0 or (j == 0 and y in D)
                    cross += not inU
            assert cross == total
    print(f"   #151: P x Z count == chi_{{G_P}}(b) on {tested} (poset,b) cases; double chain b^n(b-1)^n; ball count cut-invariant")


@block
def c171():
    # Ferrers-board route (#171) needs nested strict down-sets = interval orders (2+2-free).
    rng = random.Random(171)
    nonint = 0
    for _ in range(300):
        n = rng.randint(2, 6)
        less = random_poset(n, rng.random(), rng)
        downs = [frozenset(y for y in range(n) if less[y][x]) for x in range(n)]
        nested = all(a <= b or b <= a for a in downs for b in downs)
        two2 = any(less[a][b] and less[c][d] and not less[a][d] and not less[c][b]
                   and len({a, b, c, d}) == 4
                   and not (less[a][c] or less[c][a] or less[b][d] or less[d][b] or less[a][d] or less[d][a] or less[c][b] or less[b][c])
                   for a, b, c, d in itertools.permutations(range(n), 4))
        assert nested == (not two2)
        nonint += not nested
    print(f"   #171: drop board Ferrers <=> interval order (2+2-free); {nonint}/300 random posets are not interval orders")


# ---------------------------------------------------------------------------
# #152 / #165 finding favorites, one bad value: exact game value f_1(n)
# State = multiset of components (a, b) (two colour classes of a connected comparison
# component).  Q wins iff some ball is in the majority colour in EVERY consistent
# colouring (with a strict majority).  Different from the reader's discrepancy game.
# ---------------------------------------------------------------------------
def f1_value(n):
    # Ball on side s of component C is surely majority iff, colouring s with X, the
    # least possible X count over the other components' orientations is still >= n/2
    # (ties are excluded by the promise; for odd n ">= n/2" is "> n/2").  Every answer
    # is consistent unless all components are balanced (then only ties remain).
    # The closed form was cross-checked against brute force over orientations (n <= 9).
    def win(state):
        mins = sum(min(c) for c in state)
        return any(2 * (max(c) + mins - min(c)) >= n for c in state)

    def norm(lst):
        return tuple(sorted(tuple(sorted(c, reverse=True)) for c in lst))

    def feasible(state):
        return any(a != b for a, b in state)

    @lru_cache(maxsize=None)
    def val(state):
        if win(state):
            return 0
        best = None
        comps = list(state)
        seen = set()
        for i in range(len(comps)):
            for j in range(i + 1, len(comps)):
                key = (comps[i], comps[j])
                if key in seen:
                    continue
                seen.add(key)
                rest = comps[:i] + comps[i + 1:j] + comps[j + 1:]
                (a1, b1), (a2, b2) = comps[i], comps[j]
                worst = -1
                for merged in ((a1 + a2, b1 + b2), (a1 + b2, b1 + a2)):
                    s = norm(rest + [merged])
                    if feasible(s):
                        worst = max(worst, val(s))
                if worst >= 0 and (best is None or 1 + worst < best):
                    best = 1 + worst
        return best
    return val(norm([(1, 0)] * n))


def win_bruteforce(state, n):
    m = len(state)
    cols = [mask for mask in range(1 << m)
            if 2 * sum(c[(mask >> i) & 1] for i, c in enumerate(state)) != n]
    for i in range(m):
        for side in range(2):
            if all((2 * sum(c[(mask >> j) & 1] for j, c in enumerate(state)) > n) == (((mask >> i) & 1) == side)
                   for mask in cols):
                return True
    return False


def w2(n):
    return bin(n).count('1')


@block
def c152():
    rng = random.Random(152)
    for _ in range(3000):                       # closed-form win test == brute force
        n = rng.randint(2, 9)
        parts, left = [], n
        while left:
            a = rng.randint(1, left); b = rng.randint(0, left - a); parts.append((a, b)); left -= a + b
        assert (lambda st: any(2 * (max(c) + sum(min(d) for d in st) - min(c)) >= n for c in st))(parts) \
            == win_bruteforce(parts, n) or all(a == b for a, b in parts)
    top = 19 if SLOW else 15
    rows = []
    for n in range(1, top + 1):
        v = f1_value(n)
        rows.append((n, v))
        if n % 2 == 1:
            assert v == n - w2(n), (n, v)
    ev = {n: v for n, v in rows}
    # even n: does f_1(n+1) = n - w2(n) (= f(n)) for odd n?
    evens = [(n + 1, ev[n + 1], n - w2(n)) for n in range(1, top) if n % 2 == 1 and n + 1 <= top]
    print("   #152: f_1(n) = n - w2(n) for all odd n <=", top if top % 2 else top - 1)
    print("   #152: even n+1 (promise of strict majority): (n+1, f_1(n+1), n-w2(n)) =", evens)


# ---------------------------------------------------------------------------
# #185  2010_04 Theorem 6, oblivious majority with <= t lies
# Brute force: Q wins with multigraph E iff for every answer vector a, all labellings x
# with d(a, ans(x)) <= t share a majority element (or all tie, for even n).
# ---------------------------------------------------------------------------
def oblivious_wins(n, edges, t):
    labs = list(itertools.product((0, 1), repeat=n))
    truth = [tuple(int(x[u] != x[v]) for u, v in edges) for x in labs]

    def maj(x):
        o = sum(x)
        if 2 * o == n:
            return 'tie'
        c = 1 if 2 * o > n else 0
        return frozenset(i for i in range(n) if x[i] == c)
    M = [maj(x) for x in labs]
    for a in itertools.product((0, 1), repeat=len(edges)):
        cons = [M[k] for k, tr in enumerate(truth) if sum(p != q for p, q in zip(a, tr)) <= t]
        if not cons:
            continue
        if all(m == 'tie' for m in cons):
            continue
        if any(m == 'tie' for m in cons):
            return False
        common = frozenset(range(n))
        for m in cons:
            common &= m
        if not common:
            return False
    return True


def all_multigraphs(n, m):
    pairs = list(itertools.combinations(range(n), 2))
    for comb in itertools.combinations_with_replacement(pairs, m):
        yield list(comb)


@block
def c185():
    out = []
    for t in (1, 2):
        # n = 3: one pair asked 2t+1 times wins; theorem says ceil((t+1/2)*3) = 3t+2
        assert oblivious_wins(3, [(0, 1)] * (2 * t + 1), t)
        assert not any(oblivious_wins(3, E, t) for E in all_multigraphs(3, 2 * t))
        out.append(f"n=3,t={t}: q*={2*t+1} (Thm 6: {3*t+2})")
    # n = 5, t = 1: K4 on 4 elements + one aside -> 6 queries; theorem: 8
    K4 = list(itertools.combinations(range(4), 2))
    assert oblivious_wins(5, K4, 1)
    five = sum(oblivious_wins(5, E, 1) for E in all_multigraphs(5, 5))
    assert five == 0
    out.append("n=5,t=1: q*=6 (Thm 6: 8)")
    # even n = 4, t = 1: theorem value 6 is right
    assert oblivious_wins(4, K4, 1)
    assert not any(oblivious_wins(4, E, 1) for E in all_multigraphs(4, 5))
    out.append("n=4,t=1: q*=6 = Thm 6")
    # where the lower-bound proof breaks: n=3, low-degree vertex v=2, balanced split of others
    print("   #185:", "; ".join(out))


# ---------------------------------------------------------------------------
# #153  generalized de Bruijn cycles for AP index sets
# (a) direct brute force of I-cycles vs (b) decomposition of the de Bruijn graph
# B(q, n-1) into closed trails of length L = q^n / gcd(d, q^n);
# (c) test "valid iff L > n" (L <= n is exactly the loop obstruction).
# ---------------------------------------------------------------------------
def direct_I_cycle_exists(q, n, I):
    N = q ** n
    for chi in itertools.product(range(q), repeat=N):
        if chi[0] != 0:
            continue
        seen = set()
        ok = True
        for t in range(N):
            w = tuple(chi[(t + i) % N] for i in I)
            if w in seen:
                ok = False
                break
            seen.add(w)
        if ok:
            return True
    return False


def trail_decomposition(q, n, L, limit=None):
    """Decompose arcs (= n-words) of B(q,n-1) into closed trails of length L.
    Returns list of cyclic words or None."""
    words = list(itertools.product(range(q), repeat=n))
    idx = {w: i for i, w in enumerate(words)}
    used = [False] * len(words)
    out = []
    calls = [0]

    def extend(trail_letters):
        # trail_letters: first n letters fixed the first arc; current arc is last n letters
        calls[0] += 1
        if limit and calls[0] > limit:
            raise TimeoutError
        k = len(trail_letters) - n + 1   # arcs used so far
        if k == L:
            # closing: the windows wrapping around must equal the first ones -> letters periodic
            cyc = trail_letters[:L]
            # check wrap windows equal what we used: build windows of cyclic word
            wins = [tuple(cyc[(s + i) % L] for i in range(n)) for s in range(L)]
            if wins[:k] != [tuple(trail_letters[s:s + n]) for s in range(k)]:
                return False
            return True
        # next letter; if trail already has >= L letters, letters are forced by periodicity
        pos = len(trail_letters)
        choices = [trail_letters[pos - L]] if pos >= L else range(q)
        for a in choices:
            w = tuple(trail_letters[pos - n + 1:]) + (a,)
            i = idx[w]
            if used[i]:
                continue
            used[i] = True
            trail_letters.append(a)
            if extend(trail_letters):
                return True
            trail_letters.pop()
            used[i] = False
        return False

    def solve():
        try:
            first = used.index(False)
        except ValueError:
            return True
        w = words[first]
        used[first] = True
        letters = list(w)
        # enumerate all trails through this arc; need backtracking over alternatives
        return gen_trails(letters, first)

    def gen_trails(letters, first):
        # iterate over all completions of a trail starting with arc `first`
        stack_state = []

        def rec(letters):
            k = len(letters) - n + 1
            if k == L:
                cyc = letters[:L]
                wins = [tuple(cyc[(s + i) % L] for i in range(n)) for s in range(L)]
                if [tuple(letters[s:s + n]) for s in range(L)] != wins:
                    return False
                out.append(tuple(cyc))
                if solve():
                    return True
                out.pop()
                return False
            calls[0] += 1
            if limit and calls[0] > limit:
                raise TimeoutError
            pos = len(letters)
            choices = [letters[pos - L]] if pos >= L else range(q)
            for a in choices:
                w = tuple(letters[pos - n + 1:]) + (a,)
                i = idx[w]
                if used[i]:
                    continue
                used[i] = True
                letters.append(a)
                if rec(letters):
                    return True
                letters.pop()
                used[i] = False
            return False
        r = rec(letters)
        if not r:
            used[first] = False
        return r

    if L < 1 or (q ** n) % L:
        return None
    try:
        ok = solve()
    except TimeoutError:
        return 'timeout'
    return out if ok else None


def interleave(cycles, q, n):
    """Build an AP(n, g) I-cycle from g closed trails of equal length (constructive direction)."""
    g = len(cycles)
    L = len(cycles[0])
    N = g * L
    chi = [None] * N
    for c, cyc in enumerate(cycles):
        for s in range(L):
            chi[c + g * s] = cyc[s]
    I = [i * g for i in range(n)]
    wins = {tuple(chi[(t + i) % N] for i in I) for t in range(N)}
    assert len(wins) == N
    return chi


@block
def c153():
    # (a) vs (b) on all AP index sets for (q,n) = (2,3), (3,2), (2,2)
    for q, n in ((2, 2), (2, 3), (3, 2)):
        N = q ** n
        for d in range(1, N):
            I = [i * d % N for i in range(n)]
            if len(set(I)) < n:
                continue
            g = math.gcd(d, N)
            L = N // g
            direct = direct_I_cycle_exists(q, n, I)
            dec = trail_decomposition(q, n, L)
            assert direct == (dec is not None), (q, n, d, direct, dec)
            assert direct == (L > n), (q, n, d)
    # (c) valid iff L > n, via decompositions (and constructive interleaving)
    cases = [(2, 4), (2, 5), (3, 3), (4, 2), (2, 6), (4, 3)]
    if SLOW:
        cases += [(2, 7), (5, 3)]
    report = []
    for q, n in cases:
        N = q ** n
        Ls = sorted({N // g for g in range(1, N) if N % g == 0})
        for L in Ls:
            res = trail_decomposition(q, n, L, limit=2_000_000)
            if res == 'timeout':
                report.append(f"q={q},n={n},L={L}:timeout")
                continue
            exists = res is not None
            assert exists == (L > n), (q, n, L, exists)
            if exists:
                interleave(res, q, n)
            report.append(f"q={q},n={n},L={L}:{'Y' if exists else 'N'}")
    print("   #153: direct I-cycles == trail decompositions on (2,2),(2,3),(3,2); 'valid iff L>n' holds in:")
    print("         " + " ".join(report))


# ---------------------------------------------------------------------------
# #162  in/out shuffles of 2n cards: 2-transitivity on the n central pairs
# ---------------------------------------------------------------------------
def shuffles(m):
    n = m // 2
    O = [(2 * x) % (m - 1) if x < m - 1 else m - 1 for x in range(m)]
    I = [(2 * x + 1) % (m + 1) for x in range(m)]
    return O, I


def orbit(start, gens, act):
    seen = {start}
    st = [start]
    while st:
        s = st.pop()
        for g in gens:
            u = act(g, s)
            if u not in seen:
                seen.add(u)
                st.append(u)
    return seen


def group_order(gens, m):
    e = tuple(range(m))
    G = {e}
    st = [e]
    while st:
        p = st.pop()
        for g in gens:
            u = tuple(g[p[i]] for i in range(m))
            if u not in G:
                G.add(u)
                st.append(u)
                if len(G) > 2_000_000:
                    return None
    return G


@block
def c162():
    fails_pairs, fails_cards = [], []
    for m in range(4, 101, 2):
        n = m // 2
        O, I = shuffles(m)
        for g in (O, I):
            assert all(g[m - 1 - x] == m - 1 - g[x] for x in range(m))   # central symmetry kept
        pair = lambda x: min(x, m - 1 - x)
        orb = orbit((0, 1), (O, I), lambda g, s: (pair(g[s[0]]), pair(g[s[1]])))
        if len(orb) != n * (n - 1):
            fails_pairs.append(m)
        orbc = orbit((0, 1), (O, I), lambda g, s: (g[s[0]], g[s[1]]))
        if len(orbc) != m * (m - 2):
            fails_cards.append(m)
    pow2 = [m for m in range(4, 101, 2) if m & (m - 1) == 0]
    assert fails_pairs == [16, 32, 64], fails_pairs
    # order argument for every power of two 2^k, k >= 4: |G| = k 2^k, complement fixes all pairs
    for k in range(2, 8):
        m = 2 ** k
        O, I = shuffles(m)
        G = group_order((O, I), m)
        assert len(G) == k * 2 ** k
        Gbar = {tuple(min(p[x], m - 1 - p[x]) for x in range(m // 2)) for p in G}
        nn = m // 2
        assert len(Gbar) == (k * 2 ** (k - 1) if k >= 3 else 2)
        assert (len(Gbar) >= nn * (nn - 1)) == (k <= 3)
    print(f"   #162: action on pairs 2-transitive for every 2n in [4,100] except {fails_pairs}; "
          f"card-level (a,b)->(c,d), b not in {{a,abar}}: fails at {fails_cards}")
    print("   #162: 2n=2^k: |G|=k2^k, |Gbar|=k2^(k-1) < n(n-1) for all k>=4 (so fails at every power of 2 >= 16)")


# ---------------------------------------------------------------------------
# #163  shell colouring floor(|x|^2/h) mod 2(p+r) for a collinear (ps, rs, (p+r)s) triple
# ---------------------------------------------------------------------------
@block
def c163():
    rng = random.Random(163)

    def rat_unit3():
        a, b = Fraction(rng.randint(-20, 20), rng.randint(1, 20)), Fraction(rng.randint(-20, 20), rng.randint(1, 20))
        D = a * a + b * b + 1
        return (2 * a / D, 2 * b / D, (a * a + b * b - 1) / D)
    trials = 0
    for p, r in [(1, 1), (1, 2), (2, 3), (1, 6), (3, 4), (2, 5), (1, 3)]:
        if math.gcd(p, r) != 1:
            continue
        m = 2 * (p + r)
        for _ in range(3000):
            s = Fraction(rng.randint(1, 50), rng.randint(1, 50))
            h = p * r * s * s
            u = rat_unit3()
            assert sum(c * c for c in u) == 1
            v0 = tuple(Fraction(rng.randint(-10 ** 4, 10 ** 4), rng.randint(1, 97)) for _ in range(3))
            pts = [tuple(v0[i] + k * s * u[i] for i in range(3)) for k in (0, p, p + r)]
            cols = [math.floor(sum(c * c for c in x) / h) % m for x in pts]
            assert len(set(cols)) > 1
            trials += 1
    print(f"   #163: shell colouring with 2(p+r) colours never monochromatic on {trials} exact rational trials;")
    print("         but 2004_04 p.4 defines the 16 as ONE r working for ALL (a,b,a+b): per-ratio bounds do not lower it")


# ---------------------------------------------------------------------------
# #164  biclique->star reduction cost vs Chung-Erdos-Spencer alpha
# alpha_part(G) = min sum(r+s) over biclique PARTITIONS (CES).
# model(G)      = min over families of bicliques (stars, overlap allowed for path-delay
#                 semantics) of sum(r+s) + (#edges left as direct edges).
# ---------------------------------------------------------------------------
def bicliques(edges, R, C):
    es = set(edges)
    out = []
    for rm in range(1, 1 << R):
        rows = [i for i in range(R) if rm >> i & 1]
        cols = [j for j in range(C) if all((i, j) in es for i in rows)]
        for cm in range(1, 1 << len(cols)):
            cs = [cols[k] for k in range(len(cols)) if cm >> k & 1]
            out.append((len(rows) + len(cs), frozenset((i, j) for i in rows for j in cs)))
    return out


def alpha_part(edges, R, C):
    E = list(edges)
    pos = {e: k for k, e in enumerate(E)}
    bcs = [(c, sum(1 << pos[e] for e in s)) for c, s in bicliques(E, R, C)]

    @lru_cache(maxsize=None)
    def f(mask):
        if mask == 0:
            return 0
        low = mask & -mask
        return min(c + f(mask ^ b) for c, b in bcs if b & low and b & mask == b)
    return f((1 << len(E)) - 1)


def model_cost(edges, R, C):
    E = list(edges)
    pos = {e: k for k, e in enumerate(E)}
    bcs = [(c, sum(1 << pos[e] for e in s)) for c, s in bicliques(E, R, C)]

    @lru_cache(maxsize=None)
    def f(mask):                    # mask = edges still to realise
        if mask == 0:
            return 0
        low = mask & -mask
        best = 1 + f(mask ^ low)   # keep it as a direct edge
        for c, b in bcs:
            if b & low:
                best = min(best, c + f(mask & ~b))
        return best
    return f((1 << len(E)) - 1)


@block
def c164():
    rng = random.Random(164)
    assert alpha_part([(0, 0)], 1, 1) == 2 and model_cost([(0, 0)], 1, 1) == 1
    star = [(0, j) for j in range(4)]
    assert alpha_part(star, 1, 4) == 5 and model_cost(star, 1, 4) == 4
    diff = 0
    tot = 0
    for _ in range(60):
        R, C = 3, 4
        E = [(i, j) for i in range(R) for j in range(C) if rng.random() < 0.6]
        if not E:
            continue
        a, m = alpha_part(E, R, C), model_cost(E, R, C)
        assert m <= a
        diff += m < a
        tot += 1
    print(f"   #164: model cost < CES alpha on {diff}/{tot} random 3x4 bipartite graphs (edge: 1 vs 2; K_1,4: 4 vs 5)")


# ---------------------------------------------------------------------------
# #169 / #186  optimal jumping vs 2009_01 n-progressions
# ---------------------------------------------------------------------------
@block
def c169():
    # 2009_01 Lemma 3 constant 0.995 = e ln3 / 3 (AM-GM bound of 2008_07 / 2009_04)
    assert abs(math.e * math.log(3) / 3 - 0.99544) < 1e-5
    # slope at p=0 of c(p,S) is lambda_S = sum a_i/a_{i-1}: the j/i jump weight
    S = [1, 3, 8, 22, 60]
    lam = sum(S[i + 1] / S[i] for i in range(len(S) - 1))
    p = 1e-7
    c = sum((1 - (1 - p) ** S[i + 1]) / S[i] for i in range(len(S) - 1))
    assert abs(c / p - lam) < 1e-4
    # integer DP for F(p,n) (2009_01 objective) -- optimal ratios vs 2009_04's real window [sqrt2, 19/4)
    out = []
    for p in (0.01, 0.1, 0.3):
        q = 1 - p
        Nmax = 3000
        F = [0.0, 0.0] + [math.inf] * (Nmax - 1)
        arg = [0, 0] + [0] * (Nmax - 1)
        for b in range(2, Nmax + 1):
            qb = 1 - q ** b
            best, ba = math.inf, 0
            for a in range(1, b):
                v = F[a] + qb / a
                if v < best:
                    best, ba = v, a
            F[b], arg[b] = best, ba
        lo, hi = 9, 0
        for nn in (100, 500, 1000, 2000, 3000):
            seq = [nn]
            while seq[-1] > 1:
                seq.append(arg[seq[-1]])
            seq = seq[::-1]
            rat = [seq[i + 1] / seq[i] for i in range(len(seq) - 2)]   # all but the last jump
            if rat:
                lo, hi = min(lo, min(rat)), max(hi, max(rat))
        out.append(f"p={p}: integer-optimal ratios (except last) in [{lo:.2f},{hi:.2f}]")
        assert lo >= math.sqrt(2) - 1e-9 and hi < 4.75
    print("   #169: " + "; ".join(out))


@block
def c186():
    # |B_{n,k}| (maxdrop <= k) = k!(k+1)^(n-k) = # ground-state k-ball juggling sequences of period n
    for n in range(1, 8):
        for k in range(0, n + 1):
            B = sum(1 for pi in itertools.permutations(range(n)) if all(pi[i] >= i - k for i in range(n)))
            # ground-state sequences: closed walks of length n from state {1..k}
            ground = (1 << k) - 1
            cur = Counter({ground: 1})
            for _ in range(n):
                nxt = Counter()
                for s, c in cur.items():
                    if s & 1:
                        for h in range(1, n + k + 1):
                            if not (s >> h) & 1:
                                nxt[(s >> 1) | (1 << (h - 1))] += c
                    else:
                        nxt[s >> 1] += c
                cur = nxt
            G = cur[ground]
            assert B == G == (math.factorial(k) * (k + 1) ** (n - k) if k <= n else B), (n, k, B, G)
    print("   #186: |B_{n,k}| = ground-state count = k!(k+1)^(n-k) for n<=7 (2010_06 itself states the correspondence)")


# ---------------------------------------------------------------------------
# #182  2010_01 self-crossing path / 4-cycle in 2-coloured segments of Q_n
# ---------------------------------------------------------------------------
def cube_constraints(n, cycle):
    V = 1 << n
    seg = {}
    for a in range(V):
        for b in range(a + 1, V):
            seg[(a, b)] = len(seg)

    def S(a, b):
        return seg[(a, b) if a < b else (b, a)]
    cons = set()
    for I in range(1, 1 << n):
        if bin(I).count('1') < 2:
            continue
        rest = ((1 << n) - 1) ^ I
        sub = rest
        while True:                     # base point: fixed coordinates outside I
            base = sub
            # vertices of subcube: base | (subset of I)
            pts = []
            x = I
            while True:
                pts.append(base | x)
                if x == 0:
                    break
                x = (x - 1) & I
            diags = sorted({(min(v, v ^ I), max(v, v ^ I)) for v in pts})
            for D1, D2 in itertools.combinations(diags, 2):
                x_, y_ = D1
                z_, w_ = D2
                if cycle:
                    for (p1, p2), (q1, q2) in (((x_, y_), (z_, w_)), ((x_, y_), (w_, z_))):
                        # cycle p1-p2-q1-q2-p1 with diagonals {p1,p2},{q1,q2}
                        cons.add(frozenset((S(p1, p2), S(p2, q1), S(q1, q2), S(q2, p1))))
                else:
                    for y in D1:
                        for z in D2:
                            cons.add(frozenset((S(*D1), S(y, z), S(*D2))))
            if sub == 0:
                break
            sub = (sub - 1) & rest
    return len(seg), [tuple(c) for c in cons]


def nae_dpll(nv, cons):
    """Exact 2-colouring search: no constraint all-equal. Returns assignment or None."""
    occ = [[] for _ in range(nv)]
    for k, c in enumerate(cons):
        for v in c:
            occ[v].append(k)
    val = [-1] * nv
    order = sorted(range(nv), key=lambda v: -len(occ[v]))

    def propagate(trail, v):
        st = [v]
        while st:
            u = st.pop()
            for k in occ[u]:
                c = cons[k]
                vals = [val[w] for w in c]
                if -1 not in vals:
                    if min(vals) == max(vals):
                        return False
                    continue
                un = [w for w in c if val[w] == -1]
                asg = [val[w] for w in c if val[w] != -1]
                if len(un) == 1 and min(asg) == max(asg):
                    w = un[0]
                    val[w] = 1 - asg[0]
                    trail.append(w)
                    st.append(w)
        return True

    def rec(i):
        while i < nv and val[order[i]] != -1:
            i += 1
        if i == nv:
            return True
        v = order[i]
        for c in (0, 1):
            trail = [v]
            val[v] = c
            if propagate(trail, v) and rec(i + 1):
                return True
            for w in trail:
                val[w] = -1
        return False
    v0 = order[0]
    val[v0] = 0                         # colour symmetry
    t = [v0]
    if propagate(t, v0) and rec(0):
        return val[:]
    return None


def nae_walk(nv, cons, seconds, seed):
    rng = random.Random(seed)
    occ = [[] for _ in range(nv)]
    for k, c in enumerate(cons):
        for v in c:
            occ[v].append(k)
    val = [rng.randint(0, 1) for _ in range(nv)]
    bad = lambda k: len({val[w] for w in cons[k]}) == 1
    badset = {k for k in range(len(cons)) if bad(k)}
    t0 = time.time()
    best = len(badset)
    while badset and time.time() - t0 < seconds:
        k = rng.choice(tuple(badset)) if len(badset) < 64 else next(iter(badset))
        c = cons[k]
        if rng.random() < 0.3:
            v = rng.choice(c)
        else:
            bestv, bestd = None, None
            for v in c:
                val[v] ^= 1
                d = sum(bad(kk) for kk in occ[v]) - sum(kk in badset for kk in occ[v])
                val[v] ^= 1
                if bestd is None or d < bestd:
                    bestv, bestd = v, d
            v = bestv
        val[v] ^= 1
        for kk in occ[v]:
            if bad(kk):
                badset.add(kk)
            else:
                badset.discard(kk)
        best = min(best, len(badset))
    return (val if not badset else None), best


@block
def c182():
    rng = random.Random(1820)                  # self-test of the exact NAE solver against brute force
    for _ in range(200):
        nv = rng.randint(4, 12)
        cs = [tuple(rng.sample(range(nv), rng.choice([3, 4]))) for _ in range(rng.randint(5, 40))]
        bf = any(all(len({a[x] for x in c}) == 2 for c in cs) for a in itertools.product((0, 1), repeat=nv))
        assert (nae_dpll(nv, cs) is not None) == bf
    nv, cons = cube_constraints(3, False)
    sol3 = nae_dpll(nv, cons)
    assert sol3 is not None and all(len({sol3[v] for v in c}) == 2 for c in cons)
    nv4, cons4 = cube_constraints(4, False)
    assert (nv4, len(cons4)) == (120, 400)
    assert nae_dpll(nv4, cons4) is None
    msg = [f"path: Q3 avoidable, Q4 forced (DPLL; 120 segs, 400 triples)"]
    for n in (4, 5):
        nvc, cc = cube_constraints(n, True)
        sol, _ = nae_walk(nvc, cc, 60, 182 + n)
        assert sol is not None and all(len({sol[v] for v in c}) == 2 for c in cc)
        msg.append(f"4-cycle: Q{n} avoidable ({nvc} segs, {len(cc)} 4-cycles)")
    if SLOW:
        nvc, cc = cube_constraints(6, True)
        sol, best = nae_walk(nvc, cc, 300, 186)
        msg.append(f"4-cycle Q6: {'AVOIDABLE' if sol else 'not found, best %d violated of %d' % (best, len(cc))}")
    print("   #182: " + "; ".join(msg))


# ---------------------------------------------------------------------------
# #184  2010_08 fixed stacks, N = 2^t, k = 2, two labels (1 > 0)
# (a) brute force from the shuffle definition (k x n matrix, sort columns, heaviest first)
# (b) count down-sets of the binary-necklace poset generated by single 0->1 flips
#     (necklace of 0s >= necklace of 1s); compare, and with the printed 292,592,830 (t=10).
# ---------------------------------------------------------------------------
def shuffle_ordered(deck, k):
    N = len(deck)
    n = N // k
    out = []
    for j in range(n):
        col = sorted((deck[i * n + j] for i in range(k)), reverse=True)
        out.extend(col)
    return out


def necklace_poset(t):
    rep = {}
    for x in range(1 << t):
        r = min(((x << s) | (x >> (t - s))) & ((1 << t) - 1) for s in range(t)) if t else 0
        rep[x] = r
    nodes = sorted(set(rep.values()))
    ix = {r: i for i, r in enumerate(nodes)}
    up = [set() for _ in nodes]        # up[i]: necklaces obtained by one 0->1 flip
    for x in range(1 << t):
        for b in range(t):
            if not x >> b & 1:
                up[ix[rep[x]]].add(ix[rep[x | 1 << b]])
    return nodes, up


def count_downsets(nn, up):
    # transitive closure as bitmasks
    m = nn
    upc = [0] * m
    order = sorted(range(m), key=lambda i: -bin(i).count('1'))
    # compute by DFS
    memo = {}

    def U(i):
        if i in memo:
            return memo[i]
        r = 1 << i
        for j in up[i]:
            r |= U(j)
        memo[i] = r
        return r
    for i in range(m):
        upc[i] = U(i)
    downc = [0] * m
    for i in range(m):
        x = upc[i]
        while x:
            j = (x & -x).bit_length() - 1
            downc[j] |= 1 << i
            x &= x - 1
    sys.setrecursionlimit(10000)
    cache = {}

    def comps(mask):
        res = []
        rest = mask
        while rest:
            s = rest & -rest
            comp = s
            frontier = s
            while frontier:
                j = (frontier & -frontier).bit_length() - 1
                frontier &= frontier - 1
                nb = (upc[j] | downc[j]) & mask & ~comp
                comp |= nb
                frontier |= nb
            res.append(comp)
            rest &= ~comp
        return res

    def f(mask):
        if mask == 0:
            return 1
        if mask in cache:
            return cache[mask]
        cs = comps(mask)
        if len(cs) > 1:
            r = 1
            for c in cs:
                r *= f(c)
            cache[mask] = r
            return r
        # pivot: element maximising (comparable set within mask)
        best, bj = -1, None
        x = mask
        while x:
            j = (x & -x).bit_length() - 1
            x &= x - 1
            sc = bin((upc[j] | downc[j]) & mask).count('1')
            if sc > best:
                best, bj = sc, j
        # down-set D within mask: either j in D (then all below j in D) or j not in D (then all above j out)
        r = f(mask & ~downc[bj]) + f(mask & ~upc[bj])
        cache[mask] = r
        return r
    return f((1 << m) - 1)


@block
def c184():
    # map (1) with q = 1: A -> kA + A_{t-1} mod N is base-k digit rotation = k-handed out-shuffle
    for k in (2, 3, 4):
        for t in (1, 2, 3, 4):
            N = k ** t
            for A in range(N):
                top = A // k ** (t - 1)
                rot = (k * A + top) % N
                assert rot == ((k * A) % (N - 1) if A != N - 1 else N - 1) or N == 1
    brute = {}
    for t in range(1, 5):
        N = 1 << t
        brute[t] = sum(1 for d in itertools.product((0, 1), repeat=N) if shuffle_ordered(list(d), 2) == list(d))
    # sanity: the paper's 3-label example with k=3 (period 2)
    d = [int(c) for c in "021100122110"]
    d1 = shuffle_ordered(d, 3)
    assert ''.join(map(str, d1)) == "200210111210"
    assert ''.join(map(str, shuffle_ordered(shuffle_ordered(d1, 3), 3))) == "200210111210"
    assert ''.join(map(str, shuffle_ordered([int(c) for c in "01211201"], 2))) == "10212011"
    neck = {}
    tmax = 10
    for t in range(1, tmax + 1):
        nodes, up = necklace_poset(t)
        neck[t] = count_downsets(len(nodes), up)
    for t in brute:
        assert brute[t] == neck[t], (t, brute[t], neck[t])
    assert neck[10] == 292592830, neck[10]          # 2010_08 p.135 [pdf 15], N = 1024
    print(f"   #184: map(1), q=1 == base-k rotation; fixed 2-label stacks N=2^t brute (t<=4) {brute} == necklace down-sets")
    print(f"         necklace down-set counts t=1..{tmax}: {[neck[t] for t in range(1, tmax + 1)]}"
          + " ; t=10 = 292,592,830 = 2010_08 p.135 exactly")


# ---------------------------------------------------------------------------
# #183 (feasibility): perfect covering forces increments' sum constant; with rationally
# independent 1/alpha the carries are asymptotically independent -> impossible.
# Show on the reader's two-Rayleigh-pair example that the relation lattice is what matters.
# ---------------------------------------------------------------------------
@block
def c183():
    import decimal
    decimal.getcontext().prec = 60
    D = decimal.Decimal
    r2, r3 = D(2).sqrt(), D(3).sqrt()
    fam = [(r2, D(0)), (2 + r2, D('-1e-30')), (r3, D(0)), ((3 + r3) / 2, D('-1e-30'))]
    cnt = Counter()
    for al, be in fam:
        nmax = int(D(4000) / al) + 2
        for n in range(-nmax, nmax + 1):
            v = int((n * al + be).to_integral_value(rounding=decimal.ROUND_FLOOR))
            if -3000 <= v < 3000:
                cnt[v] += 1
    assert all(cnt[v] == 2 for v in range(-3000, 3000))
    # relation: 1/sqrt2 + 1/(2+sqrt2) = 1 and 1/sqrt3 + 2/(3+sqrt3) = 1
    assert abs(1 / r2 + 1 / (2 + r2) - 1) < D('1e-50') and abs(1 / r3 + 2 / (3 + r3) - 1) < D('1e-50')
    print("   #183: 4 distinct irrational moduli give a perfect 2-cover on [-3000,3000); 1/alpha's satisfy 2 rational relations")


if __name__ == '__main__':
    print("V-07 checks: all blocks passed" if RESULTS else "V-07 checks: no block selected")
    if RESULTS:
        print("PASS: V-07 checks completed (" + ", ".join(RESULTS) + ")" + (" [--slow]" if SLOW else ""))
    sys.exit(0)
