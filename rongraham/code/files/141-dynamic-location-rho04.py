#!/usr/bin/env python3
"""#141  Chung-Graham, "Dynamic location problems with limited look-ahead", TCS 261 (2001), Table 1.

Graph G0: two points 0,1, d(0,1)=1, move cost c(0)=c(1)=2, one server.  rho(u,w) = least competitive ratio of a
deterministic (u,w)-window algorithm (it sees its own position and the requests sigma_{t-u},...,sigma_{t+w-1}).

Model (stdlib only, exact integers):
  w >= 1: if sigma_t = position, cost 0.  Otherwise the algorithm either moves to sigma_t (cost 2) or stays (cost 1).
  w  = 0: the algorithm decides to switch points (cost 2) or not before sigma_t is revealed, then pays
          d(position, sigma_t).  (This convention only affects the column w = 0.)
  OFF: work functions W_x = least off-line cost ending at x; D = W_1 - W_0 is capped to [-2,2] (harmless: a work
       value more than 2 above the other is never used).  OFF's increment per request is the increase of min(W0,W1).
  A strategy is a map (position, window) -> {stay, move}.  The game is a finite graph on (position, window, D);
  the ratio of a strategy is its largest cycle ratio ALG/OFF.  Two cycle sets are used:
     ALL   = every cycle of the graph (strongest form of an upper bound);
     REACH = cycles reachable from the start (position 0, OFF at 0, any initial window) (strongest lower bound).
  rho(u,w) = min over strategies, found by depth-first search over the decisions with pruning:
  a positive cycle (weight Q*ALG - P*OFF) using decided states only survives every completion.
  Exactness: a simple cycle has OFF cost <= #states = N, so two distinct cycle ratios near P/Q differ by
  >= 1/(Q*N); "feasible at P/Q and infeasible at P/Q - 1/(Q*N+1)" pins the value to P/Q.
  --slow (added 2026-12-21) adds rho(4,0) = 3 and rho(0,5) = 3/2 in both models, with the incremental search
  search_fast (about 15 min).
Usage:  python3 141-dynamic-location-rho04.py [--quick | --slow]
"""
import sys, time
from fractions import Fraction as Fr

QUICK = '--quick' in sys.argv
SLOW = '--slow' in sys.argv
T0 = time.time()


def step(u, w, p, win, D, a, s):
    """one request.  win = tuple of the u+w visible requests; s = the request revealed next by the adversary.
    a = 1 means 'move'.  Returns (p', win', D', alg_cost, off_cost)."""
    if w >= 1:
        sig = win[u]
        if p == sig:
            a = 0
        alg = 0 if p == sig else (2 if a else 1)
        p2 = sig if a else p
        win2 = win[1:] + (s,)
    else:
        sig = s
        p2 = p ^ a
        alg = 2 * a + (p2 != sig)
        win2 = (win + (s,))[1:] if u else ()
    W = [0, D]
    N = [0, 0]
    N[sig] = min(W[sig], W[1 - sig] + 2)
    N[1 - sig] = min(W[1 - sig] + 1, N[sig] + 2)
    off = min(N) - min(W)
    D2 = max(-2, min(2, N[1] - N[0]))
    return p2, win2, D2, alg, off


def windows(L):
    return [tuple((k >> (L - 1 - i)) & 1 for i in range(L)) for k in range(1 << L)]


def keys(u, w):
    L = u + w
    return [(p, win) for p in (0, 1) for win in windows(L) if w == 0 or win[u] != p]


def all_states(u, w):
    return [(p, win, D) for p in (0, 1) for win in windows(u + w) for D in range(-2, 3)]


def positive_cycle(edges, nodes):
    dist = {x: 0 for x in nodes}
    for _ in range(len(nodes) + 1):
        ch = False
        for x, y, wt in edges:
            if dist[x] + wt > dist[y]:
                dist[y] = dist[x] + wt
                ch = True
        if not ch:
            return False
    return True


def make_tester(u, w, P, Q, mode):
    L = u + w

    def decided(strat, p, win):
        if w >= 1 and p == win[u]:
            return 0
        return strat.get((p, win))

    def bad(strat):
        if mode == 'ALL':
            nodes = all_states(u, w)
            edges = []
            for (p, win, D) in nodes:
                a = decided(strat, p, win)
                if a is None:
                    continue
                for s in (0, 1):
                    p2, win2, D2, ac, oc = step(u, w, p, win, D, a, s)
                    edges.append(((p, win, D), (p2, win2, D2), Q * ac - P * oc))
            return positive_cycle(edges, nodes)
        start = [(0, win, 2) for win in windows(L)]
        reach, stack, edges = set(start), list(start), []
        while stack:
            p, win, D = stack.pop()
            a = decided(strat, p, win)
            if a is None:
                continue
            for s in (0, 1):
                p2, win2, D2, ac, oc = step(u, w, p, win, D, a, s)
                v = (p2, win2, D2)
                edges.append(((p, win, D), v, Q * ac - P * oc))
                if v not in reach:
                    reach.add(v)
                    stack.append(v)
        return positive_cycle(edges, list(reach))
    return bad


def search(u, w, r, mode, count_all=False):
    """feasible(r): is there a strategy whose cycles (ALL or REACH) all have ratio <= r?
    With count_all, returns the list of all such complete strategies."""
    P, Q = r.numerator, r.denominator
    bad = make_tester(u, w, P, Q, mode)
    ks = keys(u, w)
    strat, found = {}, []

    def dfs(i):
        if bad(strat):
            return False
        if i == len(ks):
            found.append(dict(strat))
            return not count_all
        for a in (0, 1):
            strat[ks[i]] = a
            if dfs(i + 1):
                return True
            del strat[ks[i]]
        return False
    res = dfs(0)
    return found if count_all else res


def search_fast(u, w, r, mode):
    """same question as search(u, w, r, mode), answered faster (added 2026-12-21 for --slow): the decisions are
    taken in breadth-first order from the start states, and positive cycles are detected incrementally (longest-
    path potentials are relaxed only from the states that received new edges; a relaxation chain longer than the
    number of states means a positive cycle)."""
    P, Q = r.numerator, r.denominator
    L = u + w
    states = all_states(u, w)
    idx = {s: i for i, s in enumerate(states)}
    N = len(states)
    ks = keys(u, w)
    def key_of(p, win):
        if w >= 1 and p == win[u]:
            return None  # forced stay
        return (p, win)
    # precompute transitions per state and action
    trans = {}
    for (p, win, D) in states:
        for a in (0, 1):
            out = []
            for s in (0, 1):
                p2, win2, D2, ac, oc = step(u, w, p, win, D, a, s)
                out.append((idx[(p2, win2, D2)], Q * ac - P * oc))
            trans[(idx[(p, win, D)], a)] = out
    bykey = {}
    for (p, win, D) in states:
        bykey.setdefault(key_of(p, win), []).append(idx[(p, win, D)])
    # order keys: BFS from start
    start = [idx[(0, win, 2)] for win in windows(L)]
    order, seen = [], set()
    frontier = list(start); vis = set(start)
    while frontier:
        nf = []
        for x in frontier:
            st = states[x]; k = key_of(st[0], st[1])
            if k is not None and k not in seen:
                seen.add(k); order.append(k)
            for a in (0, 1):
                for y, _ in trans[(x, a)]:
                    if y not in vis:
                        vis.add(y); nf.append(y)
        frontier = nf
    order += [k for k in ks if k not in seen]
    assert sorted(order) == sorted(ks)
    strat = {}
    def action(x):
        st = states[x]; k = key_of(st[0], st[1])
        return 0 if k is None else strat.get(k)
    def add_edges(adj, dist, ln, newsrc, reach):
        # relax from newsrc; return False on positive cycle
        q = list(newsrc); inq = set(q)
        while q:
            x = q.pop(); inq.discard(x)
            for y, wt in (adj[x] or ()):
                if dist[x] + wt > dist[y]:
                    dist[y] = dist[x] + wt; ln[y] = ln[x] + 1
                    if ln[y] > N:
                        return False
                    if y not in inq:
                        inq.add(y); q.append(y)
        return True
    def extend(adj, reach, xs):
        """give edges to states xs (decided), and in REACH mode expand reachability; returns list of nodes with new out-edges"""
        newsrc = []
        stack = list(xs)
        while stack:
            x = stack.pop()
            if adj[x] is not None:
                continue
            a = action(x)
            if a is None:
                continue
            adj[x] = trans[(x, a)]; newsrc.append(x)
            if reach is not None:
                for y, _ in adj[x]:
                    if y not in reach:
                        reach.add(y); stack.append(y)
        return newsrc
    adj0 = [None] * N
    reach0 = set(start) if mode == 'REACH' else None
    dist0 = [0] * N; ln0 = [0] * N
    init = extend(adj0, reach0, start if mode == 'REACH' else range(N))
    if not add_edges(adj0, dist0, ln0, init, reach0):
        return False
    def dfs(i, adj, reach, dist, ln):
        if i == len(order):
            return True
        k = order[i]
        for a in (0, 1):
            strat[k] = a
            adj2 = list(adj); reach2 = set(reach) if reach is not None else None
            dist2 = list(dist); ln2 = list(ln)
            cand = [x for x in bykey[k] if (reach2 is None or x in reach2)]
            new = extend(adj2, reach2, cand)
            if add_edges(adj2, dist2, ln2, new, reach2) and dfs(i + 1, adj2, reach2, dist2, ln2):
                return True
            del strat[k]
        return False
    return dfs(0, adj0, reach0, dist0, ln0)

def exact_fast(u, w, r, mode):
    Nst = 2 * (1 << (u + w)) * 5
    lo = r - Fr(1, r.denominator * Nst + 1)
    return search_fast(u, w, r, mode) and not search_fast(u, w, lo, mode)


def exact(u, w, r, mode):
    N = 2 * (1 << (u + w)) * 5
    lo = r - Fr(1, r.denominator * N + 1)
    return search(u, w, r, mode) and not search(u, w, lo, mode)


def main():
    printed = {(1, 0): Fr(6), (0, 1): Fr(4), (2, 0): Fr(4), (1, 1): Fr(3), (0, 2): Fr(2),
               (3, 0): Fr(10, 3), (2, 1): Fr(8, 3), (1, 2): Fr(2), (0, 3): Fr(2)}
    todo = sorted(printed, key=lambda k: (sum(k), k))
    if QUICK:
        todo = [k for k in todo if sum(k) <= 2] + [(0, 3), (1, 2)]
    for uw in todo:
        for mode in ('ALL', 'REACH'):
            assert exact(*uw, printed[uw], mode), (uw, mode)
    print('   printed Table 1 entries reproduced exactly in both cycle models:',
          ', '.join('rho%s=%s' % (k, printed[k]) for k in todo))
    # the erratum
    for mode in ('ALL', 'REACH'):
        assert exact(0, 4, Fr(5, 3), mode)
        assert not search(0, 4, Fr(3, 2), mode)
    print('   rho(0,4) = 5/3 in both models; no (0,4)-window strategy achieves the printed 3/2')
    opt = search(0, 4, Fr(5, 3), 'ALL', count_all=True)
    print('   strategies with ratio <= 5/3 over ALL cycles: %d of 2^16' % len(opt))
    # the mirror-symmetric optimal strategy: at x, move to the request x' = 1-x iff the window starts x'x' and does
    # not end xx, i.e. window in {x'x'x'x', x'x'x'x, x'x'xx'}
    def sym(p, win):
        w = win if p == 0 else tuple(1 - c for c in win)
        return 1 if w in {(1, 1, 1, 1), (1, 1, 1, 0), (1, 1, 0, 1)} else 0
    S = {k: sym(*k) for k in keys(0, 4)}
    assert S in opt
    print('   optimal and mirror-symmetric: at x move to the request 1-x iff the window is', "x'x'x'x', x'x'x'x or x'x'xx'")
    # its worst case is attained by the periodic requests (0001101)^infinity: ALG pays 5, OFF pays 3 per period
    seq, p, W, per = (0, 0, 0, 1, 1, 0, 1), 0, [0, 2], []
    for rep in range(5):
        alg, o0 = 0, min(W)
        for j in range(7):
            win = tuple(seq[(j + i) % 7] for i in range(4))
            p, _, _, ac, _ = step(0, 4, p, win, 0, sym(p, win), 0)
            sig = win[0]
            N = [0, 0]
            N[sig] = min(W[sig], W[1 - sig] + 2)
            N[1 - sig] = min(W[1 - sig] + 1, N[sig] + 2)
            W = N
            alg += ac
        per.append((alg, min(W) - o0))
    assert per[1:] == [(5, 3)] * 4
    print('   against it, (0001101)^infinity costs ALG 5 and OFF 3 per period (ratio 5/3)')
    if not QUICK:
        for uw, r in (((3, 1), Fr(8, 3)), ((2, 2), Fr(2)), ((1, 3), Fr(2))):
            for mode in ('ALL', 'REACH'):
                assert exact(*uw, r, mode), (uw, mode)
        print('   extension, u+w=4: rho(3,1)=8/3, rho(2,2)=2, rho(1,3)=2 (both models)')
    if SLOW:
        for uw, r in (((4, 0), Fr(3)), ((0, 5), Fr(3, 2))):
            for mode in ('ALL', 'REACH'):
                t = time.time()
                assert exact_fast(*uw, r, mode), (uw, mode)
                print('   rho%s = %s in the %s model (%.0fs)' % (uw, r, mode, time.time() - t), flush=True)
        assert search_fast(0, 4, Fr(5, 3), 'ALL') and not search_fast(0, 4, Fr(3, 2), 'REACH')   # cross-check
        print('   so the printed rho(4,0) = 3 holds, and 3/2 is the value of rho(0,5), not of rho(0,4)')
    print('PASS  #141: Table 1 reproduced for %s; rho(0,4)=5/3, not 3/2%s  (%.1fs)' % ('u+w<=2, (0,3), (1,2)' if QUICK else 'u+w<=3', '; rho(4,0)=3, rho(0,5)=3/2' if SLOW else '', time.time() - T0))


if __name__ == '__main__':
    main()
