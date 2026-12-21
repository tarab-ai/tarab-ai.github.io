#!/usr/bin/env python3
"""Reader computations for batch 08 (1975_01_cubical ... 1976_02_small_trees).

Plain python3, standard library only.   python3 batch-08-checks.py              (about 1 minute)
                                         python3 batch-08-checks.py --heavy      (larger enumerations, about 4 minutes)
                                         python3 batch-08-checks.py --census14   (critical graphs up to 14 vertices, about 5 minutes)
Each check_* function belongs to one paper; assertions encode the claims that were verified, prints give the numbers
quoted in the notes with the tag [reader-computation].
"""
import sys, time, itertools, math, random
from collections import defaultdict, Counter
from fractions import Fraction as F
from math import comb, gcd
HEAVY = "--heavy" in sys.argv
def head(s): print("\n=== "+s+" ==="); sys.stdout.flush()

# ---------------------------------------------------------------------------------------------------------------------
# 1975_01  cubical and critical graphs.  Graphs are lists of neighbour bitmasks.
# ---------------------------------------------------------------------------------------------------------------------


def popc(x): return bin(x).count("1")

def bipartition(adj):
    n=len(adj); col=[-1]*n
    for s in range(n):
        if col[s]>=0: continue
        col[s]=0; st=[s]
        while st:
            v=st.pop(); a=adj[v]
            while a:
                b=a&-a; a^=b; u=b.bit_length()-1
                if col[u]<0: col[u]=col[v]^1; st.append(u)
                elif col[u]==col[v]: return None
    return col

def is_cubical(adj):
    """adj: list of neighbour bitmasks. True iff the graph embeds in some cube (injective, edges -> edges)."""
    n=len(adj)
    if bipartition(adj) is None: return False
    # components
    seen=0
    for s in range(n):
        if seen>>s&1: continue
        # BFS order of component
        order=[s]; par={s:-1}; comp=1<<s; i=0
        while i<len(order):
            v=order[i]; i+=1; a=adj[v]&~comp
            while a:
                b=a&-a; a^=b; u=b.bit_length()-1
                comp|=b; par[u]=v; order.append(u)
        seen|=comp
        m=len(order)
        if m<=2: continue
        addr={}
        addr[s]=0
        earlier_nb=[0]*m; 
        pos={v:i for i,v in enumerate(order)}
        nb_before=[[u for u in order[:i] if adj[order[i]]>>u&1] for i in range(m)]
        non_before=[[u for u in order[:i] if not adj[order[i]]>>u&1] for i in range(m)]
        def rec(i,used):
            if i==m: return True
            v=order[i]; p=par[v]; ap=addr[p]
            for c in range(used+1):
                x=ap^(1<<c)
                ok=True
                for u in nb_before[i]:
                    d=x^addr[u]
                    if d==0 or d&(d-1): ok=False; break
                if not ok: continue
                for u in non_before[i]:
                    if addr[u]==x: ok=False; break
                if not ok: continue
                addr[v]=x
                if rec(i+1, used+1 if c==used else used): return True
            return False
        if not rec(1,0): return False
    return True

def refine(adj):
    n = len(adj); col = [popc(a) for a in adj]
    nb = [[u for u in range(n) if adj[v] >> u & 1] for v in range(n)]
    for _ in range(3):
        col = [hash((col[v], tuple(sorted(col[u] for u in nb[v])))) for v in range(n)]
    return col
def isomorphic(adjG, colG, adjH, colH):
    n = len(adjG); cnt = Counter(colG)
    order = sorted(range(n), key=lambda v: (cnt[colG[v]], -popc(adjG[v]), v))
    seq = []; rem = set(range(n)); inseq = 0
    while rem:
        cand = [v for v in order if v in rem and adjG[v] & inseq]
        v = cand[0] if cand else next(v for v in order if v in rem)
        seq.append(v); rem.remove(v); inseq |= 1 << v
    mapping = [-1] * n; used = 0
    def rec(i):
        nonlocal used
        if i == n: return True
        v = seq[i]
        for x in range(n):
            if used >> x & 1 or colH[x] != colG[v]: continue
            if all(((adjG[v] >> seq[j]) & 1) == ((adjH[x] >> mapping[seq[j]]) & 1) for j in range(i)):
                mapping[v] = x; used |= 1 << x
                if rec(i + 1): return True
                used &= ~(1 << x); mapping[v] = -1
        return False
    return rec(0)

def noncut(adj):
    """bitmask of non-cut vertices of a connected graph"""
    n=len(adj); res=0; full=(1<<n)-1
    for v in range(n):
        rest=full&~(1<<v)
        if rest==0: res|=1<<v; continue
        s=rest&-rest; comp=s; fr=s
        while fr:
            nx=0
            while fr:
                b=fr&-fr; fr^=b; nx|=adj[b.bit_length()-1]
            fr=nx&rest&~comp; comp|=fr
        if comp==rest: res|=1<<v
    return res

def w(k): return popc(k)
def W(k): return sum(w(j) for j in range(k+1))

def candidate_sets(adj, col):
    """neighbour sets for a new vertex keeping the graph connected, bipartite and K_{2,3}-free"""
    n=len(adj)
    out=[]
    for side in (0,1):
        verts=[v for v in range(n) if col[v]==side]
        # subsets of verts, nonempty, such that (a) no other vertex has >=3 neighbours in s ... (new vertex v and u share >=3 nbrs)
        # (b) no two members of s have >=2 common neighbours already (then with new vertex: K_{2,3})
        bad_pair={}
        def rec(i,s,lst):
            if i==len(verts):
                if s:
                    # check (a)
                    for u in range(n):
                        if col[u]!=side and popc(adj[u]&s)>=3: return
                    out.append(s)
                return
            rec(i+1,s,lst)
            v=verts[i]
            for u in lst:
                if popc(adj[u]&adj[v])>=2: return
            lst.append(v); rec(i+1,s|1<<v,lst); lst.pop()
        rec(0,0,[])
    return out

def grow_connected_cubical(nmax, verbose=True):
    level={1:[((0,),)]}
    level={1:[(0,)]}
    for n in range(2,nmax+1):
        t=time.time()
        buckets=defaultdict(list); Emax=W(n-1)
        for adj in level[n-1]:
            col=bipartition(list(adj))
            degs=[popc(a) for a in adj]; e=sum(degs)//2
            for s in candidate_sets(adj,col):
                d=popc(s)
                if e+d>Emax: continue
                new=[adj[u]|(((s>>u)&1)<<(n-1)) for u in range(n-1)]+[s]
                # canonical: new vertex has minimum degree among non-cut vertices
                nc=noncut(new)
                if any((nc>>u&1) and popc(new[u])<d for u in range(n-1)): continue
                c2=refine(new); key=(e+d,tuple(sorted(c2)))
                if any(isomorphic(new,c2,a2,cc) for (a2,cc) in buckets[key]): continue
                if not is_cubical(new): continue
                buckets[key].append((tuple(new),c2))
        level[n]=[x for b in buckets.values() for (x,c) in b]
        if verbose: print("connected cubical graphs on",n,"vertices:",len(level[n]),"max edges",max(sum(popc(a) for a in g)//2 for g in level[n]),"W(n-1)=",W(n-1),"%.1fs"%(time.time()-t)); sys.stdout.flush()
    return level



def girth(adj):
    n=len(adj); best=99
    for s in range(n):
        dist={s:0}; par={s:-1}; q=[s]; i=0
        while i<len(q):
            v=q[i]; i+=1
            a=adj[v]
            while a:
                b=a&-a; a^=b; u=b.bit_length()-1
                if u not in dist: dist[u]=dist[v]+1; par[u]=v; q.append(u)
                elif par[v]!=u: best=min(best,dist[u]+dist[v]+1)
    return best

def edges_of(adj):
    return [(u,v) for u in range(len(adj)) for v in range(u+1,len(adj)) if adj[u]>>v&1]

def is_critical(adj):
    if is_cubical(adj): return False
    for (u,v) in edges_of(adj):
        a=list(adj); a[u]&=~(1<<v); a[v]&=~(1<<u)
        if not is_cubical(a): return False
    return True

def critical_from(level, n):
    """bipartite critical graphs on n vertices from connected cubical graphs on n-1 vertices"""
    buckets=defaultdict(list)
    for adj in level[n-1]:
        col=bipartition(list(adj)); degs=[popc(a) for a in adj]
        leaves=sum(1<<u for u in range(n-1) if degs[u]==1)
        for s in candidate_sets(adj,col):
            d=popc(s)
            if d<2 or leaves&~s: continue
            if any(degs[u]+((s>>u)&1)<d for u in range(n-1)): continue
            new=[adj[u]|(((s>>u)&1)<<(n-1)) for u in range(n-1)]+[s]
            c2=refine(new); key=(tuple(sorted(c2)))
            if any(isomorphic(new,c2,a2,cc) for (a2,cc) in buckets[key]): continue
            if is_critical(new): buckets[key].append((tuple(new),c2))
    return [x for b in buckets.values() for (x,c) in b]


def matching_cuts(adj):
    """all sets S (containing vertex 0's complement side normalised: 0 not in S) such that delta(S) is a nonempty matching;
    returns list of (S, edgemask) with edges indexed by edges_of(adj)"""
    n=len(adj); E=edges_of(adj); idx={e:i for i,e in enumerate(E)}
    out=[]
    for S in range(1,1<<n):
        if S&1: continue           # vertex 0 outside S
        ok=True; em=0
        for v in range(n):
            a=adj[v]&(S if not (S>>v&1) else ~S)&((1<<n)-1)
            if a&(a-1): ok=False; break
            if a and not (S>>v&1):
                u=a.bit_length()-1; em|=1<<idx[(min(u,v),max(u,v))]
        if ok and em: out.append((S,em))
    return out

def is_cubical_cuts(adj):
    """connected graphs only"""
    n=len(adj); E=edges_of(adj); m=len(E); full=(1<<m)-1
    cuts=matching_cuts(adj)
    by_edge=[[c for c in cuts if c[1]>>i&1] for i in range(m)]
    def rec(cov,chosen):
        if cov==full:
            addrs=set()
            for v in range(n):
                addrs.add(tuple((S>>v)&1 for S in chosen))
            return len(addrs)==n
        i=(~cov&full); i=(i&-i).bit_length()-1
        for (S,em) in by_edge[i]:
            if em&cov: continue
            chosen.append(S)
            if rec(cov|em,chosen): return True
            chosen.pop()
        return False
    return rec(0,[])



def from_edges(n,E):
    adj=[0]*n
    for u,v in E: adj[u]|=1<<v; adj[v]|=1<<u
    return adj
def apply_T(adj,a,c,b,x):
    """transformation T of Theorem 1 (as reconstructed from the proof): a,c,b,x is a 4-cycle with deg x = 2;
    delete x-b, add y,z,d and the edges a-y, y-z, x-z, z-d, d-b."""
    n=len(adj); E=[e for e in edges_of(adj) if set(e)!={x,b}]
    y,z,d=n,n+1,n+2
    return from_edges(n+3,E+[(a,y),(y,z),(x,z),(z,d),(d,b)])
def T_sites(adj):
    n=len(adj); out=[]
    for x in range(n):
        if popc(adj[x])!=2: continue
        nb=[u for u in range(n) if adj[x]>>u&1]
        for a,b in (nb,nb[::-1]):
            for c in range(n):
                if c!=x and adj[a]>>c&1 and adj[b]>>c&1: out.append((a,c,b,x))
    return out
def T_k(adj,u,v,k):
    """replace the edge uv by k internally disjoint paths of length 3"""
    n=len(adj); E=[e for e in edges_of(adj) if set(e)!={u,v}]
    for i in range(k):
        p,q=n+2*i,n+2*i+1; E+= [(u,p),(p,q),(q,v)]
    return from_edges(n+2*k,E)
def theta(k,l):
    E=[]; n=2
    for i in range(k):
        prev=0
        for j in range(l-1): E.append((prev,n)); prev=n; n+=1
        E.append((prev,1))
    return from_edges(n,E)



def embedding_by_cuts(adj):
    """a cube embedding of a connected graph as a list of 0/1 address tuples, or None (cut-partition method)"""
    n=len(adj); E=edges_of(adj); m=len(E); full=(1<<m)-1
    cuts=matching_cuts(adj); by_edge=[[c for c in cuts if c[1]>>i&1] for i in range(m)]
    def rec(cov,chosen):
        if cov==full:
            addrs=[tuple((S>>v)&1 for S in chosen) for v in range(n)]
            return addrs if len(set(addrs))==n else None
        i=(~cov&full); i=(i&-i).bit_length()-1
        for (S,em) in by_edge[i]:
            if em&cov: continue
            chosen.append(S); r=rec(cov|em,chosen)
            if r: return r
            chosen.pop()
        return None
    return rec(0,[])

G13_EDGES=[(0,1),(0,2),(0,10),(1,7),(2,3),(3,4),(3,9),(4,5),(5,6),(5,8),(5,10),(6,7),(6,12),(7,8),(7,9),(8,11),(9,12),(10,11)]

def check_75_01():
    head("1975_01 On cubical graphs (Garey-Graham)")
    NC = 14 if "--census14" in sys.argv else 13 if HEAVY else 12            # critical graphs on up to NC vertices
    t=time.time()
    level=grow_connected_cubical(NC-1, verbose=False)
    counts=[len(level[n]) for n in range(1,NC)]
    print("connected cubical graphs on n=1..%d vertices:"%(NC-1),counts)
    assert counts[:11]==[1,1,1,3,4,12,26,87,247,941,3540]
    for n in range(2,NC):
        emax=max(sum(popc(a) for a in g)//2 for g in level[n])
        assert emax==W(n-1), (n,emax)
    print("Fact 2 is sharp: the maximum number of edges is W(n-1) =",[W(n-1) for n in range(2,NC)],"for n=2..%d  (%.1fs)"%(NC-1,time.time()-t))
    # the two independent cubicality tests agree
    cnt=0
    for n in range(2,9):
        for adj in level[n-1]:
            col=bipartition(list(adj))
            for s in candidate_sets(adj,col):
                new=[adj[u]|(((s>>u)&1)<<(n-1)) for u in range(n-1)]+[s]
                assert is_cubical(new)==is_cubical_cuts(new); cnt+=1
    print("address-backtracking test and cut-partition test agree on",cnt,"graphs with <= 8 vertices")
    # odd cycles are critical; C_5 is completely decomposable territory but not cubical
    for l in (3,5,7): assert is_critical(from_edges(l,[(i,(i+1)%l) for i in range(l)]))
    # bipartite critical graphs
    crit={5:[from_edges(5,[(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)])]}
    assert is_critical(crit[5][0])
    for n in (4,6,7): assert critical_from(level,n)==[]
    print("bipartite critical graphs: K_{2,3} (n=5) only below 8 vertices; none on 4, 6, 7 vertices")
    table={}
    for n in range(8,NC+1):
        t=time.time(); cr=[list(g) for g in critical_from(level,n)]; crit[n]=cr
        info=Counter((sum(popc(a) for a in g)//2, min(popc(a) for a in g), girth(g)) for g in cr)
        table[n]=len(cr)
        print("n=%d: %d bipartite critical graphs; (edges, min degree, girth) -> count: %s  [%.1fs]"%(n,len(cr),sorted(info.items()),time.time()-t)); sys.stdout.flush()
        assert all(min(popc(a) for a in g)==2 for g in cr)                 # question (1): a vertex of degree 2 always exists here
        assert all(sum(popc(a) for a in g)/2/n < 4/3 + 1e-9 for g in cr) or n>=13       # e/n <= 4/3 up to 12 vertices, exceeded from 13 on
        if n<=11:
            for g in cr:                                                   # second, independent verification
                assert not is_cubical_cuts(g)
                for (u,v) in edges_of(g):
                    a=list(g); a[u]&=~(1<<v); a[v]&=~(1<<u); assert is_cubical_cuts(a)
    assert [table[n] for n in range(8,13)]==[1,2,2,4,11]
    if NC>=13: assert table[13]==46 and max(sum(popc(a) for a in g)//2 for g in crit[13])==18
    if NC>=14: assert table[14]==161 and max(sum(popc(a) for a in g)//2 for g in crit[14])==20
    # how many critical graphs are T-images of smaller critical graphs
    for n in range(8,NC+1):
        if n-3 not in crit: continue
        imgs=[]
        for G in crit[n-3]:
            for site in T_sites(G):
                H=apply_T(G,*site); c=refine(H)
                if not any(isomorphic(H,c,H2,c2) for (H2,c2) in imgs): imgs.append((H,c))
        print("   n=%d: %d of %d critical graphs are T-images of critical graphs on %d vertices"%(n,len(imgs),len(crit[n]),n-3))
    print("   (with --heavy: n=13: 46 graphs, max 18 edges;  with --census14: n=14: 161 graphs, max 20 edges; every graph has a vertex of degree 2)")
    best=max((sum(popc(a) for a in g)/2/len(g),len(g)) for n in crit for g in crit[n])
    print("largest e/n among bipartite critical graphs found: %.4f at n=%d   (question (5): 4/3 = 1.3333)"%best)
    # question (5): an explicit critical graph with e/n > 4/3 (13 vertices, 18 edges), with certificates
    G13=from_edges(13,G13_EDGES); assert len(edges_of(G13))==18
    assert not is_cubical(G13) and not is_cubical_cuts(G13)               # two independent exhaustive searches
    for (u,v) in edges_of(G13):
        a=list(G13); a[u]&=~(1<<v); a[v]&=~(1<<u)
        emb=embedding_by_cuts(a); assert emb is not None and len(set(emb))==13
        for (x,y) in edges_of(a): assert sum(i!=j for i,j in zip(emb[x],emb[y]))==1      # explicit embedding checked directly
    print("question (5): the graph G13 (13 vertices, 18 edges, degrees %s) is critical: e/n = 18/13 = %.4f > 4/3"%(sorted(popc(a) for a in G13),18/13))
    sites=T_sites(G13)
    print("   it has %d sites for T, so T gives critical graphs with (18+4k)/(13+3k) > 4/3 for every k (Theorem 1)"%len(sites))
    assert sites
    # Theorem 1: the transformation T
    g=apply_T(crit[5][0],0,3,1,2); assert len(g)==8 and len(edges_of(g))==10 and is_critical(g)
    tot=0
    for n in (5,8,9,10,11):
        for G in crit[n]:
            for site in T_sites(G):
                tot+=1; assert is_critical(apply_T(G,*site))
    print("Theorem 1: T (as reconstructed: +3 vertices, +4 edges) keeps criticality at all %d sites of critical graphs with <= 11 vertices; T(K_{2,3}) is the 8-vertex critical graph"%tot)
    tot=0
    for n in (6,7,8):
        for G in level[n]:
            for site in T_sites(list(G)):
                tot+=1; assert not is_critical(apply_T(list(G),*site))
    print("Theorem 1 (converse direction): T of a cubical graph was never critical (%d sites, 6-8 vertices)"%tot)
    # theta graphs / Figure 1
    assert all(is_cubical(theta(k,3)) for k in range(2,7))
    assert is_cubical(theta(2,2)) and not is_cubical(theta(3,2))            # K_{2,3}
    th=theta(4,3); th2=list(th); th2[0]|=2; th2[1]|=1; assert is_cubical(th2)
    print("Figure 1: k paths of length 3 between two vertices are cubical for every k tested (2..6); for k>=4 the two poles must be adjacent in the cube (only 3 disjoint geodesics at distance 3)")
    # Theorem 3
    stat=Counter()
    for n in ((3,5,8,9,10) if HEAVY else (3,5,8,9)):
        Gs=crit[n] if n!=3 else [from_edges(3,[(0,1),(1,2),(0,2)])]
        for G in Gs:
            for (u,v) in edges_of(G):
                kstar=None
                for k in range(1,5):
                    H=T_k(G,u,v,k)
                    if not is_cubical(H): kstar=k; break
                assert kstar is not None and is_critical(H)
                stat[(n,kstar)]+=1
    print("Theorem 3: T_k(G) is critical exactly for k* = least k with T_k(G) not cubical;  (n, k*) -> number of edges:",sorted(stat.items()))
    print("   (heavy run, n=10: k*=1 for 1 edge, 2 for 9, 3 for 14, 4 for 2 -- all four values occur by n=10)")


# ---------------------------------------------------------------------------------------------------------------------
# 1975_02  the largest small hexagon
# ---------------------------------------------------------------------------------------------------------------------

def check_75_02():
    """area formula, x0, F6, the degree-10 polynomial, the count of diameter graphs, the octagon"""
    head("1975_02 The largest small hexagon")
    from decimal import Decimal, getcontext
    getcontext().prec = 60
    def shoelace(P):
        return abs(sum(P[i][0]*P[(i+1)%len(P)][1]-P[(i+1)%len(P)][0]*P[i][1] for i in range(len(P))))/2

    def hexagon(x):
        y=math.sqrt(1-x*x); h=y-math.sqrt(1-(x+0.5)**2)
        return [(0,0),(0.5,h),(x,y),(0,1),(-x,y),(-0.5,h)]
    def area_formula(x): return (0.5-x)*math.sqrt(1-x*x)+x*(1+math.sqrt(1-(x+0.5)**2))

    for x in (0.1,0.2,0.3,0.343771,0.4,0.45):
        P=hexagon(x)
        assert abs(shoelace(P)-area_formula(x))<1e-12, (x,shoelace(P),area_formula(x))
    # golden section maximisation
    a,b=0.0,0.5; g=(math.sqrt(5)-1)/2
    for _ in range(200):
        c=b-g*(b-a); d=a+g*(b-a)
        if area_formula(c)<area_formula(d): a=c
        else: b=d
    x0=(a+b)/2; F6=area_formula(x0)
    print("x0=%.9f F6=%.9f regular=%.9f ratio=%.5f"%(x0,F6,3*math.sqrt(3)/8,F6/(3*math.sqrt(3)/8)))
    P=hexagon(x0)
    dmax=max(math.dist(p,q) for p in P for q in P)
    print("diameter of X6:",dmax, "pairs at distance 1:",sum(1 for i in range(6) for j in range(i) if abs(math.dist(P[i],P[j])-1)<1e-9))
    Q=[11993,-78488,144464,1232,-221360,146496,21056,-30848,-3008,8192,4096]   # coefficients of x^0..x^10
    def Qval(x): return sum(c*x**i for i,c in enumerate(Q))
    # high precision: solve area'(x)=0 by Newton in Decimal
    def areaD(x):
        one=Decimal(1); half=Decimal(1)/2
        return (half-x)*(one-x*x).sqrt()+x*(one+(one-(x+half)**2).sqrt())
    def dareaD(x,h=Decimal(10)**-25): return (areaD(x+h)-areaD(x-h))/(2*h)
    lo,hi=Decimal('0.3'),Decimal('0.4')
    for _ in range(180):
        mid=(lo+hi)/2
        if dareaD(mid)>0: lo=mid
        else: hi=mid
    xD=(lo+hi)/2; FD=areaD(xD)
    print("x0 =",str(xD)[:30]," F6 =",str(FD)[:30]," Q(F6) =",Qval(FD))
    # real roots of Q near F6
    print("Q(0.674981)=",Qval(0.674981), "Q changes sign:", Qval(0.6749)*Qval(0.6750)<0)

    # irreducibility of Q over Z: factor degrees mod primes
    def polmod(a,p): 
        a=[c%p for c in a]
        while a and a[-1]==0: a.pop()
        return a
    def pmul(a,b,p):
        if not a or not b: return []
        r=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b): r[i+j]=(r[i+j]+x*y)%p
        return polmod(r,p)
    def pdivmod(a,b,p):
        a=a[:]; q=[0]*max(0,len(a)-len(b)+1); inv=pow(b[-1],p-2,p)
        while len(a)>=len(b) and a:
            c=a[-1]*inv%p; d=len(a)-len(b); q[d]=c
            for i,y in enumerate(b): a[i+d]=(a[i+d]-c*y)%p
            a=polmod(a,p)
        return polmod(q,p),a
    def pgcd(a,b,p):
        while b: a,b=b,pdivmod(a,b,p)[1]
        if a:
            inv=pow(a[-1],p-2,p); a=[c*inv%p for c in a]
        return a
    def ppowmod(base,e,mod,p):
        r=[1]; base=pdivmod(base,mod,p)[1]
        while e:
            if e&1: r=pdivmod(pmul(r,base,p),mod,p)[1]
            base=pdivmod(pmul(base,base,p),mod,p)[1]; e>>=1
        return r
    def psub(a,b,p):
        n=max(len(a),len(b)); a=a+[0]*(n-len(a)); b=b+[0]*(n-len(b))
        return polmod([(x-y)%p for x,y in zip(a,b)],p)
    def degree_pattern(f,p):
        """degrees of irreducible factors of squarefree f mod p (distinct degree factorisation)"""
        f=polmod(f,p); out=[]; x=[0,1]; h=x[:]; d=0
        while len(f)-1>=2*(d+1):
            d+=1; h=ppowmod(h,p,f,p); g=pgcd(f,psub(h,x,p),p)
            if len(g)>1:
                out+= [d]*((len(g)-1)//d); f=pdivmod(f,g,p)[0]; h=pdivmod(h,f,p)[1]
        if len(f)>1: out.append(len(f)-1)
        return sorted(out)
    def deriv(f,p): return polmod([i*c for i,c in enumerate(f)][1:],p)
    pats={}
    for p in [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]:
        f=polmod(Q,p)
        if len(f)-1<10: continue
        if len(pgcd(f,deriv(f,p),p))>1: continue
        pats[p]=degree_pattern(Q,p)
    print("factor-degree patterns of Q mod p:",pats)
    # possible degrees of a rational factor: subset sums common to all patterns
    def subsums(pat):
        s={0}
        for d in pat: s|={x+d for x in s}
        return s
    common=set(range(11))
    for p,pat in pats.items(): common&=subsums(pat)
    print("degrees of a possible factor over Q:",sorted(common))

    assert abs(x0-0.343771)<2e-6 and abs(F6-0.674981)<1e-6 and abs(Qval(FD))<Decimal(10)**-40
    assert sorted(common)==[0,10]          # Q is irreducible over the rationals
    def phi(n): return sum(1 for k in range(1,n+1) if gcd(k,n)==1)
    def formula(m):
        s=sum(phi(d)*4**(m//d) for d in range(1,m+1) if m%d==0 and d%2==1)
        assert s%(8*m)==0
        return s//(8*m)+4**(m-2)+2**(m-1)-1
    # brute force: caterpillars on N vertices = spine sequences (a_1..a_k) of leaf counts, a_1,a_k>=1 (k>=2), up to reversal; N=1,2 special
    def caterpillars(N):
        if N<=2: return 1
        seen=set()
        # spine = vertices of degree >=2 (a path with k>=1 vertices); leaves attached: end spine vertices have >=1 leaf
        for k in range(1,N):
            L=N-k
            if k==1:
                if L>=2: seen.add((L,))
                continue
            def rec(i,rem,cur):
                if i==k:
                    if rem==0 and cur[0]>=1 and cur[-1]>=1:
                        t=tuple(cur); seen.add(min(t,t[::-1]))
                    return
                for a in range(rem+1): rec(i+1,rem-a,cur+[a])
            rec(0,L,[])
        return len(seen)
    def odd_cycles_with_leaves(N):
        seen=set()
        for l in range(3,N+1,2):
            L=N-l
            def rec(i,rem,cur):
                if i==l:
                    if rem==0:
                        t=tuple(cur)
                        c=min(min(t[j:]+t[:j] for j in range(l)), min((t[::-1])[j:]+(t[::-1])[:j] for j in range(l)))
                        seen.add((l,c))
                    return
                for a in range(rem+1): rec(i+1,rem-a,cur+[a])
            rec(0,L,[])
        return len(seen)
    for m in range(2,7):
        N=2*m; c=caterpillars(N); u=odd_cycles_with_leaves(N)
        print("m=%d: caterpillars %d (2^(N-4)+2^(m-2) = %d), odd cycles with pendant edges %d, total %d, formula %d"%(m,c,2**(N-4)+2**(m-2),u,c+u,formula(m)))
        assert c+u==formula(m)

    # octagon: symmetric configuration, diameter graph = 7-cycle plus a pendant edge
    def hull_area(P):
        P=sorted(set(P))
        def cross(o,a,b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
        lo=[]
        for p in P:
            while len(lo)>=2 and cross(lo[-2],lo[-1],p)<=0: lo.pop()
            lo.append(p)
        up=[]
        for p in reversed(P):
            while len(up)>=2 and cross(up[-2],up[-1],p)<=0: up.pop()
            up.append(p)
        H=lo[:-1]+up[:-1]
        return abs(sum(H[i][0]*H[(i+1)%len(H)][1]-H[(i+1)%len(H)][0]*H[i][1] for i in range(len(H))))/2
    def octagon(a,b,sign):
        P1=(math.cos(a),math.sin(a)); P2=(P1[0]+math.cos(b),P1[1]+math.sin(b))
        t=1-(0.5-P2[0])**2
        if t<0: return None
        P3=(0.5,P2[1]+sign*math.sqrt(t))
        pts=[(0,0),(0,1),P1,P2,P3,(-P1[0],P1[1]),(-P2[0],P2[1]),(-P3[0],P3[1])]
        return pts
    def value(a,b,sign):
        pts=octagon(a,b,sign)
        if pts is None: return -1
        if max(math.dist(p,q) for p in pts for q in pts)>1+1e-12: return -1
        return hull_area(pts)
    best=(-1,)
    for sign in (1,-1):
        for i in range(1,200):
            a=math.pi*i/400
            for j in range(1,400):
                b=math.pi+ math.pi*j/400
                v=value(a,b,sign)
                if v>best[0]: best=(v,a,b,sign)
    v,a,b,sign=best; step=math.pi/400
    for it in range(200):
        improved=False
        for da in (-step,0,step):
            for db in (-step,0,step):
                w=value(a+da,b+db,sign)
                if w>v: v,a,b=w,a+da,b+db; improved=True
        if not improved: step/=2
    reg8=2*math.sqrt(2)*0.25          # regular octagon inscribed in a circle of diameter 1
    print("octagon, diameter graph = 7-cycle + pendant edge (the 1975_02 conjecture), symmetric: area %.6f; regular octagon of diameter 1: %.6f"%(v,reg8))
    assert abs(v-0.726868)<2e-5
    pts=octagon(a,b,sign)
    print("unit distances:",sum(1 for i in range(8) for j in range(i) if abs(math.dist(pts[i],pts[j])-1)<1e-7))


# ---------------------------------------------------------------------------------------------------------------------
# 1975_03  prime factors of C(2n,n)
# ---------------------------------------------------------------------------------------------------------------------

def check_75_03():
    """Kummer criterion, g(n), f(n) and c0, Table 1, equal prime sets, heuristics"""
    head("1975_03 On the prime factors of C(2n,n)")
    def digits(n,b):
        d=[]
        while n: d.append(n%b); n//=b
        return d
    def divides_central(p,n):   # p | C(2n,n) iff some base-p digit of n is >= p/2  (Kummer)
        while n:
            if 2*(n%p)>=p: return True
            n//=p
        return False
    # Fact (1) against direct computation
    for p in (3,5,7,11,13):
        for n in range(1,400):
            assert (comb(2*n,n)%p==0)==divides_central(p,n)
    print("Fact (1) verified for p<=13, n<400")
    # g(n): smallest odd prime factor of C(2n,n)
    PR=[q for q in range(3,60) if all(q%d for d in range(2,q))]
    def g(n):
        for p in PR:
            if divides_central(p,n): return p
        return None
    # enumerate n <= LIM with base-3 digits in {0,1}
    def good3(LIM):
        out=[0]; pw=1
        while pw<=LIM:
            out+= [x+pw for x in out if x+pw<=LIM]; pw*=3
        return sorted(out)
    LIM=10**7
    c3=good3(LIM)
    c357=[n for n in c3 if n>0 and not divides_central(5,n) and not divides_central(7,n)]
    print("n <= 10^7 with (C(2n,n),105)=1:",c357)
    print("their g:",[(n,g(n)) for n in c357])
    first13=min(n for n in c357 if n>1 and g(n)>=13)
    print("least n>1 with g(n)>=13:",first13, " max g(n) for 1<n<=10^7:",max(g(n) for n in c357 if n>1))
    assert first13==3160 and g(3160)==13
    assert all(g(n)<=13 for n in c357 if n>1)
    # further: up to 3^19
    LIM2=3**19
    c=[n for n in good3(LIM2) if n>LIM and not divides_central(5,n) and not divides_central(7,n)]
    print("more n up to 3^19 =",LIM2,":",c,[g(n) for n in c])
    # heuristic exponents
    def expo(ps): return 1+sum(math.log(((p+1)//2)/p)/math.log(p) for p in ps)
    print("heuristic exponents: {3,5}:%.4f {3,7}:%.4f {5,7}:%.4f {3,5,7}:%.4f {3,5,7,11}:%.4f {3,5,7,11,13}:%.4f"%(expo([3,5]),expo([3,7]),expo([5,7]),expo([3,5,7]),expo([3,5,7,11]),expo([3,5,7,11,13])))
    # c0
    c0=sum(math.log(k)/2**k for k in range(2,200)); c0b=sum(math.log(1+1/r)/2**r for r in range(1,200))
    print("c0 = %.10f = %.10f"%(c0,c0b))
    # f(n) = sum of 1/p over primes p<=n not dividing C(2n,n); mean and extremes
    N=20000 if HEAVY else 6000
    sieve=bytearray([1])*(N+1); sieve[0]=sieve[1]=0
    for i in range(2,int(N**.5)+1):
        if sieve[i]: sieve[i*i::i]=bytearray(len(sieve[i*i::i]))
    primes=[i for i in range(2,N+1) if sieve[i]]
    tot=0.0; tot2=0.0; mx=(0,0); means={}
    for n in range(1,N+1):
        f=0.0
        for p in primes:
            if p>n: break
            if not divides_central(p,n): f+=1.0/p
        tot+=f; tot2+=f*f
        if f>mx[0]: mx=(f,n)
        if n in (100,1000,3000,6000,10000,20000): means[n]=(tot/n,tot2/n)
    print("mean of f, f^2 up to x:",{k:(round(a,4),round(b,4)) for k,(a,b) in means.items()}," c0^2=%.4f"%(c0*c0)," max f(n) for n<=%d: %.4f at n=%d"%(N,mx[0],mx[1]))
    # conjecture sum* 1/p ~ (1/2) log log n : primes p<=n with n mod p > p/2
    for n in ((10**3,10**4,10**5,10**6) if HEAVY else (10**3,10**4,10**5)):
        s=0.0; t=0.0
        sv=bytearray([1])*(n+1); sv[0]=sv[1]=0
        for i in range(2,int(n**.5)+1):
            if sv[i]: sv[i*i::i]=bytearray(len(sv[i*i::i]))
        for p in range(2,n+1):
            if sv[p]:
                t+=1.0/p
                if 2*(n%p)>p: s+=1.0/p
        print("n=%d: sum* 1/p = %.4f, (1/2) log log n = %.4f, sum_{p<=n} 1/p = %.4f"%(n,s,0.5*math.log(math.log(n)),t))
    # same prime divisors
    def primeset(n):
        return frozenset(p for p in primes if p<=2*n and divides_central(p,n)) if True else None
    def pset(n):
        out=[]
        for p in primes:
            if p>2*n: break
            if p>n: out.append(p)                    # n < p <= 2n divides exactly once
            elif divides_central(p,n): out.append(p)
        return frozenset(out)
    assert pset(87)==pset(88) and pset(607)==pset(608)
    same=[n for n in range(1,3000) if pset(n)==pset(n+1)]
    print("n < 3000 with C(2n,n), C(2n+2,n+1) having the same prime divisors:",same)
    # A(n): least integer not dividing C(2n,n)
    def A(n):
        c=comb(2*n,n); k=2
        while c%k==0: k+=1
        return k
    tab=[A(n) for n in range(1,101)]
    def pp(k):
        for p in range(2,k+1):
            if k%p==0:
                e=0
                while k%p==0: k//=p; e+=1
                assert k==1
                return (p,e)
    printed="""3 4 3 3 5 5 5 4 3 3 5 3 3 7 7 4 7 8 9 8
    7 7 7 7 5 5 3 3 9 3 3 4 8 8 5 3 3 9 3 3
    13 13 13 11 11 11 11 8 7 5 5 5 13 9 5 5 5 7 7 5
    5 5 7 4 7 7 9 8 13 7 7 7 7 16 17 16 19 13 13 8
    3 3 9 3 3 17 9 9 17 3 3 9 3 3 19 8 16 7 7 7"""
    printed=[int(x) for x in printed.split()]
    diff=[(n+1,printed[n],tab[n]) for n in range(100) if printed[n]!=tab[n]]
    print("Table 1 computed:",tab)
    print("differences (n, printed, computed):",diff)
    # Balakran: (n+1)^2 | C(2n,n)
    print("n<=2000 with (n+1)^2 | C(2n,n):",[n for n in range(1,2001) if comb(2*n,n)%((n+1)**2)==0][:20])
    print("n<=3000 with (2n)!/((n+2)!)^2 integral:",[n for n in range(1,3001) if (math.factorial(2*n))%(math.factorial(n+2)**2)==0][:10])

    assert c357==[1,10,756,757,3160,3186,3187,3250,7560,7561,7651,20007] and c==[59548377,59548401]
    # pairs C(2m,m), C(2n,n) with the same prime divisors: all pairs below 6200 are consecutive
    N2=6200; sv2=bytearray([1])*(2*N2+3); sv2[0]=sv2[1]=0
    for i in range(2,int((2*N2+2)**.5)+1):
        if sv2[i]: sv2[i*i::i]=bytearray(len(sv2[i*i::i]))
    primes2=[i for i in range(2,2*N2+3) if sv2[i]]
    groups=defaultdict(list)
    for n in range(1,N2):
        key=[]
        for p in primes2:
            if p>2*n: break
            if p>n or divides_central(p,n): key.append(p)
        groups[frozenset(key)].append(n)
    gs=sorted(v for v in groups.values() if len(v)>1)
    assert all(len(v)==2 and v[1]==v[0]+1 for v in gs) and len(gs)==47
    print("pairs of central binomials with equal prime sets, indices < 6200: %d, all consecutive; counts below 1000..6000: %s"%(len(gs),[sum(1 for v in gs if v[0]<x) for x in (1000,2000,3000,4000,5000,6000)]))
    assert diff==[] and same[:5]==[87,199,237,467,607]
    # Theorem 4 (direction of c(alpha)): fraction of m <= n^alpha that do NOT divide C(2n,n)
    def carries(n,p):
        c=0; carry=0
        while n or carry:
            d=n%p; n//=p
            if 2*d+carry>=p: carry=1; c+=1
            else: carry=0
        return c
    for n,p in ((87,3),(607,5),(3160,7),(10**6+3,11)): 
        e=0; cc=comb(2*n,n)
        while cc%p==0: cc//=p; e+=1
        assert e==carries(n,p)                                         # Kummer: exponent = number of carries
    def frac_nondividing(n,M):
        spf=list(range(M+1))
        for i in range(2,int(M**.5)+1):
            if spf[i]==i:
                for j in range(i*i,M+1,i):
                    if spf[j]==j: spf[j]=i
        expo={}; bad=0
        for m in range(2,M+1):
            x=m; ok=True
            while x>1:
                q=spf[x]; a=0
                while x%q==0: x//=q; a+=1
                if q not in expo: expo[q]=carries(n,q)
                if expo[q]<a: ok=False; break
            bad+=not ok
        return bad/M
    random.seed(8); res={}
    for alpha in (1/8,1/6,1/4,1/3):
        fr=[]
        for _ in range(4):
            n=random.randrange(10**11,10**12); fr.append(frac_nondividing(n,int(n**alpha)))
        res[round(alpha,3)]=round(sum(fr)/len(fr),3)
    print("Theorem 4: n ~ 10^12, fraction of m <= n^alpha NOT dividing C(2n,n):",res,"-> the non-divisors are rare for small alpha (c(alpha) -> 0, not 1)")
    assert all(v<0.15 for v in res.values())


# ---------------------------------------------------------------------------------------------------------------------
# 1975_04  resource-constrained scheduling: Examples 3, 4, 5 and Theorem 3
# ---------------------------------------------------------------------------------------------------------------------

def check_75_04():
    """exact simulation of the paper's worst-case examples"""
    head("1975_04 Bounds for multiprocessor scheduling with resource constraints")
    random.seed(8)
    def list_schedule(n, tau, res, order, prec=None):
        """Resource-constrained list scheduling (Garey-Graham model).  n processors; tau[j] length; res[j] tuple of resource
        needs (each resource available in amount 1); order = priority list.  Returns the finishing time."""
        prec=prec or {}
        done={}; running={}; t=F(0); s=len(next(iter(res.values())))
        remaining=list(order)
        while remaining or running:
            started=True
            while started:
                started=False
                if len(running)<n:
                    use=[sum(res[j][i] for j in running) for i in range(s)]
                    for j in remaining:
                        if all(p in done for p in prec.get(j,())) and all(use[i]+res[j][i]<=1 for i in range(s)):
                            running[j]=t+tau[j]; remaining.remove(j); started=True; break
            t=min(running.values())
            for j in [j for j in running if running[j]==t]:
                done[j]=t; del running[j]
        return t
    def example3(n,s):
        assert 2<=n<=s+1
        tau={'T0':F(1)}; res={'T0':tuple(F(1,2*n) for i in range(1,s+1))}
        for j in range(1,n):
            for nm in ('T%d'%j,"T'%d"%j):
                tau[nm]=F(1,2); res[nm]=tuple(F(1,2) if i==j else F(1,2*n) for i in range(1,s+1))
        L=[x for j in range(1,n) for x in ('T%d'%j,"T'%d"%j)]+['T0']
        L2=['T0']+['T%d'%j for j in range(1,n)]+["T'%d"%j for j in range(1,n)]
        return tau,res,L,L2
    for (n,s) in [(2,1),(2,3),(3,2),(4,3),(5,4),(5,6)]:
        tau,res,L,L2=example3(n,s)
        w,w2=list_schedule(n,tau,res,L),list_schedule(n,tau,res,L2)
        assert w==F(n+1,2) and w2==1, (n,s,w,w2)
    print("1975_04 Example 3: omega=(n+1)/2, omega'=1 for (n,s) in (2,1),(2,3),(3,2),(4,3),(5,4),(5,6)")
    def example4(n,s,k,eps):
        assert s+1<n<=2*s+1
        e={i:eps*F(n-1)**(i-2*k) for i in range(1,2*k+1)}
        tau={'T0':F(2*k)}; res={'T0':tuple(e[1] for _ in range(s))}
        for i in range(1,n):
            for j in range(1,k+1):
                tau[('T',i,j)]=F(1); tau[("T'",i,j)]=F(1)
                res[('T',i,j)]=tuple((1-(n-1)*e[2*j-1]) if l==i else e[2*j-1] for l in range(1,s+1))
                res[("T'",i,j)]=tuple((1-(n-1)*e[2*j]) if l==i-s else e[2*j] for l in range(1,s+1))
        L=[]
        for i in range(1,k+1):
            for j in range(1,s+1): L+=[('T',j,i),("T'",j,i)]
        for i in range(1,k):
            for j in range(1,n-s): L+=[("T'",s+j,i),('T',s+j,i+1)]
        L+=['T0']+[('T',s+j,1) for j in range(1,n-s)]+[("T'",s+j,k) for j in range(1,n-s)]
        L2=['T0']
        for i in range(1,k+1):
            L2+=[('T',j,i) for j in range(1,n)]+[("T'",j,i) for j in range(1,n)]
        assert sorted(map(str,L))==sorted(map(str,tau)) and sorted(map(str,L2))==sorted(map(str,tau))
        return tau,res,L,L2
    for (n,s,k) in [(4,2,2),(5,2,2),(5,2,3),(5,3,2),(6,3,3),(7,3,2)]:
        tau,res,L,L2=example4(n,s,k,F(1,10*n))
        w,w2=list_schedule(n,tau,res,L),list_schedule(n,tau,res,L2)
        assert w==k*(n+1)-(n-s-1) and w2==2*k, (n,s,k,w,w2)
        assert w/w2<=F(n+1,2)
    print("1975_04 Example 4: omega=k(n+1)-(n-s-1), omega'=2k for (n,s,k) in (4,2,2),(5,2,2),(5,2,3),(5,3,2),(6,3,3),(7,3,2)")
    def example5(n,s,kp,eps):
        assert n>2*s+1
        k=kp*n
        e={i:eps*F(n-1)**(i-k) for i in range(1,k+1)}
        tau={'T0':F(k)}; res={'T0':tuple(e[1] for _ in range(s))}
        for i in range(1,n):
            for j in range(1,k+1):
                tau[(i,j)]=F(1); res[(i,j)]=tuple((1-(n-1)*e[j]) if l==i else e[j] for l in range(1,s+1))
        L=[]
        for i in range(1,n-2*s): L+=[(2*s+i,j) for j in range(1,k+1)]
        for i in range(1,s+1):
            for j in range(1,k): L+=[(i,j),(s+i,j+1)]
        L+=['T0']+[(s+i,1) for i in range(1,s+1)]+[(i,k) for i in range(1,s+1)]
        L2=['T0']+[(i,j) for j in range(1,k+1) for i in range(1,n)]
        assert sorted(map(str,L))==sorted(map(str,tau)) and sorted(map(str,L2))==sorted(map(str,tau))
        return tau,res,L,L2,k
    for (n,s,kp) in [(4,1,1),(5,1,1),(4,1,2),(6,2,1),(7,2,1),(8,3,1)]:
        tau,res,L,L2,k=example5(n,s,kp,F(1,10*n))
        w,w2=list_schedule(n,tau,res,L),list_schedule(n,tau,res,L2)
        assert w==(s+2)*kp*n-(2*s+1)*kp-s and w2==k, (n,s,kp,w,w2)
        assert w/w2<s+2-F(2*s+1,n)
    print("1975_04 Example 5: omega=(s+2)k'n-(2s+1)k'-s, omega'=k'n for (n,s,k') in (4,1,1),(5,1,1),(4,1,2),(6,2,1),(7,2,1),(8,3,1)")
    # Theorem 3 on random small instances (no precedence): all lists
    worst={}
    for trial in range(300):
        r=random.choice([4,5]); n=random.choice([2,3]); s=random.choice([1,2])
        tau={j:F(random.randint(1,4)) for j in range(r)}
        res={j:tuple(F(random.randint(0,6),6) for _ in range(s)) for j in range(r)}
        times=[list_schedule(n,tau,res,list(p)) for p in itertools.permutations(range(r))]
        ratio=max(times)/min(times); bound=min(F(n+1,2),s+2-F(2*s+1,n))
        assert ratio<=bound, (n,s,tau,res,ratio)
        worst[(n,s)]=max(worst.get((n,s),0),ratio)
    print("1975_04 Theorem 3 on 300 random instances (4-5 tasks, all lists): worst ratios",{k:str(v) for k,v in sorted(worst.items())},"bounds",{(n,s):str(min(F(n+1,2),s+2-F(2*s+1,n))) for (n,s) in sorted(worst)})
    for s in range(1,6):
        n=2*s+1; assert F(n+1,2)==s+2-F(2*s+1,n)==s+1
    print("1975_04: the two bounds of Theorem 3 cross at n=2s+1 (both s+1); for n>2s+1 the bound s+2-(2s+1)/n exceeds the unlimited-processor bound s+1")


# ---------------------------------------------------------------------------------------------------------------------
# 1975_05, 1975_06, 1975_07, 1976_01
# ---------------------------------------------------------------------------------------------------------------------

def check_75_05_to_76_01():
    """difference-set colourings; packing exponents; dense-path lemma; NP-geometry arithmetic"""
    head("1975_05 multicolour Ramsey numbers / 1975_06 packing squares / 1975_07 dense long paths / 1976_01 NP-complete geometric problems")
    random.seed(8)
    # ---------------- 1975_05: difference-set colourings without monochromatic C4
    def difference_set(q):
        """a perfect difference set mod q^2+q+1 with q+1 elements, by search (q small)"""
        n=q*q+q+1
        def rec(cur,diffs,start):
            if len(cur)==q+1: return cur
            for x in range(start,n):
                nd=set()
                ok=True
                for y in cur:
                    for d in ((x-y)%n,(y-x)%n):
                        if d in diffs or d in nd: ok=False; break
                        nd.add(d)
                    if not ok: break
                if ok:
                    r=rec(cur+[x],diffs|nd,x+1)
                    if r: return r
            return None
        return rec([0,1],{1,n-1},2)
    def has_mono_c4(n,col,k):
        for c in range(k):
            adj=[set(j for j in range(n) if j!=i and col[i][j]==c) for i in range(n)]
            for i in range(n):
                for j in range(i):
                    if len(adj[i]&adj[j])>=2: return True
        return False
    for q in (2,3,4,5,7,8):
        k=q+1; n=k*k-k+1; D=difference_set(q); assert len(D)==k
        assert sorted((a-b)%n for a in D for b in D if a!=b)==list(range(1,n))
        Dset=set(D); col=[[None]*n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i!=j:
                    ts=[t for t in range(k) if (i+j+D[t])%n in Dset]
                    assert ts, "every pair gets a colour"
                    col[i][j]=ts[0]
        assert all(col[i][j]==col[j][i] for i in range(n) for j in range(n) if i!=j)
        assert not has_mono_c4(n,col,k)
        print("1975_05 Thm 3: k=%d colours on K_%d (difference set %s): no monochromatic C4; upper bound k^2+k+1=%d"%(k,n,D,k*k+k+1))
    # 3-colouring of K_10 without monochromatic C4 (shows k^2-k+1 = 7 is far from r(C4;3) = 11)
    def c4_count(n,col,k):
        tot=0
        for c in range(k):
            for i in range(n):
                for j in range(i):
                    m=sum(1 for x in range(n) if x!=i and x!=j and col[i][x]==c and col[j][x]==c)
                    tot+=m*(m-1)//2
        return tot
    def search(n,k,tries=200):
        for _ in range(tries):
            col=[[0]*n for _ in range(n)]
            for i in range(n):
                for j in range(i): col[i][j]=col[j][i]=random.randrange(k)
            cur=c4_count(n,col,k)
            for step in range(4000):
                if cur==0: return col
                i=random.randrange(n); j=random.randrange(n)
                if i==j: continue
                old=col[i][j]; new=random.randrange(k)
                if new==old: continue
                col[i][j]=col[j][i]=new; c2=c4_count(n,col,k)
                if c2<=cur or random.random()<0.02: cur=c2
                else: col[i][j]=col[j][i]=old
        return None
    col=search(10,3)
    print("1975_05: 3-colouring of K_10 with no monochromatic C4 found:", col is not None)
    if col: print("     rows:", ["".join(str(col[i][j]) if i!=j else "-" for j in range(10)) for i in range(10)])
    col5=search(5,2); print("1975_05: 2-colouring of K_5 without monochromatic C4:", col5 is not None)
    # the elementary inequality in the proof of Theorem 1
    for k in range(2,60):
        for s in range(2,8):
            assert k**(1/s)*(k+k**(1/s))**(s-1) >= k+1
    # stars
    def rstar(t,k): return k*(t-1)+1 if (k%2==0 and t%2==0) else k*(t-1)+2
    print("r(K_{1,t};k) for t,k<=4:",[[rstar(t,k) for k in range(1,5)] for t in range(1,5)])
    # Theorem 4 formula vs. the counting condition
    def thm4(s,t,k): return (2*math.pi*math.sqrt(s*t))**(1/(s+t))*((s+t)/math.e**2)*k**((s*t-1)/(s+t))
    for (s,t,k) in [(2,2,10),(2,3,10),(3,3,10),(3,3,100),(4,4,50),(5,7,20)]:
        n=int(thm4(s,t,k))
        lhs=math.comb(n,s+t)*math.comb(s+t,s)*k**(1-s*t)   # bad colourings / all colourings
        print("  Thm 4 (s,t,k)=%s: n=%d, fraction of bad colourings <= %.3g"%((s,t,k),n,lhs)); assert lhs<1
    # ---------------- 1975_06: exponents
    b,c,d=F(8,11),F(4,11),F(2,11)
    terms=[1-b/2, b-d/2, b-c+3*d/2, c+d]
    print("1975_06 waste exponents with beta=a^(8/11), m=a^(4/11), D=a^(2/11):",terms); assert max(terms)==F(7,11)
    # two-level optimum: minimise max(1-b/2, b-d/2, b-c+3d/2, c+d) with c=b/2
    best=min(((max(1-F(i,220)/2, F(i,220)-F(j,220)/2, F(i,220)/2+3*F(j,220)/2, F(i,220)/2+F(j,220)),F(i,220),F(j,220)) for i in range(1,220) for j in range(1,220)))
    print("   grid optimum (exponent, b, d):",best)
    # tilt angle: (n+1)cos(theta)+sin(theta)=beta
    for beta in (50.3,500.7,5000.2):
        n=int(beta); lo,hi=0.0,0.5
        for _ in range(100):
            mid=(lo+hi)/2
            if (n+1)*math.cos(mid)+math.sin(mid)>beta: lo=mid
            else: hi=mid
        print("   beta=%.1f: theta=%.5f, sqrt(2(n+1-beta)/(n+1))=%.5f, theta*sqrt(beta)=%.3f"%(beta,lo,math.sqrt(2*(n+1-beta)/(n+1)),lo*math.sqrt(beta)))
    # ---------------- 1975_07
    for delta in (0.5,0.25,0.1):
        d=1
        while (1-delta)**(delta*d)>=0.25: d+=1
        print("1975_07 lemma: delta=%.2f: d=%d random neighbours per vertex suffice in the union bound ((1-delta)^(delta d)<1/4)"%(delta,d))
    def lemma_holds(t,m,nb):
        """no X, X' of size m without an edge:  for every m-subset X of A, |A' minus N(X)| < m"""
        for X in itertools.combinations(range(t),m):
            N=0
            for a in X: N|=nb[a]
            if t-bin(N).count("1")>=m: return False
        return True
    t,m,dd=16,5,6; ok=0
    for trial in range(20):
        nb=[sum(1<<x for x in random.sample(range(t),dd)) for _ in range(t)]
        ok+=lemma_holds(t,m,nb)
    print("1975_07 lemma, t=16, |X|=|X'|=5, d=6 random neighbours: property (iii) holds in %d of 20 samples (%d edges vs 256)"%(ok,t*dd))
    for e in [x/20 for x in range(1,200)]:
        c=18*(e+1/e)
        assert e*c/(2+e) > 3*(1+e)
    print("1975_07 Thm 4: c > 18(eps+1/eps) implies eps*c/(2+eps) > 3(1+eps)  (checked for eps in (0,10))")
    # ---------------- 1976_01 arithmetic
    for n in range(1,8):
        for t in range(n,12):
            for q in (1, 3*n, 3*n*t-1, 9*n*t-3*t):
                K=162*n*n*t*t+96*n*n*t+10*n*t
                L_minus_T0=54*q*n*t+96*n*n*t-9*n
                # T*: n junctions (96nt), 3n warped crossovers (54nt-3), q-3n standard ones (54nt)
                assert n*96*n*t+3*n*(54*n*t-3)+(q-3*n)*54*n*t==L_minus_T0
                # Claim 2.3 lower bound
                lb=(2*q-2)*F(54*n*t-3,2)+(3*n+2)*32*n*t
                assert lb==54*q*n*t+96*n*n*t+10*n*t-3*q+3
                # TSP bounds (4.2)
                assert 108*n*t*t+276*n*t*q+60*n*t*q-6*n+108*n*n*t==108*n*t*t+336*n*t*q+108*n*n*t-6*n
                assert 72*n*t*t+252*n*t*q+60*n*t*q-6*n+108*n*n*t==72*n*t*t+312*n*t*q+108*n*n*t-6*n
    fam=[[1,2,3],[2,4,5],[1,2,6]]; n,t=2,3; q=sum(sum(f) for f in fam)
    K=162*n*n*t*t+96*n*n*t+10*n*t
    print("1976_01: Figure 6 example: q=%d crossovers, 3nt=%d; (2.3) bound 54qnt+96n^2t-9n=%d vs K=%d; max possible q=(9n-3)t=%d"%(q,3*n*t,54*q*n*t+96*n*n*t-9*n,K,(9*n-3)*t))
    assert q>3*n*t and 54*q*n*t+96*n*n*t-9*n>K
    # with q<=(9n-3)t the inequality of Claim 2.3 as printed needs 3q < 10nt+9n+3; counting only the 3t warped crossovers repairs it
    for n in range(1,10):
        for t in range(n,15):
            q=(9*n-3)*t
            assert (2*q-2)*27*n*t - F(3,2)*2*3*t + (3*n+2)*32*n*t > 54*q*n*t+96*n*n*t-9*n     # repaired bound
    print("1976_01: repaired Claim 2.3 inequality (only 3t crossovers are warped) holds for all q <= (9n-3)t, n<10, t<15")
    print("1976_01: Steiner lengths: 3 points at mutual distance 1: %.4f (sqrt3); unit square: %.4f (1+sqrt3); per connection %.4f, %.4f"%(math.sqrt(3),1+math.sqrt(3),math.sqrt(3)/2,(1+math.sqrt(3))/3))
    # sums of square roots: closest distinct sums of two square roots of integers <= N
    N=60; vals=sorted((math.sqrt(a)+math.sqrt(b),a,b) for a in range(1,N+1) for b in range(a,N+1))
    best=min(((vals[i+1][0]-vals[i][0]),vals[i][1:],vals[i+1][1:]) for i in range(len(vals)-1) if vals[i+1][0]-vals[i][0]>1e-12)
    print("1976_01: smallest positive |sqrt a+sqrt b-sqrt c-sqrt d| with entries <= %d: %.3e for %s, %s"%(N,best[0],best[1],best[2]))


# ---------------------------------------------------------------------------------------------------------------------
# 1976_02  graphs and trees containing all small trees
# ---------------------------------------------------------------------------------------------------------------------

def canon_rooted(adj, r, p=-1):
    return "(" + "".join(sorted(canon_rooted(adj,c,r) for c in adj[r] if c!=p)) + ")"
def centers(adj):
    n=len(adj); deg=[len(a) for a in adj]; rem=n; leaves=[v for v in range(n) if deg[v]<=1]; removed=[False]*n
    while rem>2:
        new=[]
        for v in leaves:
            removed[v]=True; rem-=1
            for u in adj[v]:
                if not removed[u]:
                    deg[u]-=1
                    if deg[u]==1: new.append(u)
        leaves=new
    return [v for v in range(n) if not removed[v]]
def canon(adj):
    return min(canon_rooted(adj,c) for c in centers(adj))
def all_trees(nmax):
    """trees[n] = list of adjacency lists of all trees on n vertices up to isomorphism"""
    trees={1:[[[]]]}
    for n in range(2,nmax+1):
        seen={}
        for t in trees[n-1]:
            for v in range(n-1):
                a=[list(x) for x in t]; a[v].append(n-1); a.append([v])
                c=canon(a)
                if c not in seen: seen[c]=a
        trees[n]=list(seen.values())
    return trees
def contains(T, S):
    """does tree T contain tree S as a subgraph?  backtracking embedding along a BFS order of S"""
    ns=len(S); nt=len(T)
    if ns>nt: return False
    degT=[len(a) for a in T]; degS=[len(a) for a in S]
    if sorted(degS,reverse=True)[0]>max(degT): return False
    # order S by BFS from a vertex of max degree
    r=max(range(ns), key=lambda v: degS[v]); order=[r]; par={r:-1}
    for v in order:
        for u in S[v]:
            if u not in par: par[u]=v; order.append(u)
    img=[-1]*ns; used=[False]*nt
    def rec(i):
        if i==ns: return True
        v=order[i]; p=par[v]
        cands=range(nt) if p<0 else T[img[p]]
        for x in cands:
            if used[x] or degT[x]<degS[v]: continue
            img[v]=x; used[x]=True
            if rec(i+1): return True
            used[x]=False
        img[v]=-1
        return False
    return rec(0)
def universal(T, targets):
    return all(contains(T,S) for S in targets)

def planted(n, memo={}):
    """Gbar(n): rooted tree (root of degree 1) containing every planted tree with n edges.  Returns child-list form:
    a rooted tree is the list of its root's subtrees."""
    if n==0: return []
    if n not in memo:
        inner=[]
        for k in range(1,n):
            inner+=planted((n-1)//k)
        memo[n]=[inner]              # root -- child, child carries the glued Gbar((n-1)/k)
    return memo[n]
def G(n):
    t=planted((n+1)//2)[:]
    for k in range(2,n+1): t+=planted(n//k)
    return t
def to_adj(t):
    adj=[[]]
    def rec(node,v):
        for sub in node:
            u=len(adj); adj.append([v]); adj[v].append(u); rec(sub,u)
    rec(t,0); return adj
def size(t): return sum(1+size(s) for s in t)
EB=[0,1]
def ebar(n):
    """edges of Gbar(n): 1 + sum_{k=1}^{n-1} ebar(floor((n-1)/k)), computed bottom-up with divisor blocks"""
    while len(EB)<=n:
        m=len(EB)-1; tot=1; k=1
        while k<=m-0 and k<m+1 and k<=m:
            q=m//k
            if q==0: break
            k2=min(m//q, m)          # last k with the same quotient
            hi=min(k2, m-0)
            cnt=min(hi, m)-k+1
            tot+=cnt*EB[q]; k=k2+1
        # the sum runs over k=1..m (= n-1 with n=m+1); terms with floor(m/k)=0 vanish
        EB.append(tot)
    return EB[n]
def eG(n): return ebar((n+1)//2)+sum(ebar(n//k) for k in range(2,n+1))
fbar=lambda x: math.exp(math.log(x)**2/(2*math.log(2)))


def Gwp(w,p):
    """the graph G_{w,p} of Theorem 1: K_{w+1} joined completely to two copies of G_{w,p-1}; adjacency sets"""
    if p==0: return [set(range(w+1))-{i} for i in range(w+1)]
    H=Gwp(w,p-1); m=len(H); adj=[set() for _ in range(w+1+2*m)]
    for i in range(w+1): adj[i]=set(range(w+1+2*m))-{i}
    for c in range(2):
        off=w+1+c*m
        for v in range(m): adj[off+v]={off+u for u in H[v]}|set(range(w+1))
    return adj

def check_76_02():
    head("1976_02 On graphs which contain all small trees, II (Chung-Graham-Pippenger)")
    NV = 18 if HEAVY else 14
    t=time.time(); TR=all_trees(NV)
    print("number of trees on 1..%d vertices:"%NV,[len(TR[n]) for n in range(1,NV+1)],"(%.1fs)"%(time.time()-t))
    assert [len(TR[n]) for n in range(1,15)]==[1,1,1,2,3,6,11,23,47,106,235,551,1301,3159]
    printed=[1,2,4,6,9,13,17]                     # Table 1
    for n in range(1,(8 if HEAVY else 7)):
        targets=sorted(TR[n+1], key=lambda S:-max(len(a) for a in S)); t=time.time()
        for m in range(n,NV):
            cnt=sum(1 for T in TR[m+1] if universal(T,targets))
            if cnt: break
        print("s_T(T_%d) = %d  (%d optimal trees; exhaustive over all trees with fewer edges)  %.1fs"%(n,m,cnt,time.time()-t)); sys.stdout.flush()
        assert m==printed[n-1]
    print("   (n=7 needs --heavy: s_T(T_7)=17 with 51 optimal trees)")
    # the recursive construction of Theorem 2 with integer rounding
    print("edges of the planted tree Gbar(n), n=1..12:",[ebar(n) for n in range(1,13)])
    print("edges of G(n) = Gbar(ceil(n/2)) + sum_{k>=2} Gbar(floor(n/k)), n=1..16:",[eG(n) for n in range(1,17)])
    assert [eG(n) for n in range(1,8)]==printed
    for n in range(1,(11 if HEAVY else 10)):
        A=to_adj(G(n)); assert len(A)-1==eG(n) and universal(A,TR[n+1])
    print("G(n) contains every tree with n edges for n <= %d, and |G(n)| equals the exact optimum of Table 1 for n <= 7"%(10 if HEAVY else 9))
    bound=lambda n: 2*math.sqrt(2)/n*fbar(n)
    for n in (3,5,7,8,11,12,16,32,64,128,1024,4096):
        print("   n=%d: |G(n)|=%d; Theorem 2's expression (2 sqrt2/n) exp(log^2 n/(2 log 2)) = %.4g"%(n,eG(n),bound(n)))
    assert bound(7)<17 and bound(11)<17 and all(bound(n)<n+1 for n in range(3,9))
    print("Theorem 2's expression is below the true value for small n: at n=7 it is %.2f < 17 = s_T(T_7); by monotonicity it fails for 3 <= n <= 11"%bound(7))
    first=min(n for n in range(3,400) if all(eG(m)<=bound(m) for m in range(n,400)))
    print("the integer construction is below the expression for every n from %d to 400"%first)
    xs=[2+i/100 for i in range(0,20000)]
    fails=[x for x in xs if fbar(x)<fbar(x-1)+2*fbar((x+1)/2)]
    print("(6): fbar(x) >= fbar(x-1) + 2 fbar((x+1)/2) fails on [2, %.2f] and holds on (%.2f, 202]"%(max(fails),max(fails)))
    # Theorem 1
    for (w,p) in [(0,1),(0,2),(0,3),(1,1),(1,2),(2,2)]:
        A=Gwp(w,p); nv=len(A); ne=sum(len(a) for a in A)//2
        assert nv==(w+1)*(2**(p+1)-1)
        rho=(2+(2/3)**w)/(1+(2/3)**w); guar=int(rho**p+1e-9); Al=[sorted(a) for a in A]; cap=0; lim=min(nv-1,8)
        for n in range(1,lim+1):
            if universal(Al,TR[n+1]): cap=n
            else: break
        print("G_{%d,%d}: %d vertices, %d edges; Theorem 1 guarantees all trees with <= %d edges; it contains all trees with <= %d edges%s"%(w,p,nv,ne,guar,cap," (search stopped there)" if cap==lim and lim<nv-1 else ""))
        assert cap>=min(guar,lim)
    if HEAVY:
        Al=[sorted(a) for a in Gwp(0,3)]
        assert all(universal(Al,TR[n+1]) for n in (9,10,11))
        print("   G_{0,3} (15 vertices, 34 edges) contains all trees with <= 11 edges (551 trees with 11 edges)")
    else:
        print("   (with --heavy: G_{0,3}, 15 vertices and 34 edges, contains all 551 trees with 11 edges)")
    for n in (10**3,10**6,10**9):
        q=math.ceil(math.log2(2*n)); w=math.ceil(math.log(q)/math.log(1.5)); rho=(2+(2/3)**w)/(1+(2/3)**w)
        E=(w+1)*w//2; Vp=w+1
        for p in range(1,q+1):
            E=(w+1)*w//2+2*E+2*(w+1)*Vp; Vp=(w+1)+2*Vp
        assert rho**q>=n
        print("n=%d: q=%d, w=%d; edges of G_{w,q} = %.3g = %.1f * n log2 n (log2 log2 n)^2;  lower bound (1/2) n ln n = %.3g"%(n,q,w,E,E/(n*math.log2(n)*math.log2(math.log2(n))**2),0.5*n*math.log(n)))

if __name__=="__main__":
    t0=time.time()
    check_75_01()
    check_75_02()
    check_75_03()
    check_75_04()
    check_75_05_to_76_01()
    check_76_02()
    print("\nall batch-08 checks passed (%.0fs)"%(time.time()-t0))
