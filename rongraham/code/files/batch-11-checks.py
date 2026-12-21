#!/usr/bin/env python3
"""Batch 11 reader computations (papers 1978_01 ... 1978_13).

Run:  python3 batch-11-checks.py          (standard library only; about half a minute)
      python3 batch-11-checks.py slow     (larger ranges; about four minutes)

Every [reader-computation] tag in the batch-11 notes names a function of this file:
  tags `1978_01`, `1978_02`, `1978_03`, `1978_04`  ->  check_78_01(), check_78_02(), check_78_03(), check_78_04()
  tags `check_78_04`, `check_78_05_type1`, `check_78_05_words`, `check_78_05_smt`, `check_78_08`,
       `check_78_10`, `check_78_11`, `check_78_12`, `check_78_13`  ->  the functions of the same name.

Layout.  The computations were written paper by paper as small scripts.  They are kept verbatim in
the dictionary SOURCES below (so that what is stored is exactly what was run), and each check_*
function executes the scripts of its paper.  Scripts import one another (e.g. `from treelib import
trees`) through a small finder that serves modules from SOURCES; nothing is read from disk and
nothing outside the standard library is used.  A failed assertion in any script aborts the run.
"""
import sys, time, importlib.abc, importlib.util

SLOW = any(a in ("slow", "heavy", "--slow") for a in sys.argv[1:])
if SLOW and "slow" not in sys.argv:
    sys.argv.append("slow")          # the scripts test  'slow' in sys.argv
T0 = time.time()
SOURCES = {}
# ---------------------------------------------------------------------------
# small library: all trees with n edges up to isomorphism; tree-in-graph test
# ---------------------------------------------------------------------------
SOURCES['treelib'] = r'''
# small library: all trees with n edges up to isomorphism; tree-in-graph test (not necessarily induced)
import itertools, sys
sys.setrecursionlimit(10000)
def canon_rooted(adj,r,p=-1):
    return '('+''.join(sorted(canon_rooted(adj,c,r) for c in adj[r] if c!=p))+')'
def centers(adj):
    n=len(adj); deg=[len(a) for a in adj]; leaves=[i for i in range(n) if deg[i]<=1]; rem=n
    removed=[False]*n
    while rem>2:
        new=[]
        for l in leaves:
            removed[l]=True; rem-=1
            for c in adj[l]:
                if not removed[c]:
                    deg[c]-=1
                    if deg[c]==1: new.append(c)
        leaves=new
    return [i for i in range(n) if not removed[i]]
def canon_tree(adj):
    return min(canon_rooted(adj,c) for c in centers(adj))
_cache={}
def trees(nedges):
    """list of trees with nedges edges, each as adjacency lists"""
    if nedges in _cache: return _cache[nedges]
    if nedges==0: res=[[[]]]
    else:
        seen={}; 
        for t in trees(nedges-1):
            n=len(t)
            for v in range(n):
                adj=[list(a) for a in t]+[[v]]; adj[v].append(n)
                c=canon_tree(adj)
                if c not in seen: seen[c]=adj
        res=list(seen.values())
    _cache[nedges]=res; return res
def tree_order(t):
    """BFS order from a max-degree vertex; returns list of (vertex,parent)"""
    root=max(range(len(t)),key=lambda v:len(t[v])); order=[(root,-1)]; seen={root}; i=0
    while i<len(order):
        v=order[i][0]; i+=1
        for c in sorted(t[v],key=lambda x:-len(t[x])):
            if c not in seen: seen.add(c); order.append((c,v))
    return order
def contains(gadj,t,order=None):
    """gadj: list of neighbour bitmasks of the host graph; t: tree adjacency lists"""
    if order is None: order=tree_order(t)
    n=len(gadj); gdeg=[bin(a).count('1') for a in gadj]; tdeg=[len(a) for a in t]
    img=[-1]*len(t)
    def rec(i,used):
        if i==len(order): return True
        v,p=order[i]
        cand=gadj[img[p]]&~used if p>=0 else ((1<<n)-1)&~used
        d=tdeg[v]
        while cand:
            low=cand&-cand; w=low.bit_length()-1; cand^=low
            if gdeg[w]>=d:
                img[v]=w
                if rec(i+1,used|low): return True
        return False
    return rec(0,0)
def universal(gadj,nedges,_ord={}):
    if nedges not in _ord: _ord[nedges]=[(t,tree_order(t)) for t in sorted(trees(nedges),key=lambda t:-max(len(a) for a in t))]
    return all(contains(gadj,t,o) for t,o in _ord[nedges])
if __name__=='__main__':
    print([len(trees(k)) for k in range(0,11)])
'''

# ---------------------------------------------------------------------------
# 1978_01: nearly linear sequences and spectra
# ---------------------------------------------------------------------------
SOURCES['c1'] = r'''
from fractions import Fraction as F
from math import gcd, floor
from itertools import product, combinations

def nearly_linear(a):
    n=len(a)
    for k in range(2,n+1):
        s=[a[i-1]+a[k-i-1] for i in range(1,k)]
        if not (max(s)<=a[k-1]<=1+min(s)): return False
    return True
def interval(a):
    L=max(F(x,k) for k,x in enumerate(a,1)); U=min(F(x+1,k) for k,x in enumerate(a,1))
    return L,U
def is_segment(a):
    L,U=interval(a); return L<U
# exhaustive: all sequences with a_1 in {0,1,2}, grown by the two possible continuations and by brute force
def check_theorem(N=9):
    tot=0
    for a1 in (0,1,2):
        # brute force over nondecreasing increments in a1..a1+1 is implied; enumerate all sequences with increments in [a1-1, a1+2]
        seqs=[(a1,)]
        for n in range(2,N+1):
            new=[]
            for s in seqs:
                for d in range(max(0,a1-1),a1+3):
                    t=s+(s[-1]+d,)
                    nl=nearly_linear(t); sg=is_segment(t)
                    assert nl==sg,(t,nl,sg)
                    if nl: new.append(t)
            seqs=new; tot+=len(seqs)
        if a1==0:
            cnt=len(seqs)
    return tot
def phi(n): return sum(1 for k in range(1,n+1) if gcd(k,n)==1)
# number of nearly linear sequences of length n with a_1=0 equals sum_{k<=n} phi(k)
def count(n):
    seqs=[(0,)]
    for m in range(2,n+1):
        new=[]
        for s in seqs:
            lo=max(s[i-1]+s[m-i-1] for i in range(1,m)); hi=1+min(s[i-1]+s[m-i-1] for i in range(1,m))
            for v in (lo,lo+1):
                if v<=hi: new.append(s+(v,))
        seqs=new
    return len(seqs)
print("1978_01 theorem checked on", check_theorem(9), "nearly linear sequences (a1<=2, n<=9); no sequence with other increments is nearly linear")
c=[count(n) for n in range(1,15)]
print("number of nearly linear sequences with a_1=0, n=1..14:", c)
assert c==[sum(phi(k) for k in range(1,n+1)) for n in range(1,15)]
# examples in the paper
for ex in [(2,4,6,8,11,13,15,17,20),(1,3,4,6,7,9,11,12,14,15,17,18)]:
    assert nearly_linear(ex); print(ex, "alpha in [%s, %s)"%interval(ex))
# infinite analogue fails: a_k=k-1
a=tuple(k-1 for k in range(1,60)); assert nearly_linear(a); L,U=interval(a); print("a_k=k-1, n=59: interval",L,U,"-> shrinks to the empty set {alpha<1, alpha>=1}")
'''

# ---------------------------------------------------------------------------
# 1978_01: Fraenkel's conjecture / partitions into spectra
# ---------------------------------------------------------------------------
SOURCES['c1b'] = r'''
from fractions import Fraction as F
from math import gcd
from itertools import combinations
import time
def lcm(a,b): return a*b//gcd(a,b)
def masks(p,q,P):
    # all distinct sets {floor((n p + j)/q)} mod P as bitmasks, j=0..p-1
    out=set()
    for j in range(p):
        m=0
        for n in range(q*(P//p)):
            m|=1<<(((n*p+j)//q)%P)
        out.add(m)
    return out
def fraenkel_search(N, r):
    alphas=sorted({F(p,q) for p in range(2,N+1) for q in range(1,p) if gcd(p,q)==1})
    found=[]
    def rec(start, chosen, rem):
        if len(chosen)==r:
            if rem==0: test(chosen)
            return
        for i in range(start,len(alphas)):
            a=alphas[i]
            d=1/a
            if d>rem: continue
            # remaining r-len-1 moduli are larger -> densities smaller than d
            if d*(r-len(chosen))<rem: break
            rec(i+1, chosen+[a], rem-d)
    def test(ch):
        P=1
        for a in ch: P=lcm(P,a.numerator)
        full=(1<<P)-1
        ms=[sorted(masks(a.numerator,a.denominator,P)) for a in ch]
        def go(i,used):
            if i==len(ch): return used==full
            for m in ms[i]:
                if m&used==0 and go(i+1,used|m): return True
            return False
        # fix nothing; search
        if go(0,0): found.append(tuple(ch))
    rec(0,[],F(1))
    return found
t=time.time()
f3=fraenkel_search(30,3); print("r=3, numerators<=30:", [tuple(str(x) for x in t_) for t_ in f3], round(time.time()-t,1),"s")
t=time.time()
f4=fraenkel_search(16,4); print("r=4, numerators<=16:", [tuple(str(x) for x in t_) for t_ in f4], round(time.time()-t,1),"s")
'''

# ---------------------------------------------------------------------------
# 1978_01: initial segments of inhomogeneous spectra = balanced sequences
# ---------------------------------------------------------------------------
SOURCES['c1c'] = r'''
import sys
NMAX=13 if 'slow' in sys.argv else 10
from fractions import Fraction as F
from itertools import product
def inhom_segment(b):
    n=len(b)
    lo=max([F(b[k]-b[j]-1,k-j) for j in range(n) for k in range(j+1,n)]+[F(-10**9)])
    hi=min([F(b[k]-b[j]+1,k-j) for j in range(n) for k in range(j+1,n)]+[F(10**9)])
    return lo<hi
def balanced(b):
    n=len(b)
    for k in range(1,n):
        d=[b[i+k]-b[i] for i in range(n-k)]
        if max(d)-min(d)>1: return False
    return True
tot=0;good=0
for n in range(2,NMAX+1):
    for inc in product((0,1,2),repeat=n-1):
        b=[0]
        for d in inc: b.append(b[-1]+d)
        x=inhom_segment(b); y=balanced(b)
        assert x==y,(b,x,y)
        tot+=1; good+=x
    
print("inhomogeneous spectra: 'balanced' == 'initial segment of some S(alpha,beta)' on",tot,"sequences (n<=%d, increments 0,1,2)"%NMAX,";",good,"are segments")
# count of balanced 0/1 difference words of length m: 1+sum (m-k+1) phi(k)
from math import gcd
def phi(n): return sum(1 for k in range(1,n+1) if gcd(k,n)==1)
for m in range(1,11):
    c=0
    for inc in product((0,1),repeat=m):
        b=[0]
        for d in inc: b.append(b[-1]+d)
        c+=balanced(b)
    assert c==1+sum((m-k+1)*phi(k) for k in range(1,m+1))
print("number of balanced binary words of length m = 1+sum_{k<=m}(m-k+1)phi(k), m<=10: ok")
'''

# ---------------------------------------------------------------------------
# 1978_02: small Ramsey and van der Waerden numbers, Rado's theorem
# ---------------------------------------------------------------------------
SOURCES['c2'] = r'''
import sys, itertools
sys.setrecursionlimit(10000)
# --- A(m,n) of the survey (= F of 1971_04 = 2 up^m n)
def A(m,n,cap=10**6):
    if m==1: return 2**n if n<64 else None
    if n==2: return 4
    inner=A(m,n-1)
    if inner is None or inner>cap: return None
    return A(m-1,inner)
assert A(2,3)==16 and A(2,4)==65536 and A(3,3)==65536 and A(1,5)==32
print("1978_02: A(2,3)=16, A(2,4)=A(3,3)=65536; A(m,3)=A(m-1,4)")
# --- van der Waerden numbers W(k,2), brute force DFS
def W(k,r=2,limit=200):
    best=0
    col=[]
    def ok(n):
        c=col[n-1]
        d=1
        while n-(k-1)*d>=1:
            if all(col[n-1-j*d]==c for j in range(1,k)): return False
            d+=1
        return True
    def dfs(n):
        nonlocal best
        best=max(best,n-1)
        if n>limit: return
        for c in range(r):
            col.append(c)
            if ok(n): dfs(n+1)
            col.pop()
    dfs(1)
    return best+1
w2,w3,w4=W(2),W(3),W(4)
print("W(2,2),W(3,2),W(4,2) =",w2,w3,w4); assert (w2,w3,w4)==(3,9,35)
for k in (2,3):
    print("  k=%d: k*2^k=%d  > W(k,2)=%d (printed inequality fails);  W(k+1,2)=%d > k*2^k (Berlekamp's form holds)"%(k,k*2**k,(w2,w3)[k-2],(w3,w4)[k-2]))
    assert k*2**k>(w2,w3)[k-2] and (w3,w4)[k-2]>k*2**k
# --- Schur numbers: least N with every r-colouring of [1,N] having x+y=z monochromatic
def schur(r):
    best=0; col=[]
    def dfs(n):
        nonlocal best
        best=max(best,n-1)
        for c in range(r):
            if all(not(col[x-1]==c and col[n-x-1]==c) for x in range(1,n//2+1)):
                col.append(c); dfs(n+1); col.pop()
    dfs(1); return best+1
print("Schur: N(1),N(2),N(3) =",[schur(r) for r in (1,2,3)])
# --- Greenwood-Gleason colouring of K16 by cubic residues of GF(16)
def gfmul(a,b):
    p=0
    for i in range(4):
        if (b>>i)&1: p^=a<<i
    for i in range(7,3,-1):
        if (p>>i)&1: p^=0b10011<<(i-4)
    return p
g=2; powers=[1]
for i in range(14): powers.append(gfmul(powers[-1],g))
assert len(set(powers))==15
logt={v:i for i,v in enumerate(powers)}
colour=lambda x,y: logt[x^y]%3
mono=sum(1 for x,y,z in itertools.combinations(range(16),3) if colour(x,y)==colour(y,z)==colour(x,z))
print("Greenwood-Gleason: monochromatic triangles in the cubic-residue 3-colouring of K16:",mono); assert mono==0
# --- path Ramsey numbers N(P_m,P_n) (paths with m, n vertices), brute force
def has_path(adj,nv,k):
    if k==1: return True
    def ext(path,used):
        if len(path)==k: return True
        for w in range(nv):
            if not used>>w&1 and adj[path[-1]]>>w&1:
                if ext(path+[w],used|1<<w): return True
        return False
    return any(ext([v],1<<v) for v in range(nv))
def pathram(m,n):
    N=1
    while True:
        E=list(itertools.combinations(range(N),2)); forced=True
        for mask in range(1<<len(E)):
            ra=[0]*N; ba=[0]*N
            for i,(u,v) in enumerate(E):
                if mask>>i&1: ra[u]|=1<<v; ra[v]|=1<<u
                else: ba[u]|=1<<v; ba[v]|=1<<u
            if not has_path(ra,N,m) and not has_path(ba,N,n): forced=False;break
        if forced: return N
        N+=1
for m,n in [(3,3),(4,3),(4,4),(5,3),(5,4),(5,5),(3,5),(3,4)]:
    v=pathram(m,n); f=m+n//2-1
    print("  N(P_%d,P_%d)=%d   m+[n/2]-1=%d %s"%(m,n,v,f,"" if v==f else "<-- formula needs m>=n"))
    assert v==f or m<n
assert pathram(3,5)==5
# --- Paley graph on 17 vertices: no K4, no independent 4-set  => n(2,4,2) >= 18
QR={x*x%17 for x in range(1,17)}
adj=lambda a,b: (a-b)%17 in QR
k4=sum(1 for q in itertools.combinations(range(17),4) if all(adj(a,b) for a,b in itertools.combinations(q,2)))
i4=sum(1 for q in itertools.combinations(range(17),4) if all(not adj(a,b) for a,b in itertools.combinations(q,2)))
print("Paley(17): K4's =",k4,", independent 4-sets =",i4); assert k4==0 and i4==0
'''

# ---------------------------------------------------------------------------
# 1978_02: further checks
# ---------------------------------------------------------------------------
SOURCES['c2b'] = r'''
import itertools, random
def planar_quads(n):
    V=range(1<<n); quads=set()
    # rectangles: x, x^u, x^v, x^u^v with u&v==0, u,v nonzero
    masks=[m for m in range(1,1<<n)]
    for u in masks:
        for v in masks:
            if u<v and u&v==0:
                for x in V:
                    q=frozenset((x,x^u,x^v,x^u^v))
                    quads.add(q)
    return [sorted(q) for q in quads]
def search(n,seed=1,maxflips=200000):
    rnd=random.Random(seed)
    quads=planar_quads(n)
    eid={}
    for a,b in itertools.combinations(range(1<<n),2): eid[(a,b)]=len(eid)
    qe=[[eid[p] for p in itertools.combinations(q,2)] for q in quads]
    inc=[[] for _ in eid]
    for i,es in enumerate(qe):
        for e in es: inc[e].append(i)
    col=[rnd.randrange(2) for _ in eid]
    cnt=[sum(col[e] for e in es) for es in qe]
    bad=set(i for i,c in enumerate(cnt) if c in (0,6))
    flips=0
    while bad and flips<maxflips:
        i=rnd.choice(tuple(bad))
        # flip the edge of this quad that leaves fewest bad quads
        best=None
        for e in qe[i]:
            d=0
            for j in inc[e]:
                c=cnt[j]; c2=c+(1 if col[e]==0 else -1)
                d+=(c2 in (0,6))-(c in (0,6))
            if best is None or d<best[0] or (d==best[0] and rnd.random()<0.3): best=(d,e)
        e=best[1]
        delta=1 if col[e]==0 else -1
        col[e]^=1
        for j in inc[e]:
            cnt[j]+=delta
            if cnt[j] in (0,6): bad.add(j)
            else: bad.discard(j)
        flips+=1
    return len(quads),len(eid),len(bad),flips
for n in (5,6):
    q,e,b,f=search(n)
    print("n=%d: %d planar quadruples, %d segments; monochromatic left: %d after %d flips"%(n,q,e,b,f))
    assert b==0
print("=> a 2-colouring of the 6-cube with no monochromatic planar K4 exists: N(2)>=7, so 'N(2)=6' (1978_02 p.90) is false")
'''

# ---------------------------------------------------------------------------
# 1978_03: LPT, MULTIFIT, list scheduling examples and the two-processor approximation scheme
# ---------------------------------------------------------------------------
SOURCES['c3'] = r'''
from fractions import Fraction as F
import itertools, random
def list_sched(tasks,m):
    f=[0]*m
    for t in tasks:
        j=min(range(m),key=lambda i:(f[i],i)); f[j]+=t
    return f
def opt(tasks,m):
    tasks=sorted(tasks,reverse=True); best=[sum(tasks)]
    f=[0]*m
    def rec(i):
        if max(f)>=best[0]: return
        if i==len(tasks): best[0]=max(f); return
        seen=set()
        for j in range(m):
            if f[j] in seen: continue
            seen.add(f[j]); f[j]+=tasks[i]; rec(i+1); f[j]-=tasks[i]
    rec(0); return best[0]
# Fig. 2 and Fig. 3 examples
for m in range(2,7):
    ex=[m-1]*(m-1)+[1]*(m-1)+[m]
    assert max(list_sched(ex,m))==2*m-1 and opt(ex,m)==m
    ex3=[]
    for i in range(1,m+1): ex3+=[2*m-i,2*m-i]
    ex3+=[m]
    assert max(list_sched(sorted(ex3,reverse=True),m))==4*m-1 and opt(ex3,m)==3*m
print("1978_03: Fig.2 (list: 2m-1 vs m) and Fig.3 (LPT: 4m-1 vs 3m) verified for m=2..6")
# LPT vs LB(I)=max(avg,max): bound 2-2/(m+1), tight for m+1 tasks of length m
worst={}
for m in (2,3,4):
    w=F(0)
    for n in range(1,8 if m<4 else 7):
        for ts in itertools.combinations_with_replacement(range(1,6),n):
            ts=sorted(ts,reverse=True)
            a=max(list_sched(ts,m)); lb=max(F(sum(ts),m),ts[0])
            w=max(w,F(a)/lb)
    assert w==2-F(2,m+1),(m,w); worst[m]=w
    ex=[m]*(m+1); assert F(opt(ex,m))/max(F(sum(ex),m),m)==2-F(2,m+1)
print("LPT/LB worst over small instances:",{m:str(v) for m,v in worst.items()},"= 2-2/(m+1); also OPT/LB=2-2/(m+1) for m+1 tasks of length m")
# A_k for two processors: ratio <= 1+1/(2(k+1))
def Ak(tasks,k):
    ts=sorted(tasks,reverse=True); head=ts[:2*k]; tail=ts[2*k:]
    best=None
    for mask in range(1<<max(len(head)-1,0)):
        a=sum(h for i,h in enumerate(head) if mask>>i&1); b=sum(head)-a
        if best is None or max(a,b)<max(best): best=[a,b]
    f=best if best else [0,0]
    for t in tail:
        j=0 if f[0]<=f[1] else 1; f[j]+=t
    return max(f)
rnd=random.Random(3); wk={1:F(0),2:F(0),3:F(0)}
for _ in range(20000):
    n=rnd.randint(1,9); ts=[rnd.randint(1,9) for _ in range(n)]
    o=opt(ts,2)
    for k in wk:
        r=F(Ak(ts,k),o); assert r<=1+F(1,2*(k+1)); wk[k]=max(wk[k],r)
print("A_k (m=2), worst ratios found:",{k:str(v) for k,v in wk.items()},"bounds:",{k:str(1+F(1,2*(k+1))) for k in wk})
# the two-processor fully polynomial scheme (rounding + dynamic programming)
def fptas(tasks,k):
    n=len(tasks); T=F(sum(tasks),2); delta=T/(k*n)
    v=[int(F(t)/delta) for t in tasks]
    U={0:[]}
    for i in range(n):
        for j in sorted(U.keys(),reverse=True):
            if j+v[i]<=k*n and j+v[i] not in U: U[j+v[i]]=U[j]+[i]
    jstar=max(U); T1=U[jstar]; a=sum(tasks[i] for i in T1)
    return max(a,sum(tasks)-a)
wf=F(0)
for _ in range(4000):
    n=rnd.randint(1,10); ts=[rnd.randint(1,40) for _ in range(n)]; k=rnd.randint(1,6)
    r=F(fptas(ts,k),opt(ts,2)); assert r<=1+F(1,k),(ts,k,r); wf=max(wf,r)
print("rounding/DP scheme: A(I)<=(1+1/k)OPT(I) on 4000 random instances (worst ratio seen %s)"%wf)
# sum of squares of processor finishing times under LPT (Chandra-Wong): 37/36 example, 25/24 bound
ex=[3,3,2,2,2]; f=list_sched(ex,2); print("LPT on (3,3,2,2,2), m=2:",f,"sum of squares",sum(x*x for x in f),"optimum 72 -> ratio",F(sum(x*x for x in f),72))
def optsq(tasks,m):
    best=[None]; f=[0]*m
    def rec(i):
        if i==len(tasks):
            s=sum(x*x for x in f)
            if best[0] is None or s<best[0]: best[0]=s
            return
        seen=set()
        for j in range(m):
            if f[j] in seen: continue
            seen.add(f[j]); f[j]+=tasks[i]; rec(i+1); f[j]-=tasks[i]
    rec(0); return best[0]
w=F(0)
for m in (2,3):
    for n in range(1,8):
        for ts in itertools.combinations_with_replacement(range(1,6),n):
            ts=sorted(ts,reverse=True)
            r=F(sum(x*x for x in list_sched(ts,m)),optsq(ts,m)); w=max(w,r)
print("LPT sum-of-squares ratio, worst over small instances (m=2,3; n<=7; sizes<=5):",w,"=%.4f"%float(w)," (37/36=%.4f, 25/24=%.4f)"%(37/36,25/24))
assert w<=F(25,24)
# MULTIFIT (FFD + binary search on the deadline), m=2 example with ratio 8/7
def ffd_ok(ts,m,D):
    f=[0]*m
    for t in ts:
        for j in range(m):
            if f[j]+t<=D: f[j]+=t; break
        else: return None
    return max(f)
def multifit(tasks,m):
    ts=sorted(tasks,reverse=True)
    for D in range(max(ts[0],-(-sum(ts)//m)),sum(ts)+1):   # exact least integer deadline (integer data)
        r=ffd_ok(ts,m,D)
        if r is not None: return r
ex=[3,3,2,2,2,2]; print("MULTIFIT on (3,3,2,2,2,2), m=2:",multifit(ex,2),"optimum",opt(ex,2))
assert F(multifit(ex,2),opt(ex,2))==F(8,7)
wm=F(0)
for _ in range(6000):
    m=rnd.randint(2,4); n=rnd.randint(1,9); ts=[rnd.randint(1,12) for _ in range(n)]
    r=F(multifit(ts,m),opt(ts,m)); assert r<F(122,100); wm=max(wm,r)
print("MULTIFIT worst ratio on 6000 random small instances:",wm,"(<1.22; 20/17=%.4f, 13/11=%.4f)"%(20/17,13/11))
# extremal example for Theorem 3 (two processors): 2k+1 tasks of length 2 and two of length 1, tail in the order 1,1,2
for k in range(1,6):
    f=[2*k,2*k]
    for t in (1,1,2):
        j=0 if f[0]<=f[1] else 1; f[j]+=t
    assert F(max(f),opt([2]*(2*k+1)+[1,1],2))==1+F(1,2*(k+1))
print("Theorem 3 is attained: (2k+3)/(2k+2) for k=1..5")
# schedules stable under moving one task between two processors (pair-makespan must drop): makespan <= (2-2/(n+1)) * LB
def stable(assign,ts,n):
    load=[0]*n
    for t,p in zip(ts,assign): load[p]+=t
    for t,p in zip(ts,assign):
        for q in range(n):
            if q!=p and max(load[p]-t,load[q]+t)<max(load[p],load[q]): return None
    return max(load)
wst={}
for n in (2,3):
    w=F(0)
    for nt in range(1,8 if n==2 else 7):
        for ts in itertools.combinations_with_replacement(range(1,5),nt):
            lb=max(F(sum(ts),n),max(ts))
            for assign in itertools.product(range(n),repeat=nt):
                s=stable(assign,ts,n)
                if s is not None: w=max(w,F(s)/lb)
    wst[n]=w; assert w<=2-F(2,n+1)
print("move-stable schedules, worst makespan/LB over small instances:",{n:str(v) for n,v in wst.items()},"; bound 2-2/(n+1)")
'''

# ---------------------------------------------------------------------------
# 1978_04: s(T_n; n+1) by exhaustive search
# ---------------------------------------------------------------------------
SOURCES['c4'] = r'''
import itertools, time, sys
from treelib import trees, tree_order, contains
def make_tester(nedges):
    lst=[(t,tree_order(t)) for t in trees(nedges)]
    def test(gadj):
        for i,(t,o) in enumerate(lst):
            if not contains(gadj,t,o):
                if i>0: lst.insert(0,lst.pop(i))   # fail-fast ordering
                return False
        return True
    return test
def adj_from_edges(nv,edges):
    a=[0]*nv
    for u,v in edges: a[u]|=1<<v; a[v]|=1<<u
    return a
def s_restricted(n,maxextra=6,verbose=True):
    """least number of edges of a graph on n+1 vertices containing all trees with n edges.
       Such a graph has a vertex 0 joined to all others; H=G-0 contains two disjoint paths covering its n vertices."""
    test=make_tester(n)
    verts=list(range(1,n+1))
    for total_H in range(max(n-2,0),n-2+maxextra+1):
        found=[]; seen=set()
        for a in range(0,n//2+1):
            # paths on verts[0:a] and verts[a:n]
            fe=[(verts[i],verts[i+1]) for i in range(a-1)]+[(verts[i],verts[i+1]) for i in range(a,n-1)]
            extra=total_H-len(fe)
            if extra<0: continue
            others=[e for e in itertools.combinations(verts,2) if e not in fe]
            for add in itertools.combinations(others,extra):
                edges=fe+list(add)
                key=frozenset(edges)
                if key in seen: continue
                seen.add(key)
                g=adj_from_edges(n+1,edges+[(0,v) for v in verts])
                if test(g): found.append(edges)
        if found:
            return n+total_H,found
    return None,[]
if __name__=='__main__':
    t0=time.time()
    for n in range(2,9):
        val,found=s_restricted(n)
        print("s(T_%d; %d) = %d   (%d labelled optimal H found; example H edges: %s)  [%.1fs]"%(n,n+1,val,len(found),found[0],time.time()-t0))
'''

# ---------------------------------------------------------------------------
# 1978_04: lower bounds over all graphs
# ---------------------------------------------------------------------------
SOURCES['c4b'] = r'''
import itertools, time
from c4 import make_tester, adj_from_edges
def general_lower(n,E):
    """True iff NO graph with at most E edges (any number of vertices) contains all trees with n edges.
    Such a graph contains a star K_{1,n} (centre v=0, leaves 1..n) and a path P on n+1 vertices; |E(S u P)| = 2n - shared,
    shared<=2, so v is on the path whenever E < 2n.  Path vertices other than v are leaves of S or new vertices;
    the path neighbours of v may be taken to be leaves.  Remaining edges (at most E-|E(S u P)|) are arbitrary
    (between existing vertices, or to one further new vertex each)."""
    test=make_tester(n); count=0; good=[]
    for j in range(0,(n+1)//2+1):                 # position of v on the path (0..n), up to reversal
        nb=[p for p in (j-1,j+1) if 0<=p<=n]
        free=[p for p in range(n+1) if p!=j and p not in nb]
        for flags in itertools.product((0,1),repeat=len(free)):   # 1 = leaf of S, 0 = new vertex
            if sum(flags)+len(nb)>n: continue
            nxt_leaf=1; nxt_new=n+1; pv=[None]*(n+1); pv[j]=0
            for p in nb: pv[p]=nxt_leaf; nxt_leaf+=1
            for p,f in zip(free,flags):
                if f: pv[p]=nxt_leaf; nxt_leaf+=1
                else: pv[p]=nxt_new; nxt_new+=1
            edges={(0,l) for l in range(1,n+1)}
            for a,b in zip(pv,pv[1:]): edges.add((min(a,b),max(a,b)))
            base=len(edges)
            if base>E: continue
            nv=nxt_new
            extra=E-base
            # candidate extra edges: all non-edges among existing vertices, plus pendant edges to fresh vertices
            verts=list(range(nv))
            non=[e for e in itertools.combinations(verts,2) if e not in edges]
            for k in range(0,extra+1):
                # choose k extra edges; allow up to k fresh vertices (each fresh vertex pendant or joined by chosen edges)
                fresh=list(range(nv,nv+k))
                cand=non+[(u,f) for f in fresh for u in verts]
                for add in itertools.combinations(cand,k):
                    # fresh vertices must be used in order (symmetry) 
                    used=sorted({f for (_,f) in add if f>=nv})
                    if used!=fresh[:len(used)]: continue
                    g=adj_from_edges(nv+k,list(edges)+list(add)); count+=1
                    if test(g): good.append((sorted(edges),add))
    return (len(good)==0),count,good
if __name__=='__main__':
    t0=time.time()
    for n,E in [(6,10),(7,12),(8,15)]:
        ok,count,good=general_lower(n,E)
        print("n=%d: graphs with <=%d edges containing all trees with %d edges: %s (%d candidate graphs tested) [%.1fs]"%(n,E,n,"NONE" if ok else good[:1],count,time.time()-t0))
'''

# ---------------------------------------------------------------------------
# 1978_04: s(T_9; 10)
# ---------------------------------------------------------------------------
SOURCES['c4c'] = r'''
import time
from c4 import s_restricted
t0=time.time()
val,found=s_restricted(9,maxextra=6)
print("s(T_9; 10) =",val,"; labelled optimal H:",len(found),"; example:",found[0] if found else None,"[%.0fs]"%(time.time()-t0))
'''

# ---------------------------------------------------------------------------
# 1978_04: Table I, degree-sequence bound, inequalities of Theorem 2
# ---------------------------------------------------------------------------
SOURCES['c4e'] = r'''
import math
# Table I, third column: the construction x + (G1 u G2), G1 in S(T_{2k-1}) [paper prints T_{2k}], G2 in S(T_{n-k-2})
def table(variant,N=10):
    # Pareto sets of (vertices, edges) for graphs containing all trees with n edges
    P={-1:[(0,0)],0:[(1,0)],1:[(2,1)],2:[(3,2)]}
    for n in range(3,N+1):
        cand=set()
        for k in range(1,n):
            a=2*k-1 if variant=='sharp' else 2*k
            b=n-k-2
            if a>=n or b<-1 or a not in P or b not in P: continue
            for v1,e1 in P[a]:
                for v2,e2 in P[b]:
                    cand.add((v1+v2+1,e1+v1+e2+v2))
        par=[c for c in cand if not any((d[0]<=c[0] and d[1]<=c[1] and d!=c) for d in cand)]
        P[n]=sorted(par)
    return [min(e for v,e in P[n]) for n in range(0,N+1)]
print("1978_04 Table I, ||G*(n)||, n=0..10, with G1 in S(T_{2k-1}):",table('sharp'))
print("   same with G1 in S(T_{2k}) as printed in the proof:      ",table('printed'))
assert table('sharp')==[0,1,2,4,6,8,11,14,17,21,25]
# Theorem 1: degree-sequence lower bound  d_k >= floor((n+k-1)/k)
def degbound(n):
    return -(-sum((n+k-1)//k for k in range(1,n+2))//2)
print("degree-sequence lower bound, n=1..10:",[degbound(n) for n in range(1,11)], "; (1/2) n ln n:",[round(0.5*n*math.log(n),1) for n in range(1,11)])
# inequalities (8), (9) of the proof of Theorem 2 (c cancels): from which x on do they hold?
def v(x): return x**(1+0.8/math.log(math.log(x)))
def f(x): return x**(1+0.9/math.log(math.log(x)))
def ok8(x): return v(2*x/math.log(x))+v(x-x/math.log(x))<=v(x)
def ok9(x): return v(x)+f(2*x/math.log(x))+f(x-x/math.log(x))<=f(x)
xs=[10**(j/4) for j in range(8,400)]
bad8=[x for x in xs if not ok8(x)]; bad9=[x for x in xs if not ok9(x)]
print("(8) fails for sampled x up to about %.3g; (9) (with c=1) fails up to about %.3g"%(max(bad8) if bad8 else 0,max(bad9) if bad9 else 0))
'''

# ---------------------------------------------------------------------------
# 1978_04: the apex recursion for large n
# ---------------------------------------------------------------------------
SOURCES['c4f'] = r'''
import math
def best(N):
    V={-1:0,0:1,1:2,2:3}; E={-1:0,0:0,1:1,2:2}; K={}
    for n in range(3,N+1):
        bestc=None
        for k in range(1,n//2+1):
            a=2*k-1; b=n-k-2
            if a>=n or b<-1: continue
            e=E[a]+V[a]+E[b]+V[b]; v=V[a]+V[b]+1
            if bestc is None or (e,v)<bestc[:2]: bestc=(e,v,k)
        E[n],V[n],K[n]=bestc
    return V,E,K
V,E,K=best(4000)
print("apex-vertex construction (greedy in edges): n, vertices, edges, k, edges/(n log2 n), n^(1+1/loglog n)")
for n in (10,30,100,300,1000,3000,4000):
    print("  %5d %7d %9d %4d   %.2f   %.3g"%(n,V[n],E[n],K[n],E[n]/(n*math.log2(n)),n**(1+1/math.log(math.log(n)))))
    pass
'''

# ---------------------------------------------------------------------------
# 1978_05: Type I full Steiner trees on ladders by geometric construction
# ---------------------------------------------------------------------------
SOURCES['c5'] = r'''
import math, itertools
R3=math.sqrt(3)
def dstar(x): return sum(1 for d in range(3,x+1,2) if x%d==0)
def F_formula(n):
    if n in (2,3,4): return 1
    return dstar(n-2)+dstar(3*n-2)+(1 if n%2==0 else dstar(n-1))
def crit(C,n):
    """the printed realizability inequalities (1978_05 p.194); C=(c_2..c_{n-1})"""
    d=0; D=sum(C)/(n+2*R3-3)
    for k,c in zip(range(2,n),C):
        d+=c
        if c==1:
            if not (d/k>D>(d-1)/(k+2*R3-3)): return False
        else:
            if not (d/k<D<(d+1)/(k+2*R3-3)): return False
    return True
def unit(a): return (math.cos(a),math.sin(a))
def geometric(C,n,eps=1e-9):
    """build the Type I tree for the column sequence C with all edges in three directions 60 degrees apart;
       return its length if every edge has positive length, else None"""
    m=n; b=sum(1 for c in C if c==-1)
    sigma=(m-2-2*b)/(m*(2+R3)-2); th=math.atan(sigma)
    a=lambda k:(2*k-2,1.0); bb=lambda k:(2*k-2,-1.0)
    # s0: a_1 = s0 + r u(th+120), b_1 = s0 + r' u(th-120)
    def solve(p,dp,q,dq):
        # p + x dp = q + y dq
        det=dp[0]*(-dq[1])-dp[1]*(-dq[0])
        if abs(det)<1e-14: return None
        rx=q[0]-p[0]; ry=q[1]-p[1]
        x=(rx*(-dq[1])-ry*(-dq[0]))/det; y=(dp[0]*ry-dp[1]*rx)/det
        return x,y
    u1=unit(th+2*math.pi/3); u2=unit(th-2*math.pi/3)
    r=solve(a(1),(-u1[0],-u1[1]),bb(1),(-u2[0],-u2[1]))
    if r is None or r[0]<=eps or r[1]<=eps: return None
    s=(a(1)[0]-r[0]*u1[0],a(1)[1]-r[0]*u1[1]); total=r[0]+r[1]; d=th
    pts=[]
    for k,c in zip(range(2,n),C):
        pts+= [(a(k),+1),(bb(k),-1)] if c==1 else [(bb(k),-1),(a(k),+1)]
    for p,side in pts:
        dirp=d+side*math.pi/3          # direction from the Steiner point to its regular point
        up=unit(dirp); ud=unit(d)
        r=solve(s,ud,p,(-up[0],-up[1]))   # s + lam ud = p - mu up
        if r is None or r[0]<=eps or r[1]<=eps: return None
        s=(s[0]+r[0]*ud[0],s[1]+r[0]*ud[1]); total+=r[0]+r[1]; d=d-side*math.pi/3
    # last Steiner point: joined to a_n (direction d+60) and b_n (direction d-60)
    ud=unit(d); up=unit(d+math.pi/3); un=unit(d-math.pi/3)
    r=solve(s,ud,a(n),(-up[0],-up[1]))
    if r is None or r[0]<=eps or r[1]<=eps: return None
    s2=(s[0]+r[0]*ud[0],s[1]+r[0]*ud[1]); total+=r[0]+r[1]
    w=(bb(n)[0]-s2[0],bb(n)[1]-s2[1]); mu=w[0]*un[0]+w[1]*un[1]; off=abs(w[0]*un[1]-w[1]*un[0])
    if mu<=eps or off>1e-7: return None
    return total+mu
if __name__=='__main__':
    print("1978_05 Type I full Steiner trees on the ladder L_n")
    print("  n  table  formula  inequalities  geometric   (b, length) of the geometric ones")
    table={2:1,3:1,4:1,5:2,6:1,7:3,8:2,9:3,10:2,11:4}
    for n in range(2,17):
        ci=0; cg=[]
        for rest in itertools.product((1,-1),repeat=max(n-3,0)):
            C=((1,)+rest) if n>=3 else ()
            if n>=3 and crit(C,n): ci+=1
            L=geometric(C,n)
            if L is not None:
                b=sum(1 for c in C if c==-1)
                assert abs(L-math.sqrt((n*(2+R3)-2)**2+(2*b+2-n)**2))<1e-6
                cg.append((b,round(L,3)))
        if n==2: ci=1
        print("  %2d  %s      %d        %d           %d        %s"%(n,table.get(n,'-'),F_formula(n),ci,len(cg),sorted(cg)))
'''

# ---------------------------------------------------------------------------
# 1978_05: corrected realizability criterion and F(n)
# ---------------------------------------------------------------------------
SOURCES['c5b'] = r'''
import math, itertools
from c5 import geometric, F_formula, dstar
R3=math.sqrt(3)
def crit_shifted(C,n):
    """derived criterion: delta_k/(k-1) > tau > (delta_k-1)/(k+2sqrt3-4) for c_k=1 (reversed, +1, for c_k=-1), tau=delta_{n-1}/(n+2sqrt3-4)"""
    d=0; tau=sum(C)/(n+2*R3-4)
    for k,c in zip(range(2,n),C):
        d+=c
        if c==1:
            if not (d/(k-1)>tau>(d-1)/(k+2*R3-4)): return False
        else:
            if not (d/(k-1)<tau<(d+1)/(k+2*R3-4)): return False
    return True
ok=True
for n in range(3,17):
    for rest in itertools.product((1,-1),repeat=n-3):
        C=(1,)+rest
        g=geometric(C,n) is not None
        if g!=crit_shifted(C,n): ok=False; print("mismatch",n,C,g)
print("derived (index-shifted) criterion agrees with the geometric construction for all sequences, n<=16:",ok)
def count_fast(n):
    """number of realizable Type I trees via the shifted criterion; the sequence is forced by the slope"""
    if n==2: return 1,[0]
    res=[]
    for b in range(0,n-1):
        D=n-2-2*b
        if D<0: break
        tau=D/(n+2*R3-4); d=0; good=True; nb=0
        for k in range(2,n):
            # top-first iff delta_{k-1} < tau (k+2sqrt3-4)
            if d<tau*(k+2*R3-4):
                d+=1
                if not d/(k-1)>tau: good=False;break
            else:
                d-=1; nb+=1
                if not (d/(k-1)<tau<(d+1)/(k+2*R3-4)): good=False;break
            if k==2 and d!=1: good=False;break
        if good and d==D and nb==b: res.append(b)
    return len(res),res
bad=[]
for n in range(2,17):
    assert count_fast(n)[0]==sum(1 for rest in itertools.product((1,-1),repeat=max(n-3,0)) if geometric(((1,)+rest) if n>=3 else (),n) is not None)
rows=[]
for n in range(5,301):
    c,bs=count_fast(n); f=F_formula(n)
    if c!=f: bad.append((n,c,f))
print("n in 5..300 where the count differs from the printed formula:",[x[0] for x in bad][:40],"... total",len(bad))
print("  all such n are multiples of 4:",all(x[0]%4==0 for x in bad),"; all multiples of 4 (n>4) differ:",len(bad)==len(range(8,301,4)),"; difference always 1:",all(x[2]-x[1]==1 for x in bad))
def F_corrected(n):
    if n in (2,3,4): return 1
    return dstar(n-2)+dstar(3*n-2)+(dstar(n-1) if n%2 else (1 if n%4==2 else 0))
print("corrected formula (third term 1 only for n = 2 mod 4, 0 for n = 0 mod 4) matches for 5<=n<=300:",all(count_fast(n)[0]==F_corrected(n) for n in range(5,301)))
for n in (8,10,12):
    print("  n=%d realizable b:"%n,count_fast(n)[1],[round(math.sqrt((n*(2+R3)-2)**2+(2*b+2-n)**2),3) for b in count_fast(n)[1]])
'''

# ---------------------------------------------------------------------------
# 1978_05: column words
# ---------------------------------------------------------------------------
SOURCES['c5c'] = r'''
import math
from c5b import count_fast
from c5 import geometric
R3=math.sqrt(3)
def word(n,b):
    D=n-2-2*b; tau=D/(n+2*R3-4); d=0; w=[]
    for k in range(2,n):
        if d<tau*(k+2*R3-4): d+=1; w.append(1)
        else: d-=1; w.append(0)
    return w
def balanced(w):
    n=len(w)
    for L in range(1,n+1):
        s=[sum(w[i:i+L]) for i in range(n-L+1)]
        if max(s)-min(s)>1: return False
    return True
def odd_divs(x): return [d for d in range(3,x+1,2) if x%d==0]
for n in range(5,31):
    c,bs=count_fast(n)
    Ds=[n-2-2*b for b in bs]
    print(n,"D:",Ds,"| n-2:",odd_divs(n-2),"3n-2:",odd_divs(3*n-2),"n-1:",odd_divs(n-1))
allbal=True
for n in range(3,121):
    for b in count_fast(n)[1]:
        w=word(n,b)
        if n<=40: assert geometric(tuple(1 if x else -1 for x in w),n) is not None
        if not balanced(w): allbal=False; print("unbalanced",n,b)
print("all Type I column words balanced (n<=120):",allbal)
'''

# ---------------------------------------------------------------------------
# 1978_05: brute-force Steiner minimal trees
# ---------------------------------------------------------------------------
SOURCES['c5d'] = r'''
import math, sys
R3=math.sqrt(3)
def topologies(N):
    tops=[[(0,N),(1,N),(2,N)]]
    for t in range(3,N):
        s=N+t-2; new=[]
        for E in tops:
            for i,(u,v) in enumerate(E):
                new.append(E[:i]+E[i+1:]+[(u,s),(s,v),(t,s)])
        tops=new
    return tops
def relax(E,P,N,sweeps,X=None):
    S=N-2
    nb=[[] for _ in range(S)]
    for u,v in E:
        if u>=N: nb[u-N].append(v)
        if v>=N: nb[v-N].append(u)
    if X is None:
        cx=sum(p[0] for p in P)/N; cy=sum(p[1] for p in P)/N
        X=[(cx+0.37*math.cos(1.7*i+0.3),cy+0.37*math.sin(1.7*i+0.3)) for i in range(S)]
    pos=list(P)+X
    for _ in range(sweeps):
        for i in range(S):
            sx=sy=sw=0.0
            for j in nb[i]:
                q=pos[j]; p=pos[N+i]
                d=math.hypot(q[0]-p[0],q[1]-p[1])
                w=1.0/(d if d>1e-9 else 1e-9)
                sx+=w*q[0]; sy+=w*q[1]; sw+=w
            pos[N+i]=(sx/sw,sy/sw)
    L=sum(math.hypot(pos[u][0]-pos[v][0],pos[u][1]-pos[v][1]) for u,v in E)
    return L,pos[N:]
def smt(n,coarse=40,fine=3000,slack=1.04):
    P=[(2*k,1.0) for k in range(n)]+[(2*k,-1.0) for k in range(n)]; N=2*n
    res=[]
    for E in topologies(N):
        L,X=relax(E,P,N,coarse); res.append((L,E,X))
    best=min(r[0] for r in res); out=[]
    for L,E,X in res:
        if L<=best*slack:
            L2,_=relax(E,P,N,fine,X); out.append(L2)
    return min(out),len(res)
def claimed(n):
    return math.sqrt((n*(2+R3)-2)**2+1) if n%2 else n*(2+R3)-2
if __name__=='__main__':
    for n in (2,3)+((4,) if 'slow' in sys.argv else ()):
        L,cnt=smt(n)
        print("  L_%d: minimum over all %d full topologies (degenerate ones included by relaxation) = %.4f ; theorem: %.4f"%(n,cnt,L,claimed(n)))
        assert abs(L-claimed(n))<2e-3
'''

# ---------------------------------------------------------------------------
# 1978_08: Baxter permutations
# ---------------------------------------------------------------------------
SOURCES['c8'] = r'''
import itertools, math, sys
from fractions import Fraction
from math import comb
def B(n): return sum(comb(n+1,k-1)*comb(n+1,k)*comb(n+1,k+1) for k in range(1,n+1))//(comb(n+1,1)*comb(n+1,2))
def admissible(a):
    """no i<j<k<l with a_k+1 < a_i+1 = a_l < a_j   or   a_j+1 < a_l+1 = a_i < a_k   (1978_08 p.384)"""
    n=len(a); pos={v:i for i,v in enumerate(a)}
    for v in range(1,n):
        p,q=pos[v],pos[v+1]
        if p<q:   # a_i=v at i=p, a_l=v+1 at l=q : need j<k strictly between with a_j>v+1 , a_k<v
            seen_big=False
            for t in range(p+1,q):
                if a[t]>v+1: seen_big=True
                elif a[t]<v and seen_big: return False
        else:     # a_l=v at l=p, a_i=v+1 at i=q : need j<k between with a_j<v , a_k>v+1
            seen_small=False
            for t in range(q+1,p):
                if a[t]<v: seen_small=True
                elif a[t]>v+1 and seen_small: return False
    return True
def baxter_original(pi,printed=False):
    """Baxter's conditions (i),(ii) on I_{2n-1}; pi is a tuple, pi[x-1]=pi(x).
       Corrected (ii): z between x and y (inclusive) => pi(z)>=i if i even, pi(z)<=i+1 if i odd.
       printed=True: the text's version, '>= i+1 if i is odd', read with strict betweenness."""
    M=len(pi)
    if any((x+1-pi[x])%2 for x in range(M)): return False
    inv={v:x for x,v in enumerate(pi)}
    for i in range(1,M):
        x,y=inv[i],inv[i+1]
        lo,hi=min(x,y),max(x,y)
        for z in range(lo+1,hi):
            if i%2==0 and not pi[z]>=i: return False
            if i%2==1 and not (pi[z]>=i+1 if printed else pi[z]<=i+1): return False
    return True
def Ttable(N):
    T=[{(0,0):1}]
    for n in range(N):
        new={}
        for (i,j),v in T[-1].items():
            # label (i+1,j+1) zeros -> children labels
            for m in range(0,i+1): new[(m,j+1)]=new.get((m,j+1),0)+v
            for m in range(0,j+1): new[(i+1,m)]=new.get((i+1,m),0)+v
        T.append(new)
    return T
def Ttable_by_recurrence(N):
    T=[{(0,0):1}]
    for n in range(N):
        old=T[-1]; new={}
        for i in range(-1,n+2):      # (2) is needed for i,j>=-1 (entries T(i,0), T(0,j)); negative indices give 0
            for j in range(-1,n+2):
                s=sum(old.get((i+k,j),0)+old.get((i,j+k),0) for k in range(1,n+3))
                if s: new[(i+1,j+1)]=s
        T.append(new)
    return T
def insertion_labels(n):
    """direct: for each admissible arrangement of I_n count allowed insertion positions of n+1 before/after the position of n"""
    out={}
    for a in itertools.permutations(range(1,n+1)):
        if not admissible(a): continue
        istar=a.index(n); before=after=0
        for p in range(n+1):
            if admissible(a[:p]+(n+1,)+a[p:]):
                if p<=istar: before+=1
                else: after+=1
        out[(before-1,after-1)]=out.get((before-1,after-1),0)+1
    return out
def D(n,k,i,j,strict=False):
    def c(x,y):
        if y==0 and not strict: return 1     # (18) needs C(-1,0)=1 at k=1,i=0 and k=n,j=0, against the stated convention
        return comb(x,y) if 0<=y<=x else 0
    val=Fraction(c(n+1,k)*c(n+1,k+i+1)*c(n+1,k-j-1),c(n+1,1)*c(n+1,2))
    return val*(c(k+i-2,i)*c(n+j-k-1,j)-c(k+i-2,i-1)*c(n+j-k-1,j-1))
def Qpolys(N):
    """Q_{n,k}(x,y) from recurrence (14), as dicts {(i,j):coef}"""
    Q={(1,1):{(0,0):1}}
    def get(n,k): return Q.get((n,k),{})
    for n in range(1,N):
        for k in range(1,n+2):
            new={}
            A=get(n,k); Bq=get(n,k-1)
            # (1/y)(A(x,0)(1+y)^k - A(x,y))
            for (i,j),v in A.items():
                if j==0:
                    for t in range(1,k+1): new[(i,t-1)]=new.get((i,t-1),0)+v*comb(k,t)
                else: new[(i,j-1)]=new.get((i,j-1),0)-v
            # (1/x)(Bq(0,y)(1+x)^{n+2-k} - Bq(x,y))
            for (i,j),v in Bq.items():
                if i==0:
                    for t in range(1,n+3-k): new[(t-1,j)]=new.get((t-1,j),0)+v*comb(n+2-k,t)
                else: new[(i-1,j)]=new.get((i-1,j),0)-v
            Q[(n+1,k)]={key:v for key,v in new.items() if v}
    return Q
if __name__=='__main__':
    slow='slow' in sys.argv
    print("1978_08 Baxter permutations")
    assert [B(n) for n in range(1,11)]==[1,2,6,22,92,422,2074,10754,58202,326240]
    assert B(20)==29949238543316 and B(30)==7101857696077190042814
    assert B(40)==2554987813422078288794169298972 and B(50)==1163558691573487855005674103586862832160
    print("  formula (1) reproduces Table IV (n=1..10, 20, 30, 40, 50)")
    assert admissible((2,6,3,1,5,4)) and admissible((5,1,4,3,7,6,2)) and not admissible((2,4,1,3))
    N=9 if slow else 8
    cnt=[sum(1 for a in itertools.permutations(range(1,n+1)) if admissible(a)) for n in range(1,N+1)]
    assert cnt==[B(n) for n in range(1,N+1)]
    print("  admissible arrangements counted directly, n=1..%d:"%N,cnt)
    orig=[]; prt=[]
    for n in range(1,6 if not slow else 7):
        M=2*n-1; odds=list(range(1,M+1,2)); evens=list(range(2,M+1,2)); c=0; cp=0
        for po in itertools.permutations(odds):
            for pe in itertools.permutations(evens):
                pi=[0]*M
                for x,v in zip(odds,po): pi[x-1]=v
                for x,v in zip(evens,pe): pi[x-1]=v
                pi=tuple(pi)
                if baxter_original(pi): c+=1
                if baxter_original(pi,printed=True): cp+=1
        orig.append(c); prt.append(cp)
    assert orig==[B(n) for n in range(1,len(orig)+1)]
    assert prt==[2**(n-1) for n in range(1,len(prt)+1)]
    print("  Baxter's conditions (i),(ii) on I_{2n-1}, with (ii) corrected to 'pi(z)<=i+1 if i is odd': counts",orig)
    print("    as printed ('>= i+1 if i is odd', strict betweenness) the counts would be",prt)
    T=Ttable(12); T2=Ttable_by_recurrence(8)
    assert all(T[n]==T2[n] for n in range(9))
    for n in range(0,11):
        assert sum(T[n].values())==B(n+1)
        if n>=1: assert sum(v for (i,j),v in T[n].items() if j==0)==B(n) and T[n+1].get((1,0),0)==B(n)
        assert all(T[n].get((j,i),0)==v for (i,j),v in T[n].items())
    assert [T[5].get((4-t,t),0) for t in range(5)]==[10,24,30,24,10] and T[4][(1,1)]==12 and T[5][(1,1)]==44
    for n in range(1,7):
        assert insertion_labels(n)==T[n-1], n
    print("  recurrence (2) = succession rule (p,q)->(1..p,q+1),(p+1,1..q); Table I reproduced; labels confirmed by direct insertion for n<=6; (3),(4) hold")
    # second recurrence C_n(i,j)
    R=14
    C=[[[1]*(R+2) for _ in range(R+2)]]
    for n in range(0,6):
        prev=C[-1]; size=len(prev)-1
        C.append([[sum(prev[ii][j+1] for ii in range(i+1))+sum(prev[i+1][jj] for jj in range(j+1)) for j in range(size)] for i in range(size)])
    assert C[1][2][1]==5 and C[2][0][0]==6 and C[2][1][1]==18 and C[2][2][2]==36 and C[3][0][0]==22 and C[3][2][1]==138 and C[3][1][1]==86
    assert [C[n][0][0] for n in range(0,7)]==[B(n+1) for n in range(0,7)]
    for n in range(0,5):
        for m in range(0,5):
            assert sum(C[n][i][j]*v for (i,j),v in T[m].items())==B(n+m+1)
    print("  C_n(i,j): Table II reproduced, C_1=i+j+2, B(n+1)=C_n(0,0), and (6) B(n+m+1)=sum C_n T_m")
    Q=Qpolys(11)
    bad=0
    for (n,k),poly in Q.items():
        keys=set(poly)|{(i,j) for i in range(0,n+1) for j in range(0,n+1)}
        for (i,j) in keys:
            if D(n,k,i,j)!=poly.get((i,j),0): bad+=1
    assert bad==0
    assert D(5,1,0,0)==1 and D(5,1,0,0,strict=True)==0   # the printed convention 'C(x,y)=0 if y>x' would kill D_{n,1,0,0}
    assert D(9,2,0,0)==120 and D(9,3,1,1)==7392 and D(9,4,2,1)==65520 and D(9,5,1,1)==120960 and D(9,5,0,0)==24696 and D(9,5,4,3)==980
    assert all(sum(D(n,k,0,0) for k in range(1,n+1))==B(n) for n in range(1,12))
    mx=0
    for (n,k),poly in Q.items():
        if n==9:
            for v in poly.values():
                x=v; p=2
                while x>1:
                    while x%p==0: x//=p; mx=max(mx,p)
                    p+=1
    print("  closed form (18) agrees with the polynomials Q_{n,k} generated from (14) for n<=11; Table III spot values ok; largest prime factor among D_{9,k,i,j}:",mx)
    # Mallows: D_{n,k,0,0} = # reduced Baxter permutations with k-1 rises
    for n in range(1,8):
        byr={}
        for a in itertools.permutations(range(1,n+1)):
            if admissible(a):
                r=sum(1 for t in range(n-1) if a[t]<a[t+1]); byr[r]=byr.get(r,0)+1
        assert all(byr.get(k-1,0)==D(n,k,0,0) for k in range(1,n+1))
    print("  Mallows (note added in proof): D_{n,k,0,0} = number with exactly k-1 rises pi(i)<pi(i+1) (k counts a conventional leading rise), n<=7")
    # Bruckman recurrence (21)
    for n in range(4,60):
        assert (n+1)*(n+2)*(n+3)*(3*n-2)*B(n)==2*(n+1)*(9*n**3+3*n**2-4*n+4)*B(n-1)+(3*n-1)*(n-2)*(15*n**2-5*n-14)*B(n-2)+8*(3*n+1)*(n-2)**2*(n-3)*B(n-3)
    print("  Bruckman's recurrence (21) holds for 4<=n<60")
    def lead(n): return 32*2.0**(3*n)/(n**4*math.pi*math.sqrt(3))
    print("  B(50)=%.5e ; two-term asymptotic (20) = %.5e"%(B(50),lead(50)*(1-22/150)))
    for n in (200,400,800):
        r=B(n)/ (32*Fraction(2)**(3*n)/n**4) ; r=float(r)*math.pi*math.sqrt(3)
        print("    n=%d: B(n)/leading = %.6f ; n(1-ratio) = %.4f (22/3 = 7.3333)"%(n,r,n*(1-r)))
    # insertion vectors of the two examples on p.384
    def insvec(a):
        n=len(a); return tuple(0 if admissible(a[:p]+(n+1,)+a[p:]) else 1 for p in range(n+1))
    assert insvec((2,6,3,1,5,4))==(0,0,0,1,1,0,0) and insvec((5,1,4,3,7,6,2))==(0,1,1,1,0,0,0,0)
    assert insvec((7,2,6,3,1,5,4))==(0,0,1,0,1,1,0,0) and insvec((2,6,7,3,1,5,4))==(0,0,0,0,1,1,0,0) and insvec((2,6,3,1,5,4,7))==(0,0,1,1,1,1,0,0)
    print("  insertion vectors of the worked examples on p.384 reproduced")
    # the summands as generalized binomial coefficients: Pascal (a_m=m), Runyon/Narayana (triangular), Baxter (tetrahedral)
    def genbin(a,m,j):
        num=den=1
        for i in range(1,j+1): num*=a(m-i+1); den*=a(i)
        assert num%den==0
        return num//den
    tri=lambda m: m*(m+1)//2
    tet=lambda m: m*(m+1)*(m+2)//6
    for n in range(1,13):
        for k in range(1,n+1):
            assert genbin(tet,n-1,k-1)==D(n,k,0,0)
            assert genbin(tri,n-1,k-1)==comb(n,k)*comb(n,k-1)//n      # Narayana = Runyon numbers of 1966_03
    print("  D_{n,k,0,0} = generalized binomial coefficient [n-1 choose k-1] over the tetrahedral numbers; the triangular numbers give the Runyon (Narayana) numbers, row sums Catalan")
'''

# ---------------------------------------------------------------------------
# 1978_10: bandwidth
# ---------------------------------------------------------------------------
SOURCES['c10'] = r'''
import sys, random
sys.setrecursionlimit(10000)
from treelib import trees
FIG1="A-B A-C B-E C-E C-D E-F F-G G-H H-I F-J I-J J-K K-L L-O O-R L-M M-N O-P P-Q R-S S-T T-U U-V V-W U-X U-Y X-Y X-Z X-& Y-&".split()
def graph(edges):
    adj={}
    for e in edges:
        u,v=e.split('-'); adj.setdefault(u,set()).add(v); adj.setdefault(v,set()).add(u)
    return adj
def bw(adj,s):
    pos={v:i for i,v in enumerate(s) if v!='_'}
    assert set(pos)==set(adj) and len(pos)==len([c for c in s if c!='_'])
    return max(abs(pos[u]-pos[v]) for u in adj for v in adj[u])
def layouts(adj,prefix='',blanks=False,count=True,stretch=None,limit=None):
    """bandwidth-2 layouts extending prefix. blanks=False: compact strings only.
       stretch: set of frozenset pairs that must be exactly 2 apart. Returns the number (or stops at limit)."""
    n=len(adj); res=[0]
    def ok_place(s,v):
        p=len(s)
        for w in adj[v]:
            if w in s:
                q=s.index(w)
                if p-q>2: return False
                if stretch and frozenset((v,w)) in stretch and p-q!=2: return False
        return True
    def closed(s):
        # the cell two back must have all its neighbours placed once the next cell is filled; checked lazily:
        if len(s)>=3:
            v=s[-3]
            if v!='_' and any(w not in s for w in adj[v]): return False
        return True
    def rec(s,placed):
        if limit and res[0]>=limit: return
        if placed==n:
            res[0]+=1; return
        for v in adj:
            if v not in s and ok_place(s,v):
                t=s+[v]
                if closed(t): rec(t,placed+1)
        if blanks and s and s[-1]!='_':
            t=s+['_']
            if closed(t): rec(t,placed)
    s=list(prefix)
    for i in range(len(s)):
        if s[i]!='_':
            assert ok_place(s[:i],s[i]),"prefix not a partial layout"
    for i in range(3,len(s)+1):
        if not closed(s[:i]): return 0
    rec(s,len([c for c in s if c!='_']))
    return res[0]
def levels(adj):
    INF=10**9; l={v:(1 if len(adj[v])==1 else INF) for v in adj}
    changed=True
    while changed:
        changed=False
        for v in adj:
            if l[v]==INF and len(adj[v])==2:
                ks=[l[w] for w in adj[v] if l[w]<INF]
                if ks: l[v]=min(ks)+1; changed=True
    return l
def chain_pairs(adj):
    l=levels(adj); INF=10**9
    return {frozenset((u,v)) for u in adj for v in adj[u] if l[u]<INF and l[v]<INF and abs(l[u]-l[v])==1}
if __name__=='__main__':
    slow='slow' in sys.argv
    print("1978_10 bandwidth")
    G=graph(FIG1); assert len(G)==27 and sum(len(a) for a in G.values())==60
    sol="DACBEGFHJIKNLMOPRQSWTVUYX&Z"
    assert bw(G,sol)==2 and bw(G,sol[::-1])==2 and sol[::-1]=="Z&XYUVTWSQRPOMLNKIJHFGEBCAD"
    l=levels(G); INF=10**9
    assert sorted(v for v in G if l[v]==1)==sorted("DNQWZ") and sorted(v for v in G if l[v]==2)==sorted("MPV") and all(l[v]==INF for v in G if v not in "DNQWZMPV")
    total=layouts(G)
    print("  Fig. 1: the printed layout has bandwidth 2; chain levels as in Fig. 2; number of compact bandwidth-2 layouts (both directions counted):",total)
    assert layouts(G,'DC',blanks=True,limit=1)==0 and layouts(G,'DA',blanks=True,limit=1)==1
    assert layouts(G,'Z&XYUVTWSNRMOLPK',blanks=True,limit=1)==0 and layouts(G,'Z&XYUVTWSQRPOML',blanks=True,limit=1)==1
    print("  no layout begins DC; one begins DA; the 'tempting alternative' Z&XYUVTWSNRMOLPK cannot be completed (blanks allowed)")
    G2=graph([e for e in FIG1 if e!='F-J']+['F-*','*-J'])
    s2="Z&XYUVTWSQRPOMLNKIJH*GFDECBA"
    assert bw(G2,s2)==2
    print("  modified graph (F-*-J): printed layout has bandwidth 2; compact layouts:",layouts(G2))
    # the Lemma: every graph of bandwidth 2 has a chain-stretched layout (blanks allowed) -- all trees with <= N vertices
    N=11 if slow else 9
    table=[]
    for nv in range(4,N+1):
        nb2=0; nst=0
        for t in trees(nv-1):
            adj={i:set(nb) for i,nb in enumerate(t)}       # treelib gives adjacency lists
            assert len(adj)==nv
            if max(len(a) for a in adj.values())<=2: continue      # a path: bandwidth 1
            if layouts(adj,limit=1)==0: continue
            nb2+=1
            if layouts(adj,blanks=True,stretch=chain_pairs(adj),limit=1)==1: nst+=1
        table.append((nv,nb2,nst)); assert nb2==nst
    print("  trees of bandwidth exactly 2 by number of vertices, and how many have a chain-stretched layout:",table)
    # arithmetic of the reduction in section 8
    random.seed(1)
    for _ in range(200):
        n=random.randint(1,6); A=random.randint(4,40); lg=1
        while 2**lg<6*n*A+9*n-5: lg+=1
        k=2**lg; d=lg*k; c=12*d*n*A
        a=[A]*n  # any multiset with sum nA: only the sum enters
        heads=3*(2*d*k-1); Ps=sum(2*d*k-1-c-18*d*i+12*d for i in range(1,n+1)); Fs=sum(2*d*k-1-6*d*i for i in range(1,n+1))
        tent=3*n*4*d*n+2*6*d*n*(n*A); bnd=2*n+4
        assert heads+Ps+Fs+tent+bnd==(2*n+3)*(2*d*k)+1
        assert (4*n+7-1)*d+1==4*d*n+6*d+1
        assert 2*d*k-1-c-18*d*n+12*d>=2*d-1 and (k//2<6*n*A+9*n-5 or lg==1)
        assert sum(2**lg-2**j for j in range(lg))==lg*k-2**lg+1==d-k+1
        for i in range(1,n+1):
            assert c+18*d*i-12*d-3*(i-1)*2*d==12*d*n*A+12*d*i-6*d and 3*(4*d*n-(2*n-2*i+1)*2*d)==12*d*i-6*d
    print("  section 8 bookkeeping: total vertex count (2n+3)(2dk)+1, stem length, k>=6nA+9n-5, head filling, lemma counts -- all consistent")
'''

# ---------------------------------------------------------------------------
# 1978_11: addition chains with multiplicative cost
# ---------------------------------------------------------------------------
SOURCES['c11'] = r'''
import sys, time
sys.setrecursionlimit(100000)
def g(n):
    if n==1: return 0
    h=n//2
    return g(h)+h*h+(2*h if n%2 else 0)
def binary_cost(n,L):
    """cost of the binary chain: n->2n by (n,n); n->2n+1 by (n,n),(2n,1) or (n,1),(n+1,n), whichever is cheaper"""
    if n==1: return 0
    h=n//2
    c=binary_cost(h,L)+L(h,h)
    if n%2: c=binary_cost(h,L)+min(L(h,h)+L(2*h,1),L(h,1)+L(h+1,h))
    return c
class Chains:
    """exact minimum cost f_L(n) of a chain to n under step cost L(a,b) (a<=b), by top-down branch and bound:
       keep the set U of numbers still to be produced, split the largest one in every way."""
    def __init__(self,L,tol=1e-9):
        self.L=L; self.F={1:0}; self.lb={1:0}; self.tol=tol
    def f(self,n):
        for m in range(2,n+1):
            if m not in self.F: self._solve(m)
        return self.F[n]
    def _solve(self,n):
        L=self.L; F=self.F; lb=self.lb
        lb[n]=min(L(a,n-a) for a in range(1,n//2+1))
        best=[binary_cost(n,L)]
        def rec(U,cost):
            # U: sorted tuple (descending) of unresolved numbers >1
            if not U:
                if cost<best[0]-self.tol: best[0]=cost
                return
            s=U[0]
            bound=cost+max(F.get(s,0) if s<n else 0, sum(lb[u] for u in U))
            if bound>=best[0]-self.tol: return
            rest=U[1:]
            for a in range(s//2,0,-1):
                b=s-a
                c=cost+L(a,b)
                if c>=best[0]-self.tol: continue
                new=set(rest)
                if a>1: new.add(a)
                if b>1: new.add(b)
                rec(tuple(sorted(new,reverse=True)),c)
        rec((n,),0)
        F[n]=best[0]
def first_failure(L,N):
    ch=Chains(L)
    for n in range(2,N+1):
        b=binary_cost(n,L); f=ch.f(n)
        if f<b-1e-9: return n,b,f
    return None
if __name__=='__main__':
    slow='slow' in sys.argv
    print("1978_11 addition chains with multiplicative cost")
    mul=lambda a,b:a*b
    assert [g(n) for n in range(1,11)]==[0,1,3,5,9,12,18,21,29,34]
    N=64 if slow else 40
    t0=time.time(); ch=Chains(mul)
    vals=[ch.f(n) for n in range(1,N+1)]
    assert vals==[g(n) for n in range(1,N+1)] and all(binary_cost(n,mul)==g(n) for n in range(1,200))
    print("  f(n)=g(n) by exhaustive search for n<=%d [%.1fs]; Table 1:"%(N,time.time()-t0),vals[:10])
    for t in range(0,12):
        for m in range(1,200,2):
            if 2**t*m>1: assert g(2**t*m)-g(2**t*m-1)==t+m-1
    for x in range(1,2000):
        gx=g(x)
        for n in range(x+2,2*x+2):
            assert g(n)-gx>=(n-x)**2+2*x-n
    assert all(g(2*x)-g(x)==x*x and g(2*x+1)-g(x)==x*x+2*x for x in range(1,1000))
    print("  Fact 1 and Fact 2 hold (x<2000); the two realisations of 2n+1 cost the same: n*n+2n = n+(n+1)n")
    r=first_failure(lambda a,b:a+b,40)
    assert r==(15,39,35)
    print("  cost a+b: binary chain first fails at n=%d (binary %s, optimum %s: 1,2,3,5,10,15)"%r)
    r=first_failure(lambda a,b:(a+1)*(b+1),N)
    assert r==(15,126,124) and 4+6+16+28+70==124
    print("  cost (a+1)(b+1): binary chain NOT optimal at n=15: binary 126, chain 1,2,3,6,9,15 costs 124 (the paper says binary is optimal)")
    for d in (2,3,4,5,10):
        assert first_failure(lambda a,b,d=d:(a*d+1)*(b*d+1),48) is None
    print("  cost (ad+1)(bd+1), d=2,3,4,5,10: binary optimal for n<=48")
    r=first_failure(lambda a,b:1,40)
    print("  cost 1 (ordinary addition chains): binary first fails at n=%d (%s steps vs %s)"%r)
    # the family (ab)^alpha
    def diff15(al): return (3**al+7**al+12**al+56**al)-(6**al+25**al+50**al)   # binary minus the chain 1,2,3,5,10,15
    lo,hi=0.6,0.8
    for _ in range(60):
        mid=(lo+hi)/2
        if diff15(mid)<0: hi=mid
        else: lo=mid
    a0=lo
    for al in (a0-0.001,a0+0.001):
        L=lambda a,b,al=al:(a*b)**al
        assert (Chains(L).f(15)<binary_cost(15,L)-1e-12)==(al<a0)
    print("  cost (ab)^alpha: at n=15 the chain 1,2,3,5,10,15 beats the binary chain iff alpha < %.6f (root of 3^a+7^a+12^a+56^a = 6^a+25^a+50^a)"%a0)
    res=[]
    for al,NN in ((0.25,40),(0.5,40),(0.7,40),(0.7025,128),(0.71,64),(0.75,96),(0.9,96),(1.0,96),(1.1,128),(1.15,64),(1.2,64),(1.5,40),(2.0,40)):
        r=first_failure(lambda a,b,al=al:(a*b)**al,NN)
        res.append((al,NN,r[0] if r else None))
    print("     (alpha, N, least n<=N where binary is not optimal):",res)
    assert all((r is None)==(a0<al<=1.0) for al,NN,r in res)
    # for alpha>1 the chain ...,2j,4j,4j+1,4j+2 eventually beats ...,2j+1,4j+2
    def gain(al,j): return ((2*j+1)**2)**al+min((j*j)**al+(2*j)**al,j**al+(j*(j+1))**al)-((j*j)**al+(4*j*j)**al+(4*j)**al+(4*j+1)**al)
    for al in (1.05,1.1,1.2):
        j=1
        while gain(al,j)<=0: j+=1
        print("     alpha=%.2f: adding 1 twice beats the last squaring from n=4j+2=%d on"%(al,4*j+2))
    # closed forms for g
    assert all(g(2**k)==(4**k-1)//3 for k in range(0,12))
    def g_closed(n):
        tot=0; j=1
        while n>>j:
            tot+=(n>>j)**2+2*((n>>(j-1))&1)*(n>>j); j+=1
        return tot
    assert all(g(n)==g_closed(n) for n in range(1,5000))
    print("  g(2^k)=(4^k-1)/3 and g(n)=sum_j floor(n/2^j)^2+2 sum_j eps_{j-1} floor(n/2^j): n<5000")
'''

# ---------------------------------------------------------------------------
# 1978_12: Facts 1-4, Lemma 1, the Theorem, Table III, unimodality, inertia
# ---------------------------------------------------------------------------
SOURCES['c12'] = r'''
import sys, itertools
from fractions import Fraction as Fr
from treelib import trees
def dist_matrix(adj):
    n=len(adj); D=[[0]*n for _ in range(n)]
    for s in range(n):
        seen={s:0}; q=[s]
        for u in q:
            for v in adj[u]:
                if v not in seen: seen[v]=seen[u]+1; q.append(v)
        for v,d in seen.items(): D[s][v]=d
        assert len(seen)==n
    return D
def charpoly(A):
    """coefficients c[0..n] of det(xI-A)=sum c[k] x^k (Faddeev-LeVerrier, exact integers)"""
    n=len(A); c=[0]*(n+1); c[n]=1
    M=[[0]*n for _ in range(n)]
    for k in range(1,n+1):
        # M = A*M + c[n-k+1] I
        AM=[[sum(A[i][t]*M[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        for i in range(n): AM[i][i]+=c[n-k+1]
        M=AM
        tr=sum(sum(A[i][t]*M[t][i] for t in range(n)) for i in range(n))
        assert tr%k==0
        c[n-k]=-tr//k
    return c
def delta(adj):
    """delta_k(T): det(D-xI)=sum delta_k x^k"""
    D=dist_matrix(adj); n=len(D); c=charpoly(D)
    return [(-1)**n*x for x in c]
def det(M):
    M=[[Fr(x) for x in r] for r in M]; n=len(M); d=Fr(1)
    for i in range(n):
        p=next((r for r in range(i,n) if M[r][i]!=0),None)
        if p is None: return Fr(0)
        if p!=i: M[i],M[p]=M[p],M[i]; d=-d
        d*=M[i][i]
        for r in range(i+1,n):
            f=M[r][i]/M[i][i]
            if f:
                for cc in range(i,n): M[r][cc]-=f*M[i][cc]
    return d
def matmul(A,B): return [[sum(A[i][t]*B[t][j] for t in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def transpose(A): return [list(r) for r in zip(*A)]
def edges_of(adj): return [(u,v) for u in range(len(adj)) for v in adj[u] if u<v]
def weights(adj,D,S):
    """for the subforest with edge set S: pi, sum_C (1/|C|) sum (d-1)^2, sum_C (1/|C|) sum d, sum_C ||C||/|C|"""
    comp={}
    def find(x):
        while comp.get(x,x)!=x: x=comp[x]
        return x
    for u,v in S:
        comp.setdefault(u,u); comp.setdefault(v,v)
        a,b=find(u),find(v)
        if a!=b: comp[a]=b
    groups={}
    for x in comp: groups.setdefault(find(x),[]).append(x)
    pi=1; s2=Fr(0); s1=Fr(0); se=Fr(0)
    for C in groups.values():
        m=len(C); pi*=m
        s2+=Fr(sum((D[x][y]-1)**2 for x,y in itertools.combinations(C,2)),m)
        s1+=Fr(sum(D[x][y] for x,y in itertools.combinations(C,2)),m)
        se+=Fr(m-1,m)
    return pi,s2,s1,se
def A_coeffs(adjF):
    """A_F^{(k)} for k=||F||-1, ||F||, ||F||+1 (Facts 5, 6, 7) for a forest given by adjacency lists (no isolated vertices)"""
    comps=[]; seen=set(); n=len(adjF)
    D=[[None]*n for _ in range(n)]
    for s in range(n):
        dist={s:0}; q=[s]
        for u in q:
            for v in adjF[u]:
                if v not in dist: dist[v]=dist[u]+1; q.append(v)
        for v,d in dist.items(): D[s][v]=d
        if s not in seen: comps.append(sorted(dist)); seen|=set(dist)
    E=sum(len(a) for a in adjF)//2; pi=1; s2=s1=se=Fr(0)
    for C in comps:
        m=len(C); pi*=m
        s2+=Fr(sum((D[x][y]-1)**2 for x,y in itertools.combinations(C,2)),m)
        s1+=Fr(sum(D[x][y] for x,y in itertools.combinations(C,2)),m)
        se+=Fr(m-1,m)
    return pi*(Fr(E,2)-s2), 4*pi*(E-s1), 4*pi*(se-1)
def forest(*parts):
    """disjoint union; each part is ('P',m) path with m edges, ('S',m) star with m edges, or an explicit edge list"""
    adj=[]
    for p in parts:
        base=len(adj)
        if p[0]=='P': ed=[(i,i+1) for i in range(p[1])]
        elif p[0]=='S': ed=[(0,i) for i in range(1,p[1]+1)]
        else: ed=p
        nv=max(max(e) for e in ed)+1
        adj+= [[] for _ in range(nv)]
        for u,v in ed: adj[base+u].append(base+v); adj[base+v].append(base+u)
    return adj
def theorem_rhs(adj,D,k):
    n=len(adj); E=edges_of(adj); tot=Fr(0)
    if 0<=k+1<=len(E):
        for S in itertools.combinations(E,k+1):
            pi,s2,s1,se=weights(adj,D,S); tot+=pi*(Fr(k+1,2)-s2)
    if 0<=k<=len(E):
        for S in itertools.combinations(E,k):
            pi,s2,s1,se=weights(adj,D,S); tot+=4*pi*(k-s1)
    if 0<=k-1<=len(E):
        for S in itertools.combinations(E,k-1):
            pi,s2,s1,se=weights(adj,D,S); tot+=4*pi*(se-1)
    return tot
def inertia(c):
    """(n+, n-, n0) of a real-rooted polynomial sum c[k]x^k by Descartes' rule"""
    n=len(c)-1; z=0
    while c[z]==0: z+=1
    def changes(cs):
        cs=[x for x in cs if x!=0]
        return sum(1 for a,b in zip(cs,cs[1:]) if (a>0)!=(b>0))
    pos=changes(c); neg=changes([x*(-1)**i for i,x in enumerate(c)])
    assert pos+neg+z==n
    return pos,neg,z
if __name__=='__main__':
    slow='slow' in sys.argv
    print("1978_12 distance matrix polynomials of trees")
    # Facts 1-4, Lemma 1
    cnt=0
    for nv in range(2,9):
        for adj in trees(nv-1):
            n=nv; D=dist_matrix(adj); deg=[len(a) for a in adj]
            B=[[0]+[1]*(n-1)]+[[1]+[(-2 if i==j else 0) for j in range(1,n)] for i in range(1,n)]
            N=[[1 if D[0][j]==D[0][i]+D[i][j] else 0 for j in range(n)] for i in range(n)]
            assert matmul(matmul(transpose(N),B),N)==D                                   # Fact 1
            Ns=[[1 if i==j else (-1 if D[i][j]==1 and D[0][j]==1+D[0][i] else 0) for j in range(n)] for i in range(n)]
            I=[[int(i==j) for j in range(n)] for i in range(n)]
            assert matmul(N,Ns)==I                                                       # Fact 2
            L=[[ (deg[i]+(1 if i==0 else 0)) if i==j else (-1 if j in adj[i] else 0) for j in range(n)] for i in range(n)]
            assert matmul(Ns,transpose(Ns))==L                                           # Fact 3
            Dinv=[[Fr((2-deg[i])*(2-deg[j]),2*(n-1))+(Fr(-deg[i],2) if i==j else Fr(1 if j in adj[i] else 0,2)) for j in range(n)] for i in range(n)]
            assert matmul(D,Dinv)==I                                                     # Lemma 1
            for lam in (Fr(1),Fr(-2),Fr(3,7)):
                Dp=[[-(n-1)]+[2-deg[j] for j in range(n)]]+[[2-deg[i]]+[(-2*lam-deg[i]) if i==j else (1 if j in adj[i] else 0) for j in range(n)] for i in range(n)]
                dstar=det([[Dinv[i][j]-(lam if i==j else 0) for j in range(n)] for i in range(n)])
                assert det(Dp)==-(n-1)*2**n*dstar                                        # Fact 4
            cnt+=1
    print("  Fact 1 (D=N^T B N), Fact 2, Fact 3 (N*N*^T = Laplacian + e1e1^T), Lemma 1 (D^-1 = -L/2 + (2-d)(2-d)^T/(2(n-1))), Fact 4: all",cnt,"trees with <=8 vertices")
    # the Theorem (42)
    NV=11 if slow else 9; cnt=0
    for nv in range(2,NV+1):
        for adj in trees(nv-1):
            n=nv; D=dist_matrix(adj); dl=delta(adj)
            assert dl[n]==(-1)**n and dl[n-1]==0 and dl[0]==(-1)**(n-1)*(n-1)*2**(n-2)
            for k in range(0,n-1):
                rhs=theorem_rhs(adj,D,k)
                assert Fr(dl[k])==(-1)**(n-1)*Fr(2)**(n-k-2)*rhs,(nv,k)
                assert (-1)**(n-1)*dl[k]>0                                               # (44)
            assert theorem_rhs(adj,D,n-1)==0
            # identity (43)
            E=edges_of(adj)
            sv=sum(D[x][y] for x,y in itertools.combinations(range(n),2))
            se=sum(min(D[a][c],D[a][d],D[b][c],D[b][d]) for (a,b),(c,d) in itertools.combinations(E,2))
            assert sv-se==(n-1)**2
            cnt+=1
    print("  Theorem (42) holds for every k and every tree with <=%d vertices (%d trees); (43) and (44) too"%(NV,cnt))
    # Table III spot checks
    tab={('P',1):(1,4,-4),('P',2):(2,8,-4),('S',3):(3,12,-4),('P',3):(0,8,-4),('S',4):(4,16,-4),('P',4):(-10,0,-4),('S',5):(5,20,-4),('P',5):(-35,-20,-4)}
    for key,val in tab.items(): assert A_coeffs(forest(key))==val,key
    assert A_coeffs(forest(('P',1),('P',1)))==(4,16,0) and A_coeffs(forest(('P',1),('P',2)))==(7,28,4) and A_coeffs(forest(('P',1),('P',1),('P',1)))==(12,48,16)
    assert A_coeffs(forest([(0,1),(1,2),(1,3),(3,4)]))==(-2,8,-4)       # spider with legs 2,1,1
    assert A_coeffs(forest(*[('P',1)]*4))==(32,128,64) and A_coeffs(forest(*[('P',1)]*5))==(80,320,192)
    print("  Table III: 13 rows recomputed from Facts 5-7")
    # Fact 9 and the pair F, F'
    for ms in ((1,),(2,3),(1,1,4),(5,2,2)):
        a=A_coeffs(forest(*[('S',m) for m in ms])); assert a[1]==4*a[0]
    F1=forest(('S',1),*[('S',3)]*3,*[('S',5)]*3,('S',11)); F2=forest(*[('S',2)]*4,*[('S',7)]*4)
    a1,a2=A_coeffs(F1),A_coeffs(F2)
    assert a1==a2==(2**11*3**3*37,2**13*3**3*37,2**13*3**3*31)
    print("  Fact 9; the pair F=S1+3S3+3S5+S11, F'=4S2+4S7 has equal coefficients (2^11 3^3 37, 2^13 3^3 37, 2^13 3^3 31) -- the paper prints 2^11 3^3 31 for the third")
    assert A_coeffs(forest(('S',6)))[0]==6 and len(forest(('S',6)))==7   # pi(S_m)=m+1, A^{(m-1)}=m
    # McKay's pair (17 vertices), edge lists found in batch 09
    T1=[(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(3,7),(4,8),(6,9),(7,10),(8,11),(8,12),(9,13),(9,14),(13,15),(14,16)]
    T2=[(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(3,7),(4,8),(8,9),(8,10),(9,11),(10,12),(11,13),(12,14),(13,15),(13,16)]
    d1,d2=delta(forest(T1)),delta(forest(T2))
    assert d1==d2 and sorted(map(len,forest(T1)))==sorted(map(len,forest(T2)))
    print("  the 17-vertex pair of batch 09 (= Fig. 18, McKay) has equal distance polynomials")
    # unimodality and the position of the maximum
    NV=14 if slow else 12; bad_uni=0; first_off=None
    for nv in range(3,NV+1):
        for adj in trees(nv-1):
            n=nv; dl=delta(adj); seq=[(-1)**(n-1)*dl[k]//2**(n-k-2) for k in range(0,n-1)]
            assert all((-1)**(n-1)*dl[k]%2**(n-k-2)==0 for k in range(0,n-1))
            pk=seq.index(max(seq))
            if not (all(seq[i]<=seq[i+1] for i in range(pk)) and all(seq[i]>=seq[i+1] for i in range(pk,len(seq)-1))): bad_uni+=1
            if pk!=n//2 and first_off is None: first_off=(n,pk,sorted(map(len,adj),reverse=True))
    print("  normalised coefficients unimodal for all trees with <=%d vertices: %s; first tree whose peak is not at floor(n/2): %s"%(NV,bad_uni==0,first_off))
    peaks=[]
    for n in list(range(4,31))+([40] if slow else []):
        dl=delta(forest(('P',n-1))); seq=[(-1)**(n-1)*dl[k]//2**(n-k-2) for k in range(0,n-1)]
        peaks.append((n,seq.index(max(seq))))
    off=[(n,p) for n,p in peaks if p!=n//2]
    print("  paths: (n, peak) where the peak differs from floor(n/2):",off[:12])
    stars=[(n,[(-1)**(n-1)*x//2**(n-k-2) for k,x in enumerate(delta(forest(('S',n-1)))[:n-1])]) for n in (10,20)]
    assert all(s.index(max(s))==n//2 for n,s in stars)
    # a graph with more positive than negative distance eigenvalues: the Paley graph on 13 vertices
    q=13; QR={(x*x)%q for x in range(1,q)}
    Dm=[[0 if i==j else (1 if (i-j)%q in QR else 2) for j in range(q)] for i in range(q)]
    print("  inertia (n+, n-, n0) of the distance matrix: Paley(13):",inertia(charpoly(Dm)),end="")
    q=17; QR={(x*x)%q for x in range(1,q)}
    Dm=[[0 if i==j else (1 if (i-j)%q in QR else 2) for j in range(q)] for i in range(q)]
    print("; Paley(17):",inertia(charpoly(Dm)),end="")
    K23=[[0,2,1,1,1],[2,0,1,1,1],[1,1,0,2,2],[1,1,2,0,2],[1,1,2,2,0]]
    print("; K_{2,3}:",inertia(charpoly(K23)))
'''

# ---------------------------------------------------------------------------
# 1978_12: Table II, consequences of Lemma 1, negative type
# ---------------------------------------------------------------------------
SOURCES['c12b'] = r'''
import sys, itertools
from fractions import Fraction as Fr
from treelib import trees
from c12 import *
def neg_count(M):
    """number of negative eigenvalues of a symmetric rational matrix (Sylvester: signs of LDL^t pivots); M must have nonzero leading minors"""
    M=[[Fr(x) for x in r] for r in M]; n=len(M); neg=0
    for i in range(n):
        p=M[i][i]; assert p!=0
        if p<0: neg+=1
        for r in range(i+1,n):
            f=M[r][i]/p
            if f:
                for c in range(i,n): M[r][c]-=f*M[i][c]
    return neg
def norm_coeffs(adj):
    n=len(adj); dl=delta(adj)
    return [(-1)**(n-1)*dl[k]//2**(n-k-2) for k in range(0,n-1)]
if __name__=='__main__':
    # Table II (normalised coefficients), rows as printed, compared as multisets with the computed rows
    T={5:"4 30 70 50; 4 28 58 38; 4 24 44 28",
    6:"5 48 162 224 105; 5 46 145 184 84; 5 46 143 178 77; 5 44 126 148 65; 5 42 117 136 60; 5 36 90 100 45",
    7:"6 70 308 630 588 196; 6 68 286 552 488 164; 6 68 284 540 464 148; 6 68 282 528 438 132; 6 64 248 438 366 122; 6 64 244 442 340 108; 6 58 200 324 208 86; 6 50 156 240 190 66; 6 66 264 476 402 134; 6 66 260 460 376 120; 6 62 222 366 292 96",
    8:"7 96 530 1408 1980 1344 336; 7 94 493 1280 1721 1134 291; 7 94 491 1264 1672 1068 264; 7 94 489 1246 1611 984 228; 7 94 491 1262 1662 1056 255; 7 90 445 1080 1365 875 227; 7 90 441 1052 1293 790 195; 7 90 437 1026 1227 720 172; 7 84 426 852 1011 624 164; 7 84 376 822 948 564 143; 7 76 310 636 715 432 116; 7 66 245 476 525 322 91; 7 92 466 1156 1483 952 248; 7 92 464 1138 1432 892 223; 7 92 460 1110 1356 808 191; 7 92 460 1112 1368 824 200; 7 92 462 1128 1411 872 216; 7 88 418 960 1159 720 188; 7 88 410 920 1075 640 160; 7 88 412 930 1096 660 167; 7 82 349 732 829 498 131; 7 84 362 764 867 520 136; 7 90 433 996 1185 714 179"}
    wrong=[]
    for n,rows in T.items():
        printed=[tuple(int(x) for x in r.split()) for r in rows.split(';')]
        comp=[tuple(norm_coeffs(a)) for a in trees(n-1)]
        assert len(printed)==len(comp)
        pm=sorted(r for r in printed if r not in comp); cm=sorted(r for r in comp if r not in printed)
        for r in pm:
            near=min(cm,key=lambda c:sum(x!=y for x,y in zip(r,c)))
            diffs=[(k,x,y) for k,(x,y) in enumerate(zip(r,near)) if x!=y]; assert len(diffs)==1
            wrong.append((n,)+diffs[0])
    assert wrong==[(7,4,208,258),(7,3,442,422),(8,2,426,382),(8,5,875,870),(8,2,530,520)],wrong
    assert norm_coeffs(forest(('P',7)))==[7,96,520,1408,1980,1344,336]
    print("  Table II: 43 rows compared; misprints (n, k, printed, true):",wrong)
    print("  path on 9 vertices, normalised coefficients:",norm_coeffs(forest(('P',8))))
    # consequences of Lemma 1
    cnt=0; bad=0
    for nv in range(2,9):
        for adj in trees(nv-1):
            n=nv; D=dist_matrix(adj); deg=[len(a) for a in adj]
            assert all(sum(D[i][j]*(2-deg[j]) for j in range(n))==n-1 for i in range(n))     # D(2-d) = (n-1) 1
            # Merris interlacing: #{lambda_i(D) < t} - #{Laplacian eigenvalues in (0,-2/t)} in {0,1} for t<0
            Lap=[[deg[i] if i==j else (-1 if j in adj[i] else 0) for j in range(n)] for i in range(n)]
            for num in range(1,60):
                t=-Fr(num,7)-Fr(1,1009)
                try:
                    nd=neg_count([[D[i][j]-(t if i==j else 0) for j in range(n)] for i in range(n)])
                    s=-2/t
                    nl=neg_count([[Lap[i][j]-(s if i==j else 0) for j in range(n)] for i in range(n)])-1  # minus the eigenvalue 0
                except AssertionError: continue
                if nd-nl not in (0,1): bad+=1
            cnt+=1
    assert bad==0
    print("  D(2-d)=(n-1)1 and the interlacing of distance eigenvalues with -2/(Laplacian eigenvalues): all",cnt,"trees with <=8 vertices")
    # integrality of the coefficients
    for ne in range(1,8):
        for parts in itertools.combinations_with_replacement(range(1,ne+1),2):
            if sum(parts)>ne: continue
            for ta in trees(parts[0]):
                for tb in trees(parts[1]):
                    F=[list(x) for x in ta]+[[y+len(ta) for y in x] for x in tb]
                    assert all(x.denominator==1 for x in A_coeffs(F))
    print("  A_F integral for all forests with two components and <=7 edges")
    # circulant graphs with more positive than negative distance eigenvalues
    found=[]
    for n in range(4,14):
        half=list(range(1,n//2+1))
        for r in range(1,len(half)+1):
            for S in itertools.combinations(half,r):
                conn=set(S)|{n-s for s in S}
                adj=[[(i+s)%n for s in conn] for i in range(n)]
                try: D=dist_matrix(adj)
                except AssertionError: continue
                pos,neg,zero=inertia(charpoly(D))
                if pos>neg: found.append((n,S,(pos,neg,zero)))
    assert found==[(13,(1,3,4),(7,6,0)),(13,(2,5,6),(7,6,0))]
    print("  connected circulants on <=13 vertices with n+ > n-:",found,"(the Paley graph and its complement)")
    # one positive distance eigenvalue versus negative type
    def gdist(n,E):
        adj=[[] for _ in range(n)]
        for u,v in E: adj[u].append(v); adj[v].append(u)
        try: return dist_matrix(adj)
        except AssertionError: return None
    def negtype(D):
        n=len(D)
        M=[[D[i][j]-D[i][n-1]-D[n-1][j]+D[n-1][n-1] for j in range(n-1)] for i in range(n-1)]
        return inertia(charpoly(M))[0]==0
    top=6 if 'slow' in sys.argv else 5
    for n in range(3,top+1):
        pairs=list(itertools.combinations(range(n),2))
        for mask in range(1<<len(pairs)):
            E=[pairs[i] for i in range(len(pairs)) if mask>>i&1]
            if len(E)<n-1: continue
            D=gdist(n,E)
            if D is None: continue
            assert (inertia(charpoly(D))[0]==1)==negtype(D)
    E7=[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,3),(1,4),(1,5),(1,6),(2,5)]
    D7=gdist(7,E7); assert inertia(charpoly(D7))==(1,6,0) and not negtype(D7)
    print("  n+ = 1 iff negative type for all connected labelled graphs on <=%d vertices; a 7-vertex graph with inertia (1,6,0) that is not of negative type"%top)
'''

# ---------------------------------------------------------------------------
# 1978_13: subgraph counts in trees
# ---------------------------------------------------------------------------
SOURCES['c13'] = r'''
import sys, itertools
from fractions import Fraction as Fr
from math import comb
from treelib import trees
def canon_tree(adj,verts):
    """canonical string of the tree induced on verts (dict adjacency restricted to verts)"""
    vs=set(verts); deg={v:len(adj[v]) for v in vs}
    # find centre(s) by peeling leaves
    layer=[v for v in vs if deg[v]<=1]; rem=len(vs); d=dict(deg)
    while rem>2:
        rem-=len(layer); nxt=[]
        for v in layer:
            for w in adj[v]:
                d[w]-=1
                if d[w]==1: nxt.append(w)
            d[v]=0
        layer=nxt
    def enc(v,p): return "("+"".join(sorted(enc(w,v) for w in adj[v] if w!=p))+")"
    return min(enc(c,None) for c in layer)
def canon_forest(edges):
    adj={}
    for u,v in edges: adj.setdefault(u,[]).append(v); adj.setdefault(v,[]).append(u)
    seen=set(); out=[]
    for s in adj:
        if s in seen: continue
        comp=[s]; seen.add(s)
        for u in comp:
            for w in adj[u]:
                if w not in seen: seen.add(w); comp.append(w)
        out.append(canon_tree(adj,comp))
    return tuple(sorted(out))
def edges_of(adjl): return [(u,v) for u in range(len(adjl)) for v in adjl[u] if u<v]
def counts(adjl,maxe):
    """dict: canonical forest -> number of occurrences in the tree, for forests with <=maxe edges"""
    E=edges_of(adjl); c={}
    for k in range(1,min(maxe,len(E))+1):
        for S in itertools.combinations(E,k):
            f=canon_forest(S); c[f]=c.get(f,0)+1
    return c
def F(*parts):
    """canonical form of a forest given as edge lists of components"""
    ed=[]; base=0
    for p in parts:
        ed+=[(u+base,v+base) for u,v in p]; base+=max(max(e) for e in p)+1
    return canon_forest(ed)
P=lambda m:[(i,i+1) for i in range(m)]; S=lambda m:[(0,i) for i in range(1,m+1)]
SPIDER=[(0,1),(0,2),(0,3),(3,4)]          # legs 1,1,2
def rank(rows):
    M=[[Fr(x) for x in r] for r in rows]; rk=0; ncol=len(M[0]) if M else 0
    for c in range(ncol):
        p=next((r for r in range(rk,len(M)) if M[r][c]!=0),None)
        if p is None: continue
        M[rk],M[p]=M[p],M[rk]
        for r in range(len(M)):
            if r!=rk and M[r][c]!=0:
                f=M[r][c]/M[rk][c]; M[r]=[a-f*b for a,b in zip(M[r],M[rk])]
        rk+=1
    return rk
if __name__=='__main__':
    slow='slow' in sys.argv
    print("1978_13 subgraph number independence in trees")
    # Fig. 1: G = isolated point + edge + spider(1,1,2); H = the 9-vertex tree of the figure
    H=[[] for _ in range(9)]
    for u,v in [(0,1),(0,2),(0,3),(3,4),(3,5),(5,6),(3,7),(7,8)]: H[u].append(v); H[v].append(u)
    cH=counts(H,5); Gp=F(P(1),SPIDER)
    print("  Fig. 1: N_{G'}(H) =",cH.get(Gp,0),"; N_G(H) = (9-7)*N_{G'} =",(9-7)*cH.get(Gp,0),"; E_G(H) = 4*N_G =",4*2*cH.get(Gp,0))
    assert cH.get(Gp,0)==14
    # identity (14) for stars, its truncation for bounded degree, and identity (13)
    Fp=F(P(2),P(1)); F1=F(P(2),P(1),P(1)); F2=F(P(2),P(2)); F3=F(P(3),P(1)); F4=F(S(3),P(1)); P4=F(P(4)); Y=F(SPIDER)
    bad13=0; first=None; ntrees=0
    for nv in range(2,11):
        for t in trees(nv-1):
            n=nv; c=counts(t,4); g=lambda f:c.get(f,0); deg=[len(a) for a in t]
            assert sum((-1)**(k+1)*sum(comb(d,k) for d in deg) for k in range(2,n))+(n-1)==1          # (14)
            D=max(deg)
            if n>=3: assert sum((-1)**(k+1)*g(F(S(k))) for k in range(1,min(D,4)+1))==1 or D>4
            lhs=(n-4)*g(Fp); printed=2*g(F1)+4*g(F2)+2*g(F3)+3*g(F4)
            assert lhs==printed+2*g(P4)+g(Y)                                                         # (12) with d=1
            if lhs!=printed:
                bad13+=1
                if first is None: first=(n,sorted(deg,reverse=True),lhs,printed)
            ntrees+=1
    print("  (14) and (12) hold on all %d trees with <=10 vertices; (13) as printed fails on %d of them, first %s: two forests are missing"%(ntrees,bad13,first))
    # linear independence: rank of the matrix (1, N_F(T)) over small trees
    maxe=6 if slow else 5
    allc={}; rows_by_n={}
    for nv in range(2,(13 if slow else 11)+1):
        rows_by_n[nv]=[counts(t,maxe) for t in trees(nv-1)]
        for c in rows_by_n[nv]:
            for f in c: allc[f]=sum(len(x)//2 for x in f)   # number of edges = total length/2 - components ... recomputed below
    def nedges(f): return sum(len(x)//2-1 for x in f)
    for m in range(1,maxe+1):
        cols=sorted(f for f in allc if nedges(f)<=m)
        need=len(cols)+1; got=None
        for N in sorted(rows_by_n):
            rows=[[1]+[c.get(f,0) for f in cols] for n in rows_by_n if n<=N for c in rows_by_n[n]]
            if len(rows)>=need and rank(rows)==need: got=N; break
        print("  forests with <=%d edges: %d types; (1, N_F) independent over trees with <= %s vertices"%(m,len(cols),got))
        assert got is not None
    # bounded degree: over trees of maximum degree <=3, N_{S1}-N_{S2}+N_{S3}=1 is a finite dependence
    ok=all(c.get(F(S(1)),0)-c.get(F(S(2)),0)+c.get(F(S(3)),0)==1 for nv in range(3,11) for t in trees(nv-1) if max(map(len,t))<=3 for c in [counts(t,3)])
    assert ok
    print("  over trees of maximum degree <=3 the finite relation N_{S1}-N_{S2}+N_{S3}=1 holds: the theorem needs unbounded degrees")
'''

# ---------------------------------------------------------------------------
# machinery: serve the scripts as importable modules, run them as programs
# ---------------------------------------------------------------------------
class _Finder(importlib.abc.MetaPathFinder, importlib.abc.Loader):
    def find_spec(self, name, path=None, target=None):
        if name in SOURCES:
            return importlib.util.spec_from_loader(name, self)
        return None
    def create_module(self, spec):
        return None
    def exec_module(self, module):
        exec(compile(SOURCES[module.__name__], "<batch-11:%s>" % module.__name__, "exec"), module.__dict__)
sys.meta_path.insert(0, _Finder())

def _run(name):
    """execute a script as a program (its  if __name__=='__main__'  part runs)"""
    exec(compile(SOURCES[name], "<batch-11:%s>" % name, "exec"), {"__name__": "__main__"})

def _section(title):
    print("\n=== %s   [t=%.1fs]" % (title, time.time() - T0))

def check_78_01():
    _section('1978_01  Graham, Lin & Lin: Spectra of numbers')
    _run('c1')
    _run('c1b')
    _run('c1c')

def check_78_02():
    _section('1978_02  Graham & Rothschild: Ramsey theory (survey)')
    _run('c2')
    _run('c2b')

def check_78_03():
    _section('1978_03  Garey, Graham & Johnson: Performance guarantees for scheduling algorithms (survey)')
    _run('c3')

def check_78_04():
    _section('1978_04  Chung & Graham: On graphs which contain all small trees')
    _run('c4')
    _run('c4b')
    _run('c4e')
    _run('c4f')
    _run('c4c')

def check_78_05_type1():
    _section('1978_05  Chung & Graham: Steiner trees for ladders -- Type I trees, Table 1, the F(n) formula')
    _run('c5')
    _run('c5b')

def check_78_05_words():
    _section('1978_05  column words of Type I trees are balanced')
    _run('c5c')

def check_78_05_smt():
    _section('1978_05  brute-force Steiner minimal trees of small ladders')
    _run('c5d')

def check_78_08():
    _section('1978_08  Chung, Graham, Hoggatt & Kleiman: The number of Baxter permutations')
    _run('c8')

def check_78_10():
    _section('1978_10  Garey, Graham, Johnson & Knuth: Complexity results for bandwidth minimization')
    _run('c10')

def check_78_11():
    _section('1978_11  Graham, Yao & Yao: Addition chains with multiplicative cost')
    _run('c11')

def check_78_12():
    _section('1978_12  Graham & Lovasz: Distance matrix polynomials of trees (and 1978_09, 1978_09b)')
    _run('c12')
    _run('c12b')

def check_78_13():
    _section('1978_13  Graham & Szemeredi: On subgraph number independence in trees')
    _run('c13')

CHECKS = [check_78_01, check_78_02, check_78_03, check_78_04, check_78_05_type1, check_78_05_words, check_78_05_smt, check_78_08, check_78_10, check_78_11, check_78_12, check_78_13]

if __name__ == "__main__":
    for chk in CHECKS:
        chk()
    print("\nall batch-11 checks passed   [t=%.1fs]" % (time.time() - T0))
