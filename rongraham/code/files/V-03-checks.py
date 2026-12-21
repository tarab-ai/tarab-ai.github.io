#!/usr/bin/env python3
"""V-03 independent checks (stdlib only).  Default run ~1 min; `--slow` adds: C_9 graceful search (pure Python, ~2 min),
the 830156-vertex highly irregular tree, band 3-graphs up to n=160.

Claims: #92 (1985_09 Claim 2), #135 (duality, no computation), #170 (Chang heuristic), #91 (79/127),
#93 (kernel systems), #97 (band 3-graphs), #123 (routing numbers), #124 (graceful C_7, C_9).
"""
import sys, math, random, itertools, time, threading
from fractions import Fraction as Fr
from fractions import Fraction
from math import gcd
SLOW='--slow' in sys.argv
T0=time.time()
def section(s): print('\n== '+s+'  [%.0fs]'%(time.time()-T0))

# ---------------------------------------------------------------- #92 Steiner (1985_09)
R3=math.sqrt(3)
def P(x):
    c=[1,-4,-2,40,-31,-72,116,16,-151,80,56,-64,16]; v=0
    for t in c: v=v*x+t
    return v
lo,hi=0.8,0.85
for _ in range(100):
    m=(lo+hi)/2
    if P(lo)*P(m)<=0: hi=m
    else: lo=m
rho=(lo+hi)/2
def pol(r,th): return (r*math.cos(math.radians(th)), r*math.sin(math.radians(th)))
def add(p,q): return (p[0]+q[0],p[1]+q[1])
def dist(p,q): return math.hypot(p[0]-q[0],p[1]-q[1])
def ang(P0,X,Y):
    u=(X[0]-P0[0],X[1]-P0[1]); v=(Y[0]-P0[0],Y[1]-P0[1])
    return math.degrees(math.acos(max(-1,min(1,(u[0]*v[0]+u[1]*v[1])/math.hypot(*u)/math.hypot(*v)))))
# my own frame: S2 at origin, S1 at angle 90 (up) distance s; A at S1 + a@150, B at S1 + b@30; C at c@210, D at d@330
def config(a,b,s,c,d):
    S2=(0,0); S1=pol(s,90); A=add(S1,pol(a,150)); B=add(S1,pol(b,30)); C=pol(c,210); D=pol(d,330)
    return A,B,C,D,S1,S2
def fermat3(X,Y,Z):
    """exact SMT length of 3 points via the law of cosines on the equilateral point (Torricelli), degenerate handled"""
    for P0,Q,R in ((X,Y,Z),(Y,Z,X),(Z,X,Y)):
        if ang(P0,Q,R)>=120: return dist(P0,Q)+dist(P0,R), P0
    # nondegenerate: |X E| where E equilateral point on YZ opposite X
    def eq(Q,R,away):
        for sgn in (1,-1):
            mx,my=(Q[0]+R[0])/2,(Q[1]+R[1])/2; dx,dy=R[0]-Q[0],R[1]-Q[1]
            E=(mx-sgn*dy*R3/2, my+sgn*dx*R3/2)
            # opposite side from 'away'
            cr=lambda p: (R[0]-Q[0])*(p[1]-Q[1])-(R[1]-Q[1])*(p[0]-Q[0])
            if cr(E)*cr(away)<0: return E
    E=eq(Y,Z,X); return dist(X,E), None

def pollak(a,b,s,c,d): return (2*s+a+d)*(2*s+b+c)-3*(a+d)*(b+c)
def five(a,b,s,c,d):
    A,B,C,D,S1,S2=config(a,b,s,c,d)
    w1=max(dist(A,C),dist(A,S2)); w2=max(dist(B,D),dist(B,S2))
    return a+b+c+d+s-dist(C,D)-rho*min(1+w1,1+w2,w1+w2)
def info(a,b,s,c,d):
    A,B,C,D,S1,S2=config(a,b,s,c,d); m=s+c+d
    fb=(rho-b)*(2*a+b-rho)/(a+2*b-2*rho)
    print(dict(m=m,fb=fb,pollak=pollak(a,b,s,c,d),five=five(a,b,s,c,d),gB=m+a+b-fermat3(A,C,D)[0],gA=m+a+b-fermat3(B,C,D)[0],
      AC=dist(A,C),BD=dist(B,D),BC=dist(B,C),angACD=ang(C,A,D),
      delAB_attachC=a+b+s-rho*(dist(A,C)+min(dist(B,C),1))))
def minlen(T,edges_t,edges_s):
    """min total length; Steiner points 0..2; edges_t list of (steiner, terminal), edges_s list of (st,st). Weiszfeld block updates with smoothing continuation, several starts"""
    best=1e18
    import random
    rnd=random.Random(0)
    cx=sum(p[0] for p in T)/5; cy=sum(p[1] for p in T)/5
    for start in range(4):
        S=[[cx+rnd.uniform(-1,1),cy+rnd.uniform(-1,1)] for _ in range(3)]
        for eps in (1e-1,1e-3,1e-5,1e-7,1e-9,1e-11,1e-13):
            for _ in range(300):
                for j in range(3):
                    nb=[T[t] for (s_,t) in edges_t if s_==j]+[S[v if u==j else u] for (u,v) in edges_s if j in (u,v)]
                    w=[1/math.sqrt((S[j][0]-n[0])**2+(S[j][1]-n[1])**2+eps) for n in nb]
                    S[j]=[sum(wi*n[0] for wi,n in zip(w,nb))/sum(w), sum(wi*n[1] for wi,n in zip(w,nb))/sum(w)]
        L=sum(dist(S[s_],T[t]) for s_,t in edges_t)+sum(dist(S[u],S[v]) for u,v in edges_s)
        best=min(best,L)
    return best
def smt5(a,b,s,c,d,e):
    A,B,C,D,S1,S2=config(a,b,s,c,d)
    E=add(D,pol(e,30)); F=add(D,pol(e,270)); T=[A,B,C,E,F]
    out=[]
    for mid in range(5):
        rest=[i for i in range(5) if i!=mid]; p=rest[0]
        for q in rest[1:]:
            o=[i for i in rest if i not in (p,q)]
            out.append((minlen(T,[(0,p),(0,q),(1,mid),(2,o[0]),(2,o[1])],[(0,1),(1,2)]),(p,q),mid,tuple(o)))
    out.sort(); return a+b+s+c+d+2*e, out[:2]
def check_92():
    section('#92  1985_09 Claim 2')
    assert abs(rho-0.82416874)<1e-8
    a=b=1/R3
    f13=(rho-b)*(2*a+b-rho)/(a+2*b-2*rho); assert abs(f13-2.6768)<1e-3
    # (i) the printed s' formula is |A E_CD| (Melzak point of C,D): equal to L_S(A,C,D) iff triangle ACD has no angle >=120
    rnd=random.Random(1); ndeg=0
    for _ in range(3000):
        bb=rnd.uniform(0.5,1); aa=(-bb+math.sqrt(4-3*bb*bb))/2; s,c,d=[rnd.uniform(0.01,3) for _ in range(3)]
        A,B,C,D,S1,S2=config(aa,bb,s,c,d); m=s+c+d
        L,degen=fermat3(A,C,D); f=math.sqrt(aa*aa+aa*m+m*m)
        assert L>=f-1e-9
        if degen is None: assert abs(L-f)<1e-9
        else: ndeg+=1
    print('   s\'=sqrt(a^2+am+m^2) equals L_S(A,C,D) exactly in the non-degenerate case, is a strict LOWER bound otherwise (%d/3000 degenerate)'%ndeg)
    # (ii) as c->0 the angle ACD tends to 120 + angle(A S2 S1) > 120: degenerate case is generic for small c, and the B-deletion saving does not depend on d
    for d in (3,10,100):
        A,B,C,D,S1,S2=config(a,b,0.6,0.05,d); m=0.6+0.05+d
        gB=m+a+b-fermat3(A,C,D)[0]; assert gB<rho and m>f13 and ang(C,A,D)>120
    print('   reader config a=b=1/sqrt3,s=.6,c=.05: saving(delete B) = %.4f < rho for d=3,10,100 (m up to 100.65 >> f(b)=%.3f)'%(gB,f13))
    # (iii) the reader's 5-point configuration really is a Steiner minimal tree; my a<b configuration too
    L,best=smt5(1/R3,1/R3,0.6,0.05,3.0,1.0)
    assert best[0][1:]==((0,1),2,(3,4)) and abs(best[0][0]-L)<1e-7 and best[1][0]-L>0.06
    A,B,C,D,S1,S2=config(a,b,0.6,0.05,3.0); m=3.65
    gB=m+a+b-fermat3(A,C,D)[0]; gA=m+a+b-fermat3(B,C,D)[0]
    assert gB<rho<gA
    print('   reader config is the SMT of its 5 points (next topology +%.4f); B-deletion saving %.4f<rho, but the mirror A-deletion saving %.4f>rho (a=b) kills it'%(best[1][0]-L,gB,gA))
    bb=0.65; aa=(-bb+math.sqrt(4-3*bb*bb))/2
    L,best=smt5(aa,bb,0.8,0.01,2.0,1.0)
    assert best[0][1:]==((0,1),2,(3,4)) and abs(best[0][0]-L)<1e-7 and best[1][0]-L>0.1
    A,B,C,D,S1,S2=config(aa,bb,0.8,0.01,2.0); m=2.81
    fb=(rho-bb)*(2*aa+bb-rho)/(aa+2*bb-2*rho)
    gB=m+aa+bb-fermat3(A,C,D)[0]; gA=m+aa+bb-fermat3(B,C,D)[0]
    assert gA<rho and gB<rho and m>fb+1.8 and pollak(aa,bb,0.8,0.01,2.0)>0
    sl=five(aa,bb,0.8,0.01,2.0); assert sl>0.19
    print('   a=%.4f<b=0.65,s=.8,c=.01,d=2 (+2 unit edges at D): SMT of its 5 points; m=2.81 > f(b)=%.3f; savings: delete B %.4f, delete A %.4f, both < rho;'%(aa,fb,gB,gA))
    print('     inequality (5) still holds there (slack %.3f)'%sl)
    # (iv) the hole {m>f(b), Pollak, both single deletions fail}: (5) slack sampled
    rnd=random.Random(17); cnt=0; worst=9
    for it in range(150000):
        b2=rnd.uniform(1/R3,0.95); a2=(-b2+math.sqrt(4-3*b2*b2))/2
        s=10**rnd.uniform(-3,0.5); c=10**rnd.uniform(-4,0.7); d=10**rnd.uniform(-4,1.5)
        if rnd.random()<0.5: c,d=d,c
        if pollak(a2,b2,s,c,d)<0: continue
        A,B,C,D,S1,S2=config(a2,b2,s,c,d); m=s+c+d
        fb=(rho-b2)*(2*a2+b2-rho)/(a2+2*b2-2*rho)
        if m<=fb: continue
        if m+a2+b2-fermat3(A,C,D)[0]>=rho or m+a2+b2-fermat3(B,C,D)[0]>=rho: continue
        cnt+=1; worst=min(worst,five(a2,b2,s,c,d))
    assert cnt>500 and worst>0.03
    print('   hole sampled (%d configs): inequality (5) slack >= %.4f (local search: ~0.0377 at c->0)'%(cnt,worst))
    # (v) the reader's (5) = -0.0033 point lies in Case 2 of the proof of (5) and is excluded there by a+(2-sqrt3)b >= rho d(A,S2)
    s,c,d=0.3072433455180986,3.467873164333132e-06,0.7780859271350634
    A,B,C,D,S1,S2=config(a,b,s,c,d)
    assert five(a,b,s,c,d)<0 and dist(A,C)<=dist(A,S2) and dist(B,D)>=dist(B,S2) and a+(2-R3)*b>=rho*dist(A,S2)
    print('   reader\'s (5)=-0.003 point: Case 2 of the proof of (5), excluded by the case\'s own A-deletion test')

# ---------------------------------------------------------------- #170 Chang heuristic
R3=math.sqrt(3)
def dist2(p,q): return math.hypot(p[0]-q[0],p[1]-q[1])
def angc(P0,X,Y):
    u=(X[0]-P0[0],X[1]-P0[1]); v=(Y[0]-P0[0],Y[1]-P0[1])
    return (u[0]*v[0]+u[1]*v[1])/math.hypot(*u)/math.hypot(*v)
def fermat(X,Y,Z):
    for P0,Q,R in ((X,Y,Z),(Y,Z,X),(Z,X,Y)):
        if angc(P0,Q,R)<=-0.5: return dist(P0,Q)+dist(P0,R)
    a,b,c=dist(Y,Z),dist(Z,X),dist(X,Y); s=(a+b+c)/2
    area=math.sqrt(max(s*(s-a)*(s-b)*(s-c),0))
    return math.sqrt((a*a+b*b+c*c)/2+2*R3*area)
def find(p,x):
    while p[x]!=x: p[x]=p[p[x]]; x=p[x]
    return x
def mst_contract(pts,comp):
    """MST length on terminals after contracting groups given by comp labels (Kruskal)"""
    n=len(pts); es=sorted((dist(pts[i],pts[j]),i,j) for i in range(n) for j in range(i+1,n))
    p=list(range(n))
    for i in range(n):
        p[find(p,i)]=find(p,comp[i])
    L=0
    for w,i,j in es:
        a,b=find(p,i),find(p,j)
        if a!=b: p[a]=b; L+=w
    return L
def cst(pts):
    n=len(pts); comp=list(range(n)); total=0
    while True:
        cur=mst_contract(pts,comp)
        if cur<1e-12: break
        best=None
        cands=[((i,j),dist(pts[i],pts[j])) for i,j in itertools.combinations(range(n),2)]
        cands+=[((i,j,k),fermat(pts[i],pts[j],pts[k])) for i,j,k in itertools.combinations(range(n),3)]
        for T,w in cands:
            cs={comp[t] for t in T}
            if len(cs)<len(T): continue
            nc=list(comp); lab=comp[T[0]]
            for x in range(n):
                if comp[x] in cs: nc[x]=lab
            gain=cur-mst_contract(pts,nc)-w
            if best is None or gain>best[0]: best=(gain,nc,w)
        comp=best[1]; total+=best[2]
    return total
def smt3(pts):
    n=len(pts); trip=list(itertools.combinations(range(n),3)); best=mst_contract(pts,list(range(n)))
    W={t:fermat(*[pts[i] for i in t]) for t in trip}
    for k in range(1,(n-1)//2+1):
        for S in itertools.combinations(trip,k):
            p=list(range(n)); ok=True; w=0
            for t in S:
                a,b,c=(find(p,x) for x in t)
                if len({a,b,c})<3: ok=False; break
                p[a]=c; p[b]=c; w+=W[t]
            if not ok: continue
            comp=[find(p,i) for i in range(n)]
            best=min(best,w+mst_contract(pts,comp))
    return best
def check_170():
    section('#170  Euclidean CST <= (mst+smt3)/2 on random instances')
    rnd=random.Random(2); worst=-1
    for trial in range(200):
        n=rnd.choice([4,5,6,7])
        pts=[(rnd.random(),rnd.random()) for _ in range(n)]
        if trial%3==0: pts=[(i%3+rnd.gauss(0,0.05)+0.5*(i//3%2),(i//3)*R3/2+rnd.gauss(0,0.05)) for i in range(n)]
        cc=cst(pts); m=mst_contract(pts,list(range(n))); s3=smt3(pts)
        worst=max(worst,cc-(m+s3)/2)
    assert worst<=1e-9
    print('   200 instances, n=4..7: max CST-(mst+smt3)/2 = %.2e (no violation of the transferred Lemma 3.3)'%worst)

# ---------------------------------------------------------------- #91 highly irregular trees
def lfp(lam,K,maxit=500):
    """least fixed point on branch types (k<=K, parent p<=K+1), children degrees <=K. Returns Win,Wout or None if divergent"""
    T=[(k,p) for k in range(1,K+1) for p in range(1,K+2)]
    Win={t:None for t in T}; Wout={t:None for t in T}
    def top(vals,cnt):
        if any(v is None for v in vals) and len([v for v in vals if v is not None])<cnt: return None
        v=sorted([x for x in vals if x is not None],reverse=True)
        return sum(v[:cnt],Fr(0)) if len(v)>=cnt else None
    for it in range(maxit):
        ni={};no={}
        for (k,p) in T:
            ds=[d for d in range(1,K+1) if d!=p]
            so=top([Wout[d,k] if k<=K+1 else None for d in ds],k-1)
            sm=top([None if (Win[d,k] is None and Wout[d,k] is None) else max(x for x in (Win[d,k],Wout[d,k]) if x is not None) for d in ds],k-1)
            ni[k,p]=None if so is None else 1-lam+so
            no[k,p]=None if sm is None else -lam+sm
        if ni==Win and no==Wout: return Win,Wout,it
        Win,Wout=ni,no
        if any(v is not None and v>50 for v in list(Win.values())+list(Wout.values())): return None
    return None
def certify(lam,K,bigmax=60):
    r=lfp(lam,K)
    assert r is not None
    Win,Wout,it=r
    mx=lambda d,q: max(x for x in (Win[d,q],Wout[d,q]) if x is not None)
    assert all(v is not None for v in list(Win.values())+list(Wout.values()))
    minsmall=min(list(Win.values())+list(Wout.values()))
    # bounds for big degrees k>K (any parent): children = all small degrees 1..K (types (d,K+1)) plus big degrees K+1..k-1
    Bin={};Bout={}
    for k in range(K+1,bigmax+1):
        bigsum_out=sum((Bout[d] for d in range(K+1,k)),Fr(0)); bigsum_max=sum((max(Bin[d],Bout[d]) for d in range(K+1,k)),Fr(0))
        Bin[k]=1-lam+sum((Wout[d,K+1] for d in range(1,K+1)),Fr(0))+bigsum_out
        Bout[k]=-lam+sum((mx(d,K+1) for d in range(1,K+1)),Fr(0))+bigsum_max
    Bmax={k:max(Bin[k],Bout[k]) for k in Bin}
    # case p small (p<=K): children = small degrees except p (K-1 of them) + big K+1..k ; this includes a child of degree k.
    # Bound valid by induction on height provided the remaining part is <=0:
    so=[Wout[d,K+1] for d in range(1,K+1)]; sm=[mx(d,K+1) for d in range(1,K+1)]
    assert 1-lam+sum(so,Fr(0))-min(so)<=0 and -lam+sum(sm,Fr(0))-min(sm)<=0, (float(1-lam+sum(so,Fr(0))-min(so)),float(-lam+sum(sm,Fr(0))-min(sm)))
    # and the children of small types (d,q) with q>K are of type (.,d) and do not depend on q except through exclusion of q, which is irrelevant

    # (a) big values are below every small value and decreasing -> choosing a big-degree child never beats a small one
    assert all(Bmax[k+1]<Bmax[k] for k in range(K+1,bigmax))
    worst_margin=None
    for k in range(1,K+1):
        for p in range(1,K+2):
            if k==1: continue
            ds=[d for d in range(1,K+1) if d!=p]
            thr_in=sorted([Wout[d,k] for d in ds],reverse=True)[k-2]
            thr_out=sorted([mx(d,k) for d in ds],reverse=True)[k-2]
            m=min(thr_in-Bout[K+1],thr_out-Bmax[K+1])
            worst_margin=m if worst_margin is None or m<worst_margin else worst_margin
    for k in range(1,K+1):
        thr_in=sorted([Wout[d,k] for d in range(1,K+1)],reverse=True)[k-1]
        thr_out=sorted([mx(d,k) for d in range(1,K+1)],reverse=True)[k-1]
        worst_margin=min(worst_margin,thr_in-Bout[K+1],thr_out-Bmax[K+1])
    assert worst_margin>0
    # (b) the bound for big k is valid: if p<=K the child set is (small minus p) plus K+1..k, which is <= the formula since B(k)<small value
    # (c) whole trees: root degree k<=K uses k children of distinct degree (from 1..K, parent type (d,k)); root degree >K bounded by Bmax<0
    best=None
    for k in range(1,K+1):
        vo=sorted([Wout[d,k] for d in range(1,K+1)],reverse=True)
        vm=sorted([mx(d,k) for d in range(1,K+1)],reverse=True)
        if k<=K:
            for v in (1-lam+sum(vo[:k],Fr(0)), -lam+sum(vm[:k],Fr(0))):
                best=v if best is None or v>best else best
    # root of degree k>K: <= 1-lam + sum over k children (all small + big K+1..k) = Bin/Bout-type bound for degree k+1
    assert max(Bmax[k] for k in range(K+2,bigmax))<best  # root of degree >K: value <= (bound of a degree-(K+1) branch) + 1, far below
    return best,it,float(Bmax[K+1]),float(minsmall)
sys.setrecursionlimit(100000)
def tables(lam,K,H):
    T=[(k,p) for k in range(1,K+1) for p in range(1,K+2)]
    hist=[({t:None for t in T},{t:None for t in T})]
    for h in range(H):
        Win,Wout=hist[-1]; ni={}; no={}
        for (k,p) in T:
            ds=[d for d in range(1,K+1) if d!=p]
            vo=[(Wout[d,k],d) for d in ds if Wout[d,k] is not None]
            vm=[(max(x for x in (Win[d,k],Wout[d,k]) if x is not None),d) for d in ds if (Win[d,k],Wout[d,k])!=(None,None)]
            vo.sort(reverse=True); vm.sort(reverse=True)
            ni[k,p]=1-lam+sum((v for v,_ in vo[:k-1]),Fr(0)) if len(vo)>=k-1 else None
            no[k,p]=-lam+sum((v for v,_ in vm[:k-1]),Fr(0)) if len(vm)>=k-1 else None
        hist.append((ni,no))
    return hist
def build(hist,K,k,p,state,h,adj,parent):
    """create vertex; state 'in'/'out'; returns vertex id"""
    v=len(adj); adj.append([])
    if parent is not None: adj[v].append(parent); adj[parent].append(v)
    Win,Wout=hist[h-1]
    ds=[d for d in range(1,K+1) if d!=p]
    if state=='in':
        c=sorted([(Wout[d,k],d,'out') for d in ds if Wout[d,k] is not None],reverse=True)[:k-1]
    else:
        c=[]
        for d in ds:
            opts=[(x,s) for x,s in ((Win[d,k],'in'),(Wout[d,k],'out')) if x is not None]
            if opts: x,s=max(opts); c.append((x,d,s))
        c=sorted(c,reverse=True)[:k-1]
    for _,d,s in c: build(hist,K,d,k,s,h-1,adj,v)
    return v
def mis(adj):
    n=len(adj); order=[]; par=[-1]*n; st=[0]; seen=[False]*n; seen[0]=True
    while st:
        v=st.pop(); order.append(v)
        for w in adj[v]:
            if not seen[w]: seen[w]=True; par[w]=v; st.append(w)
    a=[1]*n; b=[0]*n
    for v in reversed(order):
        for w in adj[v]:
            if w!=par[v]: a[v]+=b[w]; b[v]+=max(a[w],b[w])
    return max(a[0],b[0])
def highly_irregular(adj):
    deg=[len(x) for x in adj]
    return all(len({deg[w] for w in adj[v]})==len(adj[v]) for v in range(len(adj)))

def choices(hist,K,k,p,state,h):
    Win,Wout=hist[h-1]; ds=[d for d in range(1,K+1) if d!=p]
    if state=='in':
        return [(d,'out') for _,d,_ in sorted([(Wout[d,k],d,'out') for d in ds if Wout[d,k] is not None],reverse=True)[:k-1]]
    c=[]
    for d in ds:
        opts=[(x,s) for x,s in ((Win[d,k],'in'),(Wout[d,k],'out')) if x is not None]
        if opts: x,s=max(opts); c.append((x,d,s))
    return [(d,s) for _,d,s in sorted(c,reverse=True)[:k-1]]
def run(lam,K,H,build_limit=200000):
    hist=tables(lam,K,H)
    memo={}
    def cnt(k,p,state,h):
        key=(k,p,state,h)
        if key in memo: return memo[key]
        n=1; I=1 if state=='in' else 0
        for d,s in choices(hist,K,k,p,state,h):
            a,b=cnt(d,k,s,h-1); n+=a; I+=b
        memo[key]=(n,I); return n,I
    # whole tree = two branches glued: take an edge between type (k,p,'in'/'out') and (p,k,...) -> root edge
    best=None
    for k in range(1,K+1):
        for p in range(1,K+1):
            if k==p and False: pass
            for s1,s2 in (('in','out'),('out','in'),('out','out')):
                W1=hist[H][0 if s1=='in' else 1][k,p]; W2=hist[H][0 if s2=='in' else 1][p,k]
                if W1 is None or W2 is None: continue
                if best is None or W1+W2>best[0]: best=(W1+W2,k,p,s1,s2)
    _,k,p,s1,s2=best
    n1,I1=cnt(k,p,s1,H); n2,I2=cnt(p,k,s2,H)
    n=n1+n2; I=I1+I2
    out=dict(n=n,I=I,ratio=float(Fr(I,n)),excess=float(127*I-79*n))
    if n<=build_limit:
        adj=[[]]
        def bld(k,p,state,h,parent):
            v=len(adj); adj.append([]); adj[v].append(parent); adj[parent].append(v)
            for d,s in choices(hist,K,k,p,state,h): bld(d,k,s,h-1,v)
        # vertex 0 is root of branch 1 built manually
        for d,s in choices(hist,K,k,p,s1,H): bld(d,k,s,H-1,0)
        bld(p,k,s2,H,0)
        out['built_n']=len(adj); out['mis']=mis(adj); out['HI']=highly_irregular(adj)
        out['127*beta-79n']=127*out['mis']-79*len(adj)
    return out
def check_91():
    section('#91  highly irregular trees: sup beta/n = 79/127')
    lam=Fr(79,127)
    for K in (10,12):
        best,it,_,_=certify(lam,K); assert best==Fr(-22,127)
    print('   certified (all degrees, induction with big-degree bound): beta - 79n/127 <= -22/127 for every highly irregular tree')
    for eps in (Fr(1,10**6),Fr(1,10**9)):
        assert lfp(lam-eps,8,maxit=4000) is None
    print('   at lambda = 79/127 - 1e-6 and -1e-9 (degrees<=8) the branch values diverge: ratios above lambda exist')
    for K,l in ((4,Fr(13,21)),(5,Fr(23,37)),(6,Fr(79,127))):
        assert lfp(l,K,maxit=3000) is not None and lfp(l-Fr(1,10**4),K,maxit=3000) is None
    assert lfp(Fr(79,127),5,maxit=3000) is not None and lfp(Fr(23,37),4,maxit=3000) is not None
    print('   asymptotic sup for max degree <=4,5,6: 13/21, 23/37, 79/127 (converges at, diverges 1e-4 below); degree 6 is needed')
    sys.setrecursionlimit(1000000)
    for H in (12,13,14):
        r=run(Fr(79,127)-Fr(1,10**3),8,H,build_limit=300000)
        assert r['HI'] and r['mis']==r['I'] and 127*r['mis']-79*r['built_n']<=-22
    r=run(Fr(79,127),8,20); assert r['n']==26 and r['mis']==16 and r['HI']
    print('   explicit trees built and checked (HI + exact MIS): n=26 (paper\'s tree A, beta=16: 127*16-79*26=-22, equality), n=998..13732')
    if SLOW:
        threading.stack_size(512*1024*1024); out={}
        def job(): out['r']=run(Fr(79,127)-Fr(1,10**7),8,35,build_limit=10**6)
        t=threading.Thread(target=job); t.start(); t.join(); r=out['r']
        assert r['HI'] and r['built_n']==830156 and r['mis']==516396 and Fr(516396,830156)>Fr(23,37)
        print('   [slow] tree with n=830156, beta=516396, ratio %.7f > 23/37: degree 6 needed'%(516396/830156))

# ---------------------------------------------------------------- #93 kernel systems
def maxclique(adj, cand):
    """adj: list of int bitmasks; Tomita-style with greedy colouring bound"""
    best=[0]
    def color_sort(P):
        order=[]; bounds=[]; k=0; U=P
        while U:
            k+=1; Q=U
            while Q:
                v=(Q&-Q).bit_length()-1; Q&=~(1<<v); Q&=~adj[v]; U&=~(1<<v)
                order.append(v); bounds.append(k)
        return order,bounds
    def expand(R,P):
        order,bounds=color_sort(P)
        for i in range(len(order)-1,-1,-1):
            if R+bounds[i]<=best[0]: return
            v=order[i]
            NP=P&adj[v]
            if NP: expand(R+1,NP)
            elif R+1>best[0]: best[0]=R+1
            P&=~(1<<v)
    expand(0,cand); return best[0]
def u(n,X):
    full=(1<<n)-1
    tr=set()
    for c in range(n):
        m=0
        for x in X: m|=1<<((x+c)%n)
        tr.add(m)
    tr=list(tr)
    def good(S): return any(S&t==t for t in tr)
    V=[S for S in range(1<<n) if good(S)]
    idx={S:i for i,S in enumerate(V)}
    adj=[0]*len(V)
    for i,S in enumerate(V):
        for j,S2 in enumerate(V):
            if i!=j and good(S&S2): adj[i]|=1<<j
    return maxclique(adj,(1<<len(V))-1)
def classes(n):
    units=[u_ for u_ in range(1,n) if gcd(u_,n)==1] or [1]
    seen=set(); reps=[]
    for k in range(1,n+1):
        for X in itertools.combinations(range(n),k):
            key=min(tuple(sorted((u_*x+c)%n for x in X)) for u_ in units for c in range(n))
            if key not in seen: seen.add(key); reps.append(key)
    return reps
def katona_g(k,j):
    best=0; subs=[s for s in range(1<<k) if bin(s).count('1')>=j]
    # max family with pairwise (incl. self) |intersection|>=j, brute force
    for mask in range(1,1<<len(subs)):
        fam=[subs[i] for i in range(len(subs)) if mask>>i&1]
        if all(bin(x&y).count('1')>=j for x in fam for y in fam): best=max(best,len(fam))
    return best
def check_93():
    section('#93  kernel systems for cyclic translates')
    assert katona_g(3,2)==2 and katona_g(2,2)==1
    for n in range(3,41):
        for d in range(1,n):
            g=gcd(n,d); L=n//g
            col=[0]*n
            for st in range(g):
                for t in range(L):
                    v=(st+t*d)%n
                    col[v]=(t%2 if L%2==0 else (t%2 if t<L-1 else 2))
            assert all(col[i]!=col[(i+d)%n] for i in range(n))
            k=len(set(col)); assert k in (2,3)
    print('   g(3,2)=2, g(2,2)=1 (Katona, brute force); every X={0,d} in Z_n (n<=40) has a partition into k<=3 classes splitting all translates -> u = 2^(n-2) by Theorem 2')
    for n in range(1,7):
        for X in classes(n): assert u(n,X)==2**(n-len(X))
    print('   Conjecture 1 holds for all X in Z_n, n<=6 (max clique)')

# ---------------------------------------------------------------- #97 band 3-graphs
def band_edges(n):
    return [sorted({v for v in (i-1,i,i+2) if 0<=v<n}) for i in range(n)]
def bareiss_solve(A,b):
    """integer fraction-free elimination with partial pivoting: returns (det, x*det as integers)"""
    n=len(A); M=[list(A[i])+[b[i]] for i in range(n)]; sign=1; prev=1
    for k in range(n-1):
        piv=next(i for i in range(k,n) if M[i][k]!=0)
        if piv!=k: M[k],M[piv]=M[piv],M[k]; sign=-sign
        for i in range(k+1,n):
            for j in range(k+1,n+1):
                M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
            M[i][k]=0
        prev=M[k][k]
    det=sign*M[n-1][n-1]
    # back substitution in rationals
    x=[Fr(0)]*n
    for i in range(n-1,-1,-1):
        x[i]=(Fr(M[i][n])-sum(M[i][j]*x[j] for j in range(i+1,n)))/M[i][i]
    return det,x
def check_97():
    section('#97  1988_01 Remark 5.3: band 3-graphs')
    nar=[1,1,1]
    while len(nar)<200: nar.append(nar[-1]+nar[-3])
    rec={}
    for n in range(7,81):
        E=band_edges(n); A=[[1 if v in e else 0 for v in range(n)] for e in E]; AT=[list(r) for r in zip(*A)]
        det,t=bareiss_solve(A,[1]*n); det2,w=bareiss_solve(AT,[1]*n)
        assert abs(det)==nar[n] and min(t)>0 and min(w)>0 and sum(t)==sum(w)
        rec[n]=sum(t)
    assert rec[14]==Fr(650,129) and rec[57].denominator==1773314929
    top=160 if SLOW else 80
    for n in range(81,top+1):
        E=band_edges(n); A=[[1 if v in e else 0 for v in range(n)] for e in E]
        det,t=bareiss_solve(A,[1]*n); assert abs(det)==nar[n] and min(t)>0; rec[n]=sum(t)
    cof={n:nar[n]//rec[n].denominator for n in rec}
    runmax={}; m=0
    for n in sorted(rec): m=max(m,rec[n].denominator); runmax[n]=m
    nb=[n for n in range(14,81) if rec[n].denominator**2<=2**n]
    assert cof[64]==871 and len(nb)==28 and runmax[80]**2>100*2**80 and min(runmax[n]**2/2**n for n in range(57,top+1))>1
    print('   tau* certified by positive primal and dual all-tight solutions (n=7..%d); |det A| = Narayana a(n) ~ 1.4656^n'%top)
    print('   but the gcd cofactor a(n)/denominator is NOT small: 871 at n=64%s; reduced denominator <= 2^(n/2) at 28 values of n in [14,80]'%(', 1222 at n=90, 6419 at n=129' if SLOW else ''))
    print('   d3 is monotone, so use the running max: d3(n)/2^(n/2) >= %.1f at n=80%s'%(runmax[80]/2**40,(', %.1f at n=160'%(runmax[160]/2**80)) if SLOW else ''))
    if SLOW: assert cof[129]==6419 and cof[90]==1222

# ---------------------------------------------------------------- #123 routing numbers
def matchings(n,edges):
    res=[]
    def rec(i,used,cur):
        if i==len(edges):
            if cur: res.append(list(cur))
            return
        rec(i+1,used,cur)
        u,v=edges[i]
        if not (used>>u)&1 and not (used>>v)&1:
            cur.append((u,v)); rec(i+1,used|(1<<u)|(1<<v),cur); cur.pop()
    rec(0,0,[]); return res
def rt(n,edges):
    """eccentricity of identity in Cayley graph of S_n w.r.t. matching involutions; arrangement = tuple pebble at position"""
    ms=matchings(n,edges)
    # precompute position permutations
    perms=[]
    for m in ms:
        p=list(range(n))
        for u,v in m: p[u],p[v]=v,u
        perms.append(tuple(p))
    start=tuple(range(n)); dist={start:0}; frontier=[start]; d=0
    while frontier:
        nxt=[]
        for s in frontier:
            for p in perms:
                t=tuple(s[p[i]] for i in range(n))
                if t not in dist: dist[t]=d+1; nxt.append(t)
        if nxt: d+=1
        frontier=nxt
    assert len(dist)==__import__('math').factorial(n)
    return d
def canon(n,edges):
    adj=[[] for _ in range(n)]
    for u,v in edges: adj[u].append(v); adj[v].append(u)
    # centers
    deg=[len(a) for a in adj]; leaves=[v for v in range(n) if deg[v]<=1]; rem=n; removed=[False]*n
    while rem>2:
        nl=[]
        for v in leaves:
            removed[v]=True; rem-=1
            for w in adj[v]:
                if not removed[w]:
                    deg[w]-=1
                    if deg[w]==1: nl.append(w)
        leaves=nl
    centers=[v for v in range(n) if not removed[v]]
    def enc(v,p): return '('+''.join(sorted(enc(w,v) for w in adj[v] if w!=p))+')'
    return min(enc(c,-1) for c in centers)
def check_123():
    section('#123  routing numbers')
    Q3=[(a,b) for a in range(8) for b in range(a+1,8) if bin(a^b).count('1')==1]
    assert rt(4,[(0,1),(1,3),(3,2),(2,0)])==3 and rt(8,Q3)==4
    print('   rt(Q2)=3, rt(Q3)=4 (BFS over all 8! permutations, moves = all matchings)')
    trees={1:[[]]}
    for n in range(2,9):
        seen={}
        for E in trees[n-1]:
            for v in range(n-1):
                E2=E+[(v,n-1)]; c=canon(n,E2)
                if c not in seen: seen[c]=E2
        trees[n]=list(seen.values())
    assert [len(trees[n]) for n in range(1,9)]==[1,1,1,2,3,6,11,23]
    ext={}
    for n in range(2,9):
        bound=3*(n-1)//2; ext[n]=0
        for E in trees[n]:
            r_=rt(n,E); assert r_<=bound
            if r_==bound: ext[n]+=1
    assert ext=={2:1,3:1,4:2,5:1,6:3,7:1,8:1}
    print('   all 47 trees with <=8 vertices satisfy rt(T)<=floor(3(n-1)/2); extremal trees per n: %s (n=4: star and P4; n=6: star + 2 others)'%ext)

# ---------------------------------------------------------------- #124 graceful configurations
def regions(n):
    """sign-vector regions of the arrangement of the n extended edges of a regular n-gon (n odd); returns set of separating index-sets"""
    pts=[(math.cos(2*math.pi*i/n),math.sin(2*math.pi*i/n)) for i in range(n)]
    lines=[]
    for i in range(n):
        (x1,y1),(x2,y2)=pts[i],pts[(i+1)%n]
        a,b=y2-y1,x1-x2; c=a*x1+b*y1   # a x + b y = c ; center gives 0 < c ?
        lines.append((a,b,c))
    def sig(x,y): return frozenset(i for i,(a,b,c) in enumerate(lines) if (a*x+b*y-c)*(0-c)<0)
    S=set()
    for i,j in itertools.combinations(range(n),2):
        a1,b1,c1=lines[i]; a2,b2,c2=lines[j]; det=a1*b2-a2*b1
        if abs(det)<1e-12: continue
        x=(c1*b2-c2*b1)/det; y=(a1*c2-a2*c1)/det
        for dx in (-1e-6,0,1e-6):
            for dy in (-1e-6,0,1e-6):
                for t in range(8):
                    ang=2*math.pi*(t+0.5)/8; e=1e-5
                    S.add(sig(x+e*math.cos(ang),y+e*math.sin(ang)))
    for t in range(4000):
        ang=2*math.pi*t/4000; S.add(sig(1e6*math.cos(ang),1e6*math.sin(ang)))
    return S
def check_structure(r):
    n=2*r+1; S=regions(n)
    intervals={frozenset((i+t)%n for t in range(k)) for i in range(n) for k in range(1,r+2)}|{frozenset()}
    return S==intervals, len(S), 1+(r+1)*(2*r+1)
def graceful_search(r):
    n=2*r+1; R=1+(r+1)*(2*r+1); C=(r+1)*(r+2)//2; sols=[]; nodes=0
    for X in range(-(R-1),1):
        num=R*X+R*(R-1)//2
        if num%C or X< -(R-1)-X: continue
        T=num//C; a=[0]*n
        def dfs(j,used,s):
            nonlocal nodes; nodes+=1
            if j==n-1:
                v=T-s
                if v>=a[0]: return
                a[j]=v; u=used
                for st in range(n):
                    for k in range(1,r+2):
                        idx=[(st+t)%n for t in range(k)]
                        if n-1 not in idx: continue
                        o=sum(a[i] for i in idx)-X
                        if o<0 or o>=R or (u>>o)&1: return
                        u|=1<<o
                sols.append(list(a)); return
            for v in range(X,X+R):
                if v==0: continue
                if j>0 and v>=a[0]: break
                a[j]=v; u=used; tot=0; good=True
                for st in range(j,max(-1,j-r-1),-1):
                    tot+=a[st]; o=tot-X
                    if o<0 or o>=R or (u>>o)&1: good=False; break
                    u|=1<<o
                if good: dfs(j+1,u,s+v)
        dfs(0,1<<(0-X),0)
    return sols,nodes
def check_124():
    section('#124  graceful extended-edge configurations C_{2r+1}')
    for r in range(1,6):
        ok,cnt,formula=check_structure(r); assert ok and cnt==formula==1+(2*r+1)+(2*r+1)*r
    print('   region structure: regions <-> {centre} + cyclic intervals of length 1..r+1 (r<=5); general position')
    s1,_=graceful_search(1); s2,_=graceful_search(2); s3,n3=graceful_search(3)
    assert len(s1)>0 and s2==[] and s3==[] and n3==121791
    print('   C_3 graceful (control), C_5 not (paper), C_7 not graceful (strict search, exhaustive; twisted impossible by Thm 1)')
    bad=[r for r in range(1,3001) if (lambda R,C:(R*(R-1)//2)%gcd(R,C)!=0)(1+(r+1)*(2*r+1),(r+1)*(r+2)//2)]
    assert bad==[r for r in range(1,3001) if r%8==6]
    print('   first-moment (sum) obstruction exists exactly for r = 6 mod 8, i.e. n = 13 mod 16 (r<=3000)')
    if SLOW:
        s4,n4=graceful_search(4); assert s4==[] and n4==10380388
        print('   [slow] C_9 not graceful (%d nodes)'%n4)

if __name__=='__main__':
    for f in (check_92,check_170,check_91,check_93,check_97,check_123,check_124): f()
    print('\nV-03 checks: all passed%s (%.0fs)'%(' [slow]' if SLOW else '',time.time()-T0))
