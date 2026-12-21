#!/usr/bin/env python3
"""Reader computations for batch 06 (papers 1972_07 ... 1973_02).  Standard library only.

    python3 batch-06-checks.py            all default checks (about 4 minutes)
    python3 batch-06-checks.py 7302       one section (7207 7208 7209 7210 7211 7212 7214 7301 7302)
    python3 batch-06-checks.py --slow     also the long searches (affine groupoids up to Z_95, 6-element relations,
                                          affine planes in GF(2)^7 and GF(2)^8, critical subset for the unit square)
    python3 batch-06-checks.py --list     list the scripts

The file is a bundle: each script written while reading is kept verbatim in SRC and run in its own namespace,
in a temporary directory.  A script may read a sibling's source with open('c7208.py') or import it; both are
served from SRC.  Every script asserts what the notes claim; an AssertionError is a failed check.
"""
import sys, os, io, time, tempfile, builtins, traceback, importlib.abc, importlib.util

SRC = {}

# ====================================================================================================
# c7207.py
# ====================================================================================================
SRC['c7207.py'] = r'''
from math import sqrt, floor, ceil
tau=(1+sqrt(5))/2
F=[0,1]
while len(F)<80: F.append(F[-1]+F[-2])
L=[2,1]
while len(L)<80: L.append(L[-1]+L[-2])
def popcount(x): return bin(x).count("1")
def subset_sums(mult, N):
    mask=(1<<(N+1))-1
    b=1
    for k,m in sorted(mult.items()):
        s=F[k]
        if s>N or m<=0: continue
        m=min(m, N//s)
        p=1
        while m>0:
            t=min(p,m); m-=t; p*=2
            b|=(b<<(s*t))&mask
    return b
def miss_stats(b,N):
    comp=(~b)&((1<<(N+1))-1)
    return popcount(comp), (comp.bit_length()-1 if comp else None)
def floor_tau_pow(k): return L[k]-1 if k%2==0 else L[k]
for start,dele in ((1,1),(0,1),(0,2)):
    mult={2**n: floor_tau_pow(2**n) for n in range(start,6)}
    N=F[32]+5000
    b=subset_sums(mult,N)
    print("example m_k=[tau^k], k=2^n, n>=%d:"%start, {k:(F[k],m) for k,m in mult.items() if k<=16}, "missing in [0,%d]:"%N, miss_stats(b,N))
    mult2=dict(mult); mult2[2]-=dele
    b2=subset_sums(mult2,N)
    res=sorted({x%3 for x in range(0,3000) if (b2>>x)&1})
    print("   after deleting %d entr(ies) equal to F_2=1: (missing, largest missing)="%dele, miss_stats(b2,N), "residues mod 3 of sums:", res)
print("[tau^k]F_k == F_2k-F_k for even k:", all(floor_tau_pow(k)*F[k]==F[2*k]-F[k] for k in range(2,38,2)))
print("sum_{j=1..n}[tau^(2^j)]F_(2^j) == F_(2^(n+1))-1:", all(sum(floor_tau_pow(2**j)*F[2**j] for j in range(1,n+1))==F[2**(n+1)]-1 for n in range(1,6)))
print("m_k tau^-k at k=2^n:", [round(floor_tau_pow(2**n)/tau**(2**n),4) for n in range(0,6)])
def dist(x): return abs(x-round(x))
print("||F_k tau|| = tau^-k:", all(abs(dist(F[k]*tau)-tau**-k)<1e-9 for k in range(2,30)))
for a in (1,2,3,5):
    t=2
    while a*tau**(-t)/(1-1/tau) >= 0.25: t+=1
    mult={k:a for k in range(t,40)}
    N=200000
    b=subset_sums(mult,N)
    bad=sum(1 for x in range(N+1) if (b>>x)&1 and dist(x*tau)>0.25)
    print("a=%d: delete F_k, k<%d; representable integers <=%d with ||m tau||>1/4: %d; (missing, largest)=%s"%(a,t,N,bad,miss_stats(b,N)))
def tail_test(name, mfun, ts, N=3000000):
    for t in ts:
        mult={k:mfun(k) for k in range(t+1,60) if F[k]<=N}
        b=subset_sums(mult,N)
        print("%s, tail k>%d: (missing, largest missing) in [0,%d] = %s"%(name,t,N,miss_stats(b,N)))
tail_test("m_k=ceil(0.1 tau^k)", lambda k: ceil(0.1*tau**k), (3,6,9))
tail_test("m_k=ceil(tau^k/k)", lambda k: ceil(tau**k/k), (3,6,9))
tail_test("m_k=ceil(tau^k/k^2)", lambda k: ceil(tau**k/k**2), (3,6,9,12))
tail_test("m_k=floor(1.5^k)", lambda k: floor(1.5**k), (3,6,9,12))
'''

# ====================================================================================================
# c7208.py
# ====================================================================================================
SRC['c7208.py'] = r'''
import itertools, random, time
def mk(rows):  # rows: list of '0101' strings -> tuple of int row masks; bit j of row i set iff i R j
    n=len(rows); return tuple(sum(1<<j for j in range(n) if r[j]=='1') for r in rows)
def show(R,n): return [''.join('1' if (R[i]>>j)&1 else '0' for j in range(n)) for i in range(n)]
def comp(R,n):
    full=(1<<n)-1; return tuple(full^r for r in R)
def plus(R,n):
    R=list(R)
    for k in range(n):
        rk=R[k]; bk=1<<k
        for i in range(n):
            if R[i]&bk: R[i]|=rk
        # rk may change if R[k] has bit k; harmless
    return tuple(R)
def refl(R,n): return tuple(R[i]|(1<<i) for i in range(n))
def transp(R,n): return tuple(sum(1<<j for j in range(n) if (R[j]>>i)&1) for i in range(n))
def orbit(R,n,ops):
    seen={R}; todo=[R]
    while todo:
        X=todo.pop()
        for op in ops:
            Y=op(X,n)
            if Y not in seen: seen.add(Y); todo.append(Y)
    return seen
def is_trans(R,n): return plus(R,n)==R

# (a) example (4a)
R=mk(["00011","01011","00011","00001","00110"])
n=5
print("(4a): R+   ",show(plus(R,n),n))
print("(4a): R+-  ",show(comp(plus(R,n),n),n))
print("(4a): orbit under +,- :",len(orbit(R,n,[plus,comp])),"; with transposition:",len(orbit(R,n,[plus,comp,transp])), "; pairs in R:",sum(bin(r).count('1') for r in R))

# (b) Theorem 1 on random relations; exhaustive for n<=4
random.seed(1)
ok=True
for _ in range(20000):
    n=random.randint(1,9); p=random.random()
    R=tuple(sum(1<<j for j in range(n) if random.random()<p) for i in range(n))
    X=comp(plus(comp(plus(R,n),n),n),n)
    ok&=is_trans(X,n)
print("Theorem 1 (R+-+- transitive) on 20000 random relations:",ok)
for n in range(1,5):
    best=0;cnt={}
    for bits in range(1<<(n*n)):
        R=tuple((bits>>(n*i))&((1<<n)-1) for i in range(n))
        o=len(orbit(R,n,[plus,comp])); cnt[o]=cnt.get(o,0)+1
    print("n=%d: orbit sizes under +,- : %s"%(n,dict(sorted(cnt.items()))))

# (c) free relations on 5 elements with few pairs
def free5(R):
    n=5
    a=plus(R,n)
    if a==R: return False
    b=comp(a,n); c=plus(b,n)
    if c==b: return False
    return len(orbit(R,n,[plus,comp]))==10
t=time.time()
n=5; cells=[(i,j) for i in range(5) for j in range(5)]
for w in range(0,11):
    c=0; ex=None
    for S in itertools.combinations(range(25),w):
        rows=[0]*5
        for s in S: rows[s//5]|=1<<(s%5)
        if free5(tuple(rows)):
            c+=1
            if ex is None: ex=tuple(rows)
    print("5 elements, %2d pairs: %d free relations"%(w,c), show(ex,5) if ex else "", "(%.0fs)"%(time.time()-t))
'''

# ====================================================================================================
# c7208b.py
# ====================================================================================================
SRC['c7208b.py'] = r'''
import itertools, random, time
exec(open('c7208.py').read().split("# (a) example (4a)")[0])
OPS={"+":plus,"-":comp,"I":refl}
def ap(R,n,word):
    for ch in word: R=OPS[ch](R,n)
    return R
R9=mk(["000011101","001011101","000011101","000111101","000111101","000101101","000111101","111111111","000000000"])
print("9x9 example: orbit under +,-,I:",len(orbit(R9,9,[plus,comp,refl])))
def words(R,n):
    seen={R:""}; todo=[R]
    while todo:
        nxt=[]
        for X in todo:
            for ch in "+-I":
                Y=OPS[ch](X,n)
                if Y not in seen: seen[Y]=seen[X]+ch; nxt.append(Y)
        todo=nxt
    return seen
w=words(R9,9)
fig2="""0 + - I +- +I -+ -I I- +-+ +-I +I- -+- -+I -I- I-+ +-+- +-+I +-I- +I-+ -+-+ -+-I -+I- -I-+ I-+-
+-+-I +-+I- +I-+- -+-+- -+-+I -+-I- -+I-+ -I-+- I-+-+ +-+-I- -+-+-I -+-+I- -+I-+- -I-+-+ I-+-+- -+-+-I- -I-+-+-""".split()
got=sorted((x if x else "0") for x in w.values())
print("Fig. 2 as read has",len(fig2),"words; same relations as the 42 computed:", len({ap(R9,9,x.replace('0','')) for x in fig2})==42)
for n in (1,2,3):
    m=0
    for bits in range(1<<(n*n)):
        R=tuple((bits>>(n*i))&((1<<n)-1) for i in range(n))
        m=max(m,len(orbit(R,n,[plus,comp,refl])))
    print("n=%d: max orbit under +,-,I = %d"%(n,m))
random.seed(2); m=0; hist={}
for _ in range(6000):
    n=random.randint(4,10); p=random.random()
    R=tuple(sum(1<<j for j in range(n) if random.random()<p) for i in range(n))
    o=len(orbit(R,n,[plus,comp,refl])); m=max(m,o)
print("6000 random relations n in 4..10: max orbit under +,-,I =",m)
random.seed(3); ok=[True]*3
ids=[("I-I","-I"),("+-I-+","-I-+"),("+-+I-+-","-I-+-+")]
for _ in range(20000):
    n=random.randint(1,8); p=random.random()
    R=tuple(sum(1<<j for j in range(n) if random.random()<p) for i in range(n))
    for t,(a,b) in enumerate(ids): ok[t]&= ap(R,n,a)==ap(R,n,b)
print("identities p.26:",list(zip(ids,ok)))
# smallest n with orbit 42?
random.seed(5)
for n in (5,6,7,8):
    m=0
    for _ in range(60000):
        R=tuple(random.getrandbits(n) for i in range(n))
        m=max(m,len(orbit(R,n,[plus,comp,refl])))
    print("n=%d random search (60000): max orbit under +,-,I = %d"%(n,m))
# Theorem 5: complements relative to a total order T
def delta(R,n,T): return tuple(T[i]&~R[i] for i in range(n))
random.seed(4); ok=True; cnt=0
for _ in range(20000):
    n=random.randint(2,9)
    T=tuple(sum(1<<j for j in range(i+1,n)) for i in range(n))   # i T j iff i<j
    R=tuple(T[i]&random.getrandbits(n) for i in range(n))
    X=delta(plus(delta(plus(R,n),n,T),n),n,T)
    ok&=is_trans(X,n)
print("Theorem 5 (R^{+D+D} transitive, T total) on 20000 random R:",ok)
# the two 4x4 examples of p.26
T=mk(["0111","0011","0001","0000"]); R=mk(["0011","0000","0001","0000"])
X=delta(plus(delta(plus(R,4),4,T),4),4,T)
print("p.26 first example: R+D+D =",show(X,4),"; R+ o R+D+D contains (0,3):", any((plus(R,4)[0]>>b)&1 and (X[b]>>3)&1 for b in range(4)), "; (0,3) in R+D+D:", bool((X[0]>>3)&1))
T=mk(["0111","0001","0001","0000"]); R=mk(["0010","0000","0001","0000"])
X=delta(plus(delta(plus(R,4),4,T),4),4,T)
print("p.26 partial-order example: R+D+D == R:",X==R,"; R transitive:",is_trans(R,4))
# permutations: V, V^D transitive <=> inversion set; R^{D+D} is the largest permutation relation inside transitive R
for n in range(2,7):
    T=tuple(sum(1<<j for j in range(i+1,n)) for i in range(n))
    invsets={}
    for p in itertools.permutations(range(n)):
        V=tuple(sum(1<<j for j in range(i+1,n) if p[i]>p[j]) for i in range(n)); invsets[V]=p
    # all V subset T with V and V^D transitive
    pairs=[(i,j) for i in range(n) for j in range(i+1,n)]
    cnt=0; good=True; tested=0
    for bits in range(1<<len(pairs)):
        V=[0]*n
        for t,(i,j) in enumerate(pairs):
            if (bits>>t)&1: V[i]|=1<<j
        V=tuple(V)
        if is_trans(V,n):
            if is_trans(delta(V,n,T),n):
                cnt+=1; good&= V in invsets
            # V transitive subset of T: R^{D+D}
            X=delta(plus(delta(V,n,T),n),n,T)
            best=max((sum(bin(r).count('1') for r in W),W) for W in invsets if all(W[i]&~V[i]==0 for i in range(n)))
            good&= X in invsets and X==best[1] and sum(1 for W in invsets if all(W[i]&~V[i]==0 for i in range(n)) and sum(bin(r).count('1') for r in W)==best[0])==1
            tested+=1
    print("n=%d: #V with V,V^D transitive = %d (n! = %d), all inversion sets and R^{D+D} = unique max permutation inside R for all %d transitive R: %s"%(n,cnt,len(invsets),tested,good))
'''

# ====================================================================================================
# c7208d.py
# ====================================================================================================
SRC['c7208d.py'] = r'''
import itertools, random
exec(open('c7208.py').read().split("# (a) example (4a)")[0])
def comps(R,n):
    """strong and weak components of R (as lists of frozensets)"""
    P=plus(R,n)
    def strong_eq(P,a,b): return a==b or ((P[a]>>b)&1 and (P[b]>>a)&1)
    Q=plus(comp(P,n),n)   # (R^{+-})^+  : strong components of R^{+-}
    # union-find on a<->b(R) or a<->b(R^{+-})
    par=list(range(n))
    def f(x):
        while par[x]!=x: x=par[x]
        return x
    for a in range(n):
        for b in range(a+1,n):
            if strong_eq(P,a,b) or strong_eq(Q,a,b): par[f(a)]=f(b)
    weak={}
    for a in range(n): weak.setdefault(f(a),set()).add(a)
    strong=[]
    seen=set()
    for a in range(n):
        if a in seen: continue
        c=frozenset(b for b in range(n) if strong_eq(P,a,b)); seen|=c; strong.append(c)
    return strong,[frozenset(w) for w in weak.values()]
def info(R,n):
    strong,weak=comps(R,n)
    out=[]
    for W in weak:
        simple=any(W==s for s in strong)
        trivial=len(W)==1
        arc=any((R[a]>>b)&1 for a in W for b in W)
        out.append((W,simple,trivial,arc))
    return out
def conds(R,n):
    A=info(R,n); B=info(comp(R,n),n)
    I=any((not s) and arc for (W,s,t,arc) in A)
    II=any((not s) and arc for (W,s,t,arc) in B)
    III=any(s1 and not t1 and s2 and not t2 and (W1&W2) for (W1,s1,t1,a1) in A for (W2,s2,t2,a2) in B)
    IIIp=set(W for (W,_,_,_) in A)!=set(W for (W,_,_,_) in B)
    return I,II,III,IIIp
def free(R,n): return len(orbit(R,n,[plus,comp]))==10
random.seed(7); bad=0; nfree=0; tot=0; viaIII=viaIIIp=0
for n in (5,6,7):
    for _ in range(40000):
        R=tuple(random.getrandbits(n) for i in range(n))
        if random.random()<0.5:  # sparser / denser relations too
            p=random.random(); R=tuple(sum(1<<j for j in range(n) if random.random()<p) for i in range(n))
        I,II,III,IIIp=conds(R,n); fr=free(R,n); tot+=1
        pred=I and II and (III or IIIp)
        if fr: nfree+=1; viaIII+=III; viaIIIp+=IIIp
        if pred!=fr:
            bad+=1
            if bad<=3: print("MISMATCH n=%d"%n, show(R,n), "free",fr,"conds",(I,II,III,IIIp))
print("Theorem 3 on %d random relations (n=5,6,7): %d free, mismatches: %d; among free: (III) holds %d, (III') holds %d"%(tot,nfree,bad,viaIII,viaIIIp))
# exhaustive n<=4: nobody free, and conditions fail
for n in (3,4):
    c=0
    for bits in range(1<<(n*n)):
        R=tuple((bits>>(n*i))&((1<<n)-1) for i in range(n))
        I,II,III,IIIp=conds(R,n)
        if I and II and (III or IIIp): c+=1
    print("n=%d: relations satisfying Theorem 3's conditions: %d"%(n,c))
# clopen relations (R and R^- transitive): counts vs sum_k 2^k k! S(n,k)
def stirling2(n,k):
    if n==k: return 1
    if k==0 or k>n: return 0
    return k*stirling2(n-1,k)+stirling2(n-1,k-1)
from math import factorial
for n in range(1,5):
    c=0; mx=0
    for bits in range(1<<(n*n)):
        R=tuple((bits>>(n*i))&((1<<n)-1) for i in range(n))
        if is_trans(R,n) and is_trans(comp(R,n),n): c+=1
    print("n=%d: relations with R and R^- transitive: %d ; sum 2^k k! S(n,k) = %d"%(n,c,sum(2**k*factorial(k)*stirling2(n,k) for k in range(1,n+1))))
# 1969_01 Corollary 3: maximal proper transitive relations U×U − V×(U−V) are clopen
n=4; full=(1<<n)-1; ok=True
for Vm in range(1,full):
    R=tuple((full if not (Vm>>i)&1 else Vm) for i in range(n))   # i in V: related only to V ; i not in V: related to all
    ok&= is_trans(R,n) and is_trans(comp(R,n),n)
print("1969_01 Cor.3 maximal transitive relations are clopen (n=4):",ok)
'''

# ====================================================================================================
# c7208e.py
# ====================================================================================================
SRC['c7208e.py'] = r'''
import itertools
src=open('c7208d.py').read().split("random.seed(7)")[0]
exec(src)
R0=mk(["00011","01011","00011","00001","00110"]); n=5
bad=0; nfree=0; tot=0; only3=only3p=0
for k in (0,1,2,3):
    for S in itertools.combinations(range(25),k):
        rows=list(R0)
        for s in S: rows[s//5]^=1<<(s%5)
        R=tuple(rows); tot+=1
        I,II,III,IIIp=conds(R,n); fr=free(R,n)
        if fr:
            nfree+=1; only3+= III and not IIIp; only3p+= IIIp and not III
        if fr!=(I and II and (III or IIIp)): bad+=1
print("Theorem 3 on the %d relations within Hamming distance 3 of (4a): %d free, mismatches %d; free with (III) only: %d, with (III') only: %d"%(tot,nfree,bad,only3,only3p))
'''

# ====================================================================================================
# c7208c.py
# ====================================================================================================
SRC['c7208c.py'] = r'''
import itertools, time, sys
exec(open('c7208.py').read().split("# (a) example (4a)")[0])
# n=4 exhaustive for +,-,I
n=4; m=0; hist={}
for bits in range(1<<16):
    R=tuple((bits>>(4*i))&15 for i in range(4))
    o=len(orbit(R,n,[plus,comp,refl])); hist[o]=hist.get(o,0)+1
print("n=4 orbit sizes under +,-,I:",dict(sorted(hist.items())),flush=True)
def free5(R):
    n=5
    a=plus(R,n)
    if a==R: return False
    b=comp(a,n); c=plus(b,n)
    if c==b: return False
    return len(orbit(R,n,[plus,comp]))==10
def canon(R):
    best=None
    for p in itertools.permutations(range(5)):
        S=tuple(sum(1<<p[j] for j in range(5) if (R[i]>>j)&1) for i in sorted(range(5),key=lambda i:p[i]))
        if best is None or S<best: best=S
    return best
tot={}
for w in (10,11,12):
    c=0; classes=set()
    for S in itertools.combinations(range(25),w):
        rows=[0]*5
        for s in S: rows[s//5]|=1<<(s%5)
        R=tuple(rows)
        if free5(R):
            c+=1
            if w==10: classes.add(canon(R))
    tot[w]=c
    print("5 elements, %d pairs: %d free relations"%(w,c), ("iso classes: %d %s"%(len(classes),[show(x,5) for x in classes]) if w==10 else ""),flush=True)
print("total free relations on 5 elements = 2*(%d+%d+%d) = %d"%(tot[10],tot[11],tot[12],2*sum(tot.values())))
'''

# ====================================================================================================
# c7209.py
# ====================================================================================================
SRC['c7209.py'] = r'''
# Graham-Leeb-Rothschild: check Conditions I-III for the tower C_m of categories over GF(2)
import itertools
from math import comb
def vecs(l): return list(itertools.product((0,1),repeat=l))
def add(u,v): return tuple((a+b)%2 for a,b in zip(u,v))
def apply(phi,v):   # phi: tuple of images of basis vectors v_1..v_k (each a vector in V_l); v in V_k
    l=len(phi[0]) if phi else None
    out=None
    for c,img in zip(v,phi):
        if c: out=img if out is None else add(out,img)
    return out
def zero(l): return (0,)*l
def ap(phi,v,l):
    r=apply(phi,v); return r if r is not None else zero(l)
def span(phi,l):
    k=len(phi); return frozenset(ap(phi,c,l) for c in itertools.product((0,1),repeat=k))
def inj_maps(k,l):
    res=[]
    for phi in itertools.product(vecs(l),repeat=k):
        if len(span(phi,l))==2**k: res.append(phi)
    return res
def morphisms(m,k,l):
    return [(w,phi) for w in itertools.product(vecs(l),repeat=m) for phi in inj_maps(k,l)]
def compose(xpsi,wphi,n):   # (x,psi): l->n after (w,phi): k->l
    x,psi=xpsi; w,phi=wphi
    y=tuple(add(xi,ap(psi,wi,n)) for xi,wi in zip(x,w))
    return (y, tuple(ap(psi,img,n) for img in phi))
def subobj(mor,l):          # canonical name of the subobject represented by (w,phi): k->l
    w,phi=mor; W=span(phi,l)
    return (W, tuple(frozenset(add(wi,u) for u in W) for wi in w))
def ext(v): return v+(0,)   # V_l -> V_{l+1}
def M(mor,l):               # C_{m+1}(k,l) -> C_m(k+1,l+1)
    w,phi=mor
    wp=tuple(ext(wi) for wi in w[:-1])
    last=add(ext(w[-1]), (0,)*l+(1,))
    return (wp, tuple(ext(img) for img in phi)+(last,))
def P(mor,l):               # C_m(k,l) -> C_{m+1}(k,l)
    w,phi=mor; return (w+(zero(l),),phi)
def phi_la(m,l,a):          # l -> l+1 in C_m, a in GF(2)^m
    return (tuple(((0,)*l+(ai,)) for ai in a), tuple(ext(e) for e in ident(l)))
def ident(l): return tuple(tuple(1 if i==j else 0 for i in range(l)) for j in range(l))
def gauss(l,k,q=2):
    if k<0 or k>l: return 0
    num=den=1
    for i in range(k): num*=q**(l-i)-1; den*=q**(i+1)-1
    return num//den
ok=True
for m in (0,1,2):
    for l in (1,2,3):
        if m==2 and l==3: continue
        for k in range(0,l+1):
            # count of k-subobjects of l in C_m
            S=set(subobj(x,l) for x in morphisms(m,k,l))
            assert len(S)==gauss(l,k)*2**(m*(l-k)), (m,l,k,len(S))
        for k in range(-1,l):       # Condition I for (k+1)-subobjects of l+1 in B=C_m, A=C_{m+1}
            target=set(subobj(x,l+1) for x in morphisms(m,k+1,l+1))
            fromA=set(subobj(M(x,l),l+1) for x in morphisms(m+1,k,l)) if k>=0 else set()
            trans=[set(subobj(compose(phi_la(m,l,a),x,l+1),l+1) for x in morphisms(m,k+1,l)) for a in vecs(m)]
            union=set(fromA)
            for T in trans: union|=T
            disjoint = len(fromA)+sum(len(T) for T in trans)==len(union)
            ok&= (union==target)
            print("m=%d l=%d k+1=%d: |B[l+1,k+1]|=%d = |M(A[l,k])|=%d + t=%d translates of size %d ; covers: %s ; disjoint: %s"%(m,l,k+1,len(target),len(fromA),2**m,len(trans[0]),union==target,disjoint))
# functoriality of M and P, Conditions II and III
for m in (0,1):
    for (s,l,n) in ((1,2,2),(1,1,2),(2,2,3) if m==0 else (1,2,2)):
        for g in morphisms(m+1,s,l):
            for h in morphisms(m+1,l,n):
                assert M(compose(h,g,n),n)==compose(M(h,n),M(g,l),n+1)
        for g in morphisms(m,s,l):
            for h in morphisms(m,l,n):
                assert P(compose(h,g,n),n)==compose(P(h,n),P(g,l),n)
    for (s,l) in ((0,1),(1,1),(1,2),(2,2),(1,3) if m==0 else (0,2)):
        for g in morphisms(m,s,l):
            for a in vecs(m):
                lhs=compose(phi_la(m,l,a),g,l+1)
                rhs=compose(M(P(g,l),l),phi_la(m,s,a),l+1)
                assert lhs==rhs, "II fails"
    for l in (1,2):
        e=(tuple(zero(l+1) for _ in range(m))+(((0,)*l+(1,)),), tuple(ext(x) for x in ident(l)))   # (a_{m+1} (x) v_{l+1}, e_l) in C_{m+1}
        for a in vecs(m):
            lhs=compose(phi_la(m,l+1,a),phi_la(m,l,a),l+2)
            rhs=compose(M(e,l+1),phi_la(m,l,a),l+2)
            assert lhs==rhs, "III fails"
print("C_m over GF(2): M, P functorial; Conditions II and III hold; Condition I holds:",ok)
# Pascal-type recurrences behind Condition I
print("q-Pascal: [l+1,k+1]_q = [l,k+1]_q + q^(l-k)[l,k]_q :", all(gauss(l+1,k+1,q)==gauss(l,k+1,q)+q**(l-k)*gauss(l,k,q) for q in (2,3,4,5) for l in range(0,8) for k in range(-1,l+1)))
def stir(n,k):
    if n==k: return 1
    if k<=0 or k>n: return 0
    return k*stir(n-1,k)+stir(n-1,k-1)
def W(a,g,l,k):   # number of k-subobjects of l in C(A,G), |A|=a, |G|=g  (parameter words up to isomorphism of k)
    return sum(comb(l,j)*(a*g)**(l-j)*stir(j,k)*g**(j-k) for j in range(k,l+1))
print("parameter words: W_a(l+1,k+1) = W_{a+1}(l,k) + a|G| W_a(l,k+1):", all(W(a,g,l+1,k+1)==W(a+1,g,l,k)+a*g*W(a,g,l,k+1) for a in range(0,4) for g in (1,2,3) for l in range(0,7) for k in range(0,l+1)))
# brute-force validation of W for small cases, G=Z_2
def count_words(a,g,l,k):
    seen=set()
    letters=[('c',i,h) for i in range(a) for h in range(g)]+[('p',i,h) for i in range(k) for h in range(g)]
    for word in itertools.product(letters,repeat=l):
        used=sorted({x[1] for x in word if x[0]=='p'})
        if len(used)!=k: continue
        # canonical form: relabel parameters by first occurrence, normalise twist of first occurrence to 0 (left translation by a group element)
        first={}; canon=[]
        for x in word:
            if x[0]=='c': canon.append(x)
            else:
                if x[1] not in first: first[x[1]]=(len(first),x[2])
                idx,h0=first[x[1]]; canon.append(('p',idx,(x[2]-h0)%g))
        seen.add(tuple(canon))
    return len(seen)
print("W formula vs enumeration (G=Z_2):", all(count_words(a,2,l,k)==W(a,2,l,k) for a in (0,1,2) for l in (1,2,3) for k in range(0,l+1)))
print("fingerprints: W_0(l,k), g=1 = Stirling numbers:", [[W(0,1,l,k) for k in range(l+1)] for l in range(5)])
'''

# ====================================================================================================
# caff.py
# ====================================================================================================
SRC['caff.py'] = r'''
# affine relaxation of the planar-K4 problem: 2-colour pairs of GF(2)^n avoiding a monochromatic affine plane {x,x+a,x+b,x+a+b}
import itertools, random, sys, time
def setup(n):
    N=1<<n
    eid={}; 
    for u in range(N):
        for v in range(u+1,N): eid[(u,v)]=len(eid)
    planes=set()
    for x in range(N):
        for a in range(1,N):
            for b in range(a+1,N):
                planes.add(tuple(sorted((x,x^a,x^b,x^a^b))))
    planes=[tuple(eid[(p[i],p[j])] for i in range(4) for j in range(i+1,4)) for p in planes]
    inc=[[] for _ in eid]
    for pi,p in enumerate(planes):
        for e in p: inc[e].append(pi)
    return len(eid),planes,inc
def search(n,seed,tmax):
    E,planes,inc=setup(n)
    rnd=random.Random(seed)
    col=[rnd.randint(0,1) for _ in range(E)]
    cnt=[sum(col[e] for e in p) for p in planes]       # number of colour-1 edges in each plane
    bad=set(i for i,c in enumerate(cnt) if c in (0,6))
    t0=time.time(); steps=0
    while bad and time.time()-t0<tmax:
        steps+=1
        p=planes[rnd.choice(tuple(bad))] if len(bad)<50 or steps%3 else planes[next(iter(bad))]
        # choose edge in p whose flip minimises number of bad planes
        best=None
        for e in p:
            d=0
            for pi in inc[e]:
                c=cnt[pi]; c2=c+(1-2*col[e])
                d+=(c2 in (0,6))-(c in (0,6))
            d+=rnd.random()*0.5
            if best is None or d<best[0]: best=(d,e)
        e=best[1]
        delta=1-2*col[e]; col[e]^=1
        for pi in inc[e]:
            cnt[pi]+=delta
            if cnt[pi] in (0,6): bad.add(pi)
            else: bad.discard(pi)
    return len(planes),len(bad),steps,col
if __name__=="__main__":
    for n in (2,3,4,5,6):
        res=None
        for seed in range(3):
            P,b,steps,col=search(n,seed,40 if n<6 else 150)
            if b==0: res=(seed,steps); break
        print("n=%d: %d affine planes; colouring with no monochromatic affine plane %s"%(n,P,("FOUND (seed %d, %d steps)"%res) if res else "not found (best %d bad)"%b),flush=True)
'''

# ====================================================================================================
# caff2.py
# ====================================================================================================
SRC['caff2.py'] = r'''
import sys
sys.argv=['x']
exec(open('caff.py').read().split('if __name__')[0])
for n in (7,8):
    P,b,steps,col=search(n,0,220)
    print("n=%d: %d affine planes; %s (%d steps)"%(n,P,"FOUND colouring with no monochromatic affine plane" if b==0 else "not found, best %d bad"%b,steps),flush=True)
'''

# ====================================================================================================
# c7210.py
# ====================================================================================================
SRC['c7210.py'] = r'''
# Graham 1972: the scan exactly as described in Steps 1-5 (interior point, angular sort, cyclic three-point test)
import math, random
from fractions import Fraction
def cross(o,a,b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
def hull_reference(pts):           # monotone chain, strict (extreme points only)
    P=sorted(set(pts))
    if len(P)<=2: return set(P)
    def half(P):
        h=[]
        for p in P:
            while len(h)>=2 and cross(h[-2],h[-1],p)<=0: h.pop()
            h.append(p)
        return h
    lo=half(P); up=half(P[::-1])
    return set(lo[:-1]+up[:-1])
def half_plane_key(P,s):          # exact angular order around P: (half, cross-comparison) via atan2 on exact rationals is risky; use exact comparator
    x=s[0]-P[0]; y=s[1]-P[1]
    return (x,y)
import functools
def angle_cmp(u,v):
    def half(w): return 0 if (w[1]>0 or (w[1]==0 and w[0]>0)) else 1
    hu,hv=half(u),half(v)
    if hu!=hv: return -1 if hu<hv else 1
    c=u[0]*v[1]-u[1]*v[0]
    return -1 if c>0 else (1 if c<0 else 0)
def graham_1972(pts, start=0):
    """returns (set of extreme points, iterations of step 5 until only extreme points remain,
                iterations until a full circuit without deletion has confirmed it, n')"""
    S=list(set(pts)); n=len(S)
    # Step 1: interior point = centroid of a non-collinear triple
    tri=None
    for i in range(2,n):
        for j in range(1,i):
            if cross(S[0],S[j],S[i])!=0: tri=(S[0],S[j],S[i]); break
        if tri: break
    P=(Fraction(tri[0][0]+tri[1][0]+tri[2][0],3),Fraction(tri[0][1]+tri[1][1]+tri[2][1],3))
    # Steps 2-3: sort by angle about P (exact)
    V=[((s[0]-P[0],s[1]-P[1]),s) for s in S if (s[0]-P[0],s[1]-P[1])!=(0,0)]
    V.sort(key=functools.cmp_to_key(lambda a,b: angle_cmp(a[0],b[0])))
    # Step 4: equal angles -> keep the larger amplitude
    L=[]
    for v,s in V:
        if L and angle_cmp(L[-1][0],v)==0:
            if v[0]**2+v[1]**2>L[-1][0][0]**2+L[-1][0][1]**2: L[-1]=(v,s)
        else: L.append((v,s))
    L=[s for v,s in L]; n1=len(L)
    ref=hull_reference(S)
    # Step 5
    k=start%n1; it=0; it_hull=None; clean=0
    while True:
        if set(L)==ref and it_hull is None: it_hull=it
        if clean>=len(L): break
        a,b,c=L[k%len(L)],L[(k+1)%len(L)],L[(k+2)%len(L)]
        it+=1
        if cross(a,b,c)<=0:            # alpha+beta >= pi : middle point is not extreme
            del L[(k+1)%len(L)]
            if (k+1)%(len(L)+1)<k%(len(L)+1): k-=1      # deleted element sat before k in the array
            k=(k-1)%len(L); clean=0
        else:
            k=(k+1)%len(L); clean+=1
    assert set(L)==ref
    return ref,it_hull,it,n1
random.seed(11)
worst=(0,None); worst2=(0,None); tests=0
for trial in range(3000):
    n=random.randint(4,14)
    kind=random.random()
    if kind<0.4: pts=[(random.randint(-6,6),random.randint(-6,6)) for _ in range(n)]
    elif kind<0.7: pts=[(random.randint(-40,40),random.randint(-40,40)) for _ in range(n)]
    else:   # points near a circle plus interior points
        pts=[(round(30*math.cos(t)),round(30*math.sin(t))) for t in [random.random()*6.283 for _ in range(n//2)]]+[(random.randint(-9,9),random.randint(-9,9)) for _ in range(n-n//2)]
    if len(set(pts))<3 or all(cross(pts[0],pts[1],p)==0 for p in pts): continue
    for start in range(len(set(pts))):
        ref,ih,it,n1=graham_1972(pts,start); tests+=1
        if ih/n1>worst[0]: worst=(ih/n1,(ih,n1,len(ref)))
        if it/n1>worst2[0]: worst2=(it/n1,(it,n1,len(ref)))
print("literal 1972 scan correct on %d (point set, start) pairs"%tests)
print("max iterations of step 5 until only extreme points remain, / n' : %.3f"%worst[0], "(iterations, n', hull size) =",worst[1])
print("max iterations until a clean circuit confirms termination, / n' : %.3f"%worst2[0], worst2[1])
# adversarial family: one long reflex chain just before the start
def spiral(m):
    # hull triangle plus m points on a concave arc; start in the middle of the arc
    pts=[(-1000,-1000),(1000,-1000),(0,1500)]
    pts+= [(-300+ (600*i)//(m+1), 400-( (i*(m+1-i))*200)//((m+1)**2//4+1)) for i in range(1,m+1)]
    return pts
for m in (5,10,20,40):
    pts=spiral(m); best=0
    for start in range(len(set(pts))):
        ref,ih,it,n1=graham_1972(pts,start); best=max(best,ih/n1)
    print("concave-arc family m=%d: n'=%d, hull %d, max iterations-to-hull / n' = %.3f"%(m,n1,len(ref),best))
'''

# ====================================================================================================
# c7210c.py
# ====================================================================================================
SRC['c7210c.py'] = r'''
import math, random, functools
from fractions import Fraction
exec(open('c7210.py').read().split("random.seed(11)")[0])
def run(P,L0,start):
    """scan as in Step 5 on the angularly sorted list L0 (about interior point P); returns iterations until only extreme points remain"""
    L=list(L0); ref=hull_reference(L0); k=start; it=0
    while set(L)!=ref:
        a,b,c=L[k%len(L)],L[(k+1)%len(L)],L[(k+2)%len(L)]; it+=1
        if cross(a,b,c)<=0:
            idx=(k+1)%len(L); del L[idx]
            if idx<k%(len(L)+1): k-=1
            k=(k-1)%len(L)
        else: k=(k+1)%len(L)
        if it>10*len(L0): return None
    return it
def prepare(pts,P):
    V=[((s[0]-P[0],s[1]-P[1]),s) for s in set(pts)]
    if any(v==(0,0) for v,s in V): return None
    V.sort(key=functools.cmp_to_key(lambda a,b: angle_cmp(a[0],b[0])))
    for i in range(len(V)):
        if angle_cmp(V[i][0],V[(i+1)%len(V)][0])==0: return None   # skip equal angles (Step 4 would remove one)
    return [s for v,s in V]
def interior(P,pts):
    h=hull_reference(pts)
    # P strictly inside hull: check with all hull edges in ccw order
    hs=sorted(h,key=lambda s: math.atan2(s[1]-P[1],s[0]-P[0]))
    return len(hs)>=3 and all(cross(hs[i],hs[(i+1)%len(hs)],P)>0 for i in range(len(hs)))
random.seed(5); best={}
for trial in range(400000):
    n=random.randint(5,9)
    pts=[(random.randint(-9,9),random.randint(-9,9)) for _ in range(n)]
    if len(set(pts))<n: continue
    P=(0,0)
    if not interior(P,pts): continue
    L0=prepare(pts,P)
    if L0 is None: continue
    for start in range(n):
        it=run(P,L0,start)
        if it is not None and it>=2*n and (n not in best or it>best[n][0]): best[n]=(it,start,L0)
for n in sorted(best): print("n'=%d: %d iterations (>= 2n' = %d) from start %d on %s (interior point P=(0,0))"%(n,best[n][0],2*n,best[n][1],best[n][2]))
if not best: print("no example with >= 2n' iterations for n' <= 9 in this search")
'''

# ====================================================================================================
# c7210d.py
# ====================================================================================================
SRC['c7210d.py'] = r'''
import math, functools
exec(open('c7210c.py').read().split("random.seed(5)")[0])
def family(m):
    T1=(20000,10000); T2=(-20000,-5000); T3=(0,-30000)
    chain=[(round(1000*math.cos(math.radians(30+70*i/(m-1)))),round(1000*math.sin(math.radians(30+70*i/(m-1))))) for i in range(m)]
    return [T1]+chain+[T2,T3], chain
for m in (3,4,5,6,7,10,20,50):
    pts,chain=family(m); P=(0,0)
    assert interior(P,pts)
    L0=prepare(pts,P); n1=len(L0)
    assert len(hull_reference(pts))==3
    res=[run(P,L0,s) for s in range(n1)]
    s0=L0.index(chain[0])
    print("m=%d n'=%d: iterations from the start triple (c1,c2,c3): %d = 3n'-8 ? %s ; 2n' = %d ; max over all starts %d ; min %d ; start at hull vertex T1: %d"%(m,n1,res[s0],res[s0]==3*n1-8,2*n1,max(res),min(res),res[L0.index((20000,10000))]))
pts,chain=family(5); print("explicit n'=8 example:",prepare(pts,(0,0)))
pts,chain=family(6); print("explicit n'=9 example:",prepare(pts,(0,0)))
'''

# ====================================================================================================
# c7210e.py
# ====================================================================================================
SRC['c7210e.py'] = r'''
import math, random, functools
exec(open('c7210c.py').read().split("random.seed(5)")[0])
random.seed(8); worst=-99; cnt=0; w2=0
for trial in range(60000):
    n=random.randint(5,13)
    R=random.choice((6,15,60))
    pts=[(random.randint(-R,R),random.randint(-R,R)) for _ in range(n)]
    if len(set(pts))<n: continue
    P=(0,0)
    if not interior(P,pts): continue
    L0=prepare(pts,P)
    if L0 is None: continue
    cnt+=1
    hs=hull_reference(pts)
    for start in range(n):
        it=run(P,L0,start)
        worst=max(worst,it-(3*n-8))
        if L0[(start+1)%n] in hs and L0[start] in hs: w2=max(w2,it-2*n)
print("%d random sets: max of (iterations - (3n'-8)) over all starts = %d ; max of (iterations - 2n') when the first two points of the start triple are extreme = %d"%(cnt,worst,w2))
'''

# ====================================================================================================
# c7211.py
# ====================================================================================================
SRC['c7211.py'] = r'''
import itertools, math, random, sys, time
from math import comb, gcd
def trees(lo,hi):
    """all binary bracketings of leaves lo..hi-1 as nested tuples"""
    if hi-lo==1: return [lo]
    out=[]
    for k in range(lo+1,hi):
        for L in trees(lo,k):
            for R in trees(k,hi): out.append((L,R))
    return out
def ev(t,xs,F):
    if isinstance(t,int): return xs[t]
    return F(ev(t[0],xs,F),ev(t[1],xs,F))
for n in range(2,9): assert len(trees(0,n))==comb(2*n-1,n)//(2*n-1)
print("number of well-formed products = C(2n-1,n)/(2n-1) for n=2..8: ok")
def is_n_system(S,F,n,sample=None,rng=random.Random(1)):
    T=trees(0,n)
    it = itertools.product(S,repeat=n) if sample is None else (tuple(rng.choice(S) for _ in range(n)) for _ in range(sample))
    for xs in it:
        vals=[ev(t,xs,F) for t in T]
        if len(set(vals))<len(vals): return False
    return True
# Example 1
T1={('a','a'):'b',('a','b'):'b',('b','a'):'a',('b','b'):'a'}
assert is_n_system('ab',lambda x,y:T1[(x,y)],3)
cnt=0
for tab in itertools.product((0,1),repeat=4):
    if is_n_system((0,1),lambda x,y:tab[2*x+y],3): cnt+=1
print("Example 1 is a [3]-system; number of [3]-systems on 2 elements among the 16 tables:",cnt)
# Example 2
rows={'a':'efdefd','b':'efdefd','c':'efdefd','d':'bcabca','e':'bcabca','f':'bcabca'}
F2=lambda x,y: rows[x]['abcdef'.index(y)]
assert is_n_system('abcdef',F2,4)
print("Example 2 is a [4]-system (5 products distinct for all 6^4 arguments; C(5,2)*6^4 =",comb(5,2)*6**4,"inequalities)")
# Example 2 is affine: (Z_6, 3x+4y+1)
ok=False
for perm in itertools.permutations(range(6)):
    phi=dict(zip('abcdef',perm))
    if all(phi[F2(x,y)]==(3*phi[x]+4*phi[y]+1)%6 for x in 'abcdef' for y in 'abcdef'): ok=True; break
print("Example 2 isomorphic to (Z_6, F(x,y)=3x+4y+1):",ok, "via",phi if ok else None)
assert ok
# Example 3: F(x,y)=x*2^(2+[log2 y])+2y  = binary concatenation  bin(x) bin(y) 0
F3=lambda x,y: x*2**(1+y.bit_length())+2*y
assert [[F3(x,y) for y in range(1,6)] for x in range(1,6)]==[[6,12,14,24,26],[10,20,22,40,42],[14,28,30,56,58],[18,36,38,72,74],[22,44,46,88,90]]
assert all(bin(F3(x,y))[2:]==bin(x)[2:]+bin(y)[2:]+'0' for x in range(1,200) for y in range(1,200))
for n,B in ((3,40),(4,14),(5,7),(6,4),(7,3)):
    assert is_n_system(range(1,B+1),F3,n)
print("Example 3: Table 3 reproduced; F(x,y) = binary string  bin(x)+bin(y)+'0' (postfix notation); [n]-system verified for n<=7 on small arguments")
# Lemma 1 construction
def lemma1(n,mods=None):
    N=2**(n-2)
    if mods is None: mods=[n]*N
    def F(x,y):
        z=[0]*N
        z[0]=(x[0]+1)%n
        for i in range(1,N):
            z[i]=(x[i//2] if i%2==0 else y[i//2])%mods[i]
        return tuple(z)
    S=(lambda: list(itertools.product(*[range(m) for m in mods])))
    return S,F
S,F=lemma1(3); S=S(); assert len(S)==9 and is_n_system(S,F,3)
S,F=lemma1(4); S=S(); assert len(S)==256 and is_n_system(S,F,4,sample=30000)
S5,F5=lemma1(5); rng=random.Random(3)
assert all(len({ev(t,xs,F5) for t in trees(0,5)})==14 for xs in ([tuple(rng.randrange(5) for _ in range(8)) for _ in range(5)] for _ in range(3000)))
print("Lemma 1: T = Z_n^(2^(n-2)) is an [n]-system: n=3 exhaustive (9 elements), n=4 (256 elements, 30000 random 4-tuples), n=5 (5^8 elements, 3000 random 5-tuples)")
# the Fact (5), and its index range
def paths(t,pre=()):
    if isinstance(t,int): return {t:pre}
    d=paths(t[0],pre+(0,)); d.update(paths(t[1],pre+(1,))); return d
bad_range=0
for n in (4,5,6):
    N=2**(n-2); S_,F_=lemma1(n)
    for t in trees(0,n):
        P=paths(t)
        xs=[tuple(rng.randrange(n) for _ in range(N)) for _ in range(n)]
        z=ev(t,xs,F_)
        owner={}
        for i,p in P.items():
            mu=sum(b<<j for j,b in enumerate(p)); ti=len(p); w=0
            while w<ti and p[ti-1-w]==0: w+=1
            j=0
            while j*2**ti+mu<N:
                k=j*2**ti+mu; assert k not in owner; owner[k]=(i,j)
                assert z[k]==((xs[i][0]+w)%n if j==0 else xs[i][j])
                if not (j<2**(n-ti-2)): bad_range+=1
                j+=1
        assert len(owner)==N
print("Fact (5) verified for all trees n=4,5,6 with range 'j>=0, k<=N-1'; owners outside the printed range of j:",bad_range)
# remark (9): mixed moduli, literal reading
def mods9(n): return [n]+[n-(k.bit_length()-1)-1 for k in range(1,2**(n-2))]
assert math.prod(mods9(4))==48 and math.prod(mods9(5))==2880
S,F=lemma1(4,mods9(4)); S=S()
A=(0,(1,(2,3))); B=(0,((1,2),3))
found=None
for xs in itertools.product(S,repeat=4):
    if xs[0]!=S[0] : break
    if ev(A,xs,F)==ev(B,xs,F): found=xs; break
print("(9) read literally (component k reduced mod n-[log2 k]-1; sizes 48 for n=4, 2880 for n=5): collision x1(x2(x3x4)) = x1((x2x3)x4) at",found)
'''

# ====================================================================================================
# c7211c.py
# ====================================================================================================
SRC['c7211c.py'] = r'''
# exhaustive search: is there a [4]-system on 5 elements?  (paper: no, S(4)=6)
import sys, time, itertools
s=int(sys.argv[1]) if len(sys.argv)>1 else 5
sys.setrecursionlimit(10000)
F=[[-1]*s for _ in range(s)]
order=[(i,j) for d in range(s) for (i,j) in ([(d,d)]+[(i,d) for i in range(d)]+[(d,j) for j in range(d)])]
def f(x,y):
    if x<0 or y<0: return -1
    return F[x][y]
R=range(s)
def consistent():
    for x1 in R:
        for x2 in R:
            p12=F[x1][x2]
            for x3 in R:
                p23=F[x2][x3]
                a=f(p12,x3); b=f(x1,p23)          # (x1x2)x3 , x1(x2x3)
                if a>=0 and a==b: return False
                for x4 in R:
                    p34=F[x3][x4]
                    v=(f(a,x4), f(b,x4), f(p12,p34), f(x1,f(p23,x4)), f(x1,f(x2,p34)))
                    w=[t for t in v if t>=0]
                    if len(set(w))<len(w): return False
    return True
nodes=0; sols=[]
def dfs(k):
    global nodes
    if k==len(order):
        sols.append([row[:] for row in F]); return
    i,j=order[k]
    for v in R:
        if k==0 and v!=1: continue        # F(0,0)=0 impossible (idempotent), relabel so that F(0,0)=1
        F[i][j]=v; nodes+=1
        if consistent(): dfs(k+1)
        F[i][j]=-1
t0=time.time(); dfs(0)
print("s=%d: [4]-systems with F(0,0)=1 found: %d ; nodes %d ; %.0fs"%(s,len(sols),nodes,time.time()-t0))
'''

# ====================================================================================================
# c7211e.py
# ====================================================================================================
SRC['c7211e.py'] = r'''
import itertools
src=open('c7211.py').read().split("# Example 1")[0]
exec(src.replace('for n in range(2,9): assert','for n in range(2,3): assert').replace('print("number','0 and print("number'))
# inflation: clone one element of Example 2 (Z_6, 3x+4y+1); new element 6 behaves like 0 as an argument; make F onto by sending one preimage of 0 to 6
def F7(x,y):
    px=0 if x==6 else x; py=0 if y==6 else y
    v=(3*px+4*py+1)%6
    return 6 if (x==1 and y==2) else v
S=range(7)
assert {F7(x,y) for x in S for y in S}==set(S)
print("7-element groupoid (Example 2 with one element doubled), F onto:", is_n_system(list(S),F7,4))
'''

# ====================================================================================================
# c7211h.py
# ====================================================================================================
SRC['c7211h.py'] = r'''
# "depth-counter" groupoids: coordinates (T,w), T in {L,R}, w a word in {x,y};
#   (L,''): z = x.(L,'')+1 ; (R,''): z = y.(R,'')+1 ; (T, s+w'): z = (operand s).(T,w') reduced mod M(T,s+w')
# a pair of bracketings is separated for all arguments if some coordinate reads the same leaf entry with different counts
import itertools, sys, random
def trees(lo,hi):
    if hi-lo==1: return [lo]
    return [(L,R) for k in range(lo+1,hi) for L in trees(lo,k) for R in trees(k,hi)]
def sig(t,T,w):
    if isinstance(t,int): return (t,T,w,0)
    if w=='':
        l,a,b,c=sig(t[0] if T=='L' else t[1],T,''); return (l,a,b,c+1)
    return sig(t[0] if w[0]=='x' else t[1],T,w[1:])
def separated(E,E2,mods):
    for (T,w),M in mods.items():
        a=sig(E,T,w); b=sig(E2,T,w)
        if a[:3]==b[:3] and (a[3]-b[3])%M: return (T,w)
    return None
def is_system(n,mods):
    Ts=trees(0,n)
    return all(separated(Ts[i],Ts[j],mods) for i in range(len(Ts)) for j in range(i))
def size(mods):
    p=1
    for M in mods.values(): p*=M
    return p
def make_F(mods):
    keys=list(mods)
    def F(x,y):
        z=[]
        for (T,w) in keys:
            M=mods[(T,w)]
            if w=='': z.append(((x if T=='L' else y)[keys.index((T,''))]+1)%M)
            else: z.append((x if w[0]=='x' else y)[keys.index((T,w[1:]))]%M)
        return tuple(z)
    return F,keys
def ev(t,xs,F):
    return xs[t] if isinstance(t,int) else F(ev(t[0],xs,F),ev(t[1],xs,F))
if __name__=="__main__":
    n=int(sys.argv[1]) if len(sys.argv)>1 else 5
    LIM=int(sys.argv[2]) if len(sys.argv)>2 else 95
    words={'L':['','y','xy','yy'],'R':['','x','yx','xx']}
    def chains(T):
        out=[]
        w=words[T]
        for M0 in (1,2,3,4,5,6):
            for M1 in [d for d in range(1,M0+1) if M0%d==0]:
                for M2 in [d for d in range(1,M1+1) if M1%d==0]:
                    for M3 in [d for d in range(1,M1+1) if M1%d==0]:
                        out.append({(T,w[0]):M0,(T,w[1]):M1,(T,w[2]):M2,(T,w[3]):M3})
        return out
    res=[]
    for a in chains('L'):
        for b in chains('R'):
            mods={k:v for k,v in {**a,**b}.items() if v>1}
            # keep intermediate coordinates needed for copying
            if size(mods)>LIM: continue
            if is_system(n,mods): res.append((size(mods),mods))
    res.sort(key=lambda t:t[0])
    for s,m in res[:8]: print(s,m)
    if not res: print("none of size <=",LIM); sys.exit()
    s,mods=res[0]
    F,keys=make_F(mods); rng=random.Random(2); Ts=trees(0,n)
    dom=[range(mods[k]) for k in keys]
    for _ in range(40000):
        xs=[tuple(rng.randrange(mods[k]) for k in keys) for _ in range(n)]
        assert len({ev(t,xs,F) for t in Ts})==len(Ts)
    print("smallest: %d elements, coordinates %s ; random test on 40000 %d-tuples: all %d products distinct"%(s,mods,n,len(Ts)))
'''

# ====================================================================================================
# c7211i.py
# ====================================================================================================
SRC['c7211i.py'] = r'''
import sys, itertools, random
from c7211h import trees, sig, separated, is_system, size, make_F, ev
n=5; LIM=int(sys.argv[1]) if len(sys.argv)>1 else 95
m96={('L',''):4,('L','y'):2,('L','xy'):2,('L','xxy'):2,('R',''):3}
print("L-counter mod 4, copies (L,y),(L,xy),(L,xxy) mod 2, R-counter mod 3: size",size(m96),"[5]-system:",is_system(5,m96))
Lw=['y','xy','yy','xxy','xyy','yxy','yyy']; Rw=['x','yx','xx','yyx','yxx','xyx','xxx']
words=[('L',w) for w in Lw]+[('R',w) for w in Rw]
words.sort(key=lambda t:len(t[1]))
Ts=trees(0,n); PAIRS=[(Ts[i],Ts[j]) for i in range(len(Ts)) for j in range(i)]
res=[]; cnt=0
def rec(i,mods,prod):
    global cnt
    if i==len(words):
        cnt+=1
        m={k:v for k,v in mods.items() if v>1}
        if all(separated(a,b,m) for a,b in PAIRS): res.append((prod,m))
        return
    T,w=words[i]; tail=mods.get((T,w[1:]),1)
    for M in [d for d in range(1,tail+1) if tail%d==0]:
        if prod*M>LIM: continue
        mods[(T,w)]=M; rec(i+1,mods,prod*M); del mods[(T,w)]
for a in range(1,7):
    for b in range(1,7):
        if a*b<=LIM: rec(0,{('L',''):a,('R',''):b},a*b)
res.sort(key=lambda t:t[0])
print("designs examined:",cnt,"; [5]-systems found:",len(res))
seen=0
for s,m in res[:10]: print(s,m)
if res:
    s,mods=res[0]
    F,keys=make_F(mods); rng=random.Random(2)
    for _ in range(60000):
        xs=[tuple(rng.randrange(mods[k]) for k in keys) for _ in range(n)]
        assert len({ev(t,xs,F) for t in Ts})==len(Ts)
    print("smallest: %d elements; random test on 60000 5-tuples passed"%s)
'''

# ====================================================================================================
# c7211j.py
# ====================================================================================================
SRC['c7211j.py'] = r'''
# exact test for depth-counter designs: a pair (E,E') is NOT separated iff the leaf entries can be chosen so that all coordinates agree
import sys, itertools, random
from c7211h import trees, sig, size, make_F, ev
n=5; LIM=int(sys.argv[1]) if len(sys.argv)>1 else 95
Ts=trees(0,n); PAIRS=[(Ts[i],Ts[j]) for i in range(len(Ts)) for j in range(i)]
def equalisable(E,E2,mods):
    eqs=[]; vars_=set()
    for (T,w),M in mods.items():
        a=sig(E,T,w); b=sig(E2,T,w)
        if a[:3]==b[:3]:
            if (a[3]-b[3])%M: return False
            continue
        eqs.append((a[:3],a[3],b[:3],b[3],M)); vars_.add(a[:3]); vars_.add(b[:3])
    vs=sorted(vars_); dom={v:mods.get((v[1],v[2]),1) for v in vs}
    val={}
    def ok():
        for (u,cu,v,cv,M) in eqs:
            if u in val and v in val and (val[u]+cu-val[v]-cv)%M: return False
        return True
    def bt(i):
        if i==len(vs): return True
        for x in range(dom[vs[i]]):
            val[vs[i]]=x
            if ok() and bt(i+1): return True
        val.pop(vs[i],None); return False
    return bt(0)
def exact_system(mods): return not any(equalisable(a,b,mods) for a,b in PAIRS)
Lw=['y','xy','yy','xxy','xyy','yxy','yyy']; Rw=['x','yx','xx','yyx','yxx','xyx','xxx']
words=sorted([('L',w) for w in Lw]+[('R',w) for w in Rw],key=lambda t:len(t[1]))
res=[]; cnt=0
def rec(i,mods,prod):
    global cnt
    if i==len(words):
        cnt+=1
        m={k:v for k,v in mods.items() if v>1}
        if exact_system(m): res.append((prod,m))
        return
    T,w=words[i]; tail=mods.get((T,w[1:]),1)
    for M in [d for d in range(1,tail+1) if tail%d==0]:
        if prod*M>LIM: continue
        mods[(T,w)]=M; rec(i+1,mods,prod*M); del mods[(T,w)]
for a in range(1,7):
    for b in range(1,7):
        if a*b<=LIM: rec(0,{('L',''):a,('R',''):b},a*b)
res.sort(key=lambda t:t[0])
print("designs examined (exact test):",cnt,"; [5]-systems found:",len(res))
for s,m in res[:10]: print(s,m)
for s,mods in res[:3]:
    F,keys=make_F(mods); rng=random.Random(2)
    for _ in range(60000):
        xs=[tuple(rng.randrange(mods[k]) for k in keys) for _ in range(n)]
        assert len({ev(t,xs,F) for t in Ts})==len(Ts)
    print("  %d elements: random test on 60000 5-tuples passed"%s)
'''

# ====================================================================================================
# c7211b.py
# ====================================================================================================
SRC['c7211b.py'] = r'''
# affine groupoids F(x,y)=a x+b y+c on Z_m: which pairs of bracketings of 5 leaves are separated for ALL arguments?
import itertools, sys, time
from math import gcd
def trees(lo,hi):
    if hi-lo==1: return [lo]
    return [(L,R) for k in range(lo+1,hi) for L in trees(lo,k) for R in trees(k,hi)]
def lin(t,a,b,m,n):
    """coefficients and constant multiplier K (value = sum coef_i x_i + c*K)"""
    if isinstance(t,int):
        v=[0]*n; v[t]=1; return v,0
    v1,k1=lin(t[0],a,b,m,n); v2,k2=lin(t[1],a,b,m,n)
    return [(a*p+b*q)%m for p,q in zip(v1,v2)],(a*k1+b*k2+1)%m
def masks(m,n,T,pairs):
    out=set()
    for a in range(m):
        for b in range(m):
            L=[lin(t,a,b,m,n) for t in T]
            data=[]
            for (i,j) in pairs:
                d=m
                for p,q in zip(L[i][0],L[j][0]): d=gcd(d,p-q)
                data.append((d,(L[i][1]-L[j][1])%m))
            if all(d==1 for d,_ in data): continue
            for c in range(m):
                mk=0
                for bit,(d,dk) in enumerate(data):
                    if d>1 and (c*dk)%d: mk|=1<<bit
                if mk: out.add((mk,a,b,c))
    # keep maximal masks only
    best={}
    for mk,a,b,c in out: best.setdefault(mk,(a,b,c))
    ms=sorted(best,key=lambda x:-bin(x).count('1')); keep=[]
    for x in ms:
        if not any(x|y==y for y in keep): keep.append(x)
    return [(x,best[x]) for x in keep]
if __name__=="__main__":
    n=int(sys.argv[1]) if len(sys.argv)>1 else 5
    MAX=int(sys.argv[2]) if len(sys.argv)>2 else 32
    T=trees(0,n); pairs=list(itertools.combinations(range(len(T)),2)); FULL=(1<<len(pairs))-1
    M={}; t0=time.time()
    for m in range(2,MAX+1):
        M[m]=masks(m,n,T,pairs)
        full=[x for x in M[m] if x[0]==FULL]
        print("m=%d: %d maximal masks, best separates %d of %d pairs%s  (%.0fs)"%(m,len(M[m]),max([bin(x[0]).count('1') for x in M[m]],default=0),len(pairs)," FULL: F=%dx+%dy+%d"%full[0][1] if full else "",time.time()-t0),flush=True)
    import pickle; pickle.dump(M,open('masks%d.pkl'%n,'wb'))
'''

# ====================================================================================================
# c7211f.py
# ====================================================================================================
SRC['c7211f.py'] = r'''
import pickle, itertools
from c7211b import trees
def show(t):
    return "x%d"%(t+1) if isinstance(t,int) else "("+show(t[0])+show(t[1])+")"
n=5; M=pickle.load(open('masks5.pkl','rb'))
T=trees(0,n); pairs=list(itertools.combinations(range(len(T)),2)); FULL=(1<<len(pairs))-1
u=0
for m in M:
    for mk,_ in M[m]: u|=mk
miss=[pairs[b] for b in range(len(pairs)) if not (u>>b)&1]
print("pairs never separated by an affine groupoid ax+by+c on Z_m, m<=95:")
for i,j in miss: print("  ",show(T[i]),"  vs  ",show(T[j]))
# best: which m separate all but these
for m in sorted(M):
    for mk,abc in M[m]:
        if mk==u: print("m=%d F=%dx+%dy+%d separates all other %d pairs"%(m,*abc,bin(u).count('1'))); break
    else: continue
    break
# cheapest products covering u
best=[]
def rec(start,prod,mask,chosen,LIM=60):
    if mask==u: best.append((prod,list(chosen))); return
    for m in range(start,LIM//prod+1):
        for mk,abc in M.get(m,[]):
            if mk|mask!=mask:
                chosen.append((m,abc)); rec(m,prod*m,mask|mk,chosen); chosen.pop()
rec(2,1,0,[]); best.sort(key=lambda x:x[0])
for p,ch in best[:6]: print(p,ch)
'''

# ====================================================================================================
# c7211g.py
# ====================================================================================================
SRC['c7211g.py'] = r'''
import pickle, itertools, time, sys
from c7211b import trees
n=5; M=pickle.load(open('masks5.pkl','rb'))
T=trees(0,n); pairs=list(itertools.combinations(range(len(T)),2)); FULL=(1<<len(pairs))-1
pidx={p:b for b,p in enumerate(pairs)}
def ev(t,xs,F,s):
    if isinstance(t,int): return xs[t]
    return F[ev(t[0],xs,F,s)*s+ev(t[1],xs,F,s)]
G={}
t0=time.time()
for s in (2,3):
    args=list(itertools.product(range(s),repeat=n)); found={}
    for F in itertools.product(range(s),repeat=s*s):
        mk=FULL
        for xs in args:
            vals=[ev(t,xs,F,s) for t in T]
            # pairs with equal values are not separated
            byv={}
            for i,v in enumerate(vals): byv.setdefault(v,[]).append(i)
            for grp in byv.values():
                for a in range(len(grp)):
                    for b in range(a+1,len(grp)): mk&=~(1<<pidx[(grp[a],grp[b])])
            if not mk: break
        if mk: found.setdefault(mk,F)
    ms=sorted(found,key=lambda x:-bin(x).count('1')); keep=[]
    for x in ms:
        if not any(x|y==y for y in keep): keep.append(x)
    G[s]=[(x,('table',found[x])) for x in keep]
    print("size %d: %d maximal masks among all %d groupoids; best separates %d pairs (%.0fs)"%(s,len(keep),s**(s*s),bin(keep[0]).count('1') if keep else 0,time.time()-t0),flush=True)
pickle.dump(G,open('gen5.pkl','wb'))
for s in G: M[s]=M.get(s,[])+G[s]
LIM=int(sys.argv[1]) if len(sys.argv)>1 else 95
best=[]
def rec(start,prod,mask,chosen):
    if mask==FULL: best.append((prod,list(chosen))); return
    for m in range(start,LIM//prod+1):
        for mk,abc in M.get(m,[]):
            if mk|mask!=mask:
                chosen.append((m,abc)); rec(m,prod*m,mask|mk,chosen); chosen.pop()
rec(2,1,0,[]); best.sort(key=lambda x:x[0])
seen=set()
for p,ch in best:
    key=(p,tuple(m for m,_ in ch))
    if key in seen: continue
    seen.add(key); print(p,ch)
    if len(seen)>=8: break
if not best: print("none <=",LIM)
'''

# ====================================================================================================
# c7211d.py
# ====================================================================================================
SRC['c7211d.py'] = r'''
import pickle, itertools, sys
from c7211b import trees
n=5; M=pickle.load(open('masks5.pkl','rb'))
T=trees(0,n); pairs=list(itertools.combinations(range(len(T)),2)); FULL=(1<<len(pairs))-1
LIM=int(sys.argv[1]) if len(sys.argv)>1 else 95
best=[]
def rec(start,prod,mask,chosen):
    if mask==FULL:
        best.append((prod,list(chosen))); return
    for m in range(start,LIM//prod+1):
        if m not in M: continue
        for mk,abc in M[m]:
            if mk|mask!=mask:
                chosen.append((m,abc)); rec(m,prod*m,mask|mk,chosen); chosen.pop()
rec(2,1,0,[])
best.sort(key=lambda x:x[0])
seen=set()
for p,ch in best:
    key=(p,tuple(m for m,_ in ch))
    if key in seen: continue
    seen.add(key); print(p,ch)
    if len(seen)>=12: break
if not best: print("no product of affine cyclic groupoids of total size <=",LIM,"separates all pairs")
'''

# ====================================================================================================
# c7212.py
# ====================================================================================================
SRC['c7212.py'] = r'''
import math, random
def n2(v): return math.hypot(v[0],v[1])
def ninf(v): return max(abs(v[0]),abs(v[1]))
def n1(v): return abs(v[0])+abs(v[1])
HEX=[(math.cos(math.pi/3*k+0.2),math.sin(math.pi/3*k+0.2)) for k in range(3)]
def nhex(v):                       # unit ball = a regular hexagon
    return max(abs(v[0]*u[0]+v[1]*u[1]) for u in HEX)
def n4(v): return (abs(v[0])**4+abs(v[1])**4)**0.25
def unit(norm,phi):
    v=(math.cos(phi),math.sin(phi)); r=norm(v); return (v[0]/r,v[1]/r)
def delta_star(norm,steps=720):
    """min area of an equilateral triangle O,B,C with unit sides: scan B, solve |C|=|C-B|=1 by bisection"""
    best=1e9
    for i in range(steps):
        B=unit(norm,math.pi*i/steps)
        f=lambda phi: norm((unit(norm,phi)[0]-B[0],unit(norm,phi)[1]-B[1]))-1
        M=400; prev=None
        for j in range(M+1):
            phi=2*math.pi*j/M; val=f(phi)
            if prev is not None and (prev[1]<=0)!=(val<=0):
                lo,hi=prev[0],phi
                for _ in range(40):
                    mid=(lo+hi)/2
                    if (f(mid)<=0)==(prev[1]<=0): lo=mid
                    else: hi=mid
                C=unit(norm,(lo+hi)/2); best=min(best,abs(B[0]*C[1]-B[1]*C[0])/2)
            prev=(phi,val)
    return best
NORMS={'euclid':(n2,math.sqrt(3)/4),'sup':(ninf,0.5),'l1':(n1,0.25)}
for name,(norm,exact) in NORMS.items():
    d=delta_star(norm,180); print("Delta* for %-6s: computed %.5f, expected %.5f"%(name,d,exact)); assert abs(d-exact)<2e-3
dhex=delta_star(nhex,360); d4=delta_star(n4,360)
print("Delta* for a hexagonal norm: %.5f ; for the l4 norm: %.5f"%(dhex,d4))
NORMS['hex']=(nhex,dhex); NORMS['l4']=(n4,d4)
# Theorem 1: area >= s2*Delta*(s2+s3-s1), s1>=s2>=s3
rng=random.Random(4)
for name,(norm,D) in NORMS.items():
    worst=1e9
    for _ in range(40000):
        P=[(rng.uniform(-2,2),rng.uniform(-2,2)) for _ in range(3)]
        if rng.random()<0.3:      # near-equilateral / lattice-like triangles
            a=unit(norm,rng.uniform(0,6.3)); b=unit(norm,rng.uniform(0,6.3)); P=[(0,0),a,b]
        s=sorted([norm((P[i][0]-P[j][0],P[i][1]-P[j][1])) for i,j in ((0,1),(0,2),(1,2))],reverse=True)
        A=abs((P[1][0]-P[0][0])*(P[2][1]-P[0][1])-(P[1][1]-P[0][1])*(P[2][0]-P[0][0]))/2
        worst=min(worst,A-s[1]*D*(s[1]+s[2]-s[0]))
    print("Theorem 1 (%s): min of area - s2*Delta*(s2+s3-s1) over 40000 triangles = %.5f"%(name,worst)); assert worst>-2e-3
# Theorem 4 on random finite packings (sub-complexes of triangulations)
def triangulate(pts):
    pts=sorted(pts); tris=[]; 
    def cr(o,a,b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
    hull=[0,1] if True else None
    # incremental: keep hull as ccw list of indices
    i=2
    while abs(cr(pts[0],pts[1],pts[i]))<1e-12: i+=1
    if i!=2: pts[2],pts[i]=pts[i],pts[2]; pts=pts[:3]+sorted(pts[3:])
    a,b,c=0,1,2
    if cr(pts[a],pts[b],pts[c])<0: b,c=c,b
    hull=[a,b,c]; tris=[(a,b,c)]
    for k in range(3,len(pts)):
        p=pts[k]; m=len(hull); vis=[cr(pts[hull[j]],pts[hull[(j+1)%m]],p)<-1e-12 for j in range(m)]
        if not any(vis): return None,None   # point inside current hull (cannot happen after sorting unless ties) -> give up
        for j in range(m):
            if vis[j]: tris.append((hull[(j+1)%m],hull[j],k))
        # new hull: remove chain of visible edges
        start=[j for j in range(m) if vis[j] and not vis[(j-1)%m]][0]
        end=start
        while vis[end%m]: end+=1
        new=[]
        j=end%m
        while True:
            new.append(hull[j])
            if j==start: break
            j=(j+1)%m
        hull=new+[k]
    return pts,tris
def packing(norm,L,rng,tries=3000):
    pts=[]
    for _ in range(tries):
        p=(rng.uniform(0,L),rng.uniform(0,L))
        if all(norm((p[0]-q[0],p[1]-q[1]))>=1 for q in pts): pts.append(p)
    return pts
tot=0
for name,(norm,D) in NORMS.items():
    worst=1e9; cnt=0
    for trial in range(60):
        pts=packing(norm,rng.uniform(2,6),rng)
        if len(pts)<4: continue
        pts,tris=triangulate(pts)
        if pts is None: continue
        for rep in range(8):
            keep=[t for t in tris if rng.random()<(1 if rep==0 else rng.random())]
            edges={}
            for t in tris:
                for e in ((t[0],t[1]),(t[1],t[2]),(t[0],t[2])): edges.setdefault(tuple(sorted(e)),0)
            for t in keep:
                for e in ((t[0],t[1]),(t[1],t[2]),(t[0],t[2])): edges[tuple(sorted(e))]+=1
            # drop some edges that bound no triangle
            E={e:c for e,c in edges.items() if c>0 or rng.random()<0.5}
            a0=len(pts); a1=len(E); a2=len(keep)
            area=sum(abs((pts[t[1]][0]-pts[t[0]][0])*(pts[t[2]][1]-pts[t[0]][1])-(pts[t[1]][1]-pts[t[0]][1])*(pts[t[2]][0]-pts[t[0]][0]))/2 for t in keep)
            per=sum((2-c)*norm((pts[e[0]][0]-pts[e[1]][0],pts[e[0]][1]-pts[e[1]][1])) for e,c in E.items())
            slack=area/(2*D)+per/2+(a0-a1+a2)-a0
            assert (a0-a1+a2)+per/3>-1e-9     # chi + P/3 >= 0 on packings (used in the erratum on the 'optimum property')
            worst=min(worst,slack); cnt+=1
    tot+=cnt
    print("Theorem 4 (%s): %d random finite packings, minimum slackness %.4f"%(name,cnt,worst)); assert worst>-1e-6
# sup norm, lattice rectangles: tight; equals Pick's count
for m,n in ((1,1),(3,2),(5,7)):
    assert (m+1)*(n+1)==m*n/(2*0.5)+(2*(m+n))/2+1
print("sup norm: the (m+1)(n+1) lattice points of an m x n rectangle give equality in (3) (= Pick's formula with boundary length = boundary points)")

# the 'optimum property': f(3)+chi+P/3 is a packing inequality (chi+P/3>=0 above) but is smaller than f(3) on a tiny planar K4 without faces
import math as _m
eps=1e-3; K4=[(0,0),(eps,0),(eps/2,eps*_m.sqrt(3)/2),(eps/2,eps*_m.sqrt(3)/6)]
chi=4-6+0; per=2*sum(_m.dist(K4[i],K4[j]) for i in range(4) for j in range(i))
print("tiny K4 with no faces: chi = %d, P = %.5f, chi + P/3 = %.5f < 0"%(chi,per,chi+per/3)); assert chi+per/3<0
'''

# ====================================================================================================
# c7214.py
# ====================================================================================================
SRC['c7214.py'] = r'''
from fractions import Fraction as Fr
import random, itertools
def FF(lst):
    bins=[]
    for a in lst:
        for i in range(len(bins)):
            if bins[i]+a<=1: bins[i]+=a; break
        else: bins.append(a)
    return bins
def BF(lst):
    bins=[]
    for a in lst:
        best=-1
        for i in range(len(bins)):
            if bins[i]+a<=1 and (best<0 or bins[i]>bins[best]): best=i
        if best<0: bins.append(a)
        else: bins[best]+=a
    return bins
FFD=lambda l: FF(sorted(l,reverse=True)); BFD=lambda l: BF(sorted(l,reverse=True))
# --- Theorem 1: the 17/10 example
def thm1_list(N,delta):
    m=N//17; d=[None]+[delta*18**(m-i) for i in range(1,m+1)]
    ca=[33,-3,-7,-7,-13,9,-2,-2,-2,-2]; cb=[46,-34,6,6,12,-10,1,1,1,1]
    A=[[Fr(1,6)+c*d[i] for c in ca] for i in range(1,m+1)]
    B=[[Fr(1,3)+c*d[i] for c in cb] for i in range(1,m+1)]
    lst=[x for blk in A for x in blk]+[x for blk in B for x in blk]+[Fr(1,2)+delta]*(10*m)
    # the paper's packing into 10N/17+1 bins
    half=Fr(1,2)+delta; opt=[]
    for i in range(m):
        for j in range(2,10): opt.append([A[i][j],B[i][j],half])
        opt.append([A[i][0],B[i][1],half])
        if i+1<m: opt.append([A[i][1],B[i+1][0],half])
    opt.append([B[0][0],A[m-1][1]]); opt.append([half])
    assert sorted(x for b in opt for x in b)==sorted(lst) and all(sum(b)<=1 for b in opt)
    return lst,len(opt)
for N in (17,34,68):
    m=N//17; lst,nopt=thm1_list(N,Fr(1,1000*18**m))
    assert len(FF(lst))==N and len(BF(lst))==N and nopt==10*m+1
    print("Theorem 1 list, N=%d: first fit %d bins, best fit %d bins, a packing into %d = 10N/17+1 bins exists"%(N,len(FF(lst)),len(BF(lst)),nopt))
# --- the weighting function
def f(a):
    if a<=Fr(1,6): return Fr(6,5)*a
    if a<=Fr(1,3): return Fr(9,5)*a-Fr(1,10)
    if a<=Fr(1,2): return Fr(6,5)*a+Fr(1,10)
    return Fr(1)
for D in (60,120,420):
    best=[Fr(0)]*(D+1)                     # knapsack: max total weight of pieces k/D with total size <= c/D
    for c in range(1,D+1):
        best[c]=max(best[c-1],max(best[c-k]+f(Fr(k,D)) for k in range(1,c+1)))
    assert best[D]<Fr(17,10)
    print("Lemma 2 on the grid of multiples of 1/%d: max total weight of a bin = %s < 17/10"%(D,best[D]))
rng=random.Random(7); worst=None; maxdiff=-99
def rand_list(rng):
    D=rng.choice((30,60,84,120,101)); n=rng.randint(5,60)
    kind=rng.random()
    if kind<0.3: return [Fr(rng.randint(1,D),D) for _ in range(n)]
    if kind<0.6: return sorted(Fr(rng.randint(1,D//2+3),D) for _ in range(n))
    base=[Fr(1,6),Fr(1,3),Fr(1,2)]
    return sorted(rng.choice(base)+Fr(rng.randint(-3,3),300) for _ in range(n))
cnt=0
for _ in range(20000):
    lst=rand_list(rng); bins=FF(lst); W=sum(f(a) for a in lst)
    maxdiff=max(maxdiff,len(bins)-W); cnt+=1
    # Lemma 1 (FF): at most one bin not more than half full
    assert sum(1 for b in bins if b<=Fr(1,2))<=1
m=4; lst,nopt=thm1_list(68,Fr(1,1000*18**4)); maxdiff=max(maxdiff,len(FF(lst))-sum(f(a) for a in lst))
print("A^FF - W over %d random lists and the Theorem 1 list: max %.3f (paper: < 3)"%(cnt,float(maxdiff))); assert maxdiff<3
# --- FFD/BFD figures
def fig(n,e):
    f3=[Fr(3,5)+2*e]*(5*n)+[Fr(2,5)]*(10*n)+[Fr(1,5)]*(5*n)+[Fr(1,5)-e]*(10*n)
    f4=[Fr(2,3)]*(3*n)+[Fr(1,3)+e]*(12*n)+[Fr(1,6)]*(6*n)+[Fr(1,6)-e]*(12*n)
    f5=[Fr(1,2)+e]*(6*n)+[Fr(1,4)+2*e]*(6*n)+[Fr(1,4)+e]*(6*n)+[Fr(1,4)-2*e]*(12*n)
    return f3,f4,f5
for n in (1,2,5):
    f3,f4,f5=fig(n,Fr(1,1000))
    assert (len(FFD(f3)),len(BFD(f3)))==(11*n,10*n) and (len(FFD(f4)),len(BFD(f4)))==(9*n,10*n) and len(FFD(f5))==len(BFD(f5))==11*n
    assert sum(f3)==10*n and sum(f4)==9*n and sum(f5)==9*n      # total size = A*: the packings in the figures are perfect
print("Fig. 3: FFD=11n, BFD=10n=A*; Fig. 4: FFD=9n=A*, BFD=10n; Fig. 5: FFD=BFD=11n, A*=9n  (n=1,2,5)")
# --- Theorem 6: FFD = BFD when all pieces >= 1/5 ; Lemma: FFD < A*/(1-alpha)+1
viol=0; t6=0
for _ in range(20000):
    D=rng.choice((20,30,60,97,120)); n=rng.randint(4,40)
    lst=[Fr(rng.randint((D+4)//5,D),D) for _ in range(n)]
    assert min(lst)>=Fr(1,5)
    t6+=1; assert len(FFD(lst))==len(BFD(lst))
print("Theorem 6: FFD = BFD on %d random lists with all pieces >= 1/5"%t6)
# --- open problem (2): is 9/10 <= FFD/BFD <= 11/10 for ALL lists?  small lists
ext={}
for _ in range(300000):
    D=rng.choice((12,20,24,30,36,60)); n=rng.randint(4,16)
    lst=[Fr(rng.randint(1,D-1),D) for _ in range(n)]
    a,b=len(FFD(lst)),len(BFD(lst))
    if a!=b:
        r=Fr(a,b)
        if 'hi' not in ext or r>ext['hi'][0]: ext['hi']=(r,a,b,sorted(lst,reverse=True),D)
        if 'lo' not in ext or r<ext['lo'][0]: ext['lo']=(r,a,b,sorted(lst,reverse=True),D)
for k,(r,a,b,lst,D) in ext.items():
    print("extreme %s: FFD=%d, BFD=%d, ratio %s, pieces (in units of 1/%d): %s"%(k,a,b,r,D,[int(x*D) for x in lst]))
'''

# ====================================================================================================
# c7301.py
# ====================================================================================================
SRC['c7301.py'] = r'''
import itertools, random, math, sys
def P_of(order,n):
    """longest increasing path (walk along edges with increasing labels); order = list of edges (u,v) in increasing label order"""
    p=[0]*n
    for u,v in order:
        pu,pv=p[u],p[v]
        if pv+1>p[u]: p[u]=pv+1
        if pu+1>p[v]: p[v]=pu+1
    return max(p)
def S_of(order,n):
    """longest simple increasing path (no repeated vertex)"""
    best=0; states={}          # (end, visited mask) -> length
    for u,v in order:
        new={}
        for (a,b) in ((u,v),(v,u)):
            # start a new path a->b
            key=(b,(1<<a)|(1<<b))
            if new.get(key,0)<1: new[key]=1
            for (e,mask),L in states.items():
                if e==a and not (mask>>b)&1:
                    key=(b,mask|(1<<b))
                    if new.get(key,0)<L+1: new[key]=L+1
        for k,L in new.items():
            if states.get(k,0)<L: states[k]=L
            if L>best: best=L
    return best
def edges(n): return [(i,j) for i in range(n) for j in range(i+1,n)]
# exhaustive f(n), g(n) for n = 3, 4, 5 (label 1 on edge {0,1}; label 2 on {1,2} or {2,3} by symmetry)
for n in (3,4,5):
    E=edges(n); fmin=gmin=10**9
    firsts=[[(0,1),(1,2)]]+([[(0,1),(2,3)]] if n>=4 else [])
    for first in firsts:
        rest=[e for e in E if e not in first]
        for perm in itertools.permutations(rest):
            order=first+list(perm)
            fmin=min(fmin,P_of(order,n))
            if n<=4 or P_of(order,n)<=6: gmin=min(gmin,S_of(order,n)) if n<=4 else gmin
    print("n=%d: f(n) = min over all orderings of the longest increasing path = %d%s"%(n,fmin,"" if n==5 else " ; g(n) = %d"%gmin))
    assert fmin==(n if n in (3,5) else n-1)
# the K5 ordering of the paper
o5=[(1,2),(3,4),(5,1),(2,3),(4,5),(1,3),(2,4),(3,5),(4,1),(5,2)]
o5=[(a-1,b-1) for a,b in o5]
assert all(not set(o5[i])&set(o5[i+1]) for i in range(9)) and P_of(o5,5)==5
print("K5 ordering of p.143: consecutive edges are disjoint; longest increasing path =",P_of(o5,5))
# g(5) by sampling + hill climbing (exhaustive is slow): report the smallest S found
rng=random.Random(3)
def gsearch(n,iters):
    E=edges(n); best=10**9
    for _ in range(iters):
        o=E[:]; rng.shuffle(o); s=S_of(o,n)
        for _ in range(60):
            i,j=rng.randrange(len(o)),rng.randrange(len(o)); o[i],o[j]=o[j],o[i]
            s2=S_of(o,n)
            if s2<=s: s=s2
            else: o[i],o[j]=o[j],o[i]
        best=min(best,s)
    return best
print("smallest longest simple increasing path found by search: K5:",gsearch(5,150),"; K6:",gsearch(6,120),"; K7:",gsearch(7,60),"; K8:",gsearch(8,30))
# Theorem 1 on random graphs: P >= 2q/n ; Theorem 2 bound
for _ in range(3000):
    n=rng.randint(3,9); E=[e for e in edges(n) if rng.random()<rng.random()]
    if not E: continue
    rng.shuffle(E); assert P_of(E,n)*n>=2*len(E)
for n in range(3,8):
    for _ in range(200):
        o=edges(n); rng.shuffle(o); assert S_of(o,n)>=(math.sqrt(4*n-3)-1)/2
print("Theorem 1 (P >= 2q/n) on 3000 random edge-ordered graphs; Theorem 2 lower bound on random orderings of K3..K7: ok")
# even n: matchings (round robin) give f(n) <= n-1
for n in (4,6,8,10,12):
    order=[]
    for r in range(n-1):
        order.append((n-1,r))
        for k in range(1,n//2): order.append(((r+k)%(n-1),(r-k)%(n-1)))
    assert sorted(tuple(sorted(e)) for e in order)==edges(n) and P_of(order,n)==n-1
print("even n: ordering by the n-1 perfect matchings of a 1-factorization gives longest increasing path n-1 (n=4..12)")
# odd n = 7: decompose K7 into 3 'admissible' graphs (components: even cycle with pendant edges) -> f(7) <= 6
def admissible7():
    n=7; out=[]; idx={e:i for i,e in enumerate(edges(n))}
    em=lambda a,b: 1<<idx[(min(a,b),max(a,b))]
    for cyc_len in (4,6):
        for verts in itertools.combinations(range(n),cyc_len):
            first=verts[0]
            for perm in itertools.permutations(verts[1:]):
                if perm[0]>perm[-1]: continue
                cyc=(first,)+perm
                cm=0
                for i in range(cyc_len): cm|=em(cyc[i],cyc[(i+1)%cyc_len])
                others=[v for v in range(n) if v not in verts]
                for att in itertools.product(cyc,repeat=len(others)):
                    m=cm
                    for v,a in zip(others,att): m|=em(v,a)
                    out.append((m,cyc,tuple(zip(others,att))))
    return out
adm=admissible7(); FULL=(1<<21)-1
with0=[g for g in adm if g[0]&1]; found=None
bymask={}
for g in adm: bymask.setdefault(g[0],g)
for g1 in with0:
    rem=FULL^g1[0]; low=rem&-rem
    for g2 in adm:
        if g2[0]&low and not g2[0]&g1[0]:
            r=rem^g2[0]
            if r in bymask: found=(g1,g2,bymask[r]); break
    if found: break
assert found
order=[]
for m,cyc,tails in found:
    L=len(cyc); cyc_edges=[(cyc[i],cyc[(i+1)%L]) for i in range(L)]
    order+=cyc_edges[0::2]+[(v,a) for v,a in tails]+cyc_edges[1::2]
assert sorted(tuple(sorted(e)) for e in order)==edges(7) and P_of(order,7)==6
print("K7 = 3 admissible graphs (%d admissible graphs on 7 points examined), e.g. cycles %s with tails %s; resulting ordering has longest increasing path %d = n-1"%(len(adm),[g[1] for g in found],[g[2] for g in found],P_of(order,7)))
# the definition read literally (consecutive edges merely share a vertex) would give 3 on an admissible graph with a tail
# upper bound construction for g: four parts
def four_part(n):
    m,k=divmod(n,4); sizes=[m+1]*k+[m]*(4-k); parts=[]; s=0
    for z in sizes: parts.append(list(range(s,s+z))); s+=z
    inside=[(a,b) for p in parts for a in p for b in p if a<b]
    between=lambda i,j: [(a,b) for a in parts[i] for b in parts[j]]
    return inside+between(0,1)+between(2,3)+between(0,2)+between(1,3)+between(0,3)+between(1,2), sizes
for n in (8,9,10,11,12,13):
    o,sizes=four_part(n); s=S_of(o,n); m,k=divmod(n,4)
    print("four-part ordering of K%d (parts %s): longest simple increasing path %d ; 3m+k-1 = %d ; 3n/4 = %.2f"%(n,sizes,s,3*m+k-1,3*n/4))
'''

# ====================================================================================================
# c7301b.py
# ====================================================================================================
SRC['c7301b.py'] = r'''
import random, itertools
exec(open('c7301.py').read().split("# exhaustive f(n)")[0])
rng=random.Random(5)
def four_part_blocks(n):
    m,k=divmod(n,4); sizes=[m+1]*k+[m]*(4-k); parts=[]; s=0
    for z in sizes: parts.append(list(range(s,s+z))); s+=z
    inside=[(a,b) for p in parts for a in p for b in p if a<b]
    bt=lambda i,j: [(a,b) for a in parts[i] for b in parts[j]]
    return [inside,bt(0,1),bt(2,3),bt(0,2),bt(1,3),bt(0,3),bt(1,2)],sizes
for n in (8,9,10,11,12,13):
    blocks,sizes=four_part_blocks(n); m,k=divmod(n,4)
    vals=[]
    for t in range(300 if n<=10 else 80):
        o=[]
        for b in blocks:
            b=b[:]; rng.shuffle(b); o+=b
        vals.append(S_of(o,n))
    print("K%d parts %s: over random within-block orders, longest simple increasing path ranges %d..%d ; claimed 3m+k-1 = %d ; 3n/4 = %.2f"%(n,sizes,min(vals),max(vals),3*m+k-1,3*n/4))
# explicit path through all four parts in K8, lexicographic within blocks
o,_=(lambda bl: ([e for b in bl[0] for e in b],bl[1]))(four_part_blocks(8))
lab={frozenset(e):i for i,e in enumerate(o)}
path=[2,0,4,1,6]      # S2 -> S1 -> S3 -> S1 -> S4   (parts {0,1},{2,3},{4,5},{6,7})
L=[lab[frozenset((path[i],path[i+1]))] for i in range(len(path)-1)]
print("K8, parts {0,1},{2,3},{4,5},{6,7}: path",path,"has labels",L,"increasing:",L==sorted(L),"- it meets all four parts")
'''

# ====================================================================================================
# c7301c.py
# ====================================================================================================
SRC['c7301c.py'] = r'''
import random, itertools
exec(open('c7301.py').read().split("# exhaustive f(n)")[0])
rng=random.Random(6)
def blocks_for(sizes):
    parts=[]; s=0
    for z in sizes: parts.append(list(range(s,s+z))); s+=z
    inside=[(a,b) for p in parts for a in p for b in p if a<b]
    bt=lambda i,j: [(a,b) for a in parts[i] for b in parts[j]]
    return [inside,bt(0,1),bt(2,3),bt(0,2),bt(1,3),bt(0,3),bt(1,2)]
for n in (9,10,11,13,14):
    m,k=divmod(n,4); res={}
    for big in itertools.combinations(range(4),k):
        sizes=[m+1 if i in big else m for i in range(4)]
        blocks=blocks_for(sizes); vals=[]
        for t in range(60 if n<=11 else 25):
            o=[]
            for b in blocks:
                b=b[:]; rng.shuffle(b); o+=b
            vals.append(S_of(o,n))
        res[tuple(sizes)]=(min(vals),max(vals))
    print("K%d: 3m+k-1 = %d, 3n/4 = %.2f ; (sizes of S1..S4) -> (min,max) of longest simple increasing path over within-block orders: %s"%(n,3*m+k-1,3*n/4,res))
'''

# ====================================================================================================
# c7301d.py
# ====================================================================================================
SRC['c7301d.py'] = r'''
import random, itertools
exec(open('c7301c.py').read().split("for n in (9,10,11,13,14)")[0])
rng=random.Random(9)
blocks=blocks_for([3,3,2,2]); best=99
for restart in range(12):
    bl=[b[:] for b in blocks]
    for b in bl: rng.shuffle(b)
    cur=S_of([e for b in bl for e in b],10)
    for it in range(150):
        bi=rng.randrange(len(bl)); b=bl[bi]; i,j=rng.randrange(len(b)),rng.randrange(len(b))
        b[i],b[j]=b[j],b[i]; s=S_of([e for b_ in bl for e in b_],10)
        if s<=cur: cur=s
        else: b[i],b[j]=b[j],b[i]
    best=min(best,cur)
print("K10 with |S1|=|S2|=3, |S3|=|S4|=2: smallest longest simple increasing path over within-block orders found by hill climbing:",best)
'''

# ====================================================================================================
# c7302.py
# ====================================================================================================
SRC['c7302.py'] = r'''
# 1973_02 Euclidean Ramsey Theorems I -- reader computations
import itertools, math, random
from fractions import Fraction as Fr
random.seed(7302)
def dist(p,q): return math.sqrt(sum((a-b)**2 for a,b in zip(p,q)))
def rot(p,c,t):
    x,y=p[0]-c[0],p[1]-c[1]; return (c[0]+x*math.cos(t)-y*math.sin(t), c[1]+x*math.sin(t)+y*math.cos(t))
EPS=1e-9
# --- intro: strip colouring parity of [2y/sqrt3] has no monochromatic unit equilateral triangle
bad=0
for _ in range(200000):
    p=(random.uniform(-5,5),random.uniform(-5,5)); t=random.uniform(0,2*math.pi)
    q=(p[0]+math.cos(t),p[1]+math.sin(t)); r=rot(q,p,math.pi/3)
    if len({math.floor(2*z[1]/math.sqrt(3))%2 for z in (p,q,r)})==1: bad+=1
print("intro: strip colouring [2y/sqrt3] mod 2, monochromatic unit equilateral triangles in 200000 random ones:",bad); assert bad==0
# --- Theorem 5: seven points (Fig. 1), 11 unit edges, independence number 2 => 4 colours needed
A=(0.0,0.0); B=(1.0,0.0); C=rot(B,A,math.pi/3); D=(B[0]+C[0],B[1]+C[1])
th=2*math.asin(1/(2*math.sqrt(3)))
E,F,G=rot(B,A,th),rot(C,A,th),rot(D,A,th)
P7=[A,B,C,D,E,F,G]
edges=[(i,j) for i in range(7) for j in range(i+1,7) if abs(dist(P7[i],P7[j])-1)<EPS]
indep=max(len(S) for k in range(1,8) for S in itertools.combinations(range(7),k) if all(not(i in S and j in S) for i,j in edges))
three=any(all(c[i]!=c[j] for i,j in edges) for c in itertools.product(range(3),repeat=7))
print("Thm 5: Fig. 1 has %d unit edges, independence number %d, 3-colourable: %s"%(len(edges),indep,three)); assert len(edges)==11 and indep==2 and not three
# --- Theorem 6: the degenerate torus
R_eq=(math.sqrt(2)+math.sqrt(3))/2
print("Thm 6: equatorial radius (sqrt2+sqrt3)/2 = %.4f; inscribed equilateral triangle has side R*sqrt3 = %.4f = (sqrt6+3)/2 = %.4f ; the printed (sqrt6+3)/4 = %.4f"%(R_eq,R_eq*math.sqrt(3),(math.sqrt(6)+3)/2,(math.sqrt(6)+3)/4))
assert abs(R_eq*math.sqrt(3)-(math.sqrt(6)+3)/2)<EPS
# blue circle: centre O, radius sqrt3/2 in the plane z=0; chord PQ of length 1; red circle = points at distance 1 from P and Q
ct=(1/math.sqrt(3)-math.sqrt(2)/2)/(math.sqrt(3)/2); st=math.sqrt(1-ct*ct)   # meridian angle with rho = 1/sqrt3
pts=[]
for j in range(3):
    phi=2*math.pi*j/3
    rho=math.sqrt(2)/2+math.sqrt(3)/2*ct; z=math.sqrt(3)/2*st
    X=(rho*math.cos(phi),rho*math.sin(phi),z); pts.append(X)
    # the chord whose midpoint is in direction phi
    M=(math.sqrt(2)/2*math.cos(phi),math.sqrt(2)/2*math.sin(phi),0.0)
    Pp=(M[0]-0.5*math.sin(phi),M[1]+0.5*math.cos(phi),0.0); Qq=(M[0]+0.5*math.sin(phi),M[1]-0.5*math.cos(phi),0.0)
    assert abs(dist(Pp,(0,0,0))-math.sqrt(3)/2)<EPS and abs(dist(Pp,Qq)-1)<EPS and abs(dist(X,Pp)-1)<EPS and abs(dist(X,Qq)-1)<EPS
assert all(abs(dist(pts[i],pts[j])-1)<EPS for i in range(3) for j in range(i))
print("        three torus points mutually at distance 1 found at meridian angle %.2f deg (each at distance 1 from the ends of a unit chord of the blue circle)"%math.degrees(math.acos(ct)))
# --- Theorem 7: K6 -> monochromatic 4-cycle ; K5 not
def has_mono_c4(n,col):
    idx={}
    for k,(i,j) in enumerate(itertools.combinations(range(n),2)): idx[(i,j)]=idx[(j,i)]=k
    for a,b,c,d in itertools.permutations(range(n),4):
        if a<b and a<c and a<d and b<d:
            if col[idx[(a,b)]]==col[idx[(b,c)]]==col[idx[(c,d)]]==col[idx[(d,a)]]: return True
    return False
def c4_table(n):
    idx={}
    for k,(i,j) in enumerate(itertools.combinations(range(n),2)): idx[(i,j)]=idx[(j,i)]=k
    cyc=set()
    for a,b,c,d in itertools.permutations(range(n),4):
        if a<b and a<c and a<d and b<d: cyc.add((1<<idx[(a,b)])|(1<<idx[(b,c)])|(1<<idx[(c,d)])|(1<<idx[(d,a)]))
    return sorted(cyc)
for n in (5,6):
    cyc=c4_table(n); m=n*(n-1)//2; full=(1<<m)-1
    good=sum(1 for col in range(1<<m) if not any((col&c)==c or ((full^col)&c)==c for c in cyc))
    print("Thm 7: 2-colourings of the edges of K%d with no monochromatic 4-cycle: %d of %d"%(n,good,1<<m))
    assert (good==0)==(n==6)
p6=[tuple((1/math.sqrt(2) if k in e else 0.0) for k in range(6)) for e in itertools.combinations(range(6),2)]
sq=[p6[i] for i,e in enumerate(itertools.combinations(range(6),2)) if e in ((0,1),(1,2),(2,3),(0,3))]
ds=sorted(dist(a,b) for a,b in itertools.combinations(sq,2))
assert all(abs(x-1)<EPS for x in ds[:4]) and all(abs(x-math.sqrt(2))<EPS for x in ds[4:])
print("        the 4-cycle (12)(23)(34)(41) is a unit square in E^6: sides",[round(x,6) for x in ds[:4]],"diagonals",[round(x,6) for x in ds[4:]])
# --- Theorem 8: Fig. 2
def fig2(a,b,gam):
    Bp=(0.0,0.0); Cp=(a,0.0); Ap=rot(Cp,Bp,math.pi/3)
    Ep=(b*math.cos(math.pi/3+gam),b*math.sin(math.pi/3+gam))      # angle ABE = gam
    Dp=rot(Ep,Bp,-math.pi/3); Fp=(Ep[0]+a,Ep[1]); Gp=rot(Fp,Ep,-math.pi/3); Hp=rot(Fp,Cp,math.pi/3)
    return dict(A=Ap,B=Bp,C=Cp,D=Dp,E=Ep,F=Fp,G=Gp,H=Hp)
six=["ABE","DBC","GFC","EFH","ACH","DEG"]
worst=0; extra=0
for _ in range(2000):
    a=random.uniform(.5,2); b=random.uniform(.5,2); gam=random.uniform(.05,math.pi-0.05)
    c=math.sqrt(a*a+b*b-2*a*b*math.cos(gam)); P=fig2(a,b,gam)
    for t in six:
        s=sorted(dist(P[x],P[y]) for x,y in itertools.combinations(t,2)); worst=max(worst,max(abs(u-v) for u,v in zip(s,sorted((a,b,c)))))
    for t,side in (("ABC",a),("EFG",a),("DBE",b),("FCH",b),("AEH",c),("DCG",c)):
        extra=max(extra,max(abs(dist(P[x],P[y])-side) for x,y in itertools.combinations(t,2)))
print("Thm 8: Fig. 2 with angle ABE = gamma: six triangles congruent to (a,b,c), max error %.1e; equilateral ABC, EFG (a), DBE, FCH (b), AEH, DCG (c): max error %.1e"%(worst,extra))
assert worst<1e-9 and extra<1e-9
names="ABCDEFGH"
def mono(col,t): return len({col[names.index(x)] for x in t})==1
cnt=0
for col in itertools.product((0,1),repeat=8):
    if mono(col,"ABC"): assert any(mono(col,t) for t in six); cnt+=1
    lhs=any(mono(col,t) for t in six); rhs=any(mono(col,t) for t in ("ABC","EFG","DBE","FCH","AEH","DCG"))
    assert lhs==rhs
print("        all 256 colourings: some of the six triangles is monochromatic iff one of the six equilateral ones is (Part III, Theorem 1, already in Part I's figure)")
# --- Theorem 9
u=(1.0,0.0); v=(0.5,math.sqrt(3)/2)
P9={"0":(0,0),"u":u,"v":v,"u-v":(u[0]-v[0],u[1]-v[1]),"2u":(2,0),"2v":(2*v[0],2*v[1]),"u+v":(u[0]+v[0],u[1]+v[1])}
keys=list(P9); tri=[]
for t in itertools.combinations(keys,3):
    s=[dist(P9[x],P9[y]) for x,y in itertools.combinations(t,2)]
    if max(s)-min(s)<EPS and any(abs(s[0]-w)<EPS for w in (1,math.sqrt(3),2)): tri.append(t)
ok=all(any(len({col[keys.index(x)] for x in t})==1 for t in tri) for col in itertools.product((0,1),repeat=7) if col[0]==col[1])
print("Thm 9: equilateral triangles of side d, sqrt3 d, 2d among {0,u,v,u-v,2u,2v,u+v}:",tri,"; every 2-colouring with 0,u alike has a monochromatic one:",ok); assert ok
# --- Theorem 11: the points used
h=math.sqrt(7)/2
print("Thm 11: chord of length 1 in the circle of radius sqrt2 is at distance %.4f from B; the unit circle about r perpendicular to pqr meets S at height %.4f <= 1 (so inside S')"%(h,math.sqrt(1-1/(4*h*h))))
assert math.sqrt(1-1/(4*h*h))<=1 and abs(2*math.sqrt(2-h*h)-1)<EPS
# --- Lemma 14 on L3 and Theorem 12 sampled in E^3
def rnd_unit(n):
    w=[random.gauss(0,1) for _ in range(n)]; s=math.sqrt(sum(x*x for x in w)); return [x/s for x in w]
for k,colf,name in ((3,lambda a:math.floor(a)%4,"[|x|^2] mod 4"),(4,lambda a:math.floor(2*a)%3,"[2|x|^2] mod 3"),(6,lambda a:math.floor(a/6)%2,"[|x|^2/6] mod 2")):
    bad=0
    for _ in range(100000):
        n=random.choice((1,2,3,5)); x=[random.uniform(-6,6) for _ in range(n)]; w=rnd_unit(n)
        if len({colf(sum((x[t]+i*w[t])**2 for t in range(n))) for i in range(k)})==1: bad+=1
    print("Thm 12: L%d, colouring %s: monochromatic copies among 100000 random ones: %d"%(k,name,bad)); assert bad==0
# --- three collinear points with ratio alpha: 16 colours for every real alpha (answers the question after Cor. 19)
bad=0
for _ in range(200000):
    al=random.choice([random.uniform(0.05,5),Fr(random.randint(1,9),random.randint(1,9)),math.pi,math.sqrt(2),1.0])
    al=float(al); n=random.choice((1,2,3,4)); w=rnd_unit(n); L=random.uniform(.3,3)
    b=al*(1+al)*L*L
    v0=[random.uniform(-8,8) for _ in range(n)]; v2=[v0[t]+L*w[t] for t in range(n)]; v1=[v0[t]-al*L*w[t] for t in range(n)]
    cols={(math.floor(2*sum(x*x for x in p)/b)%4, math.floor(2*al*sum(x*x for x in p)/b)%4) for p in (v0,v1,v2)}
    if len(cols)==1: bad+=1
print("after Cor. 19: colouring ([2|v|^2/b] mod 4, [2 alpha |v|^2/b] mod 4), b = alpha(1+alpha)|v2-v0|^2: monochromatic triples among 200000 random (alpha rational, algebraic, transcendental):",bad); assert bad==0
# general k: colour x by ([k c_i x / b] mod 2k)_i  -> no solution of sum c_i (x_i - x_i') = b with chi(x_i)=chi(x_i')
bad=0
for _ in range(100000):
    k=random.randint(1,4); c=[random.choice((-1,1))*random.uniform(.1,4) for _ in range(k)]; b=random.choice((-1,1))*random.uniform(.2,3)
    chi=lambda x:tuple(math.floor(k*ci*x/b)%(2*k) for ci in c)
    # adversarial sample: choose x_i' random, x_i = x_i' + (2 m_i + e_i) b / c_i with sum of (2m_i+e_i) = 1 and |e_i|<1/k as nearly as possible
    xs=[]; tot=0
    for i in range(k):
        xp=random.uniform(-5,5); m=random.randint(-2,2); e=random.uniform(-1.0/k,1.0/k)
        if i==k-1: e=1-tot-2*m
        tot+=2*m+e; xs.append((xp+(2*m+e)*b/c[i],xp))
    assert abs(sum(ci*(x-xp) for ci,(x,xp) in zip(c,xs))-b)<1e-9
    if all(chi(x)==chi(xp) for x,xp in xs): bad+=1
print("        (2k)^k-colouring x -> ([k c_i x/b] mod 2k)_i : solutions with chi(x_i)=chi(x_i') among 100000 adversarial samples:",bad); assert bad==0
# --- Theorem 17 arithmetic
for k in range(1,9):
    f=math.factorial(k)
    for i in range(1,k+2):
        for j in range(i+1,k+2):
            n=Fr(f*(k+i)*(k+j),j-i); assert n.denominator==1 and n<f*(2*k+1)**2
print("Thm 17: 1/(k!(k+i)) - 1/(k!(k+j)) = 1/n with n an integer < k!(2k+1)^2 for all 1<=i<j<=k+1, k<=8")
# --- Theorem 20 remark: rectangle in E^8, and no better from the same point set
pats=[p for p in itertools.product((0,1),repeat=3) if len(set(p))>1]
keyset={(tuple(sorted(e)),p[e[0]]) for p in pats for e in itertools.combinations(range(3),2) if p[e[0]]==p[e[1]]}
print("Thm 20 remark: the 6 non-constant colourings of a triangle have %d distinct (monochromatic edge, colour) pairs, one each: triangle x 6-point simplex (E^7) can be 2-coloured with no monochromatic rectangle; 7 points (E^8) force one"%len(keyset)); assert len(keyset)==6
# --- Theorem 23: non-obtuse four-point 'squared metrics' are in a 6-brick; the cut-cone reading
cuts4=[(3,),(2,),(2,3),(1,),(1,3),(1,2),(1,2,3)]      # coordinates 1..7 of the paper: which of v1..v4 (0-based) are non-zero
def solve(Am,bv):
    n=len(bv); M=[[Fr(x) for x in row]+[Fr(y)] for row,y in zip(Am,bv)]
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None: return None
        M[c],M[p]=M[p],M[c]; M[c]=[x/M[c][c] for x in M[c]]
        for r in range(n):
            if r!=c and M[r][c]!=0: M[r]=[x-M[r][c]*y for x,y in zip(M[r],M[c])]
    return [M[r][n] for r in range(n)]
pairs4=list(itertools.combinations(range(4),2)); tested=0
while tested<3000:
    m={p:Fr(random.randint(1,40)) for p in pairs4}; g=lambda i,j:m[(min(i,j),max(i,j))]
    if not all(g(i,j)+g(j,k)>=g(i,k) for i,j,k in itertools.permutations(range(4),3)): continue
    tested+=1; found=False
    for zero in range(7):
        use=[c for c in range(7) if c!=zero]
        Am=[[1 if ((i in cuts4[c])!=(j in cuts4[c])) else 0 for c in use] for (i,j) in pairs4]
        sol=solve(Am,[m[p] for p in pairs4])
        if sol is not None and all(x>=0 for x in sol): found=True; break
    assert found
print("Thm 23: 3000 random 4-point tables d_ij^2 with the triangle inequality for squares: each is realised in a brick with one of the seven a_i = 0")
# five points
import itertools as it
d2={(0,1):2,(0,2):2,(1,2):2,(0,3):1,(1,3):1,(2,3):1,(0,4):1,(1,4):1,(2,4):1,(3,4):Fr(4,3)}
def cayley_menger(d2,n):
    M=[[Fr(0)]*(n+1) for _ in range(n+1)]
    for i in range(n):
        M[0][i+1]=M[i+1][0]=Fr(1)
        for j in range(n):
            if i!=j: M[i+1][j+1]=Fr(d2[(min(i,j),max(i,j))])
    # determinant
    det=Fr(1); n1=n+1; M=[r[:] for r in M]
    for c in range(n1):
        p=next((r for r in range(c,n1) if M[r][c]!=0),None)
        if p is None: return Fr(0)
        if p!=c: M[c],M[p]=M[p],M[c]; det=-det
        det*=M[c][c]
        for r in range(c+1,n1):
            f=M[r][c]/M[c][c]; M[r]=[x-f*y for x,y in zip(M[r],M[c])]
    return det
print("five-point example (p.358): Cayley-Menger determinant with d45^2 = 4/3:",cayley_menger(d2,5),"(0 = the five points lie in a 3-space: a triangular bipyramid, not a simplex)")
assert cayley_menger(d2,5)==0
nonobt=all(d2[(min(i,j),max(i,j))]+d2[(min(j,k),max(j,k))]>=d2[(min(i,k),max(i,k))] for i,j,k in it.permutations(range(5),3))
bvec=(1,1,1,-1,-1)
cutvals=[sum(bvec[i]*bvec[j] for i in range(5) for j in range(i+1,5) if ((mask>>i)&1)!=((mask>>j)&1)) for mask in range(1,16)]
for d45 in (Fr(4,3),Fr(1),Fr(1,4),Fr(1,100)):
    d2[(3,4)]=d45
    pent=sum(bvec[i]*bvec[j]*d2[(i,j)] for i in range(5) for j in range(i+1,5))
    print("   d45^2 = %-5s: Cayley-Menger %s, all triangles non-obtuse: %s, pentagonal form sum b_i b_j d_ij^2 = %s > 0 while every cut gives <= %d  => not in any brick"%(d45,cayley_menger(d2,5),nonobt,pent,max(cutvals)))
    assert pent>0 and max(cutvals)<=0
# --- Theorem 24
for k in range(1,8):
    # regular unit simplex with k+1 vertices: circumradius sqrt(k/(2(k+1)))
    V=[[ (1/math.sqrt(2) if t==i else 0.0) for t in range(k+1)] for i in range(k+1)]; cen=[1/(math.sqrt(2)*(k+1))]*(k+1)
    assert abs(dist(V[0],cen)-math.sqrt(k/(2.0*(k+1))))<EPS
print("Thm 24: circumradius of the unit simplex with k+1 points = sqrt(k/(2(k+1))) checked for k<=7")
print("1973_02 checks done")
'''

# ====================================================================================================
# c7302s.py
# ====================================================================================================
SRC['c7302s.py'] = r'''
# 1973_02 Theorem 12: exhaustive verification, other block widths, sharpness for shell colourings, the gap at L5
import sys, itertools, time
from fractions import Fraction as Fr
from c7302d import two_colourable
from c7302g import rigorous, canon
SLOW = "slow" in sys.argv
t0=time.time()
# 1. the three colourings of the paper, all real placements (cell enumeration; grid 1/(6*L*den) meets every cell when L = lcm(1..k-1))
assert rigorous(3,[0,1,2,3],Fr(1),L=2,quick=False) is None;  print("L3: [|x|^2] mod 4 has no monochromatic copy (all cells of the arrangement)")
assert rigorous(4,[0,1,2],Fr(1,2),L=6,quick=False) is None;  print("L4: [2|x|^2] mod 3 has no monochromatic copy")
assert rigorous(6,[0,1],Fr(6),L=60,quick=False) is None;     print("L6: parity of [|x|^2/6] has no monochromatic copy  (%.0fs)"%(time.time()-t0))
# 2. other widths
def table(k,pat,L,hs):
    return ", ".join("h=%s:%s"%(h,"avoids" if rigorous(k,pat,h,L=L) is None else "fails") for h in hs)
print("L3, [|x|^2/h] mod 4:",table(3,[0,1,2,3],2,(Fr(1,2),Fr(1),Fr(2),Fr(4))))
print("L4, [|x|^2/h] mod 3:",table(4,[0,1,2],6,(Fr(1,4),Fr(1,2),Fr(1),Fr(2))))
print("L6, parity of [|x|^2/h]:",table(6,[0,1],60,(Fr(4,3),Fr(2),Fr(3),Fr(4),Fr(5),Fr(6),Fr(8),Fr(12))))
r5=table(5,[0,1],12,(Fr(3),Fr(7,2),Fr(4),Fr(9,2),Fr(5),Fr(6)))
print("L5, parity of [|x|^2/h]:",r5); assert "avoids" not in r5
# 3. sharpness for shell colourings: finite sets of norms with no good colouring.  Norms are (B+j)/q ; a tuple
#    (C + S i + q i^2)/q, i<k, is the set of squared norms of an actual copy iff (S/q)^2 <= 4 C/q, which holds for all tuples in the window once B is large.
def realizable_tuples(k,q,M,B):
    out=set()
    for C in range(B,B+M):
        for S in range(-M-q*k*k,M+1):
            t=tuple(C+S*i+q*i*i for i in range(k))
            if all(B<=x<B+M for x in t):
                assert S*S<=4*C*q            # realizable: s^2 <= 4c
                out.add(tuple(x-B for x in t))
    return sorted(out)
def colourable(n,ncol,tups):
    col=[-1]*n; cons=[[] for _ in range(n)]
    for t in tups: cons[max(t)].append(t)
    def rec(v):
        if v==n: return True
        for c in range(ncol):
            col[v]=c
            if all(any(col[x]!=c for x in t) for t in cons[v]) and rec(v+1): return True
        col[v]=-1; return False
    return rec(0)
T=realizable_tuples(3,3,12,127)
assert not colourable(12,3,T) and colourable(9,3,[t for t in T if max(t)<9])
print("L3 with 3 shell colours: the 12 norms (127+j)/3, j<12, cannot be 3-coloured without a monochromatic realizable triple (%d triples); 9 norms can"%len(T))
T=realizable_tuples(4,1,12,196)
assert not colourable(12,2,T)
print("L4 with 2 shell colours: the 12 norms 196..207 cannot be 2-coloured without a monochromatic realizable 4-tuple (%d tuples)"%len(T))
# 4. L5 with two colours: no periodic pattern of period <= 12 cells works ...
found=[]
for N in range(2,13):
    pats={canon(p) for p in itertools.product((0,1),repeat=N) if 0<sum(p)<N}
    pats=[p for p in pats if not any(N%d==0 and p==p[d:]+p[:d] for d in range(1,N))]
    for w in (Fr(1),Fr(1,2),Fr(2),Fr(3,2),Fr(1,3),Fr(2,3),Fr(4,3),Fr(5,2),Fr(3),Fr(1,4),Fr(3,4)):
        for p in pats:
            if rigorous(5,list(p),w) is None: found.append((p,w))
print("L5: periodic 0/1 patterns of period <= 12 cells (11 cell widths) with no monochromatic copy:",len(found)); assert not found
# ... but no small finite obstruction either: norms in (1/q)Z, < 32
def all_tuples(k,q,M):
    out=set()
    for C in range(M):
        for S in range(-M-q*k*k,M+1):
            t=tuple(C+S*i+q*i*i for i in range(k))
            if all(0<=x<M for x in t): out.add(t)
    return list(out)
for q in ((1,2,3,4) if SLOW else (1,2,3)):
    r=two_colourable(32*q,all_tuples(5,q,32*q)); assert r not in (None,"timeout")
    print("L5: norms in (1/%d)Z below 32 can be 2-coloured with no monochromatic L5-tuple (even allowing non-realizable tuples)"%q)
print("1973_02 Theorem 12 checks done (%.0fs)"%(time.time()-t0))
'''

# ====================================================================================================
# c7302i.py
# ====================================================================================================
SRC['c7302i.py'] = r'''
# triangles forced by Ramsey's theorem through order-dependent encodings  p_S = sum_t alpha_t e_{s_t}  (S = {s_1<...<s_k})
import itertools, math, random
random.seed(5)
def pt(S,al,n):
    v=[0.0]*n
    for t,s in enumerate(sorted(S)): v[s]=al[t]
    return v
def d2(u,v): return sum((a-b)**2 for a,b in zip(u,v))
def shape(A,B,C,al,n):
    s=sorted([d2(pt(A,al,n),pt(B,al,n)),d2(pt(A,al,n),pt(C,al,n)),d2(pt(B,al,n),pt(C,al,n))])
    if s[0]<1e-12: return None
    cosmax=(s[0]+s[1]-s[2])/(2*math.sqrt(s[0]*s[1]))
    return math.degrees(math.acos(max(-1,min(1,cosmax)))), math.sqrt(s[0]/s[1])     # largest angle, ratio of the two sides enclosing it
# k=2: the 120-degree family
n=6
for al in ((1,-1),(1,-2),(1,-0.3),(2.5,-1)):
    shapes={tuple(round(x,9) for x in shape((i,j),(j,k),(i,k),al,n)) for i,j,k in itertools.combinations(range(n),3)}
    print("k=2, weights %s: triangle p_ij,p_jk,p_ik (i<j<k): (largest angle, side ratio) over all 20 triples of [6]: %s"%(al,sorted(shapes)))
    assert len(shapes)==1 and abs(list(shapes)[0][0]-120)<1e-6
# which obtuse angles can k=2 reach with any three pairs?
angs=set()
pairs=list(itertools.combinations(range(6),2))
for t in [x/50.0 for x in range(-250,251) if x!=0]:
    for A,B,C in itertools.combinations(pairs,3):
        sh=shape(A,B,C,(1,t),6)
        if sh and sh[0]>90.0001: angs.add(round(sh[0],3))
print("k=2: obtuse angles reached by any three pairs of [6] with weights (1,t):",sorted(angs)[:5],"...",len(angs),"values; min %.3f max %.3f"%(min(angs),max(angs)))
# k=3: sample
grid=set()
trip=list(itertools.combinations(range(7),3))
pats=random.sample(list(itertools.combinations(trip,3)),1500)
for _ in range(400):
    al=(1.0,random.uniform(-3,3),random.uniform(-3,3))
    for A,B,C in pats:
        sh=shape(A,B,C,al,7)
        if sh and sh[0]>90.0001: grid.add((int(sh[0]//5)*5,int(sh[1]*10)))
cells=[(a,r) for a in range(90,180,5) for r in range(0,10)]
print("k=3: (largest angle in 5-degree bins) x (side ratio in tenths): %d of %d obtuse shape cells reached by sampled weighted triples of [7]"%(len(grid&set(cells)),len(cells)))
miss=sorted(set(cells)-grid); print("   cells not reached in the sample:",miss[:20])
'''

# ====================================================================================================
# c7302f.py
# ====================================================================================================
SRC['c7302f.py'] = r'''
# 1973_02: unit squares in finite subsets of the D_n lattice (minimal vectors = unit length): the hypergraph of unit squares is 2-colourable,
# so these point sets do not decide the unit square in E^3, E^4  (in E^5 the minimal vectors alone do: see the next script)
import itertools, sys, time
from c7302d import two_colourable
SLOW = "slow" in sys.argv
def squares(points,dim):
    idx={p:i for i,p in enumerate(points)}
    mins=[v for v in itertools.product((-1,0,1),repeat=dim) if sum(x*x for x in v)==2]
    out=set()
    for p in points:
        for u in mins:
            q=tuple(a+b for a,b in zip(p,u))
            if q not in idx: continue
            for w in mins:
                if sum(a*b for a,b in zip(u,w))!=0: continue
                r=tuple(a+b for a,b in zip(p,w)); s=tuple(a+b for a,b in zip(q,w))
                if r in idx and s in idx: out.add(tuple(sorted((idx[p],idx[q],idx[r],idx[s]))))
    return sorted(out)
cases=[(3,12),(4,6),(4,12)]+([(4,8)] if SLOW else [])
for dim,R2 in cases:
    pts=[p for p in itertools.product(range(-3,4),repeat=dim) if sum(p)%2==0 and sum(x*x for x in p)<=R2]
    sq=squares(pts,dim); t0=time.time()
    r=two_colourable(len(pts),sq,limit=2*10**6)
    assert r not in (None,"timeout")
    assert all(len({r[v] for v in s})==2 for s in sq)
    print("D%d, norm^2 <= %d: %d points, %d unit squares: 2-coloured with no monochromatic unit square (%.1fs)"%(dim,R2,len(pts),len(sq),time.time()-t0),flush=True)
'''

# ====================================================================================================
# c7302k.py
# ====================================================================================================
SRC['c7302k.py'] = r'''
# 1973_02, the unit square in E^5: the 40 points (+-e_i +- e_j)/sqrt2, i<j<=5, cannot be 2-coloured without a monochromatic unit square.
import itertools, random, sys, time
from c7302j import build
sys.setrecursionlimit(10000)
def colourable(order,sq):
    pos={v:i for i,v in enumerate(order)}
    inc={v:[] for v in order}
    for s in sq: inc[max(s,key=lambda v:pos[v])].append(s)
    col={}
    def rec(i):
        if i==len(order): return True
        v=order[i]
        for c in ((0,) if i==0 else (0,1)):
            col[v]=c
            if all(any(col[x]!=c for x in s) for s in inc[v]) and rec(i+1): return True
        col.pop(v,None); return False
    return rec(0)
pts,sq=build(5,False)
assert len(pts)==40 and len(sq)==300
for s in sq:                                   # every listed 4-set is a planar unit square after scaling by 1/sqrt2
    P=[pts[v] for v in s]
    for (i,j),(k,l) in (((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))):
        if sum((x-y)**2 for x,y in zip(P[i],P[j]))==4:
            assert all(a+b==c+d for a,b,c,d in zip(P[i],P[j],P[k],P[l]))      # diagonals bisect each other
rng=random.Random(1)
for trial in range(4):
    order=list(range(40))
    if trial: rng.shuffle(order)
    assert not colourable(order,sq)
print("unit square in E^5: the 40 points (+-e_i+-e_j)/sqrt2 carry 300 unit squares and admit NO 2-colouring without a monochromatic one (4 vertex orders)  => R(C_2,5,2)")
# the same construction in E^4 (24 points, 72 squares) is 2-colourable
p4,s4=build(4,False); assert len(p4)==24 and colourable(list(range(24)),s4)
print("in E^4 the 24 points (+-e_i+-e_j)/sqrt2 (72 unit squares) are 2-colourable")
if "slow" in sys.argv:
    # a smaller witness: remove points greedily while non-2-colourability persists
    keep=list(range(40)); rng=random.Random(3); cand=keep[:]; rng.shuffle(cand)
    for v in cand:
        test=[u for u in keep if u!=v]; S=set(test)
        if not colourable(test,[s for s in sq if set(s)<=S]): keep=test
    S=set(keep); sub=[s for s in sq if set(s)<=S]
    print("a critical subset: %d points, %d unit squares, still not 2-colourable; every proper subset obtained by deleting one point is 2-colourable"%(len(keep),len(sub)))
    print("   points:",[pts[v] for v in keep])
'''

# ====================================================================================================
# c7302b.py
# ====================================================================================================
SRC['c7302b.py'] = r'''
import sys, time
sys.setrecursionlimit(100000)
def tuples(k,q,M):
    """k-tuples (C + S*i + q*i^2), i=0..k-1, inside [0,M) : squared norms (units 1/q) of k unit-spaced collinear points"""
    out=set()
    for C in range(M):
        for S in range(-M-q*k*k,M+1):
            t=tuple(C+S*i+q*i*i for i in range(k))
            if all(0<=x<M for x in t): out.add(t)
    return list(out)
def backtrack(npts,ncol,tups,limit=3*10**6):
    col=[-1]*npts; cons=[[] for _ in range(npts)]
    for t in tups: cons[max(t)].append(t)
    nodes=[0]
    def rec(v):
        if v==npts: return True
        for c in range(ncol):
            nodes[0]+=1
            if nodes[0]>limit: raise TimeoutError
            col[v]=c
            if all(any(col[x]!=c for x in t) for t in cons[v]) and rec(v+1): return True
        col[v]=-1; return False
    try:
        return (list(col) if rec(0) else None), nodes[0]
    except TimeoutError:
        return "timeout", nodes[0]
if __name__=="__main__":
    for (k,ncol) in ((4,2),(5,2),(3,3),(4,3)):
        for q in (1,2,3,4,6):
            res=None
            for M in (12,18,24,32,40,50,64):
                r,n=backtrack(M,ncol,tuples(k,q,M))
                if r is None:
                    res="NO %d-colouring of {0,1/%d,...,%d/%d} without a monochromatic L%d-tuple"%(ncol,q,M-1,q,k); break
                if r=="timeout": res="undecided at M=%d (search limit)"%M; break
            else: res="colourings exist up to M=64, e.g. period guess "+"".join(map(str,r[:36]))
            print("L%d, %d colours, norms in (1/%d)Z: %s"%(k,ncol,q,res),flush=True)
'''

# ====================================================================================================
# c7302d.py
# ====================================================================================================
SRC['c7302d.py'] = r'''
import sys, time
from c7302b import tuples
sys.setrecursionlimit(100000)
def two_colourable(n,tups,limit=4*10**6):
    """DPLL for 2-colouring of a hypergraph (no monochromatic edge). returns colouring, None, or 'timeout'"""
    inc=[[] for _ in range(n)]
    for e,t in enumerate(tups):
        for v in t: inc[v].append(e)
    col=[-1]*n; cnt=[[0,0] for _ in tups]; size=[len(t) for t in tups]; nodes=[0]
    deg=sorted(range(n),key=lambda v:-len(inc[v]))
    def assign(v,c,trail):
        # returns False on conflict
        stack=[(v,c)]
        while stack:
            v,c=stack.pop()
            if col[v]!=-1:
                if col[v]!=c: return False
                continue
            col[v]=c; trail.append(v)
            for e in inc[v]: cnt[e][c]+=1          # update every edge before testing, so that undo() is exact
            for e in inc[v]:
                if cnt[e][c]==size[e]: return False
                if cnt[e][c]==size[e]-1 and cnt[e][1-c]==0:
                    for u in tups[e]:
                        if col[u]==-1: stack.append((u,1-c)); break
        return True
    def undo(trail):
        for v in trail:
            c=col[v]; col[v]=-1
            for e in inc[v]: cnt[e][c]-=1
    def rec():
        nodes[0]+=1
        if nodes[0]>limit: raise TimeoutError
        v=next((u for u in deg if col[u]==-1),None)
        if v is None: return True
        for c in (0,1):
            trail=[]
            if assign(v,c,trail) and rec(): return True
            undo(trail)
        return False
    try:
        if not rec(): return None
    except TimeoutError:
        return "timeout"
    assert all(len({col[v] for v in t})==2 for t in tups)      # the colouring returned is verified
    return list(col)
if __name__=="__main__":
    k=int(sys.argv[1]) if len(sys.argv)>1 else 5
    for q in (1,2,3,4,5,6,8,10,12):
        t0=time.time(); out=None
        for M in [m*q for m in (8,12,16,20,26,32)]:
            if M>220: break
            r=two_colourable(M,tuples(k,q,M))
            if r is None: out="NO 2-colouring of {0,...,%d}/%d without a monochromatic L%d-tuple"%(M-1,q,k); break
            if r=="timeout": out="undecided at M=%d"%M; break
            out="2-colourings exist up to M=%d (norms < %d)"%(M,M//q)
        print("L%d, norms in (1/%d)Z: %s (%.0fs)"%(k,q,out,time.time()-t0),flush=True)
'''

# ====================================================================================================
# c7302g.py
# ====================================================================================================
SRC['c7302g.py'] = r'''
# search for periodic two-colourings  col(a) = pat[floor(a/w) mod N]  of the squared norm with no monochromatic L5 (and L4 for 2 colours as a control)
import sys, time, itertools
from fractions import Fraction as Fr
def rigorous(k,col,w,L=12,quick=True):
    w=Fr(w); Q=6*L*w.denominator; N=len(col); wq=int(w*Q); PQ=N*wq
    # quick pre-test on a coarse sublattice first
    steps=[max(1,PQ//97),1] if quick else [1]
    for st in steps:
        for S in range(0,PQ,st):
            base=[i*i*Q+i*S for i in range(k)]
            for C in range(0,PQ,st):
                c0=col[(C//wq)%N]
                for b in base[1:]:
                    if col[((b+C)//wq)%N]!=c0: break
                else: return (Fr(S,Q),Fr(C,Q))
    return None
def canon(p):
    N=len(p); best=None
    for r in range(N):
        q=p[r:]+p[:r]
        for qq in (q,tuple(1-x for x in q)):
            if best is None or qq<best: best=qq
    return best
if __name__=="__main__":
    k=int(sys.argv[1]) if len(sys.argv)>1 else 5
    t0=time.time(); found=[]
    for N in range(2,13):
        pats={canon(p) for p in itertools.product((0,1),repeat=N) if 0<sum(p)<N}
        # skip patterns with a smaller period
        pats=[p for p in pats if not any(N%d==0 and p==p[d:]+p[:d] for d in range(1,N))]
        for w in (Fr(1),Fr(1,2),Fr(2),Fr(3,2),Fr(1,3),Fr(2,3),Fr(4,3),Fr(5,2),Fr(3),Fr(1,4),Fr(3,4)):
            for p in pats:
                if rigorous(k,list(p),w) is None:
                    found.append((N,w,p)); print("FOUND: no monochromatic L%d for pattern %s, cell width %s"%(k,"".join(map(str,p)),w),flush=True)
        print("N=%d done, %d patterns, %.0fs"%(N,len(pats),time.time()-t0),flush=True)
        if found and N>=8: break
'''

# ====================================================================================================
# c7302j.py
# ====================================================================================================
SRC['c7302j.py'] = r'''
# independent check: the 40 minimal vectors of D5 (+- e_i +- e_j) with or without the origin; unit squares; 2-colourability by plain backtracking
import itertools, sys, time
sys.setrecursionlimit(10000)
def build(dim,with_origin):
    mins=[v for v in itertools.product((-1,0,1),repeat=dim) if sum(x*x for x in v)==2]
    pts=list(mins)+([tuple([0]*dim)] if with_origin else [])
    idx={p:i for i,p in enumerate(pts)}
    sq=set()
    for a,b,c,d in itertools.combinations(range(len(pts)),4):
        P=[pts[a],pts[b],pts[c],pts[d]]
        dd=lambda i,j: sum((x-y)**2 for x,y in zip(P[i],P[j]))
        # a square of side sqrt2 (= unit after scaling): the two diagonals (squared length 4) are disjoint pairs, the other four pairs have squared length 2
        if any(dd(i,j)==4 and dd(k,l)==4 and dd(i,k)==dd(i,l)==dd(j,k)==dd(j,l)==2 for (i,j),(k,l) in (((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2)))): sq.add((a,b,c,d))
    return pts,sorted(sq)
def colourable(n,sq):
    inc=[[] for _ in range(n)]
    for s in sq: inc[max(s)].append(s)
    col=[-1]*n; nodes=[0]
    def rec(v):
        nodes[0]+=1
        if v==n: return True
        for c in ((0,) if v==0 else (0,1)):
            col[v]=c
            if all(any(col[x]!=c for x in s) for s in inc[v]) and rec(v+1): return True
        col[v]=-1; return False
    ok=rec(0); return (list(col) if ok else None), nodes[0]
if __name__=="__main__":
    for dim,orig in ((4,True),(5,False),(5,True)):
        t0=time.time(); pts,sq=build(dim,orig); r,nodes=colourable(len(pts),sq)
        if r is not None: assert all(len({r[v] for v in s})==2 for s in sq)
        print("D%d minimal vectors%s: %d points, %d unit squares: %s (%d nodes, %.1fs)"%(dim," + origin" if orig else "",len(pts),len(sq),"2-colourable" if r else "NOT 2-colourable",nodes,time.time()-t0),flush=True)
'''

MANIFEST = [
    ('7207', 'c7207.py', [], 'default', False, '1972_07 Fibonacci multisets: completeness criteria, examples, thresholds'),
    ('7208', 'c7208.py', [], 'default', False, '1972_08 complements and transitive closures: 10 relations, identities, free relations need 5 elements and 10 pairs (about 70 s)'),
    ('7208', 'c7208b.py', [], 'default', False, '1972_08 further identities and counts'),
    ('7208', 'c7208d.py', [], 'default', False, '1972_08 additional operations'),
    ('7208', 'c7208e.py', [], 'default', False, '1972_08 small follow-up'),
    ('7208', 'c7208c.py', [], 'slow', False, '1972_08 exhaustive search on 6 elements (minutes)'),
    ('7209', 'c7209.py', [], 'default', False, '1972_09 categories C_m over GF(2): Conditions I-III, functors M and P, counts'),
    ('7209', 'caff.py', [], 'default', False, '1972_09 affine relaxation: 2-colourings of pairs of GF(2)^n with no monochromatic affine plane, n<=6'),
    ('7209', 'caff2.py', [], 'slow', False, '1972_09 affine relaxation, n=7,8 (inconclusive local search, about 8 min)'),
    ('7210', 'c7210.py', [], 'default', False, '1972_10 Graham scan simulated literally; hull against reference'),
    ('7210', 'c7210c.py', [], 'default', False, '1972_10 iteration counts'),
    ('7210', 'c7210d.py', [], 'default', False, "1972_10 explicit family needing 3n'-8 iterations from a non-extreme starting triple"),
    ('7210', 'c7210e.py', [], 'default', False, "1972_10 random sets: iterations <= 3n'-8, <= 2n' from an extreme start"),
    ('7211', 'c7211.py', [], 'default', False, '1972_11 [n]-systems: examples 1-3, lemmas, remark (9) read literally'),
    ('7211', 'c7211c.py', [], 'default', False, '1972_11 no [4]-system on 3, 4, 5 elements (exhaustive)'),
    ('7211', 'c7211e.py', [], 'default', False, '1972_11 a 7-element [4]-system with F onto'),
    ('7211', 'c7211h.py', ['5', '96'], 'default', False, '1972_11 depth-counter framework'),
    ('7211', 'c7211i.py', ['96'], 'default', False, '1972_11 depth-counter [5]-systems of size 96'),
    ('7211', 'c7211j.py', ['96'], 'default', False, '1972_11 exact test: the only depth-counter [5]-systems of size <= 96'),
    ('7211', 'c7211b.py', ['5', '95'], 'slow', False, '1972_11 affine groupoids ax+by+c on Z_m, m<=95 (about 2 min)'),
    ('7211', 'c7211f.py', [], 'slow', False, '1972_11 the one pair of bracketings never separated by affine groupoids'),
    ('7211', 'c7211g.py', [], 'slow', False, '1972_11 all groupoids of size 2, 3 as factors'),
    ('7211', 'c7211d.py', [], 'slow', False, '1972_11 products of affine groupoids of size <= 95'),
    ('7212', 'c7212.py', [], 'default', False, "1972_12 Minkowski plane: Delta*, Theorem 1, inequality (3) on random packings, the 'optimum property'"),
    ('7214', 'c7214.py', [], 'default', False, '1972_14 bin packing: FF/BF 17/10 lists, weighting function, FFD/BFD examples (about 45 s)'),
    ('7301', 'c7301.py', [], 'default', False, '1973_01 increasing paths: f(n), g(n) small values, Theorems 1-2, K7 decomposition'),
    ('7301', 'c7301b.py', [], 'default', False, '1973_01 four-part construction: a simple increasing path through all four parts'),
    ('7301', 'c7301c.py', [], 'default', False, '1973_01 placements of the larger parts'),
    ('7301', 'c7301d.py', [], 'default', False, '1973_01 hill climbing on K10'),
    ('7302', 'c7302.py', [], 'default', False, '1973_02 Euclidean Ramsey I: Theorems 5-11, 17, 20, 23, 24; (2k)^k colouring; five-point example'),
    ('7302', 'c7302s.py', [], 'default', True, '1973_02 Theorem 12: exhaustive verification, sharpness for shell colourings, L5'),
    ('7302', 'c7302i.py', [], 'default', False, '1973_02 triangles with a 120-degree angle are Ramsey (ordered encodings)'),
    ('7302', 'c7302f.py', [], 'default', True, '1973_02 unit squares in D_3, D_4 lattice balls are 2-colourable'),
    ('7302', 'c7302k.py', [], 'default', True, '1973_02 the unit square is forced in E^5 (40 points, 300 squares)'),
]

def _open(file, *a, **k):
    if isinstance(file, str) and os.path.basename(file) in SRC and (not a or a[0] in ("r", "rt")):
        return io.StringIO(SRC[os.path.basename(file)][1:])
    return builtins.open(file, *a, **k)

class _Finder(importlib.abc.MetaPathFinder, importlib.abc.Loader):
    def find_spec(self, name, path=None, target=None):
        if name + ".py" in SRC:
            return importlib.util.spec_from_loader(name, self)
        return None
    def create_module(self, spec):
        return None
    def exec_module(self, module):
        module.__dict__["open"] = _open
        exec(compile(SRC[module.__name__ + ".py"][1:], module.__name__ + ".py", "exec"), module.__dict__)

def main(argv):
    slow = "--slow" in argv
    wanted = [a for a in argv if not a.startswith("--")]
    if "--list" in argv:
        for sec, script, args, mode, aware, what in MANIFEST:
            print("%s  %-11s %-8s %s" % (sec, script, mode, what))
        return 0
    sys.meta_path.insert(0, _Finder())
    sys.setrecursionlimit(100000)
    here = os.getcwd(); tmp = tempfile.mkdtemp(prefix="batch06-"); os.chdir(tmp)
    failed = []; ran = 0; t_all = time.time()
    try:
        for sec, script, args, mode, aware, what in MANIFEST:
            if wanted and sec not in wanted: continue
            if mode == "slow" and not slow: continue
            print("\n" + "=" * 100 + "\n[%s] %s -- %s\n" % (sec, script, what) + "=" * 100, flush=True)
            sys.argv = [script] + list(args) + (["slow"] if (slow and aware) else [])
            ns = {"__name__": "__main__", "__file__": script, "open": _open}
            t0 = time.time(); ran += 1
            try:
                exec(compile(SRC[script][1:], script, "exec"), ns)
                print("[%s] %s ok (%.1fs)" % (sec, script, time.time() - t0), flush=True)
            except SystemExit as e:
                if e.code not in (0, None): failed.append(script)
            except Exception:
                traceback.print_exc(); failed.append(script)
                print("[%s] %s FAILED" % (sec, script), flush=True)
    finally:
        os.chdir(here)
    print("\n%d scripts run, %d failed%s (%.0fs)" % (ran, len(failed), (": " + ", ".join(failed)) if failed else "", time.time() - t_all))
    return 1 if failed else 0

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
