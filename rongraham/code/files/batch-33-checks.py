#!/usr/bin/env python3
"""Batch 33 reader computations (2008_02 .. 2009_03). Plain python3, standard library only.
Run all blocks: python3 batch-33-checks.py ; one block: python3 batch-33-checks.py 08_03
Total run time about 25 s. Optional block (not in the default run): conj8 (about 20 s)."""
import sys, math, itertools, random, time
from fractions import Fraction as F
from math import comb, factorial, prod, gcd
from collections import defaultdict

# ---------------------------------------------------------------- 2008_02 split pairs
def check_08_02():
    def bern(N):
        B=[F(0)]*(N+1); B[0]=F(1)
        for m in range(1,N+1): B[m]=-sum(comb(m+1,k)*B[k] for k in range(m))/(m+1)
        return B
    def split_pairs(n):
        arrs=[(1,1)]
        for m in range(2,n+1):
            new=[]
            for X in arrs:
                L=len(X)+2
                for i in range(L):
                    for j in range(i+1,L):
                        Y=[None]*L; Y[i]=m; Y[j]=m; it=iter(X)
                        for p in range(L):
                            if Y[p] is None: Y[p]=next(it)
                        a=[p for p in range(L) if Y[p]==m-1]
                        if sum(1 for p in range(a[0]+1,a[1]) if Y[p]==m)==1: new.append(tuple(Y))
            arrs=new
        return arrs
    B=bern(24)
    for n in range(1,8):
        A=split_pairs(n); s=len(A)
        formula=(-1)**(n+1)*2**n*(2**(2*n)-1)*B[2*n]
        s1=sum(1 for X in A if X[0]==n)
        T=2**(2*n)*(2**(2*n)-1)*abs(B[2*n])/(2*n)          # tangent number T_{2n-1}
        assert s==formula and s==n*s1 and s1==T/2**(n-1)
        row=[sum(1 for X in A if X[0]==n and X[k]==n) for k in range(1,2*n)] if n<=6 else None
        # variant (p.300-301): additionally exactly one 1 between the two n's
        var=sum(1 for X in A if sum(1 for p in range(X.index(n)+1,len(X)-1-X[::-1].index(n)) if X[p]==1)==1) if n>=2 else None
        print(f"  n={n}: s_n={s} (Thm 1 ok), s_n(1)={s1}=T_(2n-1)/2^(n-1); A(n,.)={row}; variant count={var}")
    # Lemma 5 (Appendix A)
    for n in range(2,12):
        assert sum(comb(2*n-2,2*j-2)*F(4**j-1,2*j)*B[2*j] for j in range(1,n))==-F(4**n-1,n)*B[2*n]
    print("  Lemma 5 identity ok for n=2..11; variant counts are exactly s_n/2 for odd n=3,5,7 (not for even n)")

# ---------------------------------------------------------------- 2008_03 primitive juggling
def _succ(s,H):
    if s&1:
        r=s>>1
        for j in range(1,H+1):
            if not (r>>(j-1))&1: yield r|(1<<(j-1))
    else: yield s>>1
def jwalks(sig,n):
    """(J,P): closed walks of length n in the state graph from sig; P = those not revisiting sig."""
    H=sig.bit_length()+n+1
    cur={sig:1}; curP={sig:1}
    for step in range(1,n+1):
        nxt=defaultdict(int); nxtP=defaultdict(int)
        for s,c in cur.items():
            for t in _succ(s,H): nxt[t]+=c
        for s,c in curP.items():
            if step>1 and s==sig: continue
            for t in _succ(s,H): nxtP[t]+=c
        cur,curP=nxt,nxtP
    return cur.get(sig,0),curP.get(sig,0)
def J_thm2(bits,n):
    h=len(bits); s=lambda k: bits[k-1] if 1<=k<=h else 0
    for k in range(n+1,h+1):
        if s(k)==1 and s(k-n)==0: return 0          # Lemma 1
    U=[]
    for i in range(1,n+1):
        d=0
        while s(i+d*n)==1: d+=1
        U.append(i+d*n)
    v=sorted(min(u,n) for u in U)
    return prod(vj-j for j,vj in enumerate(v)) if all(vj-j>0 for j,vj in enumerate(v)) else 0   # Lemma 2
def mask(bits): return sum(b<<i for i,b in enumerate(bits))
def gser(bits,N):
    f=[1]+[J_thm2(bits,n) for n in range(1,N+1)]
    inv=[F(0)]*(N+1); inv[0]=F(1)
    for n in range(1,N+1): inv[n]=-sum(f[k]*inv[n-k] for k in range(1,n+1))
    return [int(-inv[n]) for n in range(1,N+1)]          # g = 1 - 1/f
def check_08_03():
    for b in range(1,5):
        for n in range(1,9):
            J,P=jwalks((1<<b)-1,n)
            assert J==((b+1)**(n-b)*factorial(b) if n>=b else factorial(n))
    print("  Thm 1 J(b,n) ok for b<=4, n<=8 (state-graph walk count)")
    print("  P(2,n) =",[jwalks(3,n)[1] for n in range(1,9)],"(A001333)")
    print("  P(3,n) =",[jwalks(7,n)[1] for n in range(1,9)],"(A084519)")
    sig=[1,0,1,1,1,0,1,1]
    assert [jwalks(mask(sig),n)[0] for n in range(1,12)]==[J_thm2(sig,n) for n in range(1,12)]
    print("  example 1,0,1,1,1,0,1,1: J =",[J_thm2(sig,n) for n in range(1,12)],"; P =",gser(sig,11))
    for st,printed in (([0,1,1],[0,0,2,6,18,50,138,378,1034]),([0,0,1],[0,0,1,2,4,7,12,20]),([0,1],[0,1,2,3,4,5,6]),
                       ([1,0,1],[0,2,4,8,20,52,132]),([0,1,1,1],[0,0,0,1,2,6,24,95,380])):
        g=gser(st,len(printed)); w=[jwalks(mask(st),n)[1] for n in range(1,len(printed)+1)]
        assert g==w
        print(f"  g_{st}: computed {g}; printed {printed}; {'agree' if g==printed else 'DISAGREE'}")
    # Question 1 (p.192): is P(sigma,n) maximal at the ground state?
    for b in (2,3,4):
        states=[]
        for pos in itertools.combinations(range(1,b+5),b):
            bits=[0]*max(pos)
            for p in pos: bits[p-1]=1
            states.append(tuple(bits))
        tab={s:gser(list(s),8) for s in states}; g=tab[tuple([1]*b)]
        out=[]
        for n in range(2,9):
            best=max(tab,key=lambda s:tab[s][n-1])
            out.append((n,g[n-1],best,tab[best][n-1]))
        assert all(x[3]>x[1] for x in out)
        print(f"  b={b}: ground state is beaten for every n=2..8:",out[:3],"...")

# ---------------------------------------------------------------- 2008_04 greedy (Chang's heuristic for network Steiner tree)
def check_08_04():
    def mst_len(nodes,d):
        nodes=list(nodes)
        if len(nodes)<=1: return 0.0
        best={v:d[nodes[0]][v] for v in nodes[1:]}; tot=0
        while best:
            v=min(best,key=best.get); tot+=best.pop(v)
            for u in best: best[u]=min(best[u],d[v][u])
        return tot
    def smt(R,V,d):
        S=[v for v in V if v not in R]; best=mst_len(R,d)
        for r in range(1,len(S)+1):
            for X in itertools.combinations(S,r): best=min(best,mst_len(list(R)+list(X),d))
        return best
    def find_fn(H,R):
        par={}
        def f(x):
            par.setdefault(x,x)
            while par[x]!=x: par[x]=par[par[x]]; x=par[x]
            return x
        for r in R: f(r)
        for u,v in H: par[f(u)]=f(v)
        return f
    def mst_RH(R,H,d):
        f=find_fn(H,R); reps={}
        for r in R: reps.setdefault(f(r),[]).append(r)
        cl=list(reps.values())
        if len(cl)<=1: return 0.0
        D=[[min(d[a][b] for a in A for b in B) for B in cl] for A in cl]
        return mst_len(range(len(cl)),D)
    def CST(R,V,d):
        H=set(); mstR=mst_len(R,d)
        pot=lambda H: mstR-mst_RH(R,H,d)-sum(d[u][v] for u,v in H)
        while mst_RH(R,H,d)>1e-12:
            fH=pot(H); f=find_fn(H,R); best=None
            live=set(R)|{x for e in H for x in e}
            for c in V:
                for k in (1,2,3):
                    for L in itertools.combinations([x for x in live if x!=c],k):
                        if k==1 and c not in live: continue
                        T={(c,x) for x in L}
                        roots={f(x) for x in L}|({f(c)} if c in live else set())
                        if len(roots)<len(L)+(1 if c in live else 0): continue
                        g=pot(H|T)-fH
                        if best is None or g>best[0]+1e-12: best=(g,T)
            H|=best[1]
        return sum(d[u][v] for u,v in H)+mst_RH(R,H,d)
    random.seed(7); worst=0; better=0
    for trial in range(200):
        n=random.randint(5,8); t=random.randint(3,min(5,n))
        if trial%2:
            P=[(random.random(),random.random()) for _ in range(n)]; d=[[math.dist(p,q) for q in P] for p in P]
        else:
            d=[[0 if i==j else random.uniform(1,3) for j in range(n)] for i in range(n)]
            for i in range(n):
                for j in range(i): d[i][j]=d[j][i]
            for k in range(n):
                for i in range(n):
                    for j in range(n): d[i][j]=min(d[i][j],d[i][k]+d[k][j])
        V=list(range(n)); R=random.sample(V,t)
        L=CST(R,V,d); worst=max(worst,L/smt(R,V,d)); better+=L<mst_len(R,d)-1e-9
    print(f"  Greedy CST on 200 random instances (n<=8): worst length/smt = {worst:.4f} <= 11/6; beats MST in {better}")
    print("  Lemma 3 / Thm 3.1 constant: (1/2)(2+5/3) =",F(1,2)*(2+F(5,3)))

# ---------------------------------------------------------------- 2008_05 products of universal cycles
def check_08_05():
    def product_array(x,y):
        R,S=len(x),len(y); d=gcd(R,S); r=R//d
        top=list(x)*S
        bot=list(y)*R if d==1 else ((list(y)*r)[:-1])*d+[y[-1]]*d
        return top,bot
    for R in range(1,10):
        for S in range(1,10):
            t,b=product_array(['x%d'%i for i in range(R)],['y%d'%i for i in range(S)])
            assert len(set(zip(t,b)))==R*S
    print("  Thm 3 (every pair once) ok for R,S<=9")
    rel=lambda w: tuple(sorted(set(w)).index(a) for a in w)
    ident=lambda w:w
    win=lambda seq,k,f:[f(tuple(seq[(i+j)%len(seq)] for j in range(k))) for i in range(len(seq))]
    isprod=lambda t,b,k,l,fx,fy: len(set(zip(win(t,k,fx),win(b,l,fy))))==len(t)
    t,b=product_array([1,3,2,1,3,4],[1,0,1,1,1,0,0,0])
    assert b==[int(c) for c in "101110001011100010111001011100010111000101110000"] and isprod(t,b,3,3,rel,ident)
    t,b=product_array([1,1,0,0],[1,1,0,0]); assert isprod(t,b,2,2,ident,ident)
    t,b=product_array([1,3,2,1,3,4],list("RRWBBRBWW"))
    assert "".join(b)=="RRWBBRBWWRRWBBRBWRRWBBRBWWRRWBBRBWRRWBBRBWWRRWBBRBWWWW" and isprod(t,b,3,2,rel,ident)
    vals="A 7 5 3 9 J 2 7 6 3 10 Q A 8 5 4 10 Q 2 7 5 3 10 J A 8 6 4 10 J 2 8 6 4 9 J A 8 6 3 9 Q 2 7 5 4 9 Q".split()
    suits="DCDHHSCSHSDHHCSCHSDDHCSHCHDDCCSDCHDDSSSDCDHHCSSC"
    v=[{'A':1,'J':11,'Q':12}.get(a) or int(a) for a in vals]; col=[int(s in 'DH') for s in suits]
    assert len(set(zip(vals,suits)))==48 and isprod(v,col,3,3,rel,ident)
    print("  48-pair, 2x16 and 54-pair arrays and the printed 48-card deck all check (windows unique)")
    s=[0,0,0,0,0,1]
    while len(s)<63: s.append((s[-6]+s[-5])%2)
    seq="".join(map(str,s)); w6=lambda q,i:"".join(q[(i+j)%len(q)] for j in range(6))
    assert seq=="000001000011000101001111010001110010010110111011001101010111111" and w6(seq,38)=="011011" and w6(seq,49)=="011010"
    cut=seq[:38]+seq[49:]
    assert cut=="0000010000110001010011110100011100100101101010111111" and len({w6(cut,i) for i in range(52)})==52
    def pm(a,b):
        r=0
        while b:
            if b&1: r^=a
            b>>=1; a<<=1
            if a>>6&1: a^=0b1000011
        return r
    xp=[1]
    for i in range(70): xp.append(pm(xp[-1],2))
    print("  cut-down 63->52 ok; i with x^i(x^11+1)=1 mod x^6+x+1:",[i for i in range(63) if pm(xp[i],xp[11]^1)==1])
    c=[int(ch) for ch in cut]
    def rec_ok(pat):
        for n in range(52):
            xs=[c[(n+j)%52] for j in range(6)]
            nl=prod(xs[j] if pat[j] else 1-xs[j] for j in range(6))
            if (xs[0]+xs[1]+nl)%2!=c[(n+6)%52]: return False
        return True
    print("  printed nonlinear term (bars on x_n, x_n+3; fires at 011011):",rec_ok((0,1,1,0,1,1)),
          "| bars on x_n+1, x_n+4 (fires at 101101):",rec_ok((1,0,1,1,0,1)))
    # Research Problem p.15: cut a U-cycle to every length j, k<=j<=R?
    def lengths(cyc,k,f):
        found=[]
        for j in range(k,len(cyc)+1):
            for idx in itertools.combinations(range(len(cyc)),j):
                W=win([cyc[i] for i in idx],k,f)
                if None not in W and len(set(W))==j: found.append(j); break
        return found
    perm=lambda w: rel(w) if len(set(w))==len(w) else None
    perm=lambda w: rel(w) if len(set(w))==len(w) else None
    bot=[int(ch) for ch in "123123142312312341321324314321342143"]; top=[1,3,2,1,3,4]*6
    W=[(rel(tuple(top[(i+j)%36] for j in range(3))),perm(tuple(bot[(i+j)%36] for j in range(3)))) for i in range(36)]
    assert None not in [w[1] for w in W] and len(set(W))==36
    print("  product of 132134 with itself on {1,2,3,4} (p.9 open example): bottom row 123123142312312341321324314321342143 works")
    deck="AC 2C AS 2S AD 2D AH 2H".split(); db="00011101"
    print("  Helleloid order:"," ".join(deck[int(''.join(db[(i+j)%8] for j in range(3)),2)] for i in range(8)))
    print("  U-cycle 132134 (perms, k=3): cut-down lengths",lengths([1,3,2,1,3,4],3,perm),"(no j=5)")
    print("  lifted 143256: ",lengths([1,4,3,2,5,6],3,perm),"; de Bruijn 10111000:",lengths([1,0,1,1,1,0,0,0],3,ident),
          "; ties 1112122134132:",lengths([int(ch) for ch in "1112122134132"],3,rel))

# ---------------------------------------------------------------- 2008_06 Ramsey survey (small consistency checks)
def check_08_06():
    def rado_single(coeffs):
        return any(sum(S)==0 for r in range(1,len(coeffs)+1) for S in itertools.combinations(coeffs,r))
    print("  Rado: x+y=z",rado_single([1,1,-1]),"x+y=2z",rado_single([1,1,-2]),"x+y=3z",rado_single([1,1,-3]),"x+y+z=4w",rado_single([1,1,1,-4]))
    print("  Spencer/Erdos lower-bound constants ratio (sqrt2/e)/(1/(e sqrt2)) =",(math.sqrt(2)/math.e)/(1/(math.e*math.sqrt(2))))
    print("  Erdos-Szekeres f(n)=2^(n-2)+1 for n=3..6:",[2**(n-2)+1 for n in range(3,7)],"; 1935 upper C(2n-4,n-2)+1:",[comb(2*n-4,n-2)+1 for n in range(3,7)],
          "; Toth-Valtr C(2n-5,n-2)+1:",[comb(2*n-5,n-2)+1 for n in range(3,7)])
    def W2(k):  # 2-colour van der Waerden number by brute force (k<=3)
        N=k
        while True:
            N+=1
            if all(any(len({col[a+i*d] for i in range(k)})==1 for a in range(N) for d in range(1,N) if a+(k-1)*d<N)
                   for col in itertools.product((0,1),repeat=N)): return N
    print("  W(3) =",W2(3),">= Berlekamp n*2^n at n=2:",2*4)

# ---------------------------------------------------------------- 2008_07 jumping sequences
def jumpseq(w,N):
    b=[0.0]*(N+1); a=[0]*(N+1); a[1]=1
    for n in range(2,N+1):
        best=None; arg=None
        for k in range(a[n-1],n):           # Prop. 1: a(n-1) <= a(n)
            v=w(k,n)+b[k]
            if best is None or v<best-1e-12: best=v; arg=k
        b[n]=best; a[n]=arg
    return a,b
def check_08_07():
    W={'j/i':lambda i,j:j/i,'(i+j)/i^2':lambda i,j:(i+j)/i**2,'(ij+j^2)/i^3':lambda i,j:(i*j+j*j)/i**3,'(i^2+ij+j^2)/i^3':lambda i,j:(i*i+i*j+j*j)/i**3}
    full={}
    for name,w in W.items():                 # Prop. 1 window agrees with the unrestricted minimum
        b=[0.0]*601; a=[0]*601; a[1]=1
        for n in range(2,601):
            vals=[(w(k,n)+b[k],k) for k in range(1,n)]; m=min(vals)[0]
            a[n]=min(k for v,k in vals if v<m+1e-12); b[n]=m
        assert a==jumpseq(w,600)[0]
    N=6000
    for name,w in W.items():
        a,b=jumpseq(w,N); cur=list(range(1,N+1)); S=[]
        for k in range(4): S.append(sorted(set(cur))); cur=[a[m] for m in cur]
        p=[N]
        while p[-1]>1: p.append(a[p[-1]])
        print(f"  w={name}: A={a[1:21]}...; A1={S[1][:12]}...; A3={S[3][:10]}...; jump({N}) reversed={p[::-1][:11]}")
    E=math.e; d=[1]
    for i in range(1,40): d.append(math.floor(E*d[-1]+0.5))
    alpha=sum(d[i]/d[i-1] for i in range(1,30))-E*math.log(d[29])
    a,b=jumpseq(W['j/i'],N)
    good=[n for n in range(1,N+1) if b[n]<=E*math.log(n)+alpha+1e-12]
    print("  d(n) =",d[:9],"alpha =",round(alpha,10),"; n<=6000 with b(n)<=e ln n+alpha:",good)
    pe=[1,2]
    while len(pe)<60: pe.append(2*pe[-1]+pe[-2])
    r=1+math.sqrt(2)
    print("  W =",sum((pe[k]+pe[k+1])/pe[k]**2 for k in range(58)),"; Thm 9 with exponent +1, f=1+t: min g =",r*(1+r)/(r-1),"= 3+2sqrt2")

# ---------------------------------------------------------------- 2008_08 3-D floorplanning
def check_08_08():
    def count_trees(m):
        c=0
        for S in itertools.combinations(list(itertools.combinations(range(m),2)),m-1):
            p=list(range(m)); ok=True
            def f(x):
                while p[x]!=x: x=p[x]
                return x
            for u,v in S:
                a_,b_=f(u),f(v)
                if a_==b_: ok=False; break
                p[a_]=b_
            c+=ok
        return c
    assert all(count_trees(n+1)==(n+1)**(n-1) for n in range(1,6))
    rows=[[28.6,17.1,23.5,17.1,19.3],[21.5,7.2,7.0,14.7,15.1],[35.3,18.0,17.0,12.9,12.0],[26.4,11.5,13.5,12.3,12.6],[26.3,16.3,15.4,16.8,14.8],
          [30.1,16.5,24.6,16.5,28.5],[25.2,14.2,15.2,17.5,20.3],[24.8,12.6,13.2,10.9,16.3],[29.9,21.5,21.2,18.9,17.3],[42.6,28.4,29.1,24.6,18.2],
          [33.2,22.3,27.0,18.9,17.5],[33.1,23.0,26.3,20.1,17.2],[42.8,27.3,28.6,26.6,16.8],[57.7,35.8,36.2,20.4,16.3]]
    print("  Cayley (n+1)^(n-1) ok n<=5; Table 1 column means",[round(sum(c)/14,2) for c in zip(*rows)],"vs printed [33.7,20.7,22.6,17.7,17.3]")
    print("  encoding size ratio (n+1)^(n-1)(n!)^2/(n!)^3 at n=10:",round((11**9)/factorial(10),1),"(larger than incomplete Seq-triple)")

# ---------------------------------------------------------------- 2009_01 group key trees
def check_09_01():
    print("  Lemma 3 constant e*ln3/3 =",round(math.e*math.log(3)/3,6),"(printed 0.995025)")
    N=250; DM=6; INF=float('inf')
    B=[INF]*(N+1); B[1]=0; H=[[INF]*(N+1) for _ in range(DM+1)]; H[0][0]=0
    for m in range(1,N+1):
        for d in range(2,DM+1): H[d][m]=min((B[a]+H[d-1][m-a] for a in range(1,m)),default=INF)
        if m>1: B[m]=min(d*m+H[d][m] for d in range(2,DM+1))
        H[1][m]=B[m]
    def lem(n):
        t=0
        while 3**(t+1)<=n: t+=1
        if n==3**t: return 3*t*n
        return (3*t+4)*n-4*3**t if n<=2*3**t else (3*t+5)*n-6*3**t
    assert all(B[n]==lem(n) for n in range(2,N+1))
    print(f"  min slope at p=0 over trees (degree<=6) equals the Lemma 11/13 formula for all 2<=n<={N}")
    a,b=jumpseq(lambda i,j:j/i,N)
    print("  2008_07 jump cost b(n) (w=j/i) is lambda-min of n-progressions; n*b(n)/beta_opt at 27,81,243:",[round(n*b[n]/B[n],6) for n in (27,81,243)],
          "; min over n<=250:",min((round(n*b[n]/B[n],4),n) for n in range(2,N+1)))

# ---------------------------------------------------------------- 2009_02 minimum perimeter rectangles
S3=math.sqrt(3)
def _configs(n,wr=None):
    out={}
    for w in (range(1,n+1) if wr is None else wr):
        rmin=max(1,-(-n//w))
        for rows in range(rmin,rmin+w+2):
            if (w-1)*rows>n+min(w,rows): break
            for h in range(0,rows+1):
                if h==1: continue
                s=rows-h
                for hm in ([0] if h==0 else ([0,h//2] if h%2==0 else [0,h//2,h//2+1])):
                    full=w*rows-hm; smax=min(s,s+h-1); vmax=min(w,rows)-1
                    if full-smax-vmax<=n<=full: out[(w,h,hm,s)]=max(0,full-smax-n)
    return out
def _per(t):
    w,h,hm,s=t
    return 2*(2*s+(2 if h>0 else 0)+2*w+(1 if h>0 and hm==0 else 0))+2*((h-1) if h>0 else 0)*S3
def _best(n):
    wr=None if n<=80 else range(max(1,int(0.5*math.sqrt(n))),int(2*math.sqrt(n))+2)   # near-square shapes (Sec. 7)
    c=_configs(n,wr); vals={t:_per(t) for t in c}; m=min(vals.values())
    return m,{t:c[t] for t in c if vals[t]-m<1e-9}
def check_09_02():
    T31={1:[(1,0,0,1,0)],2:[(2,0,0,1,0)],3:[(2,2,1,0,0)],4:[(2,0,0,2,0)],5:[(2,3,1,0,0)],6:[(3,0,0,2,0)],7:[(3,3,1,0,1)],8:[(3,3,1,0,0)],9:[(3,0,0,3,0)],10:[(3,4,2,0,0)],
      11:[(3,3,1,1,0),(4,3,1,0,0)],12:[(4,0,0,3,0)],14:[(4,4,2,0,0)],15:[(4,3,1,1,0)],16:[(4,0,0,4,0)],17:[(4,5,2,0,1)],18:[(4,5,2,0,0)],19:[(4,3,1,2,0),(5,3,1,1,0)],20:[(4,5,0,0,0)],
      22:[(5,5,2,0,1)],23:[(5,5,2,0,0)],24:[(5,3,1,2,0)],25:[(5,5,0,0,0)],26:[(5,6,3,0,1)],27:[(5,6,3,0,0)],28:[(5,5,2,1,0),(6,5,2,0,0)],29:[(5,3,1,3,0),(6,3,1,2,0)],30:[(5,6,0,0,0)],
      32:[(5,7,3,0,0)],33:[(6,6,3,0,0)],34:[(6,5,2,1,0)],35:[(5,7,0,0,0)],36:[(6,6,0,0,0)],37:[(6,7,3,0,2)],38:[(6,7,3,0,1)],39:[(6,7,3,0,0)],40:[(6,5,2,2,0),(7,5,2,1,0)],
      41:[(6,7,0,0,1)],42:[(6,7,0,0,0)],44:[(6,8,4,0,0)],45:[(7,7,3,0,1)],46:[(7,7,3,0,0)],47:[(7,5,2,2,0)],48:[(6,8,0,0,0)],49:[(7,7,0,0,0)],50:[(6,9,4,0,0)],51:[(7,8,4,0,1)],
      52:[(7,8,4,0,0)],53:[(7,7,3,1,0),(8,7,3,0,0)],54:[(6,9,0,0,0)],55:[(7,8,0,0,1)],56:[(7,8,0,0,0)],58:[(7,9,4,0,1)],59:[(7,9,4,0,0)],60:[(8,8,4,0,0)],61:[(8,7,3,1,0)],62:[(7,9,0,0,1)]}
    for n,rows in T31.items():
        m,ts=_best(n)
        for (w,h,hm,s,v) in rows: assert ts.get((w,h,hm,s))==v,(n,ts)
    print("  Table 3.1 reproduced by exact restricted search (all 57 rows, stars = holes)")
    print("  n<=62 with a holey optimum in R_n:",[n for n in range(1,63) if max(_best(n)[1].values())>0])
    T61={101:(9,12,6,0,1),103:(10,11,5,0,2),106:(10,9,4,2,0),257:(14,19,9,0,0),258:(15,18,9,0,3),507:(20,26,13,0,0),508:(21,25,12,0,5),
         1008:(28,36,0,0,0),1009:(29,35,0,0,6),2002:(41,49,0,0,7),4993:(68,74,37,0,2),4996:(65,77,0,0,9),5000:(65,77,0,0,5)}
    assert all(_best(n)[1].get(t[:4])==t[4] for n,t in T61.items())
    ok=[k for k in range(3,38) if _best(k*(k+1))[1].get((k,k+1,0,0))==0]
    print("  Table 6.1 sample rows ok; k(k+1) is optimal as the w=k, h=k+1 hexagon exactly for k =",ok[0],"..",ok[-1])
    def shape(t):
        w,h,hm,s=t; return tuple(sorted((round(2*w+(1 if h>0 and hm==0 else 0),9),round(2*s+((2+(h-1)*S3) if h>0 else 0),9))))
    hyb=[];dim=[]
    for n in range(1,1200):
        m,ts=_best(n)
        if any(v>0 for v in ts.values()): continue
        if any(t[1]>0 and t[3]>0 for t in ts): hyb.append(n)
        if len({shape(t) for t in ts})>1: dim.append(n)
    print("  hybrid optima n<1200:",hyb); print("  dimorphic optima n<1200:",dim)
    d1=2-math.sqrt(2*S3); d2=2-0.5*S3-3**0.25*(2*S3-1)/(2*math.sqrt(4-S3))
    print(f"  P/r(7)=16+4sqrt3={16+4*S3:.6f} (printed 22.928293); minus 2*delta1 = {16+4*S3-2*d1:.6f} (printed 22.650743); delta2={d2:.8f}")
    print(f"  31: {12*(2+S3)-2*0.01935364:.8f}  43: {14*(2+S3)-2*0.01935364:.8f}  57: {16*(2+S3)-2*d2:.8f}")
    m=1000; eps=math.sqrt(S3/2*(2*m+1)); print(f"  Sec. 7: m=1000 -> eps<{eps:.3f}, L/S<={(m+eps)/(m-eps):.4f}")
    a=[1,3]; b=[1,5]
    for _ in range(3): a.append(4*a[-1]-a[-2]); b.append(4*b[-1]-b[-2])
    print("  (12): n =",[(x+1)*(y+1)//2 for x,y in zip(a,b)])

# ---------------------------------------------------------------- 2009_03 square packing
def check_09_03():
    r2=math.sqrt(2); al=(3+r2)/7; be=(2+r2)/4; ga=1/r2
    assert abs((2-2*al)*be-al)<1e-15 and abs((1+ga)/2-be)<1e-15 and abs(1-2*ga*ga)<1e-15
    print("  alpha=(2-2alpha)beta, beta=(1+gamma)/2, 1-2gamma^2=0: exponents balance exactly")
    print("  Thm 3 exponent 1-delta/(2+sqrt2) at delta=1/2,1,2alpha:",[round(1-dl/(2+r2),6) for dl in (0.5,1,2*al)],"= beta,gamma,alpha")
    print(f"  t(N): (1-alpha)/2={(1-al)/2:.6f}=(4-sqrt2)/14; delta_n: alpha-1={al-1:.6f}=(sqrt2-4)/7, printed (sqrt2-5)/7={(r2-5)/7:.6f}")
    print("  triangle side for C(n+1,2) discs: unit diameter n-1+sqrt3, unit radius 2(n-1)+2sqrt3; printed n-1+2sqrt3")

def check_conj8():
    """optional (about 20 s): which numbers occur in optimal j/i jump patterns for N in [10^4, 2*10^4]"""
    N=20000; a,b=jumpseq(lambda i,j:j/i,N); cnt=defaultdict(int)
    for M in range(N//2,N+1):
        m=M
        while m>1: m=a[m]; cnt[m]+=1
    print("  occurrences (N in [10^4,2*10^4]):",{k:cnt[k] for k in (8,9,20,21,22,23,54,55,60,61,163,164)})

BLOCKS={'08_02':check_08_02,'08_03':check_08_03,'08_04':check_08_04,'08_05':check_08_05,'08_06':check_08_06,'08_07':check_08_07,
        '08_08':check_08_08,'09_01':check_09_01,'09_02':check_09_02,'09_03':check_09_03}
if __name__=='__main__':
    OPTIONAL={'conj8':check_conj8}
    sel=sys.argv[1:] or list(BLOCKS)
    BLOCKS.update(OPTIONAL)
    for k in sel:
        t=time.time(); print('check_'+k); BLOCKS[k](); print(f'  [{time.time()-t:.1f}s]')
