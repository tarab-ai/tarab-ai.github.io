#!/usr/bin/env python3
"""V-01 verification checks (standard library only).

    python3 V-01-checks.py          default run, well under 2 minutes
    python3 V-01-checks.py --slow   also compiles (cc) and runs the embedded C enumerator of primitive graphs:
                                    census n <= 12, girth >= 5 to 13 vertices, girth >= 6 to 17 vertices (~6 min)

Claims (FINDINGS.md rows): #34/#20 (primitive graphs, 1970_04 / 1975_01), #24 (1973_04 simplicial lattice),
#28 (1973_02 unit square in E^5), #8 (1969_08 simplex packing, D4), #60 (1980_09 double stars),
#39/#50 (1976_04 canonical form).  Every check asserts; the last line is the pass line.
"""
import sys, itertools, random, math, subprocess, tempfile, os, time
from fractions import Fraction
from math import isqrt
SLOW = "--slow" in sys.argv
T0 = time.time()
pc = lambda x: bin(x).count("1")
def W(k): return sum(pc(j) for j in range(k + 1))

# =====================================================================================================
print("== #34 / #20  primitive graphs (1970_04 question 5; 1975_01 Theorem 4)")
# Matching cut ("simple cutset"): bipartition (A,B), both non-empty, every vertex <= 1 neighbour across.
# Written independently of the batch-04 code: plain backtracking in BFS order, no propagation.
def matching_cut(adj, S):
    order = []; seen = S & -S; order.append(seen.bit_length() - 1); i = 0
    while i < len(order):
        nb = adj[order[i]] & S & ~seen; seen |= nb
        while nb: b = nb & -nb; nb ^= b; order.append(b.bit_length() - 1)
        i += 1
    assert seen == S, "disconnected"
    if len(order) < 2: return None
    def rec(i, A, B):
        if i == len(order): return A if (A and B) else None
        v = order[i]
        for side in (0, 1):
            A2, B2 = (A | 1 << v, B) if side == 0 else (A, B | 1 << v)
            asg = A2 | B2; ok = True
            chk = (adj[v] & S & asg) | (1 << v)
            while chk and ok:
                b = chk & -chk; chk ^= b; u = b.bit_length() - 1
                oth = B2 if A2 >> u & 1 else A2
                if pc(adj[u] & S & oth) > 1: ok = False
            if ok:
                r = rec(i + 1, A2, B2)
                if r is not None: return r
        return None
    return rec(0, 0, 0)
def comps(adj, S):
    out = []
    while S:
        c = S & -S; f = c
        while f:
            b = f & -f; f ^= b; nb = adj[b.bit_length() - 1] & S & ~c; c |= nb; f |= nb
        out.append(c); S &= ~c
    return out
def completely_decomposable(adj, S):
    """G[S] CD iff each component has a matching cut (A,B) and G[A], G[B] are CD (any cut will do:
    a connected subgraph meeting both sides inherits the crossing matching as a disconnecting set)."""
    st = [S]
    while st:
        T = st.pop()
        for c in comps(adj, T):
            if pc(c) < 2: continue
            A = matching_cut(adj, c)
            if A is None: return False
            st += [A, c & ~A]
    return True
def adj_from(n, E):
    a = [0] * n
    for u, v in E: a[u] |= 1 << v; a[v] |= 1 << u
    return a
def is_primitive(n, E):
    a = adj_from(n, E); full = (1 << n) - 1
    if len(comps(a, full)) != 1 or matching_cut(a, full) is not None: return False
    for (u, v) in E:
        h = list(a); h[u] &= ~(1 << v); h[v] &= ~(1 << u)
        if not completely_decomposable(h, full): return False
    return True
def girth(n, E):
    a = adj_from(n, E); best = 10 ** 9
    for s in range(n):
        d = {s: 0}; p = {s: -1}; q = [s]
        for u in q:
            for v in range(n):
                if a[u] >> v & 1:
                    if v not in d: d[v] = d[u] + 1; p[v] = u; q.append(v)
                    elif p[u] != v: best = min(best, d[u] + d[v] + 1)
    return best
# naive cross-check on tiny graphs: primitive = indecomposable and every proper subgraph decomposable,
# subgraphs enumerated literally (all vertex subsets x all edge subsets) -- only for <= 7 vertices
def naive_has_simple_cutset(n, vs, E):
    vs = list(vs)
    if len(vs) < 2: return False                    # K1: convention, not counted
    a = adj_from(n, E); S = sum(1 << v for v in vs)
    if len(comps(a, S)) > 1: return True             # empty cutset
    for r in range(1, len(vs)):
        for A in itertools.combinations(vs, r):
            As = set(A); cross = [(u, v) for (u, v) in E if (u in As) != (v in As)]
            ends = [x for e in cross for x in e]
            if len(ends) == len(set(ends)): return True
    return False
def naive_primitive(n, E):
    if naive_has_simple_cutset(n, range(n), E): return False
    for k in range(2, n + 1):
        for vs in itertools.combinations(range(n), k):
            Es = [e for e in E if e[0] in vs and e[1] in vs]
            for r in range(len(Es) + 1):
                for sub in itertools.combinations(Es, r):
                    if k == n and r == len(Es): continue
                    if not naive_has_simple_cutset(n, vs, list(sub)): return False
    return True
K3 = [(0, 1), (1, 2), (0, 2)]
C5chord = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2)]
K23 = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
P5 = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (5, 6), (6, 2)]   # 7 vertices, theta-like
for nm, n, E in (("K3", 3, K3), ("C5+chord", 5, C5chord), ("K_{2,3}", 5, K23), ("theta 7v", 7, P5)):
    f, g = is_primitive(n, E), naive_primitive(n, E)
    print("  %-9s primitive: fast=%s naive=%s" % (nm, f, g)); assert f == g
diamond = [(0, 1), (1, 2), (0, 2), (1, 3), (2, 3)]
assert not is_primitive(4, diamond) and not naive_primitive(4, diamond)   # every G-e decomposable, yet G-v = K3
print("  diamond K4-e: not primitive (vertex-deleted K3), both methods agree")

# The 1975_01 Theorem 4 argument with the 1970_04 bound: a graph with more than W(n-1) edges is not
# completely decomposable (1970_04 Thm 2), hence contains a primitive subgraph (1970_04 Fact 1), which is not a
# forest and so has girth >= girth(G).  Explicit instances instead of Erdos 1959:
def pg2(q):
    pts = [(x, y, 1) for x in range(q) for y in range(q)] + [(x, 1, 0) for x in range(q)] + [(1, 0, 0)]
    n = len(pts); E = []
    for i, p in enumerate(pts):
        for j, l in enumerate(pts):
            if (p[0] * l[0] + p[1] * l[1] + p[2] * l[2]) % q == 0: E.append((i, n + j))
    return 2 * n, E
for q in (2, 3, 5, 7, 11, 13):
    n, E = pg2(q)
    print("  PG(2,%2d) incidence graph (girth 6): n=%4d, e=%5d, W(n-1)=%5d, e > W(n-1): %s"
          % (q, n, len(E), W(n - 1), len(E) > W(n - 1)))
n, E = pg2(7); assert len(E) > W(n - 1)
n, E = pg2(3); a = adj_from(n, E)
assert girth(n, E) == 6 and not completely_decomposable(a, (1 << n) - 1)
print("  PG(2,3) incidence graph (26 v, 52 e <= W(25)=57) is nevertheless NOT completely decomposable")
G24 = [(0, 20), (0, 21), (0, 22), (0, 23), (1, 13), (1, 16), (1, 19), (1, 23), (2, 12), (2, 15), (2, 18), (2, 23),
       (3, 17), (3, 18), (3, 19), (3, 20), (4, 13), (4, 15), (4, 17), (4, 22), (5, 12), (5, 16), (5, 17), (5, 21),
       (6, 14), (6, 15), (6, 20), (7, 14), (7, 18), (7, 21), (8, 11), (8, 14), (8, 23), (9, 11), (9, 16), (9, 18),
       (9, 22), (10, 11), (10, 12), (10, 13)]
t = time.time()
assert girth(24, G24) == 6 and is_primitive(24, G24)
print("  explicit primitive graph of girth 6 (subgraph of the PG(2,3) incidence graph): 24 vertices, 40 edges -- "
      "verified primitive (%.1fs)" % (time.time() - t))
G12 = [(0, 1), (0, 2), (0, 8), (1, 3), (1, 7), (2, 4), (2, 6), (3, 5), (3, 6), (4, 5), (4, 7), (5, 8), (6, 9),
       (6, 10), (7, 9), (7, 11), (8, 10), (8, 11)]       # batch-04's girth-5 graph
assert girth(12, G12) == 5 and is_primitive(12, G12)
print("  batch-04's 12-vertex girth-5 graph: primitive, girth 5 (independent code)")

C_PRIM = r'''/* V-01 independent enumeration of primitive graphs (minimal graphs without a matching cut).
   Generation: connected, completely decomposable (CD) graphs of girth >= g, grown one vertex at a time,
   deduplicated by an individualisation-refinement canonical form (twin pruning).  Every primitive graph G
   on n vertices is 2-connected and G - v is connected and CD, so G = (CD graph on n-1 vertices) + vertex.
   usage: v01_prim g nmax [allcount]
     allcount=1 : no CD filter (counts all connected graphs of girth >= g; for validation against OEIS). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint32_t u32; typedef uint64_t u64;
#define MAXN 20
static int N; /* current n */
static int popc(u32 x){return __builtin_popcount(x);}

/* ---------- canonical form ---------- */
static u32 best[MAXN]; static int have_best;
static void refine(const u32*adj,int n,int*col){
  /* col: values 0..k-1; refine to equitable partition, canonical relabelling of colours */
  for(;;){
    int k=0; for(int i=0;i<n;i++) if(col[i]+1>k) k=col[i]+1;
    /* signature: (col, counts per colour) */
    static int sig[MAXN][MAXN+1]; int ord[MAXN];
    for(int v=0;v<n;v++){ sig[v][0]=col[v]; for(int c=0;c<k;c++) sig[v][c+1]=0;
      for(u32 m=adj[v];m;m&=m-1){int u=__builtin_ctz(m); sig[v][col[u]+1]++;} ord[v]=v;}
    /* insertion sort by sig */
    for(int i=1;i<n;i++){int x=ord[i],j=i-1; while(j>=0 && memcmp(sig[ord[j]],sig[x],sizeof(int)*(k+1))>0){ord[j+1]=ord[j];j--;} ord[j+1]=x;}
    int nc[MAXN]; int c=0; nc[ord[0]]=0;
    for(int i=1;i<n;i++){ if(memcmp(sig[ord[i]],sig[ord[i-1]],sizeof(int)*(k+1))) c++; nc[ord[i]]=c; }
    int newk=c+1; memcpy(col,nc,sizeof(int)*n);
    if(newk==k) return;
  }
}
static void leaf(const u32*adj,int n,const int*col){
  int pos[MAXN]; for(int v=0;v<n;v++) pos[v]=col[v];
  u32 r[MAXN]; for(int v=0;v<n;v++){u32 m=0; for(u32 a=adj[v];a;a&=a-1){int u=__builtin_ctz(a); m|=1u<<pos[u];} r[pos[v]]=m;}
  if(!have_best || memcmp(r,best,sizeof(u32)*n)<0){ memcpy(best,r,sizeof(u32)*n); have_best=1; }
}
static void search(const u32*adj,int n,int*col){
  refine(adj,n,col);
  int k=0; for(int i=0;i<n;i++) if(col[i]+1>k) k=col[i]+1;
  if(k==n){ leaf(adj,n,col); return; }
  /* target cell: smallest colour with >=2 vertices */
  int cnt[MAXN]={0}; for(int i=0;i<n;i++) cnt[col[i]]++;
  int t=0; while(cnt[t]<2) t++;
  int tried[MAXN]; int nt=0;
  for(int v=0;v<n;v++) if(col[v]==t){
    int skip=0;
    for(int j=0;j<nt;j++){ int w=tried[j]; u32 a=adj[v]&~(1u<<w), b=adj[w]&~(1u<<v); if(a==b){skip=1;break;} }
    if(skip) continue; tried[nt++]=v;
    int c2[MAXN]; for(int u=0;u<n;u++) c2[u]= 2*col[u] + ((col[u]==t && u!=v)?1:0);
    /* compress */
    int used[2*MAXN+2]={0}; for(int u=0;u<n;u++) used[c2[u]]=1; int map[2*MAXN+2],z=0; for(int i=0;i<2*MAXN+2;i++){ if(used[i]) map[i]=z++; }
    for(int u=0;u<n;u++) c2[u]=map[c2[u]];
    search(adj,n,c2);
  }
}
static void canon(const u32*adj,int n,u32*out){
  int col[MAXN]; for(int i=0;i<n;i++) col[i]=0; have_best=0; search(adj,n,col); memcpy(out,best,sizeof(u32)*n);
}
/* ---------- hash set of canonical forms ---------- */
typedef struct { u32 *data; size_t cap, cnt; int n; } Set;
static u64 hsh(const u32*a,int n){u64 h=1469598103934665603ULL; for(int i=0;i<n;i++){h^=a[i]; h*=1099511628211ULL; h^=h>>29;} return h;}
static void set_init(Set*s,int n){s->n=n;s->cap=1<<16;s->cnt=0;s->data=calloc(s->cap*(n+1),sizeof(u32));}
static int set_add(Set*s,const u32*a);
static void set_grow(Set*s){ Set t; t.n=s->n; t.cap=s->cap*2; t.cnt=0; t.data=calloc(t.cap*(t.n+1),sizeof(u32));
  for(size_t i=0;i<s->cap;i++){u32*e=s->data+i*(s->n+1); if(e[0]) set_add(&t,e+1);} free(s->data); *s=t; }
static int set_add(Set*s,const u32*a){ if(2*(s->cnt+1)>s->cap) set_grow(s);
  size_t i=hsh(a,s->n)&(s->cap-1);
  for(;;){ u32*e=s->data+i*(s->n+1); if(!e[0]){ e[0]=1; memcpy(e+1,a,sizeof(u32)*s->n); s->cnt++; return 1; }
    if(!memcmp(e+1,a,sizeof(u32)*s->n)) return 0; i=(i+1)&(s->cap-1);} }

/* ---------- matching cuts ---------- */
/* find a bipartition of vertex set S (connected in adj) into nonempty A,B with every vertex having <=1 neighbour
   across; avoid: vertices that must have 0 neighbours across.  Returns 1 and A if found. */
static int ms_n; static const u32*ms_adj; static u32 ms_S, ms_avoid, ms_A;
static int ms_order[MAXN];
static int ms_rec(int i,u32 A,u32 B){
  if(i==ms_n){ if(A&&B){ms_A=A;return 1;} return 0; }
  int v=ms_order[i]; u32 nb=ms_adj[v]&ms_S;
  for(int side=0;side<2;side++){
    u32 A2=A,B2=B; if(side==0) A2|=1u<<v; else B2|=1u<<v;
    /* check v and its assigned neighbours */
    int ok=1; u32 assigned=A2|B2;
    for(u32 m=(nb|(1u<<v))&assigned;m&&ok;m&=m-1){int u=__builtin_ctz(m); u32 other=(A2>>u&1)?B2:A2;
      int lim=(ms_avoid>>u&1)?0:1; if(popc(ms_adj[u]&ms_S&other)>lim) ok=0;}
    if(ok && ms_rec(i+1,A2,B2)) return 1;
  }
  return 0;
}
static int matching_cut(const u32*adj,u32 S,u32 avoid,u32*Aout){
  /* BFS order from lowest vertex */
  int n=0; u32 seen=S&-S; int q[MAXN]; q[n++]=__builtin_ctz(S);
  for(int h=0;h<n;h++){ u32 nb=adj[q[h]]&S&~seen; seen|=nb; for(;nb;nb&=nb-1) q[n++]=__builtin_ctz(nb); }
  if(seen!=S) { fprintf(stderr,"matching_cut on disconnected set\n"); exit(1);}
  if(n<2) return 0;
  ms_n=n; memcpy(ms_order,q,sizeof(int)*n); ms_adj=adj; ms_S=S; ms_avoid=avoid;
  /* first vertex fixed in A */
  int r=ms_rec(0,0,0); /* symmetric; fine */
  if(r&&Aout) *Aout=ms_A; return r;
}
static u32 comp_of(const u32*adj,u32 S,int v){ u32 c=1u<<v, f=c; while(f){int u=__builtin_ctz(f); f&=f-1; u32 nb=adj[u]&S&~c; c|=nb; f|=nb;} return c; }
/* CD test of the subgraph induced on S, knowing that every subgraph avoiding vertex x is CD (x=-1: nothing known) */
static int cd(const u32*adj,u32 S,int x){
  while(S){
    int v = (x>=0 && (S>>x&1)) ? x : __builtin_ctz(S);
    u32 C=comp_of(adj,S,v); S&=~C;
    if(x>=0 && !(C>>x&1)) continue;            /* subgraph of the CD graph G - x */
    if(popc(C)<2) continue;
    u32 A; if(!matching_cut(adj,C,0,&A)) return 0;
    if(!cd(adj,A,x)) return 0; if(!cd(adj,C&~A,x)) return 0;
  }
  return 1;
}
static int girth(const u32*adj,int n){ int g=99; for(int s=0;s<n;s++){ int d[MAXN],p[MAXN],q[MAXN],h=0,t=0; for(int i=0;i<n;i++)d[i]=-1; d[s]=0;p[s]=-1;q[t++]=s;
  while(h<t){int u=q[h++]; for(u32 m=adj[u];m;m&=m-1){int w=__builtin_ctz(m); if(d[w]<0){d[w]=d[u]+1;p[w]=u;q[t++]=w;} else if(p[u]!=w){int c=d[u]+d[w]+1; if(c<g)g=c;}}}} return g; }

int main(int argc,char**argv){
  int g=atoi(argv[1]), nmax=atoi(argv[2]); int allcount=argc>3?atoi(argv[3]):0;
  Set lev; set_init(&lev,1); u32 one[1]={0}; set_add(&lev,one);
  printf("g=%d: n=1 connected graphs in class: 1\n",g);
  for(int n=1;n<nmax;n++){
    Set nxt; set_init(&nxt,n+1); Set prim; set_init(&prim,n+1);
    long cand=0;
    for(size_t i=0;i<lev.cap;i++){ u32*e=lev.data+i*(n+1); if(!e[0]) continue; const u32*adj=e+1;
      /* distances */
      int dist[MAXN][MAXN];
      for(int s=0;s<n;s++){ for(int t=0;t<n;t++) dist[s][t]=99; dist[s][s]=0; int q[MAXN],h=0,tt=0; q[tt++]=s; while(h<tt){int u=q[h++]; for(u32 m=adj[u];m;m&=m-1){int w=__builtin_ctz(m); if(dist[s][w]==99){dist[s][w]=dist[s][u]+1;q[tt++]=w;}}}}
      /* enumerate nonempty S with pairwise distance >= g-2 */
      for(u32 S=1;S<(1u<<n);S++){
        int ok=1; for(u32 m=S;m&&ok;m&=m-1){int u=__builtin_ctz(m); for(u32 m2=m&(m-1);m2;m2&=m2-1){int w=__builtin_ctz(m2); if(dist[u][w]<g-2){ok=0;break;}}}
        if(!ok) continue;
        u32 G[MAXN]; for(int u=0;u<n;u++) G[u]=adj[u]|((S>>u&1)?(1u<<n):0); G[n]=S; cand++;
        u32 full=(1u<<(n+1))-1;
        if(allcount){ u32 c[MAXN]; canon(G,n+1,c); set_add(&nxt,c); continue; }
        if(cd(G,full,n)){ u32 c[MAXN]; canon(G,n+1,c); set_add(&nxt,c); }
        else if(popc(S)>=2){
          /* G is not CD.  primitive iff no matching cut and every G-e is CD */
          int mind=99; for(int u=0;u<=n;u++) if(popc(G[u])<mind) mind=popc(G[u]); if(mind<2) continue;
          if(matching_cut(G,full,0,NULL)) continue;
          int prim_ok=1;
          for(int u=0;u<=n && prim_ok;u++) for(u32 m=G[u]&~((2u<<u)-1);m;m&=m-1){int w=__builtin_ctz(m);
              u32 H[MAXN]; memcpy(H,G,sizeof(u32)*(n+1)); H[u]&=~(1u<<w); H[w]&=~(1u<<u);
              if(!cd(H,full,-1)){prim_ok=0;break;} }
          if(prim_ok){ u32 c[MAXN]; canon(G,n+1,c); set_add(&prim,c); }
        }
      }
    }
    printf("n=%d: class graphs %zu (candidates %ld); primitive %zu\n",n+1,nxt.cnt,cand,prim.cnt);
    /* details of primitive graphs */
    for(size_t i=0;i<prim.cap;i++){ u32*e=prim.data+i*(n+2); if(!e[0]) continue; const u32*G=e+1; int m=0,mind=99,nonreg=0;
      for(int u=0;u<=n;u++){m+=popc(G[u]); if(popc(G[u])<mind) mind=popc(G[u]);} m/=2;
      u32 full=(1u<<(n+1))-1;
      for(int u=0;u<=n;u++) for(u32 mm=G[u]&~((2u<<u)-1);mm;mm&=mm-1){int w=__builtin_ctz(mm);
        u32 H[MAXN]; memcpy(H,G,sizeof(u32)*(n+1)); H[u]&=~(1u<<w); H[w]&=~(1u<<u);
        int r1=matching_cut(H,full,1u<<u,NULL), r2=matching_cut(H,full,1u<<w,NULL); if(!(r1&&r2)) nonreg++; }
      printf("  PRIM n=%d e=%d mindeg=%d girth=%d nonregular_edges=%d edges:",n+1,m,mind,girth(G,n+1),nonreg);
      for(int u=0;u<=n;u++) for(u32 mm=G[u]&~((2u<<u)-1);mm;mm&=mm-1) printf(" %d-%d",u,__builtin_ctz(mm)); printf("\n"); }
    fflush(stdout);
    free(lev.data); free(prim.data); lev=nxt;
  }
  return 0;
}
'''
C_VERIFY = r'''/* V-01: verify that a graph (edge list on stdin: n m then m pairs) is primitive:
   connected, no matching cut, and every G-e completely decomposable.  Masks: unsigned __int128 (n <= 128).
   Matching-cut search: plain backtracking in BFS order (no propagation).  If n <= 27 also brute-forces all
   2^(n-1) bipartitions for the no-matching-cut part. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 M;
static int n; static M adj[128];
static int pc(M x){ return __builtin_popcountll((unsigned long long)x)+__builtin_popcountll((unsigned long long)(x>>64)); }
static int ctz(M x){ unsigned long long lo=(unsigned long long)x; return lo? __builtin_ctzll(lo) : 64+__builtin_ctzll((unsigned long long)(x>>64)); }
#define BIT(v) (((M)1)<<(v))
static M *gA; static M gS; static int ord[128], on; static long long nodes;
static int rec(int i,M A,M B){
  nodes++;
  if(i==on) return A&&B;
  int v=ord[i];
  for(int s=0;s<2;s++){ M A2=A,B2=B; if(s==0)A2|=BIT(v); else B2|=BIT(v);
    int ok=1; M as=A2|B2; M chk=(gA[v]&gS&as)|BIT(v);
    for(M m=chk;m&&ok;m&=m-1){int u=ctz(m); M oth=(A2&BIT(u))?B2:A2; if(pc(gA[u]&gS&oth)>1) ok=0;}
    if(ok&&rec(i+1,A2,B2)) return 1; }
  return 0;
}
static int mcut(M*a,M S,M*Aout){
  on=0; M seen=S&(~S+1); ord[on++]=ctz(S);
  for(int h=0;h<on;h++){ M nb=a[ord[h]]&S&~seen; seen|=nb; for(;nb;nb&=nb-1) ord[on++]=ctz(nb); }
  if(seen!=S){fprintf(stderr,"disconnected\n"); exit(2);} if(on<2) return 0;
  gA=a; gS=S;
  /* to return A we redo with capture: simple approach - search again recording */
  int r=rec(0,0,0);
  if(r&&Aout){ /* recover a cut by greedy re-search: try fixing vertices one at a time */
    M A=0,B=0; for(int i=0;i<on;i++){ int v=ord[i]; /* try A */
      M A2=A|BIT(v); int okA=0;
      { /* feasibility of extension: run rec from i+1 with prefix */
        int ok=1; M as=A2|B; for(M m=((a[v]&S&as)|BIT(v));m&&ok;m&=m-1){int u=ctz(m); M oth=(A2&BIT(u))?B:A2; if(pc(a[u]&S&oth)>1) ok=0;}
        if(ok && rec(i+1,A2,B)) okA=1; }
      if(okA) A=A2; else B|=BIT(v); }
    *Aout=A; }
  return r;
}
static M comp(M*a,M S,int v){ M c=BIT(v),f=c; while(f){int u=ctz(f); f&=f-1; M nb=a[u]&S&~c; c|=nb; f|=nb;} return c; }
static int cd(M*a,M S){ while(S){ int v=ctz(S); M C=comp(a,S,v); S&=~C; if(pc(C)<2) continue; M A; if(!mcut(a,C,&A)) return 0; if(!cd(a,A)||!cd(a,C&~A)) return 0; } return 1; }
static int girth(void){ int g=999; for(int s=0;s<n;s++){int d[128],p[128],q[128],h=0,t=0; for(int i=0;i<n;i++)d[i]=-1; d[s]=0;p[s]=-1;q[t++]=s;
  while(h<t){int u=q[h++]; for(M m=adj[u];m;m&=m-1){int w=ctz(m); if(d[w]<0){d[w]=d[u]+1;p[w]=u;q[t++]=w;} else if(p[u]!=w){int c=d[u]+d[w]+1; if(c<g)g=c;}}}} return g; }
int main(void){
  int m; if(scanf("%d %d",&n,&m)!=2) return 1; int eu[1000],ev[1000];
  for(int i=0;i<m;i++){ scanf("%d %d",&eu[i],&ev[i]); adj[eu[i]]|=BIT(ev[i]); adj[ev[i]]|=BIT(eu[i]); }
  M full=0; for(int i=0;i<n;i++) full|=BIT(i);
  int mind=999; for(int i=0;i<n;i++) if(pc(adj[i])<mind) mind=pc(adj[i]);
  printf("n=%d m=%d girth=%d mindeg=%d connected=%d\n",n,m,girth(),mind,comp(adj,full,0)==full);
  nodes=0; int hascut=mcut(adj,full,NULL); printf("matching cut exists: %d (nodes %lld)\n",hascut,nodes);
  if(n<=27){ long long found=0; unsigned long long lim=1ULL<<(n-1);
    for(unsigned long long A=1; A<lim; A++){ /* vertex n-1 always in B; A over vertices 0..n-2 nonempty */
      int ok=1; for(int v=0;v<n&&ok;v++){ int inA=(A>>v)&1; if(v==n-1) inA=0; unsigned long long nb=(unsigned long long)adj[v];
        unsigned long long Am=A; int cross= inA? __builtin_popcountll(nb&~Am) : __builtin_popcountll(nb&Am); if(cross>1) ok=0; }
      if(ok){found++; break;} }
    printf("brute force over all 2^%d bipartitions: matching cut found: %lld\n",n-1,found); }
  int allcd=1; for(int i=0;i<m;i++){ M a2[128]; memcpy(a2,adj,sizeof(M)*n); a2[eu[i]]&=~BIT(ev[i]); a2[ev[i]]&=~BIT(eu[i]); if(!cd(a2,full)){allcd=0; printf("G-e not CD for edge %d-%d\n",eu[i],ev[i]); break;} }
  printf("every G-e completely decomposable: %d\n",allcd);
  printf("PRIMITIVE: %s\n", (!hascut && allcd && comp(adj,full,0)==full)?"yes":"no");
  return 0;
}
'''
G8_EDGELIST = '''76 135
0 38
0 39
0 40
0 41
1 42
1 43
1 44
1 45
2 46
2 48
3 49
3 50
3 51
3 52
4 38
4 42
4 46
4 49
5 38
5 53
5 54
5 55
6 38
6 56
6 57
7 42
7 58
7 59
7 60
8 46
8 61
8 62
8 63
9 49
9 64
9 65
9 66
10 42
10 67
10 68
11 49
11 70
11 71
11 72
12 46
12 73
12 74
12 75
13 39
13 43
13 47
13 50
14 39
14 58
14 61
14 64
15 39
15 67
15 70
15 73
16 43
16 56
16 65
16 74
17 47
17 57
17 59
17 71
18 50
18 62
18 68
19 63
19 72
20 50
20 54
20 60
20 75
21 55
21 66
21 69
22 40
22 44
22 51
23 40
23 60
23 63
23 66
24 40
24 68
24 71
24 74
25 44
25 57
25 64
25 75
26 58
26 72
27 51
27 61
27 69
28 44
28 55
28 62
28 70
29 54
29 65
30 41
30 45
30 48
30 52
31 59
31 62
32 69
32 72
32 75
33 48
33 56
33 60
33 70
34 52
34 57
34 63
34 67
35 45
35 54
35 61
35 71
36 52
36 55
36 58
36 74
37 48
37 53
37 64
37 68
'''

# Census by a generation different from batch 04's: grow connected completely decomposable graphs (a hereditary
# class) one vertex at a time, deduplicate by an individualisation-refinement canonical form; a primitive graph on
# n vertices is 2-connected and G-v is connected and CD, so it is (CD graph on n-1 vertices) + one vertex.
def refine(adj, n, col):
    while True:
        k = max(col) + 1
        sig = [(col[v],) + tuple(sum(1 for u in range(n) if adj[v] >> u & 1 and col[u] == c) for c in range(k))
               for v in range(n)]
        keys = sorted(set(sig)); r = {s: i for i, s in enumerate(keys)}
        new = [r[s] for s in sig]
        if len(keys) == k: return new
        col = new
def canon(adj, n):
    best = [None]
    def search(col):
        col = refine(adj, n, col)
        if max(col) == n - 1:
            rows = [0] * n
            for v in range(n):
                m = 0
                for u in range(n):
                    if adj[v] >> u & 1: m |= 1 << col[u]
                rows[col[v]] = m
            t = tuple(rows)
            if best[0] is None or t < best[0]: best[0] = t
            return
        cnt = [col.count(c) for c in range(max(col) + 1)]
        tgt = next(c for c in range(len(cnt)) if cnt[c] > 1)
        tried = []
        for v in range(n):
            if col[v] != tgt: continue
            if any((adj[v] & ~(1 << w)) == (adj[w] & ~(1 << v)) for w in tried): continue   # twins
            tried.append(v)
            search([2 * col[u] + (1 if (col[u] == tgt and u != v) else 0) for u in range(n)])
    search([0] * n)
    return best[0]
def census(nmax, g=3):
    level = {(0,)}
    prim = {}
    for n in range(1, nmax):
        nxt = set(); pr = set()
        for G in level:
            adj = list(G)
            dist = []
            for s in range(n):
                d = [99] * n; d[s] = 0; q = [s]
                for u in q:
                    for w in range(n):
                        if adj[u] >> w & 1 and d[w] == 99: d[w] = d[u] + 1; q.append(w)
                dist.append(d)
            for S in range(1, 1 << n):
                vs = [v for v in range(n) if S >> v & 1]
                if any(dist[u][w] < g - 2 for u, w in itertools.combinations(vs, 2)): continue
                H = [adj[u] | ((S >> u & 1) << n) for u in range(n)] + [S]
                full = (1 << (n + 1)) - 1
                if completely_decomposable(H, full): nxt.add(canon(H, n + 1)); continue
                if len(vs) < 2 or min(pc(x) for x in H) < 2 or matching_cut(H, full) is not None: continue
                E = [(u, w) for u in range(n + 1) for w in range(u + 1, n + 1) if H[u] >> w & 1]
                if is_primitive(n + 1, E): pr.add(canon(H, n + 1))
        level = nxt; prim[n + 1] = pr
    return prim
t = time.time(); NC = 9
P = census(NC)
counts = [len(P[n]) for n in range(3, NC + 1)]
print("  primitive graphs on 3..%d vertices (new generation + canonical forms): %s (%.0fs)" % (NC, counts, time.time() - t))
assert counts == [1, 0, 1, 0, 1, 0, 4]
e9 = sorted(sum(map(pc, G)) // 2 for G in P[9]); print("  edges of the four 9-vertex primitive graphs:", e9)
assert e9 == [12, 12, 12, 13]
def nonregular_edges(G):
    n = len(G); full = (1 << n) - 1; bad = 0
    for u in range(n):
        for w in range(u + 1, n):
            if not G[u] >> w & 1: continue
            h = list(G); h[u] &= ~(1 << w); h[w] &= ~(1 << u)
            # a simple cutset of G-e avoiding x <=> a matching cut in which x has no neighbour across
            def cut_avoiding(x):
                for A in range(1, 1 << (n - 1)):            # vertex n-1 on side B
                    ok = True
                    for v in range(n):
                        inA = A >> v & 1
                        if pc(h[v] & (~A if inA else A) & full) > (0 if v == x else 1): ok = False; break
                    if ok: return True
                return False
            if not (cut_avoiding(u) and cut_avoiding(w)): bad += 1
    return bad
G913 = next(G for G in P[9] if sum(map(pc, G)) // 2 == 13)
nr = nonregular_edges(list(G913)); print("  the 9-vertex 13-edge primitive graph has %d non-regular edges (brute force)" % nr)
assert nr == 3
print("  [slow mode runs the C enumerator for n = 10..12, girth 5 to 13 and girth 6 to 17 vertices]")
if SLOW:
    src = os.path.join(tempfile.mkdtemp(prefix="v01_"), "prim.c"); open(src, "w").write(C_PRIM)
    exe = src[:-2]; subprocess.check_call(["cc", "-O2", "-o", exe, src])
    def runc(g, nmax):
        out = subprocess.run([exe, str(g), str(nmax)], capture_output=True, text=True).stdout
        return [l for l in out.splitlines()]
    t = time.time(); out = runc(3, 12)
    cnt = [int(l.split("primitive ")[1]) for l in out if l.startswith("n=")]
    print("  [slow] C census, primitive graphs on 2..12 vertices:", cnt, "(%.0fs)" % (time.time() - t))
    assert cnt == [0, 1, 0, 1, 0, 1, 0, 4, 2, 37, 242]
    pl = [l for l in out if "PRIM" in l]
    assert any("n=10 e=16 mindeg=3" in l for l in pl)
    assert [l for l in pl if "girth=5" in l] and all("n=12 e=18" in l for l in pl if "girth=5" in l)
    out = runc(5, 13); pl = [l for l in out if "PRIM" in l]
    print("  [slow] girth >= 5: %d on 12 vertices, %d on 13 vertices" % (sum("n=12" in l for l in pl), sum("n=13" in l for l in pl)))
    assert sum("n=12" in l for l in pl) == 1 and sum("n=13" in l for l in pl) == 5
    t = time.time(); out = runc(6, 17)
    cnt = [int(l.split("primitive ")[1]) for l in out if l.startswith("n=")]
    print("  [slow] girth >= 6: primitive graphs on 2..17 vertices:", cnt, "(%.0fs)" % (time.time() - t))
    assert sum(cnt) == 0

if SLOW:
    src = os.path.join(tempfile.mkdtemp(prefix="v01_"), "verify.c"); open(src, "w").write(C_VERIFY)
    exe = src[:-2]; subprocess.check_call(["cc", "-O2", "-o", exe, src]); t = time.time()
    out = subprocess.run([exe], input=G8_EDGELIST, capture_output=True, text=True).stdout
    print("  [slow] girth-8 subgraph of the GQ W(3) incidence graph:", " | ".join(out.split("\n")[:1] + [l for l in out.split("\n") if "PRIMITIVE" in l]), "(%.0fs)" % (time.time() - t))
    assert "girth=8" in out and "PRIMITIVE: yes" in out

# =====================================================================================================
print("== #24  1973_04: three collinear unit-spaced points in the simplicial lattice")
# basis v_1..v_m, |v_i| = 1, v_i.v_j = 1/2: Q(x) = sum x_i^2 + sum_{i<j} x_i x_j; unit vectors = roots
def Q(x): return sum(a * a for a in x) + sum(x[i] * x[j] for i in range(len(x)) for j in range(i + 1, len(x)))
for m in (2, 3, 4):
    R = [x for x in itertools.product(range(-2, 3), repeat=m) if Q(x) == 1]
    assert len(R) == m * (m + 1)
dirs3 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, -1, 0), (1, 0, -1), (0, 1, -1)]
print("  unit lattice vectors: m(m+1) = 6, 12, 20 for m = 2, 3, 4 (the roots e_i, e_i - e_j)")
def triples_box(dims, dirs, torus=False):
    pts = list(itertools.product(*[range(d) for d in dims])); idx = {p: i for i, p in enumerate(pts)}; T = set()
    for p in pts:
        for d in dirs:
            q = [tuple((p[k] + t * d[k]) % dims[k] if torus else p[k] + t * d[k] for k in range(len(p))) for t in range(3)]
            if all(x in idx for x in q):
                s = frozenset(idx[x] for x in q)
                if len(s) == 3: T.add(s)
    return pts, [tuple(s) for s in T]
def max_free(pts, T, lines):
    """branch and bound; `lines` = partition of the points into disjoint 3-point lines (<= 2 each)"""
    order = [p for L in lines for p in L]; lineof = {p: i for i, L in enumerate(lines) for p in L}
    by_last = {p: [] for p in order}; pos = {p: i for i, p in enumerate(order)}
    for t in T: by_last[max(t, key=lambda p: pos[p])].append(t)
    best = [0]
    def rec(i, S, cnt, used):
        if cnt > best[0]: best[0] = cnt
        if i == len(order): return
        # bound: 2 per untouched line, plus what is left in the current line
        L = lineof[order[i]]; left_in_L = sum(1 for p in lines[L] if pos[p] >= i)
        bound = cnt + min(2 - used.get(L, 0), left_in_L) + 2 * (len(lines) - L - 1)
        if bound <= best[0]: return
        p = order[i]
        if all(not all((q == p) or (q in S) for q in t) for t in by_last[p]):
            S.add(p); used[L] = used.get(L, 0) + 1
            rec(i + 1, S, cnt + 1, used)
            S.discard(p); used[L] -= 1
        rec(i + 1, S, cnt, used)
    rec(0, set(), 0, {})
    return best[0]
for dims, torus, expect in (((3, 3, 3), False, 16), ((3, 3, 3), True, 14), ((4, 4, 3), False, 28)):
    pts, T = triples_box(dims, dirs3, torus)
    idx = {p: i for i, p in enumerate(pts)}
    lines = [[idx[(a, b, c)] for c in range(3)] for a in range(dims[0]) for b in range(dims[1])]
    t = time.time(); v = max_free(list(range(len(pts))), T, lines)
    print("  %s %s: %d triples, largest K-free subset = %d  (%.1fs)" % ("x".join(map(str, dims)), "torus Z_3^3" if torus else "window", len(T), v, time.time() - t))
    assert v == expect
print("  => density <= 28/48 = 7/12 < 2/3 for every K-free subset of S_{m,n}, m >= 3 (averaging over windows);"
      " period-3 sets: at most 14/27")
# exact 2/3 would need E in Z_3^3 meeting every line of the 6 directions exactly once; E is the graph of a function
# f: Z_3^2 -> Z_3 (from the e_3 lines) -- all 3^9 functions tried
cnt = 0
for f in itertools.product(range(3), repeat=9):
    E = {(a, b, f[3 * a + b]) for a in range(3) for b in range(3)}
    ok = True
    for d in dirs3[:2] + dirs3[3:]:
        for p in itertools.product(range(3), repeat=3):
            if sum(tuple((p[k] + t * d[k]) % 3 for k in range(3)) in E for t in range(3)) != 1: ok = False; break
        if not ok: break
    cnt += ok
print("  functions Z_3^2 -> Z_3 whose graph meets every line of all 6 directions exactly once:", cnt); assert cnt == 0
# the m = 2 control: i - j != 0 mod 3 is K-free with density 2/3 (torus Z_3^2, 3 directions)
pts2, T2 = triples_box((3, 3), [(1, 0), (0, 1), (1, -1)], True)
S2 = {i for i, p in enumerate(pts2) if (p[0] - p[1]) % 3}
assert len(S2) == 6 and all(not set(t) <= S2 for t in T2)
# lower bounds: Q(x) mod 3 colouring (any m), and x1+2x2+3x3 mod 4 in {2,3} (m = 3)
for m in (3, 4, 5):
    R = [x for x in itertools.product(range(-1, 2), repeat=m) if Q(x) == 1]
    rng = random.Random(m); bad = 0
    for _ in range(3000):
        x = [rng.randint(-20, 20) for _ in range(m)]; d = rng.choice(R)
        c = [Q([x[k] + t * d[k] for k in range(m)]) % 3 for t in range(3)]
        bad += c[0] == c[1] == c[2]
    assert bad == 0
print("  Q(x) mod 3 is a 3-colouring with no monochromatic unit-spaced collinear triple (m=3,4,5; random tests;"
      " proof: Q(x+-d) = Q(x) +- t + 1, t = 2<x,d>, and 1+t = 1-t = 0 mod 3 is impossible) => density >= 1/3")
pts4, T4 = triples_box((4, 4, 4), dirs3, True)
S4 = {i for i, p in enumerate(pts4) if (p[0] + 2 * p[1] + 3 * p[2]) % 4 in (2, 3)}
assert len(S4) == 32 and all(not set(t) <= S4 for t in T4)
print("  x1+2x2+3x3 mod 4 in {2,3}: density 1/2, K-free (checked on Z_4^3)")

# =====================================================================================================
print("== #28  1973_02: monochromatic unit square from the 40 points (+-e_i +- e_j)/sqrt2 of E^5")
def config(d):
    P = []
    for i, j in itertools.combinations(range(d), 2):
        for si in (1, -1):
            for sj in (1, -1):
                v = [0] * d; v[i] = si; v[j] = sj; P.append(tuple(v))
    d2 = lambda a, b: sum((x - y) ** 2 for x, y in zip(a, b))
    sq = set()
    for a, c in itertools.combinations(range(len(P)), 2):
        if d2(P[a], P[c]) != 4: continue                       # diagonal (scaled by sqrt2: side^2 2, diagonal^2 4)
        mid = tuple(x + y for x, y in zip(P[a], P[c]))
        for b in range(len(P)):
            if b in (a, c) or d2(P[a], P[b]) != 2 or d2(P[b], P[c]) != 2: continue
            e = tuple(m - x for m, x in zip(mid, P[b]))
            if e in P:
                k = P.index(e)
                if d2(P[b], P[k]) == 4: sq.add(tuple(sorted((a, b, c, k))))
    return P, sorted(sq)
def two_colour(n, sq):
    """exhaustive: returns a colouring with no monochromatic square, or None.  Propagation: 3 of one colour
    forces the 4th.  Point 0 fixed to colour 0 (colour symmetry)."""
    at = [[] for _ in range(n)]
    for s in sq:
        for v in s: at[v].append(s)
    col = [-1] * n; nodes = [0]
    def assign(v, c, trail):
        stack = [(v, c)]
        while stack:
            v, c = stack.pop()
            if col[v] == c: continue
            if col[v] != -1: return False
            col[v] = c; trail.append(v)
            for s in at[v]:
                cs = [col[u] for u in s]
                if cs.count(c) == 4: return False
                if cs.count(c) == 3 and cs.count(-1) == 1:
                    stack.append((s[cs.index(-1)], 1 - c))
        return True
    def rec():
        nodes[0] += 1
        try: v = col.index(-1)
        except ValueError: return True
        for c in (0, 1):
            trail = []
            if assign(v, c, trail) and rec(): return True
            for u in trail: col[u] = -1
        return False
    trail = []
    ok = assign(0, 0, trail) and rec()
    return (list(col) if ok else None), nodes[0]
for d, expect in ((3, 6), (4, 72), (5, 300)):
    P, sq = config(d); t = time.time(); colouring, nodes = two_colour(len(P), sq)
    print("  E^%d: %d points, %d unit squares, 2-colourable without monochromatic square: %s (%d nodes, %.1fs)"
          % (d, len(P), len(sq), colouring is not None, nodes, time.time() - t))
    assert len(sq) == expect
    if colouring is not None:
        assert all(len({colouring[v] for v in s}) == 2 for s in sq)
    assert (colouring is None) == (d == 5)
P, sq = config(5)
assert all(abs(sum(x * x for x in p) - 2) == 0 for p in P)
print("  => R(unit square, 5, 2) true (subsumed by Toth 1996, E^5 -> any rectangle, as reported in 1997_04 Thm 11.1.4(g))")

# =====================================================================================================
print("== #8  1969_08: D4 points in the regular 4-simplex of edge n (unit minimum distance)")
# simplex: vertices n e_1..n e_4, n t (1,1,1,1), t = (1+sqrt5)/4 (edge n sqrt2); D4 = {x in Z^4: sum even}
# (minimum distance sqrt2).  x is in the closed simplex iff u = sum x - n >= 0 and, for each j,
# a_j = 20 x_j - 5u >= 0 and a_j^2 >= 5u^2 (exact integer test).
def inside(x, n):
    u = sum(x) - n
    return u >= 0 and all(20 * xj - 5 * u >= 0 and (20 * xj - 5 * u) ** 2 >= 5 * u * u for xj in x)
def count_D4(n, shift1=0):
    """shift1 = 1: the other coset (sum odd), i.e. D4 translated by e_1."""
    s5 = 5 ** 0.5; tot = 0
    for x1 in range(0, n + 1):
        for x2 in range(0, n + 1):
            for x3 in range(0, n + 1):
                P = x1 + x2 + x3
                L = max(0.0, 20 * (P - n) / (15 - s5)); Rr = 20 * min(x1, x2, x3) / (5 + s5)
                if L > Rr + 2: continue
                lo = max(0, math.floor(L) - 2); hi = math.floor(Rr) + 2
                while lo <= hi and not inside((x1, x2, x3, lo + n - P), n): lo += 1
                while hi >= lo and not inside((x1, x2, x3, hi + n - P), n): hi -= 1
                if lo > hi: continue
                # u must satisfy u + n = sum x == shift1 (mod 2)
                want = (shift1 - n) % 2
                a = lo + ((want - lo) % 2)
                if a <= hi: tot += (hi - a) // 2 + 1
    return tot
def brute(n, shift1=0):
    return sum(1 for x in itertools.product(range(0, n + 1), repeat=4) if sum(x) % 2 == shift1 and inside(x, n))
for n in (4, 7, 10):
    assert count_D4(n) == brute(n) and count_D4(n, 1) == brute(n, 1)
print("  interval counting agrees with brute force for n = 4, 7, 10")
t = time.time()
for n, sh in ((67, 1), (68, 0), (96, 0), (100, 0)):
    c = count_D4(n, sh); b = math.comb(n + 4, 4)
    print("  n=%3d coset %d: D4 points %8d   C(n+4,4) = %8d   difference %+d" % (n, sh, c, b, c - b))
    if n >= 68: assert c > b
print("  (%.0fs)  => rho(T_n^(4)) > C(n+4,4) already at n = 68 (axis-aligned D4); the reader's n = 96, 100 hold a fortiori"
      % (time.time() - t))

# =====================================================================================================
print("== #60  1980_09: two integral double stars with the same eigenvalue a")
def mn_of(a, b):
    s = a * a + b * b - 1; disc = s * s - 4 * a * a * b * b
    if disc < 0: return None
    r = isqrt(disc)
    if r * r != disc or (s + r) % 2: return None
    return (s - r) // 2, (s + r) // 2
for a, b in ((332640, 332695), (332640, 333217)):
    m, n = mn_of(a, b)
    assert m + n + 1 == a * a + b * b and m * n == a * a * b * b and m != n
    print("  a=%d b=%d: S_{m,n} with m=%d, n=%d; x^2-(m+n+1)x+mn = (x-a^2)(x-b^2)" % (a, b, m, n))
# double-star spectrum, exactly, on small cases: characteristic polynomial = x^(m+n-2) (x^4 - (m+n+1)x^2 + mn)
def charpoly_det(M):
    """Faddeev-LeVerrier with Fractions; returns coefficients of det(xI - M), highest first"""
    n = len(M); I = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    c = [Fraction(1)]; Mk = [row[:] for row in I]
    for k in range(1, n + 1):
        AM = [[sum(Fraction(M[i][l]) * Mk[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        ck = -sum(AM[i][i] for i in range(n)) / k; c.append(ck)
        Mk = [[AM[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return c
for m_, n_ in ((3, 48), (2, 5), (4, 4)):
    N = m_ + n_ + 2; M = [[0] * N for _ in range(N)]
    def e(u, v): M[u][v] = M[v][u] = 1
    e(0, 1)
    for k in range(m_): e(0, 2 + k)
    for k in range(n_): e(1, 2 + m_ + k)
    cp = charpoly_det(M); want = [0] * (N + 1); want[0] = 1; want[2] = -(m_ + n_ + 1); want[4] = m_ * n_
    assert cp == want
print("  double-star characteristic polynomial x^(m+n-2)(x^4-(m+n+1)x^2+mn) confirmed exactly on 3 small cases")
# (A^2-1)(B^2-1)=C^2, A=b-a, B=b+a: completeness of {T_i(x)} by brute force for A, B <= 1200
def cheb_values(x, limit):
    out = [1, x]
    while True:
        nx = 2 * x * out[-1] - out[-2]
        if nx > limit: return out
        out.append(nx)
LIM = 1200
gen = set()
for x in range(2, LIM + 1):
    vals = cheb_values(x, LIM)
    for A in vals:
        for B in vals:
            if 1 < A < B: gen.add((A, B))
bf = {(A, B) for A in range(2, LIM + 1) for B in range(A + 1, LIM + 1)
      if isqrt((A * A - 1) * (B * B - 1)) ** 2 == (A * A - 1) * (B * B - 1)}
assert bf == gen
print("  every solution with 2 <= A < B <= %d is (T_i(x), T_j(x)) (brute force: %d solutions)" % (LIM, len(bf)))
# all non-trivial solutions (A >= 2, i.e. excluding the family b = a+1 / m = n) with b <= 10^12, grouped by a
BMAX = 10 ** 12; t = time.time(); by_a = {}; nsol = 0
x = 2
while 2 * x * x - 1 <= 2 * BMAX:
    vals = cheb_values(x, 2 * BMAX + 1)
    for i in range(1, len(vals)):
        for j in range(i + 1, len(vals)):
            A, B = vals[i], vals[j]
            if (A + B) % 2 or (A + B) // 2 > BMAX: continue
            a, b = (B - A) // 2, (A + B) // 2
            if mn_of(a, b) is None: continue
            s = by_a.setdefault(a, set())
            if b not in s: s.add(b); nsol += 1
    x += 1
coll = {a: sorted(s) for a, s in by_a.items() if len(s) > 1}
print("  solutions with b <= 10^12: %d; values of a with two b's: %s (%.0fs)" % (nsol, coll, time.time() - t))
assert coll == {332640: [332695, 333217]}

# =====================================================================================================
print("== #39 / #50  1976_04 canonical form, 1971_05 reduction, 1978_12 Fact 1")
def random_tree(n, rng):
    par = [-1] + [rng.randrange(i) for i in range(1, n)]
    return par
def tree_dist(par):
    n = len(par); adj = [[] for _ in range(n)]
    for v in range(1, n): adj[v].append(par[v]); adj[par[v]].append(v)
    D = []
    for s in range(n):
        d = [-1] * n; d[s] = 0; q = [s]
        for u in q:
            for w in adj[u]:
                if d[w] < 0: d[w] = d[u] + 1; q.append(w)
        D.append(d)
    return D
def matmul(A, B): return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def transpose(A): return [list(r) for r in zip(*A)]
def det_frac(M):
    M = [[Fraction(x) for x in r] for r in M]; n = len(M); d = Fraction(1)
    for i in range(n):
        p = next((r for r in range(i, n) if M[r][i] != 0), None)
        if p is None: return Fraction(0)
        if p != i: M[i], M[p] = M[p], M[i]; d = -d
        d *= M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            for c in range(i, n): M[r][c] -= f * M[i][c]
    return d
def inertia(M):
    """signature of a symmetric rational matrix by symmetric Gaussian elimination (LDL^T with pivoting on 2x2 if needed)"""
    M = [[Fraction(x) for x in r] for r in M]; pos = neg = 0
    while M:
        n = len(M)
        k = next((i for i in range(n) if M[i][i] != 0), None)
        if k is None:
            pr = next(((i, j) for i in range(n) for j in range(n) if M[i][j] != 0), None)
            if pr is None: break
            i, j = pr                                   # make a non-zero diagonal: row/col i += row/col j
            for c in range(n): M[i][c] += M[j][c]
            for r in range(n): M[r][i] += M[r][j]
            continue
        p = M[k][k]; pos += p > 0; neg += p < 0
        M = [[M[r][c] - M[r][k] * M[k][c] / p for c in range(n) if c != k] for r in range(n) if r != k]
    return pos, neg
rng = random.Random(1976)
for trial in range(40):
    n = rng.randint(2, 11); par = random_tree(n, rng); D = tree_dist(par)
    L = [[int(j == 0) for j in range(n)]] + [[int(j == v) - int(j == par[v]) for j in range(n)] for v in range(1, n)]
    Dstar = [[0] + [1] * (n - 1)] + [[1] + [-2 * int(i == j) for j in range(1, n)] for i in range(1, n)]
    assert matmul(matmul(L, D), transpose(L)) == Dstar                       # L D L^t = D*  (exact)
    for xv in (0, 1, -3):
        DxI = [[D[i][j] - xv * int(i == j) for j in range(n)] for i in range(n)]
        LLt = matmul(L, transpose(L))
        assert matmul(matmul(L, DxI), transpose(L)) == [[Dstar[i][j] - xv * LLt[i][j] for j in range(n)] for i in range(n)]
    assert det_frac(L) in (1, -1)
    assert det_frac(D) == (-1) ** (n - 1) * (n - 1) * 2 ** (n - 2)       # Graham-Pollak
    assert inertia(D) == (1, n - 1)                                        # one positive, n-1 negative
    for _ in range(5):                                                     # negative type, explicit cut form
        xs = [rng.randint(-5, 5) for _ in range(n)]; xs[0] -= sum(xs)
        q = sum(D[i][j] * xs[i] * xs[j] for i in range(n) for j in range(n))
        # subtree sums y_v = sum of x over the subtree of v (v != root)
        order = []; ch = [[] for _ in range(n)]
        for v in range(1, n): ch[par[v]].append(v)
        st = [0]
        while st: u = st.pop(); order.append(u); st += ch[u]
        sub = list(xs)
        for u in reversed(order):
            if u: sub[par[u]] += sub[u]
        assert q == -2 * sum(sub[v] ** 2 for v in range(1, n))
print("  40 random trees: L(D-xI)L^t = D* - xLL^t exactly; det D = (-1)^(n-1)(n-1)2^(n-2); inertia (1, n-1);"
      " sum d_ij x_i x_j = -2 sum_e (subtree sum)^2 when sum x = 0")
print("  (the x = 0 case is the symmetric row/column reduction to D* printed in 1971_05, p.2510)")

print("ALL V-01 CHECKS PASSED (%.0fs%s)" % (time.time() - T0, ", slow mode" if SLOW else ""))
