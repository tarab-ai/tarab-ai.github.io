/* Line drawings computed from each paper's mathematics. Each <div data-fig="ID" data-size="big|thumb"> gets its SVG. */
(function(){
const sqfree=n=>{for(let p=2;p*p<=n;p++)if(n%(p*p)===0)return false;return true};
const loseD=(()=>{const N=1500,L=[false,true];for(let n=2;n<=N;n++){let w=false;for(let k=2;k*k<n;k++)if(n%(k*k)===0&&L[n-k*k]){w=true;break}L[n]=!w}return L})();
const loseG=(()=>{const L=[false];for(let n=1;n<=320;n++){let w=false;for(let d=2;d<n&&!w;d++)if(n%d===0){if(n-d>=1&&L[n-d])w=true;if(n-2*d>=1&&L[n-2*d])w=true}L[n]=!w}return L})();
const loseP=(()=>{const L=[];for(let x=1;x<=200;x++){if(!sqfree(x))continue;let w=false;for(let t=1;t<x;t*=2)if(sqfree(x-t)&&L[x-t])w=true;L[x]=!w}return L})();
const phi2=(3-Math.sqrt(5))/2;
const frac=x=>x-Math.floor(x);
const f=x=>+x.toFixed(2);

function figD(big){const cols=big?72:24,rows=big?20:16,s=10,W=cols*s,H=rows*s;let o='';
 for(let r=0;r<rows;r++)for(let c=0;c<cols;c++){const n=r*cols+c+1,x=c*s+5,y=r*s+5;o+=loseD[n]?`<circle class="d" cx="${x}" cy="${y}" r="1.7"/>`:`<circle class="o" cx="${x}" cy="${y}" r="1.5"/>`}
 return `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Losing positions of game D">${o}</svg>`}

function figG(big){const S=big?300:150,c=S/2,Rm=S/2-(big?24:6),N=big?300:180;let o='';
 for(let i=0;i<6;i++){const a=2*Math.PI*i/6-Math.PI/2;o+=`<line class="f" x1="${c}" y1="${c}" x2="${f(c+Rm*Math.cos(a))}" y2="${f(c+Rm*Math.sin(a))}"/>`;
  if(big)o+=`<text x="${f(c+(Rm+13)*Math.cos(a))}" y="${f(c+(Rm+13)*Math.sin(a)+4)}" text-anchor="middle">${i}</text>`}
 for(let n=1;n<=N;n++){const a=2*Math.PI*(n%6)/6-Math.PI/2+n*0.0009,r=6+(Rm-6)*n/N,x=f(c+r*Math.cos(a)),y=f(c+r*Math.sin(a));
  o+=loseG[n]?`<circle class="d" cx="${x}" cy="${y}" r="${big?2.2:1.8}"/>`:`<circle class="o" cx="${x}" cy="${y}" r="${big?1.4:1.1}"/>`}
 return `<svg viewBox="0 0 ${S} ${S}" role="img" aria-label="Losing positions of game G by residue mod 6">${o}</svg>`}

function figF(big){const S=big?300:150,c=S/2,Rr=S/2-(big?30:12),N=big?89:55;let o=`<circle class="f" cx="${c}" cy="${c}" r="${Rr}"/>`;
 const pt=(t,r)=>[f(c+r*Math.sin(2*Math.PI*t)),f(c-r*Math.cos(2*Math.PI*t))];
 const [x1,y1]=pt(0,Rr),[x2,y2]=pt(phi2,Rr);o+=`<path class="l" style="stroke-width:2.2" d="M${x1} ${y1}A${Rr} ${Rr} 0 0 1 ${x2} ${y2}"/>`;
 for(let n=0;n<N;n++){const t=frac(n*phi2),[x,y]=pt(t,Rr),[xi,yi]=pt(t,Rr-(big?9:5));o+=`<line class="${t<phi2?'l':'f'}" x1="${x}" y1="${y}" x2="${xi}" y2="${yi}"/>`;
  if(big&&n<=8){const [xt,yt]=pt(t,Rr+15);o+=`<text x="${xt}" y="${yt+4}" text-anchor="middle">${n}</text>`}}
 if(big){const [xa,ya]=pt(phi2/2,Rr-26);o+=`<text x="${xa}" y="${ya+4}" text-anchor="middle">S</text>`}
 return `<svg viewBox="0 0 ${S} ${S}" role="img" aria-label="Rotation by phi to the minus two on the circle">${o}</svg>`}

function figC(big){const k=13,w=k+6,m=Math.floor(3*w/7),a=8,per=big?3:2,cell=big?12:6.6,n=w*per,W=n*cell,top=big?58:8,H=top+cell+(big?26:6);
 let o='';const inS=x=>((a*x)%w+w)%w<m;
 for(let i=0;i<n;i++){const x=i*cell;o+=`<rect class="${inS(i)?'d':'o'}" x="${f(x+.6)}" y="${top}" width="${f(cell-1.2)}" height="${cell}"/>`}
 for(let p=0;p<=per;p++)o+=`<line class="f" x1="${p*w*cell}" y1="${top-4}" x2="${p*w*cell}" y2="${top+cell+4}"/>`;
 if(big){const s0=[...Array(w).keys()].find(i=>inS(i)),cx=i=>f(i*cell+cell/2);
  for(const d of [1,k,k+5]){const x0=cx(s0),x1=cx(s0+d),h=Math.min(50,8+d*2.4);o+=`<path class="a" d="M${x0} ${top-2}C${x0} ${top-2-h} ${x1} ${top-2-h} ${x1} ${top-2}"/>`;o+=`<text x="${f((+x0+ +x1)/2)}" y="${f(top-2-h*.75-4)}" text-anchor="middle">${d}</text>`}
  o+=`<text x="0" y="${top+cell+20}">period ${w}: ${m} of ${w} cells</text>`}
 return `<svg viewBox="0 0 ${f(W)} ${H}" role="img" aria-label="A periodic independent set for k equal to 13">${o}</svg>`}

function figP(big){const X=big?64:40,sp=big?11:3.6,base=big?118:52,W=X*sp+8;let o=`<line class="f" x1="2" y1="${base}" x2="${f(W-2)}" y2="${base}"/>`;const cx=x=>f(4+(x-1)*sp);
 const from=big?61:31;for(let t=1;t<from;t*=2){const y=from-t;if(!sqfree(y))continue;const r=(from-y)*sp/2,mx=(+cx(from)+ +cx(y))/2;o+=`<path class="a" d="M${cx(from)} ${base}A${f(r)} ${f(Math.min(r,base-8))} 0 0 0 ${cx(y)} ${base}"/>`}
 for(let x=1;x<=X;x++){if(!sqfree(x))continue;o+=loseP[x]?`<circle class="d" cx="${cx(x)}" cy="${base}" r="${big?3:1.6}"/>`:`<circle class="o" style="stroke:var(--ink)" cx="${cx(x)}" cy="${base}" r="${big?2.6:1.3}"/>`}
 if(big)for(const x of [1,16,32,48,61])o+=`<text x="${cx(x)}" y="${base+20}" text-anchor="middle">${x}</text>`;
 return `<svg viewBox="0 0 ${f(W)} ${base+(big?26:6)}" role="img" aria-label="Squarefree numbers with power-of-two moves">${o}</svg>`}

function figE(big){/* sigma(rho): smallest positive zero of D(s)=sum_m (-1)^m cosh(s m h) sech^5(m h/2), h=ln rho; sigma=1 at rho_c */
 const D=(s,h)=>{let v=1;for(let m=1;m<600;m++){const t=Math.cosh(s*m*h)/Math.pow(Math.cosh(m*h/2),5);if(!isFinite(t)||t<1e-17&&m>5)break;v+=2*(m%2?-t:t)}return v};
 const sig=r=>{const h=Math.log(r);let a=0.005,fa=D(a,h);for(let b=0.01;b<2.45;b+=0.005){const fb=D(b,h);if(fa*fb<=0){let lo=a,hi=b;for(let i=0;i<50;i++){const mid=(lo+hi)/2;if(D(lo,h)*D(mid,h)<=0)hi=mid;else lo=mid}return (lo+hi)/2}a=b;fa=fb}return NaN};
 const W=big?600:150,H=big?300:150,l=big?46:6,rr=big?14:6,t=big?14:6,bt=big?40:6,x0=Math.log(1.5),x1=Math.log(64),y0=0.4,y1=1.8;
 const X=r=>f(l+(Math.log(r)-x0)/(x1-x0)*(W-l-rr)),Y=s=>f(H-bt-(s-y0)/(y1-y0)*(H-t-bt));
 let pts=[];for(let i=0;i<=(big?160:60);i++){const r=Math.exp(x0+(x1-x0)*i/(big?160:60));pts.push(`${X(r)},${Y(sig(r))}`)}
 const rc=5.066239085584132;let o=`<line class="f" x1="${l}" y1="${Y(1)}" x2="${W-rr}" y2="${Y(1)}"/><line class="f" x1="${X(rc)}" y1="${t}" x2="${X(rc)}" y2="${H-bt}"/>`;
 o+=`<polyline class="a" fill="none" points="${pts.join(' ')}"/><circle class="d" cx="${X(rc)}" cy="${Y(1)}" r="${big?3.5:2.5}"/>`;
 if(big){o+=`<line class="f" x1="${l}" y1="${H-bt}" x2="${W-rr}" y2="${H-bt}"/>`;for(const r of [2,4,8,16,32,64])o+=`<text x="${X(r)}" y="${H-bt+18}" text-anchor="middle">${r}</text>`;
  for(const s of [0.5,1,1.5])o+=`<text x="${l-8}" y="${f(+Y(s)+4)}" text-anchor="end">${s}</text>`;
  o+=`<text x="${f(+X(rc)+6)}" y="${f(+Y(1)+16)}">ρ<tspan font-size="9" dy="3">c</tspan><tspan dy="-3"> = 5.0662</tspan></text><text x="${f((l+W-rr)/2)}" y="${H-4}" text-anchor="middle">ratio ρ (log scale)</text><text x="${l+6}" y="${t+12}">σ(ρ)</text>`}
 return `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="The exponent sigma of the alternating mode against the ratio rho">${o}</svg>`}

function figK(big){const P=big?[1,3]:[3],pw=big?230:150,gap=big?40:0,H=big?130:90,A=big?26:22,c=big?58:45;let o='';
 const pts=(T,s,x0)=>{const a=[];for(let i=0;i<=120;i++){const t=i/120;a.push([x0+10+t*(pw-20),c+s*A*Math.cos(Math.PI*T*t)])}return a};
 const path=a=>'M'+a.map(p=>f(p[0])+' '+f(p[1])).join('L');
 P.forEach((T,q)=>{const x0=q*(pw+gap),s1=pts(T,1,x0),s2=pts(T,-1,x0);o+=`<path class="l" d="${path(s1)}"/><path class="l" d="${path(s2)}"/>`;
  for(let m=0;m<T;m++){const i0=Math.round(120*(m+.5)/T),seg=(m%2===0?s1:s2).slice(Math.max(0,i0-9),i0+10);
   o+=`<path d="${path(seg)}" style="fill:none;stroke:var(--bg);stroke-width:7"/><path class="l" d="${path(seg)}"/>`}
  const xl=x0+10,xr=x0+pw-10,yT=c-A,yB=c+A,R=big?40:30;
  o+=`<path class="f" d="M${f(xl)} ${f(c+A)}C${f(xl-R)} ${f(yB+R)} ${f(xr+R)} ${f(yB+R)} ${f(xr)} ${f(c+A)}"/>`;
  o+=`<path class="f" d="M${f(xl)} ${f(c-A)}C${f(xl-R)} ${f(yT-R)} ${f(xr+R)} ${f(yT-R)} ${f(xr)} ${f(c-A)}"/>`;
  if(big)o+=`<text x="${f(x0+pw/2)}" y="${H-4}" text-anchor="middle">T = +${T}: ${T===1?'unknotted':'trefoil'}</text>`});
 if(big)o+=`<text x="${f(pw+gap/2)}" y="${c+4}" text-anchor="middle">→</text>`;
 const W=P.length*pw+(P.length-1)*gap;return `<svg viewBox="-20 -14 ${W+40} ${H+18}" role="img" aria-label="Two-strand closure with one and three half-twists">${o}</svg>`}
function figL(big){/* layer 0 of the fan mesh of Theorem 2: gamma=6, fans (2,10), offset -1, N0=4; segment triangles in the link colour, fans faint; vertical scale compressed */
 const g=6,m=[2,10],s=-1,N0=4,p=m.length,W=big?600:150,H=big?170:150,top=big?24:20,bot=big?(H-30):(H-20);
 const c={};let acc=s;for(let k=0;k<N0+p;k++){acc+=m[k%p];c[k]=acc}c[-1]=c[p-1]-p*g;
 const X=x=>f(4+x*(W-8)),C=k=>[X(k/N0),top],F=j=>[X(j/(N0*g)),bot];
 const tri=(a,b,d,cls)=>`<path class="${cls}" d="M${a[0]} ${a[1]}L${b[0]} ${b[1]}L${d[0]} ${d[1]}Z"/>`;
 let o='';
 for(let k=0;k<=N0;k++)for(let j=c[k-1];j<c[k];j++){const a=C(k),b=F(Math.max(0,Math.min(N0*g,j))),d=F(Math.max(0,Math.min(N0*g,j+1)));if(b[0]!==d[0])o+=tri(a,b,d,'f')}
 for(let k=0;k<N0;k++)o+=tri(C(k),C(k+1),F(c[k]),'a');
 for(let k=0;k<=N0;k++){const a=C(k);o+=`<circle class="d" cx="${a[0]}" cy="${a[1]}" r="${big?3:2}"/>`}
 if(big)o+=`<text x="${f(W/2)}" y="${top-8}" text-anchor="middle">line 0</text><text x="${f(W/2)}" y="${bot+20}" text-anchor="middle">line 1: six times as many nodes</text>`;
 return `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="One layer of the fan mesh: coarse nodes alternately carry fans of 2 and 10 triangles">${o}</svg>`}

/* four papers of 2026-12-11: figA (almagest-error-frames), figM (millikan-table-xx), figT (thomas-fermi-first-break), figS (eclipse-1919-plates) */
function figA(big){const W=big?560:160,H=big?220:110,p=big?36:6,X=l=>f(p+(W-2*p)*l/360),Y=v=>f(H/2-v*(H/2-p)/0.5);
 const h=(c,l)=>c[0]+c[1]*Math.cos(l*Math.PI/180)+c[2]*Math.sin(l*Math.PI/180);
 const lon=[-0.131,0.245,0.067],lat=[0.004,0.172,-0.141];let a='',b='';
 for(let l=0;l<=360;l+=3){a+=(l?'L':'M')+X(l)+' '+Y(h(lon,l));b+=(l?'L':'M')+X(l)+' '+Y(h(lat,l))}
 let o=`<line class="f" x1="${p}" y1="${Y(0)}" x2="${W-p}" y2="${Y(0)}"/><path class="l" style="fill:none;stroke-width:2" d="${a}"/><path class="a" style="fill:none" d="${b}"/>`;
 if(big){for(const l of [0,90,180,270,360])o+=`<text x="${X(l)}" y="${H-8}" text-anchor="middle">${l}°</text>`;o+=`<text x="${p}" y="${p-12}">longitude error (solid), latitude error (thin), degrees, against longitude</text>`}
 return `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="First harmonics of the Almagest errors in longitude">${o}</svg>`}
function figM(big){const D=[0.101, 0.002, 0.006, -0.004, 0.101, -0.001, 0.102, 0.003, -0.002, 0.008, 0.003, 0.007, 0.002, 0.004, 0.073, 0.015, -0.072, 0.003, -0.021, 0.007, 0.003, 0.001, 0.006, 0.002, 0.018, 0.006, 0.005, 0.001, 0.005, 0.005, 0.008, 0.005, 0.006, -0.002, 0.009, 0.007, 0.007, 0.012, 0.006, 0.01, 0.012, 0.006, 0.01, 0.016, 0.014, 0.008, 0.016, 0.014, 0.018, 0.022, 0.015, 0.018, 0.017, -0.078, 0.013, 0.021, 0.022, 0.021],W=big?560:160,H=big?200:110,p=big?30:6,X=i=>f(p+(W-2*p)*i/57),Y=v=>f(H/2-v*(H/2-p)/0.12);
 const mark=new Set([0,4,6,14,16]);let o=`<line class="f" x1="${p}" y1="${Y(0)}" x2="${W-p}" y2="${Y(0)}"/>`;
 D.forEach((v,i)=>{o+=`<line class="f" x1="${X(i)}" y1="${Y(0)}" x2="${X(i)}" y2="${Y(v)}"/>`+(mark.has(i)?`<circle class="d" cx="${X(i)}" cy="${Y(v)}" r="${big?3:2}"/>`:`<circle class="o" cx="${X(i)}" cy="${Y(v)}" r="${big?2:1.3}"/>`)});
 if(big)o+=`<text x="${p}" y="${H-6}">printed e^(2/3) minus e1^(2/3) − 61.13·b/pa, drops 1 to 58; filled: rows 1, 5, 7, 15, 17</text>`;
 return `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Departures of Millikan's last column from the subtraction rule">${o}</svg>`}
function figT(big){const k0=1.658653,s=(Math.sqrt(73)-7)/2,T=0.063053,W=big?560:160,H=big?220:110,p=big?36:6,X=n=>f(p+(W-2*p)*(n-1)/29),Y=v=>f(H-p-v*(H-2*p)/0.04);
 const pts=[[5,0.01517],[10,0.01003],[11,0.00945],[20,0.00643],[30,0.00491]];let a='',c='';
 for(let n=1;n<=30;n+=0.25){const z=(n+0.25)/k0;a+=(n>1?'L':'M')+X(n)+' '+Y(T*Math.pow(z,-s)-0.0335/z);c+=(n>1?'L':'M')+X(n)+' '+Y(T*Math.pow(z,-s))}
 let o=`<line class="f" x1="${p}" y1="${Y(0)}" x2="${W-p}" y2="${Y(0)}"/><path class="a" style="fill:none" d="${c}"/><path class="l" style="fill:none;stroke-width:2" d="${a}"/>`;
 for(const [n,v] of pts)o+=`<circle class="d" cx="${X(n)}" cy="${Y(v)}" r="${big?3.2:2}"/>`;
 if(big)o+=`<text x="${p}" y="${p-14}">κ(0)Z^(1/3) − (n + 1/4) for the ns thresholds (dots); T_s Z^(−σ/3) (thin), with −0.0335 Z^(−1/3) (solid)</text>`;
 return `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Excess of the s thresholds over n plus one quarter">${o}</svg>`}
function figS(big){const P=[1.943,1.442,1.541,1.666],L=[2.060,1.635,1.591,1.692],nm=['X-G1','X-H1','W-D1','W-I2'],W=big?560:160,H=big?220:110,p=big?40:8,X=i=>f(p+(W-2*p)*(i+0.5)/4),Y=v=>f(H-p-(v-1.3)*(H-2*p)/0.9);
 let o=`<line class="a" x1="${p}" y1="${Y(1.75)}" x2="${W-p}" y2="${Y(1.75)}"/>`;
 P.forEach((v,i)=>{o+=`<line class="l" x1="${X(i)}" y1="${Y(v)}" x2="${X(i)}" y2="${Y(L[i])}"/><circle class="o" cx="${X(i)}" cy="${Y(v)}" r="${big?3.5:2.2}"/><circle class="d" cx="${X(i)}" cy="${Y(L[i])}" r="${big?3.5:2.2}"/>`;if(big)o+=`<text x="${X(i)}" y="${H-10}" text-anchor="middle">${nm[i]}</text>`});
 if(big)o+=`<text x="${p}" y="${Y(1.75)-6}">1.75″</text><text x="${p}" y="${p-16}">Principe limb values: printed orientations (open), least-squares orientations (filled)</text>`;
 return `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Principe limb values with printed and least-squares orientations">${o}</svg>`}
function figR(big){/* most squares in N consecutive terms: 24n+1 (solid) and the better of 120n+1, 120n+49 (thin), both computed here from the square roots modulo q */
 const M=big?210:96,W=big?560:160,H=big?220:110,p=big?36:6,top=big?24:16,X=n=>f(p+(W-2*p)*(n-1)/(M-1)),Y=v=>f(H-p-v*(H-2*p)/top);
 const least=(q,as)=>{const L=[0,1];for(const a of as){const r=[];for(let x=1;x<6*q+200;x++)if(x*x%q===a)r.push(x);
   for(let i=0;i<r.length&&r[i]<q;i++)for(let m=i+1;m<r.length;m++){const c=m-i+1,N=(r[m]*r[m]-r[i]*r[i])/q+1;if(N>M)break;if(!L[c]||N<L[c])L[c]=N}}return L};
 const stairs=L=>{let d='',v=0,c=1;for(let N=1;N<=M;N++){while(L[c+1]&&L[c+1]<=N)c++;if(N===1)d='M'+X(1)+' '+Y(c);else d+='L'+X(N)+' '+Y(v)+'L'+X(N)+' '+Y(c);v=c}return d};
 let o=`<line class="f" x1="${p}" y1="${Y(0)}" x2="${W-p}" y2="${Y(0)}"/><path class="a" style="fill:none" d="${stairs(least(120,[1,49]))}"/><path class="l" style="fill:none;stroke-width:${big?2:1.4}" d="${stairs(least(24,[1]))}"/>`;
 if(big){for(const n of [50,100,150,200])o+=`<text x="${X(n)}" y="${H-p+16}" text-anchor="middle">${n}</text>`;
  o+=`<text x="${p}" y="${p-14}">Squares among N consecutive terms: 24n + 1 (solid) and the best with difference 120 (thin)</text>`}
 return `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Number of squares in N consecutive terms of 24n+1 and of the best progression with difference 120">${o}</svg>`}
function figN(big){/* 59:29: residues k mod 59 on a circle, chord k -> 3k (conjugation by n sends y^k to y^(3k)); filled: squares mod 59 (y^k in 59A), open: non-squares (59B) */
 const S=big?320:150,c=S/2,R=S/2-(big?22:8),P=k=>[f(c+R*Math.sin(2*Math.PI*k/59)),f(c-R*Math.cos(2*Math.PI*k/59))],sq=new Set();for(let x=1;x<59;x++)sq.add(x*x%59);
 let o='';for(let k=1;k<59;k++){const [x1,y1]=P(k),[x2,y2]=P(3*k%59);o+=`<line class="${sq.has(k)?'l':'a'}" x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}"/>`}
 for(let k=0;k<59;k++){const [x,y]=P(k);o+=k===0?`<circle class="o" cx="${x}" cy="${y}" r="${big?3.6:2.2}"/>`:sq.has(k)?`<circle class="d" cx="${x}" cy="${y}" r="${big?2.6:1.6}"/>`:`<circle class="o" cx="${x}" cy="${y}" r="${big?2.2:1.4}"/>`}
 if(big)o+=`<text x="${c}" y="${f(c-R-8)}" text-anchor="middle">0</text>`;
 return `<svg viewBox="0 0 ${S} ${S}" role="img" aria-label="The residues modulo 59 joined k to 3k, squares filled">${o}</svg>`}
function figJ(big){/* game 49/20, 9/98, 10/21, 28 on exponents of (2,3,5,7), run from 49: exponent of 7 per step; dots at 4*7^(3e) */
 const F=[[-2,0,-1,2],[-1,2,0,-2],[1,-1,1,-1],[2,0,0,1]],steps=big?4200:1250;let v=[0,0,0,2];const y=[],hit=[];
 for(let s=0;s<=steps;s++){y.push(v[3]);if(v[0]===2&&v[1]===0&&v[2]===0&&v[3]>0&&v[3]%3===0&&(!hit.length||hit[hit.length-1][1]!==v[3]))hit.push([s,v[3]]);
  for(const d of F){if(d.every((x,i)=>v[i]+x>=0)){v=v.map((x,i)=>x+d[i]);break}}}
 const W=big?560:160,H=big?220:110,p=big?30:6,M=Math.max(...y),X=s=>f(p+(W-2*p)*s/steps),Y=e=>f(H-p-(H-2*p)*e/M);
 let o=`<line class="f" x1="${p}" y1="${H-p}" x2="${W-p}" y2="${H-p}"/>`,pts='';const st=big?2:5;for(let s=0;s<=steps;s+=st)pts+=`${X(s)},${Y(y[s])} `;
 o+=`<polyline class="l" fill="none" points="${pts}"/>`;for(const [s,e] of hit)o+=`<circle class="d" cx="${X(s)}" cy="${Y(e)}" r="${big?2.6:1.6}"/>`;
 if(big)for(const [s,e] of hit.slice(-4))o+=`<text x="${X(s)}" y="${f(Y(e)-7)}" text-anchor="middle">${e/3}</text>`;
 return `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Exponent of 7 in the Josephus game, with dots at the Josephus numbers">${o}</svg>`}
function figZ(big){/* eight points with no convex pentagon: G(p) by brute force over subsets, every convex quadrilateral drawn faint, sum of 2^(1-G(p)) printed */
 const P=[[0,40],[3,13],[15,34],[17,22],[22,35],[31,40],[40,28],[60,21]],n=P.length,cr=(o,a,b)=>(a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0]);
 const inTri=(d,a,b,c)=>{const s=[cr(a,b,d)>0,cr(b,c,d)>0,cr(c,a,d)>0];return s[0]===s[1]&&s[1]===s[2]};
 const conv=I=>I.every(d=>{const R=I.filter(x=>x!==d);for(let i=0;i<R.length;i++)for(let j=i+1;j<R.length;j++)for(let k=j+1;k<R.length;k++)if(inTri(P[d],P[R[i]],P[R[j]],P[R[k]]))return false;return true});
 const G=Array(n).fill(1),quads=[];for(let m=1;m<1<<n;m++){const I=[];for(let i=0;i<n;i++)if(m>>i&1)I.push(i);if(I.length<3||conv(I)){for(const i of I)G[i]=Math.max(G[i],I.length);if(I.length===4)quads.push(I)}}
 const W=big?560:160,H=big?240:110,p=big?24:8,sx=(W-2*p)/60,sy=(H-2*p)/40,X=x=>f(p+x*sx),Y=y=>f(H-p-y*sy);
 let o='';for(const I of quads){const c=I.map(i=>P[i]),mx=c.reduce((a,q)=>a+q[0],0)/4,my=c.reduce((a,q)=>a+q[1],0)/4;c.sort((a,b)=>Math.atan2(a[1]-my,a[0]-mx)-Math.atan2(b[1]-my,b[0]-mx));o+=`<polygon class="f" points="${c.map(q=>X(q[0])+','+Y(q[1])).join(' ')}"/>`}
 for(let i=0;i<n;i++)o+=`<circle class="d" cx="${X(P[i][0])}" cy="${Y(P[i][1])}" r="${big?3.4:2}"/>`;
 return `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Eight points with no convex pentagon and all their convex quadrilaterals">${o}</svg>`}
function figW(big){/* a 6x8 domino tiling in which every interior grid line is crossed by at least two dominoes (k=2), found by search on this page */
 const R=6,C=8;if(!figW.t){const g=Array.from({length:R},()=>Array(C).fill(-1)),D=[];let found=null;
  const ok=()=>{for(let i=1;i<R;i++){let n=0;for(const d of D)if(d[2]&&d[0]===i-1)n++;if(n<2)return false}
   for(let j=1;j<C;j++){let n=0;for(const d of D)if(!d[2]&&d[1]===j-1)n++;if(n<2)return false}return true};
  const go=()=>{let r=-1,c=-1;for(let i=0;i<R&&r<0;i++)for(let j=0;j<C;j++)if(g[i][j]<0){r=i;c=j;break}
   if(r<0){if(ok()){found=D.map(d=>d.slice());return true}return false}
   if(c+1<C&&g[r][c+1]<0){g[r][c]=g[r][c+1]=D.length;D.push([r,c,0]);if(go())return true;D.pop();g[r][c]=g[r][c+1]=-1}
   if(r+1<R){g[r][c]=g[r+1][c]=D.length;D.push([r,c,1]);if(go())return true;D.pop();g[r][c]=g[r+1][c]=-1}return false};
  go();figW.t=found}
 const s=big?34:18,p=big?14:2,W=big?560:C*s+2*p,H=R*s+2*p+(big?26:0),ox=big?(W-C*s)/2:p,x=j=>ox+j*s,y=i=>p+i*s;let o='';
 for(let i=1;i<R;i++)o+=`<line class="a" x1="${x(0)}" y1="${y(i)}" x2="${x(C)}" y2="${y(i)}" style="stroke-dasharray:2 3;stroke-width:.6"/>`;
 for(let j=1;j<C;j++)o+=`<line class="a" x1="${x(j)}" y1="${y(0)}" x2="${x(j)}" y2="${y(R)}" style="stroke-dasharray:2 3;stroke-width:.6"/>`;
 for(const[r,c,v]of figW.t)o+=`<rect class="l" x="${x(c)+1}" y="${y(r)+1}" width="${(v?1:2)*s-2}" height="${(v?2:1)*s-2}" rx="${big?3:1.5}"/>`;
 if(big)o+=`<text x="${W/2}" y="${H-6}" text-anchor="middle">each interior line (dashed) is crossed at least twice</text>`;
 return `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="A domino tiling of a 6 by 8 rectangle with every fault line broken twice">${o}</svg>`}
function figY(big){/* Chung-Graham 1985, Claim 2: the configuration of Proposition 2.2 of the errata note; a from a^2+ab+b^2=1, all angles at S1, S2, D are 120 degrees */
 const b=0.65,a=(-b+Math.sqrt(4-3*b*b))/2,s=0.8,c=0.01,d=2,r3=Math.sqrt(3);
 const S2=[0,0],S1=[0,s],A=[-a*r3/2,s+a/2],B=[b*r3/2,s+b/2],Cc=[-c*r3/2,-c/2],Dd=[d*r3/2,-d/2],P=[Dd[0]+r3/2,Dd[1]+1/2],Q=[Dd[0],Dd[1]-1];
 const ang=(o,u,v)=>{const p=[u[0]-o[0],u[1]-o[1]],q=[v[0]-o[0],v[1]-o[1]];return Math.acos((p[0]*q[0]+p[1]*q[1])/Math.hypot(...p)/Math.hypot(...q))*180/Math.PI};
 const W=big?560:160,H=big?400:110,p=big?24:8,x0=-0.6,x1=2.8,y0=-2.1,y1=1.25,lb=big?22:0,sc=Math.min((W-2*p)/(x1-x0),(H-2*p-lb)/(y1-y0)),ox=p+((W-2*p)-(x1-x0)*sc)/2,X=u=>f(ox+(u-x0)*sc),Y=v=>f(H-p-lb-(v-y0)*sc);
 const seg=(u,v,cl)=>`<line class="${cl}" x1="${X(u[0])}" y1="${Y(u[1])}" x2="${X(v[0])}" y2="${Y(v[1])}"/>`;
 let o=seg(A,S1,'l')+seg(B,S1,'l')+seg(S1,S2,'l')+seg(Cc,S2,'l')+seg(Dd,S2,'l')+seg(Dd,P,'l')+seg(Dd,Q,'l')+seg(A,Cc,'a')+seg(Cc,Dd,'a');
 for(const q of[S1,S2,Dd])o+=`<circle class="o" cx="${X(q[0])}" cy="${Y(q[1])}" r="${big?3:1.6}" style="stroke:var(--ink);fill:var(--bg)"/>`;
 for(const q of[A,B,Cc,P,Q])o+=`<circle class="d" cx="${X(q[0])}" cy="${Y(q[1])}" r="${big?3.4:2}"/>`;
 if(big){const L=(q,t,dx,dy)=>`<text x="${f(X(q[0])+dx)}" y="${f(Y(q[1])+dy)}">${t}</text>`;
  o+=L(A,'A',-14,-6)+L(B,'B',8,-6)+L(Cc,'C',-16,14)+L(Dd,'D',-20,4)+L(P,'P',8,4)+L(Q,'Q',8,14);
  o+=`<text x="${W/2}" y="${H-6}" text-anchor="middle">angle ACD = ${ang(Cc,A,Dd).toFixed(1)}°</text>`}
 return `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="The five-point Steiner configuration where the proof of Claim 2 breaks">${o}</svg>`}
const FIG={'game-d':figD,'game-g':figG,'halved-fibonacci':figF,'conjecture-38':figC,'pow2-squarefree':figP,'even-tempered-threshold':figE,'protein-knots':figK,'l2-projection-grading':figL,'almagest-error-frames':figA,'millikan-table-xx':figM,'thomas-fermi-first-break':figT,'eclipse-1919-plates':figS,'rudin-strong-conjecture':figR,'monster-59-generation':figN,'fractran-runs-gap':figJ,'erdos-szekeres-localized':figZ,'graham-open-questions':figW,'graham-errata':figY};
for(const el of document.querySelectorAll('[data-fig]')){const fn=FIG[el.dataset.fig];if(fn)el.innerHTML=fn(el.dataset.size==='big')}
})();
