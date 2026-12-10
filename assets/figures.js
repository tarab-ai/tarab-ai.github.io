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
const FIG={'game-d':figD,'game-g':figG,'halved-fibonacci':figF,'conjecture-38':figC,'pow2-squarefree':figP,'even-tempered-threshold':figE,'protein-knots':figK,'l2-projection-grading':figL};
for(const el of document.querySelectorAll('[data-fig]')){const fn=FIG[el.dataset.fig];if(fn)el.innerHTML=fn(el.dataset.size==='big')}
})();
