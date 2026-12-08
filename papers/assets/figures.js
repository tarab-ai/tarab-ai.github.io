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

const FIG={'game-d':figD,'game-g':figG,'halved-fibonacci':figF,'conjecture-38':figC,'pow2-squarefree':figP};
for(const el of document.querySelectorAll('[data-fig]')){const fn=FIG[el.dataset.fig];if(fn)el.innerHTML=fn(el.dataset.size==='big')}
})();
