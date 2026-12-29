/* 1. quanta: points, open strings and closed strings leave a point behind the board and fly past the reader.
   Strings vibrate in their lowest modes: open x(s) ~ sum a_n sin(n pi s) cos(n w t); closed r(s) = 1 + a_n cos(n s) cos(n w t). */
(function(){
const cv=document.getElementById('quanta');if(!cv)return;
const g=cv.getContext('2d'),still=matchMedia('(prefers-reduced-motion:reduce)').matches;
let W,H,D,cx,cy,tx,ty,B=[],Q=[],on=true,last=0;
const R=Math.random,TAU=2*Math.PI;
function born(q,z){
  const a=R()*TAU,r=.03+.62*Math.pow(R(),.75);
  q.x=Math.cos(a)*r;q.y=Math.sin(a)*r;q.z=z||1.05;q.v=.10+.17*R();
  const k=R();q.kind=k<.66?0:k<.86?1:2;                // point, open, closed
  q.hot=R()<.24;q.th=R()*TAU;q.w=(R()-.5)*.9;q.L=.035+.05*R();
  q.n=1+Math.floor(R()*3);q.a=.22+.3*R();q.ph=R()*TAU;return q}
function size(){
  D=Math.min(devicePixelRatio||1,2);W=cv.clientWidth;H=cv.clientHeight;cv.width=W*D;cv.height=H*D;
  tx=cx=W*(W>900?.63:.5);ty=cy=H*(W>900?.44:.34);
  B=[...cv.parentElement.querySelectorAll('.lede,.cap')].map(e=>{let x=0,y=0,o=e;while(o&&o!==cv.parentElement){x+=o.offsetLeft;y+=o.offsetTop;o=o.offsetParent}return[x,y,e.offsetWidth,e.offsetHeight]});
  const n=Math.round(Math.min(330,120+W*H/6500));Q=[];for(let i=0;i<n;i++)Q.push(born({},.06+R()))}
function frame(t){
  const dt=Math.min(.05,(t-last)/1000||.016);last=t;const T=t/1000,F=Math.max(W,H)*.62;
  cx+=(tx-cx)*.04;cy+=(ty-cy)*.04;
  g.setTransform(D,0,0,D,0,0);g.clearRect(0,0,W,H);g.lineCap='round';g.lineJoin='round';
  for(const q of Q){
    const z0=q.z;if(!still)q.z-=q.v*dt*(1.25-.55*q.z);
    if(q.z<.045){born(q);continue}
    const s=F/q.z,X=cx+q.x*s*.55,Y=cy+q.y*s*.55;
    if(X<-260||X>W+260||Y<-260||Y>H+260){born(q);continue}
    const near=1-q.z,al=Math.min(1,(1.05-q.z)*4)*Math.min(1,(q.z-.045)*9)*(.28+.72*near);
    g.strokeStyle=g.fillStyle=q.hot?`rgba(240,160,106,${al})`:`rgba(244,240,228,${al*.85})`;
    if(q.kind===0){                                    // a point and its track
      const s0=F/(z0+.016+.03*near),X0=cx+q.x*s0*.55,Y0=cy+q.y*s0*.55;
      g.lineWidth=Math.min(5,.55/q.z);g.beginPath();g.moveTo(X0,Y0);g.lineTo(X,Y);g.stroke();
    }else{
      const L=q.L*s*.5,th=q.th+q.w*T,c=Math.cos(th),d=Math.sin(th),vib=Math.cos(q.n*3.1*T+q.ph);
      g.lineWidth=Math.min(4.5,.34/q.z+.35);g.beginPath();
      const N=Math.round(Math.min(110,(q.kind===1?20:36)+L*.35));
      for(let i=0;i<=N;i++){let u,v;const p=i/N;
        if(q.kind===1){u=(p-.5)*2*L;v=L*q.a*(Math.sin(q.n*Math.PI*p)*vib+.35*Math.sin((q.n+1)*Math.PI*p)*Math.cos((q.n+1)*3.1*T))}
        else{const f=p*TAU,rr=L*.55*(1+q.a*.6*Math.cos((q.n+1)*f)*vib);u=rr*Math.cos(f);v=rr*Math.sin(f)*.8}
        const px=X+u*c-v*d,py=Y+u*d+v*c;i?g.lineTo(px,py):g.moveTo(px,py)}
      g.stroke()}
  }
  // keep the small text readable: the quanta fade where it stands
  g.globalCompositeOperation='destination-out';
  for(const [x,y,w,h] of B){g.save();g.filter='blur(22px)';g.fillStyle='rgba(0,0,0,.86)';g.fillRect(x-14,y-10,w+28,h+20);g.restore()}
  g.globalCompositeOperation='source-over';
  if(on&&!still)requestAnimationFrame(frame)}
size();addEventListener('resize',()=>{size();if(still)frame(0)});
const hero=cv.parentElement;
hero.addEventListener('pointermove',e=>{const b=hero.getBoundingClientRect();tx=W*(W>900?.63:.5)+(e.clientX-b.left-W/2)*.14;ty=H*(W>900?.44:.34)+(e.clientY-b.top-H/2)*.14});
new IntersectionObserver(([e])=>{const was=on;on=e.isIntersecting;if(on&&!was&&!still)requestAnimationFrame(t=>{last=t;frame(t)})}).observe(hero);
requestAnimationFrame(frame);
})();

/* 2. chalk: each drawing is made once, when it comes into view */
(function(){
document.querySelectorAll('.draw .c:not(.dash)').forEach(p=>p.setAttribute('pathLength',1));
const io=new IntersectionObserver(es=>es.forEach(e=>{if(e.isIntersecting){e.target.classList.add('in');io.unobserve(e.target)}}),{threshold:.3});
document.querySelectorAll('.draw').forEach(d=>io.observe(d));
})();

/* 3. the lattice of charges: filled where gcd(k,l)=1 */
(function(){
const s=document.getElementById('lattice');if(!s)return;
const NS='http://www.w3.org/2000/svg',out=document.getElementById('charge'),U=46,L=7,K=9,ox=L*U+30,oy=K*U+30;
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const el=(n,a,p=s)=>{const e=document.createElementNS(NS,n);for(const k in a)e.setAttribute(k,a[k]);p.append(e);return e};
s.setAttribute('viewBox',`0 0 ${2*ox} ${oy+56}`);
el('line',{x1:8,y1:oy,x2:2*ox-8,y2:oy});el('line',{x1:ox,y1:oy+10,x2:ox,y2:6});
el('text',{x:ox+12,y:16}).textContent='magnetic charge k';
el('text',{x:2*ox-8,y:oy+34,'text-anchor':'end'}).textContent='electric charge l';
let cur;
function say(k,l,c){const d=gcd(k,l);if(cur)cur.classList.remove('on');cur=c;c.classList.add('on');
  out.textContent=`(k, l) = (${k}, ${String(l).replace('-','−')}):  gcd = ${d}. `+(d===1?'Exactly one bound state.':'No bound state, only free ones.')}
for(let k=1;k<=K;k++)for(let l=-L;l<=L;l++){const p=gcd(k,l)===1;
  const c=el('circle',{cx:ox+l*U,cy:oy-k*U,r:p?7.5:5,class:p?'b':'g'});c.dataset.k=k;c.dataset.l=l;if(k===3&&l===2)cur=c}
say(3,2,cur);
s.addEventListener('pointermove',pick);s.addEventListener('pointerdown',pick);
function pick(e){const m=s.getScreenCTM().inverse(),p=new DOMPoint(e.clientX,e.clientY).matrixTransform(m);
  const l=Math.max(-L,Math.min(L,Math.round((p.x-ox)/U))),k=Math.max(1,Math.min(K,Math.round((oy-p.y)/U)));
  const c=s.querySelector(`circle[data-k="${k}"][data-l="${l}"]`);if(c&&c!==cur)say(k,l,c)}
})();
