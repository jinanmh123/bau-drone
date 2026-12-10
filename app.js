(function(){
const W=1000,H=620;               // logical world size
const cv=document.getElementById('c'),ctx=cv.getContext('2d');
const main=document.getElementById('main');
const msg=document.getElementById('msg'),goBtn=document.getElementById('go'),resetBtn=document.getElementById('reset'),spd=document.getElementById('spd');
const cur=document.getElementById('cur');
const sImgs=['sImg','sImg2','sImg3'].map(i=>document.getElementById(i)),setImgs=n=>sImgs.forEach(e=>e.textContent=n),setTot=t=>document.querySelectorAll('.tot').forEach(e=>e.textContent=t),sX=document.getElementById('sX'),sY=document.getElementById('sY'),sExtra=document.getElementById('sExtra');

// ---- glyph support check (𖥂) with fallbacks
function glyphOK(){
  try{
    const mk=t=>{const c=document.createElement('canvas');c.width=c.height=40;const x=c.getContext('2d');x.font='28px sans-serif';x.fillText(t,2,30);return c.toDataURL();};
    const blank=mk(''),a=mk('\u{16942}'),b=mk('\u{10FFFD}');
    return a!==blank&&a!==b;
  }catch(e){return true}
}
const OK=glyphOK();
const SYM=OK?'\u{16942}':'\u2708';
const CURSYM=OK?'\u{16942}':'\u271B';
cur.textContent=CURSYM;

// ---- state
let state='start';              // start -> poly -> ready -> flying -> done
let start=null,poly=[],mouse=null,plan=null;
let dist=0,photoIdx=0,taken=[],pos=null,trail=[],last=0,raf=0;
let scale=1,ox=0,oy=0,dpr=1;

function setMsg(){
  const m={
    start:'Step 1: click the map to place the <b>drone starting point</b>.',
    poly:'Step 2: click the <b>corners of the crop field</b> ('+poly.length+' / 6 placed).',
    ready:'Field set. Press <b>Start flight</b>.',
    flying:'Flying…',
    done:'Mission complete. Drone is back at the start.'
  };
  msg.innerHTML=m[state]+(state==='poly'&&poly.length>=3?'':'');
}

function resize(){
  dpr=window.devicePixelRatio||1;
  const r=main.getBoundingClientRect();
  cv.width=Math.round(r.width*dpr);cv.height=Math.round(r.height*dpr);
  scale=Math.min(r.width/W,r.height/H);
  ox=(r.width-W*scale)/2;oy=(r.height-H*scale)/2;
  draw();
}
window.addEventListener('resize',resize);

function toWorld(e){
  const r=cv.getBoundingClientRect();
  return {x:(e.clientX-r.left-ox)/scale,y:(e.clientY-r.top-oy)/scale};
}
const inWorld=p=>p.x>=0&&p.y>=0&&p.x<=W&&p.y<=H;

// ---- geometry
function polyArea(p){let a=0;for(let i=0;i<p.length;i++){const q=p[(i+1)%p.length];a+=p[i].x*q.y-q.x*p[i].y}return Math.abs(a)/2}
function inside(p,x,y){let c=false;for(let i=0,j=p.length-1;i<p.length;j=i++){
  if((p[i].y>y)!==(p[j].y>y)&&x<(p[j].x-p[i].x)*(y-p[i].y)/(p[j].y-p[i].y)+p[i].x)c=!c}return c}
function segInt(a,b,c,d){
  const o=(p,q,r)=>(q.x-p.x)*(r.y-p.y)-(q.y-p.y)*(r.x-p.x);
  return o(a,b,c)*o(a,b,d)<0&&o(c,d,a)*o(c,d,b)<0;
}
function selfIntersects(p){
  const n=p.length;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    if(j===i+1||(i===0&&j===n-1))continue;
    if(segInt(p[i],p[(i+1)%n],p[j],p[(j+1)%n]))return true;
  }
  return false;
}
const D=(a,b)=>Math.hypot(a.x-b.x,a.y-b.y);

// ---- planning: best non-rotated square grid placement
function planCells(p){
  const area=polyArea(p),s=Math.sqrt(area/75);
  let minX=1e9,minY=1e9,maxX=-1e9,maxY=-1e9;
  p.forEach(q=>{minX=Math.min(minX,q.x);minY=Math.min(minY,q.y);maxX=Math.max(maxX,q.x);maxY=Math.max(maxY,q.y)});
  const STEPS=18,SS=5,thr=[.6,.5,.4,.3,.22,.15,.1,.06,.03];
  let best=null;
  const nx=Math.ceil((maxX-minX)/s)+2,ny=Math.ceil((maxY-minY)/s)+2;
  for(let a=0;a<STEPS;a++)for(let b=0;b<STEPS;b++){
    const gx=minX-s*(a/STEPS)-s*0, gy=minY-s*(b/STEPS)-s*0;
    const cells=[];let totalIn=0;
    for(let i=0;i<nx;i++)for(let j=0;j<ny;j++){
      const x0=gx+i*s,y0=gy+j*s;let c=0;
      for(let u=0;u<SS;u++)for(let v=0;v<SS;v++){
        if(inside(p,x0+(u+.5)*s/SS,y0+(v+.5)*s/SS))c++;
      }
      if(c>0){cells.push({x:x0+s/2,y:y0+s/2,f:c/(SS*SS),c});totalIn+=c}
    }
    for(const t of thr){
      const sel=cells.filter(q=>q.f>=t);
      const cov=sel.reduce((m,q)=>m+q.c,0)/totalIn;
      const cand={cells:sel,cov,n:sel.length};
      if(!best||better(cand,best))best=cand;
    }
  }
  function better(a,b){
    const aok=a.cov>=.97,bok=b.cov>=.97;
    if(aok!==bok)return aok;
    if(aok)return a.n<b.n||(a.n===b.n&&a.cov>b.cov);
    return a.cov>b.cov;
  }
  return {cells:best.cells.map(q=>({x:q.x,y:q.y})),cov:best.cov,s,area};
}

function tourLen(pts,order){let L=0;for(let i=0;i<order.length;i++)L+=D(pts[order[i]],pts[order[(i+1)%order.length]]);return L}

function planRoute(st,cells){
  const pts=[st,...cells];
  const n=pts.length;
  const variants=[];
  // snake orders, rows and columns, both directions
  for(const axis of ['y','x'])for(const rev of [false,true])for(const flip of [false,true]){
    const o=axis==='y'?'x':'y';
    const key=c=>Math.round(c[axis]*1000)/1000;
    const idx=cells.map((c,i)=>i+1);
    const vals=[...new Set(cells.map(c=>Math.round(c[axis]/ (1)) ))];
    // group by lines using tolerance
    const lines=[];
    idx.slice().sort((a,b)=>pts[a][axis]-pts[b][axis]).forEach(i=>{
      const L=lines[lines.length-1];
      if(L&&Math.abs(pts[i][axis]-pts[L[0]][axis])<1e-6+0.0001*100)L.push(i);else lines.push([i]);
    });
    // tolerance merge (grid cells share exact axis coordinate up to fp error)
    const merged=[];
    lines.forEach(L=>{const m=merged[merged.length-1];
      if(m&&Math.abs(pts[L[0]][axis]-pts[m[0]][axis])<0.5)m.push(...L);else merged.push(L)});
    if(rev)merged.reverse();
    let dir=flip;
    const order=[0];
    merged.forEach(L=>{
      L.sort((a,b)=>pts[a][o]-pts[b][o]);
      if(dir)L.reverse();
      order.push(...L);dir=!dir;
    });
    variants.push(order);
  }
  let order=variants.reduce((a,b)=>tourLen(pts,a)<=tourLen(pts,b)?a:b);
  // 2-opt on the closed tour (start fixed at position 0)
  let improved=true,guard=0;
  while(improved&&guard++<200){
    improved=false;
    for(let i=1;i<n-1;i++)for(let j=i+1;j<n;j++){
      const a=pts[order[i-1]],b=pts[order[i]],c=pts[order[j]],d=pts[order[(j+1)%n]];
      if(D(a,c)+D(b,d)<D(a,b)+D(c,d)-1e-7){
        order=order.slice(0,i).concat(order.slice(i,j+1).reverse(),order.slice(j+1));
        improved=true;
      }
    }
  }
  const route=order.map(i=>pts[i]);
  route.push(pts[0]);
  const cum=[0];
  for(let i=1;i<route.length;i++)cum.push(cum[i-1]+D(route[i-1],route[i]));
  return {route,cum,total:cum[cum.length-1]};
}

// ---- interaction
function onDown(e){
  if(state!=='start'&&state!=='poly')return;
  const p=toWorld(e);if(!inWorld(p))return;
  if(state==='start'){start=p;state='poly';}
  else{
    poly.push(p);
    if(poly.length===6){
      if(selfIntersects(poly)){
        poly=[];setMsg();msg.innerHTML='Those edges cross each other. Click the corners again <b>in order around the field</b> (6 points).';
        draw();return;
      }
      if(polyArea(poly)<4000){
        poly=[];msg.innerHTML='Field is too small. Click the 6 corners again, a bit further apart.';draw();return;
      }
      const pl=planCells(poly);
      const rt=planRoute(start,pl.cells);
      plan={...pl,...rt};
      state='ready';goBtn.disabled=false;
      setTot(pl.cells.length);
      sExtra.innerHTML='Photo side: '+pl.s.toFixed(1)+'<br>Coverage: '+(pl.cov*100).toFixed(1)+'%<br>Route: '+rt.total.toFixed(0);
      pos={x:start.x,y:start.y};
      cur.style.display='none';
    }
  }
  if(state!=='ready')setMsg();else setMsg();
  draw();
}
function onMove(e){
  mouse=toWorld(e);
  if(e.pointerType==='mouse'&&(state==='start'||state==='poly')){
    cur.style.display='block';cur.style.left=e.clientX+'px';cur.style.top=e.clientY+'px';
  }
  if(state==='poly')draw();
}
cv.addEventListener('pointerdown',onDown);
cv.addEventListener('pointermove',onMove);
cv.addEventListener('pointerleave',()=>{cur.style.display='none';mouse=null;if(state==='poly')draw()});

goBtn.onclick=()=>{
  if(state!=='ready')return;
  state='flying';goBtn.disabled=true;dist=0;photoIdx=1;taken=[];trail=[{x:start.x,y:start.y}];last=0;
  setMsg();raf=requestAnimationFrame(tick);
};
resetBtn.onclick=()=>{
  cancelAnimationFrame(raf);
  state='start';start=null;poly=[];plan=null;taken=[];trail=[];pos=null;dist=0;photoIdx=0;goBtn.disabled=true;
  setImgs(0);setTot('–');sX.textContent='–';sY.textContent='–';sExtra.textContent='';
  setMsg();draw();
};

// ---- animation
function tick(t){
  if(!last)last=t;
  const dt=Math.min(.05,(t-last)/1000);last=t;
  dist=Math.min(plan.total,dist+Number(spd.value)*dt);
  // position along route
  const cum=plan.cum,R=plan.route;
  let k=1;while(k<cum.length-1&&cum[k]<dist)k++;
  const segL=cum[k]-cum[k-1]||1,f=Math.min(1,Math.max(0,(dist-cum[k-1])/segL));
  pos={x:R[k-1].x+(R[k].x-R[k-1].x)*f,y:R[k-1].y+(R[k].y-R[k-1].y)*f};
  trail.push({x:pos.x,y:pos.y});
  // photos are taken in flight as the drone passes each waypoint (R[1..N])
  const N=plan.cells.length;
  while(photoIdx<=N&&cum[photoIdx]<=dist){taken.push({x:R[photoIdx].x,y:R[photoIdx].y});photoIdx++}
  setImgs(taken.length);
  sX.textContent=pos.x.toFixed(1);sY.textContent=pos.y.toFixed(1);
  draw();
  if(dist>=plan.total){state='done';setMsg();return}
  raf=requestAnimationFrame(tick);
}

// ---- drawing
function draw(){
  ctx.setTransform(1,0,0,1,0,0);
  ctx.clearRect(0,0,cv.width,cv.height);
  ctx.setTransform(dpr*scale,0,0,dpr*scale,dpr*ox,dpr*oy);
  const cs=getComputedStyle(document.documentElement);
  ctx.fillStyle=cs.getPropertyValue('--world');ctx.fillRect(0,0,W,H);
  ctx.strokeStyle='rgba(0,0,0,.08)';ctx.lineWidth=1/scale;
  for(let x=0;x<=W;x+=50){ctx.beginPath();ctx.moveTo(x,0);ctx.lineTo(x,H);ctx.stroke()}
  for(let y=0;y<=H;y+=50){ctx.beginPath();ctx.moveTo(0,y);ctx.lineTo(W,y);ctx.stroke()}
  ctx.strokeStyle='rgba(0,0,0,.35)';ctx.lineWidth=2/scale;ctx.strokeRect(0,0,W,H);

  // photos (black squares)
  if(plan){
    ctx.fillStyle='#000';
    const s=plan.s;
    taken.forEach(p=>ctx.fillRect(p.x-s/2,p.y-s/2,s,s));
  }
  // field border
  if(poly.length){
    ctx.strokeStyle='#000';ctx.lineWidth=2.5/scale;ctx.lineJoin='round';
    ctx.beginPath();ctx.moveTo(poly[0].x,poly[0].y);
    for(let i=1;i<poly.length;i++)ctx.lineTo(poly[i].x,poly[i].y);
    if(poly.length===6)ctx.closePath();
    else if(mouse&&state==='poly'){ctx.setLineDash([6/scale,6/scale]);ctx.lineTo(mouse.x,mouse.y)}
    ctx.stroke();ctx.setLineDash([]);
    poly.forEach((p,i)=>{
      ctx.fillStyle='#000';ctx.beginPath();ctx.arc(p.x,p.y,4/scale,0,7);ctx.fill();
    });
  }
  // flight trail
  if(trail.length>1){
    ctx.strokeStyle='rgba(225,29,72,.9)';ctx.lineWidth=1.5/scale;ctx.beginPath();
    ctx.moveTo(trail[0].x,trail[0].y);
    for(let i=1;i<trail.length;i+=1)ctx.lineTo(trail[i].x,trail[i].y);
    ctx.stroke();
  }
  // start marker
  if(start){
    ctx.fillStyle='#2563eb';ctx.strokeStyle='#fff';ctx.lineWidth=2/scale;
    ctx.beginPath();ctx.arc(start.x,start.y,7/scale,0,7);ctx.fill();ctx.stroke();
    ctx.fillStyle='#2563eb';ctx.font=(12/scale)+'px system-ui,sans-serif';ctx.textAlign='left';ctx.textBaseline='middle';
    ctx.fillText('Start',start.x+11/scale,start.y);
  }
  // drone
  if(pos&&(state==='flying'||state==='done'||state==='ready')){
    ctx.font=(34/scale)+'px "Noto Sans Pahawh Hmong",system-ui,sans-serif';
    ctx.textAlign='center';ctx.textBaseline='middle';
    ctx.lineWidth=4/scale;ctx.strokeStyle='#fff';ctx.strokeText(SYM,pos.x,pos.y);
    ctx.fillStyle='#e11d48';ctx.fillText(SYM,pos.x,pos.y);
  }
  if(state==='ready'||state==='start'||state==='poly'){
    if(pos){sX.textContent=pos.x.toFixed(1);sY.textContent=pos.y.toFixed(1)}
  }
}

resize();setMsg();
})();

(function(){
const cv=document.getElementById('radar'),ctx=cv.getContext('2d'),stEl=document.getElementById('radarStat');
const S=520,R=215,FOV=Math.PI/12,STEPS=24,STEP_MS=1000/STEPS;
function glyphOK(){try{const mk=t=>{const c=document.createElement('canvas');c.width=c.height=40;const x=c.getContext('2d');x.font='28px sans-serif';x.fillText(t,2,30);return c.toDataURL()};const bl=mk(''),a=mk('\u{16942}'),b=mk('\u{10FFFD}');return a!==bl&&a!==b}catch(e){return true}}
const SYM=glyphOK()?'\u{16942}':'\u2708';
let dpr=1,scale=1;
function resize(){const r=cv.getBoundingClientRect();dpr=window.devicePixelRatio||1;cv.width=Math.round(r.width*dpr);cv.height=Math.round(r.height*dpr);scale=r.width/S}
window.addEventListener('resize',resize);resize();
const rnd=(a,b)=>a+Math.random()*(b-a);
let d={x:0,y:0},tgt={x:0,y:0},bird=null,detected=false,wait=1.2,t=0,last=0,lastTxt='';
const angAt=()=>-Math.floor(t/STEP_MS)*FOV;   // each turn shifts 15 degrees to the left (counter-clockwise)

function spawn(){
  const a=angAt()+rnd(-.35,.35)*FOV,r=rnd(.55,.9)*R;
  const x=Math.cos(a)*r,y=Math.sin(a)*r;
  const dx=rnd(-35,35)-x,dy=rnd(-35,35)-y,L=Math.hypot(dx,dy),sp=rnd(26,36);
  bird={x:x,y:y,vx:dx/L*sp,vy:dy/L*sp};detected=false;
}
function step(dt){
  t+=dt*1000;
  if(!bird){wait-=dt;if(wait<=0)spawn()}
  else{
    bird.x+=bird.vx*dt;bird.y+=bird.vy*dt;
    if(!detected){
      const rx=bird.x-d.x,ry=bird.y-d.y,dist=Math.hypot(rx,ry);
      let diff=Math.atan2(ry,rx)-angAt();diff=Math.atan2(Math.sin(diff),Math.cos(diff));
      if(dist<=R&&Math.abs(diff)<=FOV/2){
        detected=true;
        const sp=Math.hypot(bird.vx,bird.vy),nx=-bird.vy/sp,ny=bird.vx/sp;
        const side=((0-bird.x)*nx+(0-bird.y)*ny)>=0?1:-1;
        tgt={x:side*nx*62,y:side*ny*62};      // sidestep away from the bird's path
      }
    }
    if(Math.hypot(bird.x,bird.y)>R*1.02&&bird.x*bird.vx+bird.y*bird.vy>0){
      bird=null;detected=false;tgt={x:0,y:0};wait=rnd(2,4);
    }
  }
  const k=Math.min(1,dt*3);d.x+=(tgt.x-d.x)*k;d.y+=(tgt.y-d.y)*k;
}
function draw(){
  ctx.setTransform(dpr*scale,0,0,dpr*scale,0,0);
  ctx.fillStyle=getComputedStyle(document.documentElement).getPropertyValue('--world');
  ctx.fillRect(0,0,S,S);
  const c=S/2;
  ctx.setLineDash([]);ctx.strokeStyle='rgba(0,0,0,.14)';ctx.lineWidth=1;
  [R/3,2*R/3,R].forEach(r=>{ctx.beginPath();ctx.arc(c,c,r,0,7);ctx.stroke()});
  ctx.fillStyle='rgba(0,0,0,.55)';ctx.font='12px system-ui,sans-serif';ctx.textAlign='center';ctx.textBaseline='middle';
  ctx.fillText('~4-5 m range',c,c-R+14);
  const a=angAt(),px=c+d.x,py=c+d.y;
  ctx.beginPath();ctx.moveTo(px,py);ctx.arc(px,py,R,a-FOV/2,a+FOV/2);ctx.closePath();
  ctx.fillStyle=detected?'rgba(139,0,0,.18)':'rgba(0,0,0,.06)';ctx.fill();
  if(detected){ctx.setLineDash([]);ctx.strokeStyle='#8b0000';ctx.lineWidth=3}
  else{ctx.setLineDash([2,6]);ctx.lineCap='round';ctx.strokeStyle='#000';ctx.lineWidth=2.5}
  ctx.stroke();ctx.setLineDash([]);ctx.lineCap='butt';
  if(bird){ctx.font='26px sans-serif';ctx.textAlign='center';ctx.textBaseline='middle';ctx.fillStyle='#000';ctx.fillText('\u{1F426}',c+bird.x,c+bird.y)}
  ctx.font='34px "Noto Sans Pahawh Hmong",system-ui,sans-serif';ctx.textAlign='center';ctx.textBaseline='middle';
  ctx.lineWidth=4;ctx.strokeStyle='#fff';ctx.strokeText(SYM,px,py);
  ctx.fillStyle='#e11d48';ctx.fillText(SYM,px,py);
  const deg=Math.round(((-a*180/Math.PI)%360+360)%360);
  const txt=detected?'Obstacle detected - drone sidestepping':'Scanning - clear ('+deg+'\u00B0, turn '+(Math.floor(t/STEP_MS)%STEPS+1)+' of 24)';
  if(txt!==lastTxt){lastTxt=txt;stEl.textContent=txt;stEl.className=detected?'alert':''}
}
function loop(ts){
  if(!last)last=ts;
  const dt=Math.min(.05,(ts-last)/1000);last=ts;
  step(dt);draw();requestAnimationFrame(loop);
}
requestAnimationFrame(loop);
})();
