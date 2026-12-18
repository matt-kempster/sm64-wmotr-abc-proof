// Prepared JP deceleration geometry, not a controller route. Run after
// docs/wall-orders.py. The prior +1130 and each shifted start are supplied.
// Only the separate post-turn trials also replace the facing after 1191.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const page = path.resolve(__dirname,"../../../../../build/pss-tyler/wall-orders.html");
const html = fs.readFileSync(page,"utf8");
const elements = Object.fromEntries(Array.from(html.matchAll(/ id="([^"]+)"/g),([_,k])=>[k,{value:""}]));
const code=html.match(/<script>([\s\S]+?)<\/script>/)[1];
const {planner,records,rows} = Function("document","setTimeout",code+";return {planner,records,rows};")(
  {getElementById:k=>elements[k]},()=>{});
const {start,end}=planner.preset("bypass-target");
const step=planner.stepGround;

const base={...records.cases.find(c=>c.name==="5057-1130").turns.at(-2)};
for(let n=3662;n<=3670;n++) assert.equal(step(base),0);
const f=Math.fround, wrap=n=>(n<<16)>>16;
const range=(lo,hi)=>Array.from({length:hi-lo+1},(_,i)=>lo+i);
const headings=range(-2048,2047).map(i=>i*16);
const band=range(-14550,-13942); // yaw after five turns is wrap(-28534 - h)
const normal=rows[1191][0];
assert.equal(normal,rows[1192][0]);

// Shift the previous sample parallel to the two faces, resolving world Y
// with the planner's setup floor query. The first actual step performs its
// own corrections again from the supplied XZ and this ground height.
function precursor(k,x=f(base.x+3*k),z=f(base.z+2*k)) {
  const p={x, y:base.y,z,
           speed:base.speed, yaw:base.yaw, floor:base.floor};
  let seed;
  step({...p},null,e=>{if(e.kind==="floor" && e.quarter===0) seed=e;});
  if(seed.height==null || seed.floor<1450 || seed.floor>1550) return;
  p.y=seed.height;
  p.floor=seed.floor;
  return {...p,k};
}
function turn(a,yaw) {
  const p={...a,yaw};
  const w=step(p);
  if(w!==1191 && w!==1192) return;
  assert.equal(p.yaw,wrap(2*normal-yaw));
  assert.equal(p.speed,start.speed);
  return {...p,w};
}
const sources=range(-205,60).map(i=>precursor(i)).filter(Boolean);
const positions=sources.map(p=>turn(p,p.yaw)).filter(Boolean);
for(const [k,v] of Object.entries(start)) {
  if(k!=="sample") assert.equal(positions.find(p=>p.k===0)[k],v);
}
assert.equal(positions.length,226);

// In these trials vary the incoming yaw and require the game model itself
// to produce the 1191/1192 turn. No change after that turn is allowed.
function* incoming(angles) {
  for(const a of sources) for(const h of angles) {
    const p=turn(a,h);
    if(p) yield p;
  }
}
function* supplied(points,angles) {
  for(const a of points) for(const h of angles) yield {...a,yaw:h};
}
function check(name,starts) {
  const touched=[],best={},when={},counts={starts:0,steps:0,stops:0,positive:0,sector:0,exact:0};
  for(const a of starts) {
    const p={x:a.x,y:a.y,z:a.z,speed:a.speed,yaw:a.yaw,floor:a.floor};
    counts.starts++;
    const walls=[];
    for(let i=1;i<=13;i++) {
      touched.length=0;
      const w=step(p,touched);
      counts.steps++;
      assert(!touched.includes(903));
      if(w<0){counts.stops++;break;}
      if(w) walls.push(w);
      if((w!==1189 && w!==1190)||p.speed<=0) continue;
      counts.positive++;
      if(p.yaw<-14592 || p.yaw>-13984) continue;
      counts.sector++;
      when[i]=(when[i]||0)+1;
      const miss=Math.hypot(p.x-end.x,p.z-end.z);
      function keep(key,score) {
        if(!best[key]||score<best[key].score)
          best[key]={score,k:a.k,h:a.yaw,i,exit:{...p},walls:walls.slice()};
      }
      keep("xz",miss);
      keep("shift",Math.abs(a.k));
      if(p.yaw===end.yaw){
        counts.exact++;
        keep("exactShift",Math.abs(a.k));
        keep("exactXZ",miss);
      }
    }
  }
  console.log(name,counts,when,JSON.stringify(best));
  return {counts,when,best};
}
console.log(sources.length,"precursors",positions.length,"turns at +19774");
const fixed=check("position only",positions);
// Wider road grid before the turn. Retain turns only, with no post-turn
// edit. Repeated states are retained as separate sampled precursors.
function* wide() {
  for(let x=600;x<=1700;x+=4) for(let z=-6900;z<=-5600;z+=4) {
    const a=precursor(0,x,z);
    if(!a) continue;
    const p=turn(a,base.yaw);
    if(p) yield p;
  }
}
const broad=check("wide grid at fixed incoming and outgoing facing",wide());
const old=check("four bands, natural turns",incoming(
  [[32706,32750],[-32078,-32014],[-32006,-31996],[-31947,-31932]]
  .flatMap(([lo,hi])=>range(lo,hi).map(h=>wrap(2*normal-h)))));
const natural=check("incoming bins, natural turns",incoming(headings));
const grid=check("position plus supplied facing bins",supplied(positions,headings));
const narrow=check("five-turn sector inputs",supplied(positions,band));
const close=range(-256,256).map(i=>precursor(i/128)).filter(Boolean)
                          .map(a=>turn(a,a.yaw)).filter(Boolean);
const near=check("small shifts, five-turn sector inputs",supplied(close,band));

for(const [result,n] of [[fixed,226],[broad,18325],[old,30962],[natural,225300]]) {
  assert.equal(result.counts.starts,n);
  assert.equal(result.counts.positive,0);
}
assert.equal(broad.counts.stops,0);
for(const [result,n] of [[grid,829],[narrow,13266],[near,33358]])
  assert.deepEqual(result.when,{13:n});
assert.equal(near.best.shift.score,69/128);
assert.equal(narrow.best.exactShift.k,8);
assert.equal(narrow.best.exactShift.h,-14292);
assert.equal(narrow.best.exactShift.exit.yaw,end.yaw);
assert.equal(narrow.best.exactShift.exit.speed,306.78070068359375);
console.log("Shifted 1191 departure before supplied yaw",positions.find(p=>p.k===8));

// Control. Keep the unshifted 1191 exit, coast three updates and supply
// the original bypass facing on open road. Check the known T11 pair.
const control={...start};
for(let n=3672;n<=3674;n++) assert.equal(step(control),0);
control.sample=3674;
console.log("Unshifted 3674 before supplied yaw",control);
control.yaw=-7408;
assert.equal(step(control),0);
assert.equal(step(control),1189);
for(const k of ["x","y","z","floor","yaw","speed"]) assert.equal(control[k],end[k]);
for(let n=3677;n<=3679;n++) assert.equal(step(control),0);
const touched=[];
assert.equal(step(control,touched),-1);
assert.deepEqual(touched,[903,1034]);
console.log("Original 3674 change reproduces T11",touched,control.speed);
