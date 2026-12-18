// Exercise the offline calculator against known routes and an exhaustive
// facing sweep for the rejected 1201 -> 1191 -> 1037 -> 1189 order.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const page = path.resolve(__dirname,"../../../../build/pss-tyler/wall-orders.html");
const html = fs.readFileSync(page,"utf8");
const elements = Object.fromEntries(Array.from(html.matchAll(/ id="([^"]+)"/g),([_,k])=>[k,{value:""}]));
elements.speed.value="377";
const code=html.match(/<script>([\s\S]+?)<\/script>/)[1];
const queue=[];
const calc = Function("document","setTimeout",code+"; return {orderOf,search,rows,draw,planner,records,mesh,controllerDemos,studyResults,controllerAt};")(
  {getElementById:k=>elements[k]},callback=>queue.push(callback));
assert.equal(Object.keys(calc.rows).length,606);
for(const [id,expected] of [[0,3910],[1,1130],[3,-7408]]) {
    elements["example"+id].onclick();
    assert.ok(elements.verdict.innerHTML.includes("first facing +"+expected) ||
              elements.verdict.innerHTML.includes("first facing "+expected));
}
for(const [x,y] of [[0,1130],[0,1129],[-32044,-7408],[-32044,-7394],[-32045,-7394],[-32045,-7408]]){
    assert.deepEqual(calc.search(x,y),{one:[],two:[]});
}
elements.known.onclick();
assert.match(elements.results.innerHTML,/1189/);
assert(calc.search(1130,2662).two.some(s=>s.includes("1135")&&s.includes("1009")));
elements.example2.onclick();
assert.match(elements.verdict.innerHTML,/Glancing contact at 1201/);
elements.find.value="997";
elements.speed.value="360";
calc.draw();
assert.match(elements.walls.innerHTML,/341.+329.+326/);
elements.order.value="1041 99999";
calc.draw();
assert.equal(elements.turns.innerHTML,"");
for(let h=-16337;h<=-7792;h++){
    for(const r of [h,h+32768]){
        assert(!calc.orderOf([1201,1191,1037,1189],r).every(t=>t.ok));
    }
}
console.log("OK: 606 rows, four examples, filtering, bad input, both signs in the excluded sector.");

// Run the embedded search against independent JP states and ordered pushes.
const {planner:P,records,mesh}=calc;
assert.equal(Object.keys(mesh).length,1126);
assert.equal(P.local.length,60);
assert.equal(new Set(P.local.map(k=>calc.rows[k][0])).size,30);
const sameState=(p,state)=>{
  for(const k of ["x","y","z","speed","yaw","floor"]) assert.equal(p[k],state[k],k);
};
function run(name,options={},limited=false) {
  const q=Object.assign(P.preset(name),options);
  const {stats,iterator}=P.search(q);
  for(const _ of iterator) {} // drain all batches
  assert.equal(stats.limited,limited,name);
  return stats;
}
let pushes=0, turns=0;
for(const c of records.cases) {
  const p={...c.start};
  for(let t=p.sample+1;t<=c.end.sample;t++) {
    const touched=[],wall=P.stepGround(p,touched);
    const hit=c.turns.find(r=>r.sample===t);
    assert.equal(wall,hit?.wall||0);
    if(hit) {
      sameState(p,hit);
      assert.equal(calc.rows[wall][0],hit.normal);
      turns++;
    }
    assert.deepEqual(touched,c.contacts.find(r=>r.sample===t)?.walls||[]);
    pushes+=touched.length;
    const adjustment=c.adjustments.find(r=>r.sample===t);
    if (adjustment) p.yaw=adjustment.yaw;
  }
  sameState(p,c.end);
  if (!c.adjustments.length) {
    const s=run(c.name);
    assert.equal(s.orders,1);
    assert.equal(s.hits,1);
    assert.deepEqual(s.shown[0].order,c.turns.map(t=>t.wall));
    assert.deepEqual(s.shown[0].steps.filter(t=>t.wall).map(t=>t.sample),c.turns.map(t=>t.sample));
    sameState(s.shown[0].steps.at(-1),c.end);
    console.log(c.name,s.starts,"starts, one matching order",s.shown[0].order.join(" ")||"coast");
  }
}
assert.equal(pushes,561);
assert.equal(turns,119);
for (const key of ["aim-4949","aim-14966"]) {
  const route=records.cases.find(r=>r.name===key);
  const target=records.cases.find(r=>r.name==="carry-48");
  assert.equal(route.kind,"controller");
  assert.equal(route.start.yaw,-5720);
  assert.equal(route.start.sample,3618);
  assert.equal(route.turns[0].sample,3619);
  assert.deepEqual(route.turns.map(t=>[t.wall,t.yaw]),target.turns.map(t=>[t.wall,t.yaw]));
}
assert.equal(run("exit-14966",{start:P.preset("aim-14966").end}).hits,0);
const by1197=P.preset("aim-8866"), by1198=P.preset("order-5841");
assert.equal(by1197.start.yaw,-5841);
assert.equal(by1198.start.yaw,-5841);
assert.equal(by1197.end.sample,3676);
assert.equal(by1197.end.speed,-299.67633056640625);
assert.equal(by1197.end.yaw,-28977);
assert.equal(run("exit-8866",{start:by1197.end}).hits,0);
for (const id of [997,1001]) {
  const arrival=P.preset("raise-"+id).end;
  assert.equal(arrival.sample,3673);
  assert.equal(arrival.speed,P.preset("late-"+id).start.speed);
  assert.equal(run("late-"+id,{start:arrival}).hits,0);
}
const actual13292=P.preset("actual-13292"), first13292=P.preset("carry-13292");
sameState({...actual13292.start,yaw:-5673},first13292.start);
assert.equal(actual13292.start.yaw,0);
assert.equal(actual13292.start.speed,-371.6427001953125);
assert.equal(run("carry-13292",{start:actual13292.start}).hits,0);
sameState({...first13292.end,yaw:-7328},P.preset("exit-13292").start);
assert.equal(run("exit-13292",{start:first13292.end}).hits,0);
const west1001=P.preset("west-1001");
assert.equal(west1001.start.yaw,-5664);
assert.equal(west1001.end.yaw,-28800);
assert.equal(west1001.end.sample,3678);
assert.equal(west1001.end.speed,-295.5087585449219);
const real=P.preset("side-1198"), changed=P.preset("turn-1508");
for(const k of ["sample","x","y","z","floor"]) assert.equal(real.end[k],changed.start[k]);
assert.equal(run("turn-1508",{start:real.end}).hits,0);
const slow=P.preset("side-1001"), fast=P.preset("speed-997");
sameState({...slow.start,speed:336.625},fast.start);
assert.equal(slow.ticks-fast.ticks,1);
assert.equal(run("speed-997",{start:slow.start}).hits,0);
const direct=P.preset("5057-unchanged");
for (const mode of ["ground","boxes"]) {
  assert.equal(run("5057-unchanged",{mode,maxTurns:0}).hits,1);
  assert.equal(run("5057-unchanged",{mode,ticks:4}).hits,0);
  assert.equal(run("5057-unchanged",{mode,distance:1500}).hits,0);
  assert.equal(run("5057-unchanged",{mode,maxTurns:0,end:{...direct.end,yaw:-32043}}).hits,0);
  assert.equal(run("5057-unchanged",{mode,maxTurns:0,end:{...direct.end,speed:-direct.end.speed}}).hits,0);
  assert.equal(run("5057-unchanged",{mode,maxTurns:0,end:{...direct.end,x:3000}}).hits,0);
  assert.equal(run("bypass-target",{mode}).hits,0);
  assert.equal(run("window",{mode,limit:1},true).hits,0);
}
assert.equal(run("5057-unchanged",{radius:1,grid:1,spread:1}).starts,27);
assert.equal(run("5057-unchanged",{end:{...direct.end,y:direct.end.y+10}}).hits,0);
assert.equal(run("natural-997",{spread:0,maxTurns:13}).hits,0);
assert.equal(run("natural-997",{spread:0,pool:"1191"}).hits,0);
assert.equal(run("natural-997",{spread:0,last:"1192"}).hits,0);
assert.throws(()=>run("sector",{pool:"1191"}),/final wall/);
assert.throws(()=>run("sector",{pool:"888888"}),/known/);
assert.throws(()=>run("sector",{minTurns:7,maxTurns:5}),/Minimum/);
assert.throws(()=>run("sector",{wallLow:100,wallHigh:0}),/Maximum wall Y/);
assert.throws(()=>run("sector",{grid:0}),/Grid/);
assert.throws(()=>run("sector",{spread:32769}),/Yaw range/);

// A displacement inside independent X and Z intervals can still miss a ray.
assert.equal(P.transfer([0,0,0,0],[1,1,0,0],0.7,0.7,2,0.49),null);
assert(P.transfer([0,0,0,0],[1,1,0,0],0.7,0.7,2,0.5));
const w=run("window");
assert.equal(w.orders,80);
assert.equal(w.hits,2128);
assert(w.shown.some(r=>r.order.join(" ")==="1014 1201 1191"));
assert.equal(run("window",{mode:"ground"}).orders,1);
const six=run("5057-1130",{mode:"boxes",minTurns:6,maxTurns:6,spread:0,
  pool:"1135 1009 1205 1014 1201 1191"});
assert(six.shown.some(r=>r.order.join(" ")==="1135 1009 1205 1014 1201 1191"));
assert.equal(run("sector").hits,0);
const reverse=P.preset("sector").end;
reverse.speed*=-1;
reverse.yaw+=32768;
const upper=run("sector",{pool:"all",end:reverse});
assert.equal(upper.orders,64);
assert(upper.shown.every(r=>r.order[0]===789||r.order[0]===790));
assert.equal(run("sector",{pool:"all",end:reverse,wallLow:-2750,wallHigh:-1700}).hits,0);

// The four yaw bands in the local Rocq check, including both speed signs.
// Separately test all walls whose Y spans meet the late-road height band.
for(const [lo,hi] of [[32706,32750],[-32078,-32014],[-32006,-31996],[-31947,-31932]]) {
  const q=P.preset("sector");
  for(const end of [q.end,reverse]) {
    // Even counts need an additional singleton to avoid extending the band.
    const mid=Math.floor((lo+hi)/2), span=mid-lo;
    for(const [yaw,spread] of [[mid,span],...(mid+span<hi?[[hi,0]]:[])]) {
      for(const pool of ["all","local"]) {
        const s=run("sector",{start:{...q.start,yaw},spread,pool,end,wallLow:-2750,wallHigh:-1700});
        assert.equal(s.hits,0);
        assert.equal(s.starts,spread*2+1);
      }
    }
  }
}
console.log("OK: regional orders, timing, parity, distance, Y filter and 137 late facings with both signs.");
const sweep=run("sweep");
assert.equal(sweep.starts,65536);
assert.equal(sweep.hits,0);
assert.equal(sweep.unsupported,10254);
assert.deepEqual(sweep.byTime,{1:7074,7:4545,13:1472});
assert.equal(sweep.eligible,13091);
assert.equal(sweep.skip.heading,sweep.eligible);
assert.equal(sweep.nearXZ.start.yaw,-6817);
assert.equal(sweep.nearYaw.start.yaw,-14769);
assert.equal(sweep.nearYaw.delta,523);
assert.deepEqual(sweep.nearYaw.order,[1190,1037,1189,1042,1190]);
assert.deepEqual(sweep.nearXZ.order,[1191,1037,1189]);
console.log("All yaws",sweep.work,"movements,",sweep.eligible,"eligible exits,",sweep.unsupported,"unsupported stops.");
for(const r of [sweep.nearXZ,sweep.nearYaw])
  console.log("Near miss",r.start.yaw,"->",r.steps.at(-1).yaw,"XZ",r.miss,"speed",r.steps.at(-1).speed);

// What happens at a known T11 launch? The ground search stops before
// scoring a drop. Inspect the optional movement contacts separately.
const prepared={...P.preset("bypass-target").end};
const touched=[];
for(let i=1;i<=4;i++) {
  touched.length=0;
  assert.equal(P.stepGround(prepared,touched),i===4?-1:0);
}
assert.deepEqual(touched,[903,1034]);
assert.equal(prepared.speed,310.78070068359375);
assert.equal(prepared.floor,1653);
for(const [speed,yaw,x] of [[307.0458984375,-14480,919.06658935546875],
                             [306.9595947265625,-14496,918.96881103515625]]) {
  const p={x:993.00006103515625,y:-2369.000244140625,z:-5614.00048828125,speed,yaw};
  touched.length=0;
  assert.equal(P.stepGround(p,touched),-1);
  assert.deepEqual(touched,[903,1034]);
  assert.equal(p.x,x);
}
// Diagnose the same sweep through the first unsupported movement, including
// that movement's pushes. The flat log omits initial position corrections.
const query=P.preset("sweep");
let drops=0, movements=0;
for(let yaw=-32768;yaw<=32767;yaw++) {
  const p={...query.start,yaw};
  for(let i=1;i<=query.ticks;i++) {
    touched.length=0;
    const wall=P.stepGround(p,touched);
    movements++;
    assert(!touched.includes(903));
    if(wall<0) {
      assert.equal(wall,-1);
      assert.equal(p.floor,1653);
      drops++;
      break;
    }
  }
}
assert.equal(movements,sweep.work);
assert.equal(drops,sweep.unsupported);
console.log("Known T11 pair reproduced. All",drops,"stops are drops, no 903 movement pushes in the sweep.");

// Drive the real panel and its cancellable batches with an offline DOM stub.
function flush(){while(queue.length) queue.shift()();}
function example(name) {
  elements.scenario.value=name;
  elements.scenario.onchange();
  elements.go.onclick();
}
flush();
assert.match(elements.trace.innerHTML,/997/);
assert.match(elements.plot.innerHTML,/polyline/);
assert.match(elements.summary.innerHTML,/movement transitions/);
assert.equal(elements.wallJP.hidden,false);
if(calc.controllerDemos["approach-1191"]) {
  assert.equal(elements.wallJPLoad.hidden,false);
  assert.match(elements.wallJPHint.textContent,/same speed and facing/);
  elements.wallJPLoad.onclick();
  assert.equal(elements.jpLab.hidden,false);
  assert.equal(elements.jpStart.value,"approach-1191");
  assert.equal(elements.jpMoment.value,"2");
}
if(calc.controllerDemos["prepared-t11"]) {
  const prepared=calc.controllerDemos["prepared-t11"].runs[0].initial;
  assert.equal(calc.controllerAt(prepared),undefined);
}
example("window");flush();
assert.match(elements.summary.innerHTML,/80 candidate/);
assert.equal(elements.wallJPLoad.hidden,true);
elements.replayOne.onclick();flush();
assert.match(elements.summary.innerHTML,/1 matching/);
elements.order.scrollIntoView=()=>{};
elements.sendOrder.onclick();
assert.equal(elements.order.value,"1014 1201 1191");
assert.match(elements.verdict.innerHTML,/Passes/);
example("sector");flush();
assert.equal(elements.matches.hidden,true);
assert.match(elements.summary.innerHTML,/movement transitions.*before ruling out/);
const prior=elements.jpProgram.value;
elements.wallJPOpen.onclick();
assert.equal(elements.jpLab.hidden,false);
assert.equal(elements.jpProgram.value,prior);
if(calc.studyResults["fast-1001"]) {
  example("carry-13292");flush();
  assert.match(elements.wallJPHint.textContent,/differs.*-371\.642700, 0/);
  elements.wallJPLoad.onclick();
  assert.equal(elements.jpStudy.value,"fast-1001");
  assert.equal(elements.jpMoment.value,"37");
  assert.equal(elements.jpYaw.value,"0");
  assert.equal(elements.syaw.value,"-5673");
  elements.sx.value=String(Number(elements.sx.value)+0.01);
  elements.searchInputs.oninput();
  assert.equal(elements.wallJP.hidden,true);
  elements.go.onclick();flush();
  assert.equal(elements.wallJPLoad.hidden,true);
}
example("sweep");elements.cancel.onclick();flush();
assert.match(elements.summary.innerHTML,/Stopped early/);
elements.limit.value="1";
elements.go.onclick();flush();
assert.match(elements.summary.innerHTML,/Limit reached/);
elements.ticks.value="";
elements.go.onclick();flush();
assert.match(elements.summary.innerHTML,/Fill all/);
assert.equal(elements.wallJP.hidden,true);
console.log("OK: calculator controls, plots, backward link, cancellation, partial output and validation.");
