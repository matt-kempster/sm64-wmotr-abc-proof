// Run against the generated, self-contained page. No browser or network.
const assert=require("node:assert/strict");
const fs=require("node:fs");
const path=require("node:path");
const html=fs.readFileSync(path.resolve(__dirname,"../../../../build/pss-tyler/wall-orders.html"),"utf8");
const fields=Object.fromEntries(Array.from(html.matchAll(/ id="([^"]+)"/g),([,id])=>[id,{value:""}]));
const code=html.match(/<script>([\s\S]+?)<\/script>/)[1];
const pending=[];
const api=Function("document","setTimeout",code+
  ";return {records,planner,eventFinder,makeEventFinder,rows,studyResults};")(
    {getElementById:id=>fields[id]},fn=>pending.push(fn));
const E=api.eventFinder, drain=()=>{while(pending.length) pending.shift()();};
function run(name,patch={},finder=E) {
  const {stats,iterator}=finder.search({...E.preset(name),...patch});
  for(const _ of iterator) {}
  return stats;
}
drain();

// Flat JP logs exclude setup. Optional observation must preserve motion,
// end-of-movement turns and both radii of all four movement queries.
let pushes=0,turns=0;
for(const c of api.records.cases) {
  const p={...c.start};
  for(let i=p.sample+1;i<=c.end.sample;i++) {
    const flat=[],parts=[],reference={...p};
    const expected=api.planner.stepGround(reference);
    const action=api.planner.stepGround(p,flat,b=>parts.push(b));
    assert.equal(action,expected);
    assert.deepEqual(p,reference);
    assert.deepEqual(parts.filter(b=>b.kind==="floor").map(b=>b.quarter),[0,1,2,3,4]);
    const queried=parts.filter(b=>b.kind==="push" && b.quarter>0);
    assert.deepEqual(queried.flatMap(b=>b.ids),flat);
    assert.deepEqual(flat,c.contacts.find(t=>t.sample===i)?.walls||[]);
    assert.equal(action,c.turns.find(t=>t.sample===i)?.wall||0);
    pushes+=flat.length;
    if(action>0) turns++;
    const change=c.adjustments.find(t=>t.sample===i);
    if(change) p.yaw=change.yaw;
  }
}
assert.equal(pushes,561);
assert.equal(turns,119);
console.log("Ground observer matched all",pushes,"JP movement pushes and",turns,"turns.");

for(const [demo,prior] of [["carry13292","carry-13292"],["carry48","carry-48"],["carry5766","carry-5766"],["simultaneous","side-1198"],["raise997","raise-997"],["raise1001","raise-1001"],["return1197","aim-8866"],["return770","aim-14966"]]){
  const original=api.records.cases.find(r=>r.name===prior).end;
  const q=E.preset(demo);
  for(const key of ["x","y","z","sample"])assert.equal(original[key],q[key]);
  if(demo.startsWith("carry"))assert.equal(original.speed,q.speed);
  assert.equal(run(demo).best[0].tick,5);
  assert.equal(run(demo,{yaw:original.yaw,speed:original.speed,until:original.speed}).best.length,0);
}
const positive=run("via1034").best[0];
assert.equal(positive.tick,4);
assert.equal(positive.point.quarter,1);
assert.equal(positive.point.floor,1653);
assert.equal(positive.point.height,-8191);
assert.equal(positive.point.x,919.8112182617188);
assert.equal(positive.point.z,-5598.888671875);
assert.deepEqual(positive.pushes.map(b=>b.ids),[[903,1034]]);
assert.equal(positive.speed,310.78070068359375);
assert(positive.paired && positive.point.drop);
const bypass=run("bypass").best[0];
assert.equal(bypass.tick,6);
assert.deepEqual(bypass.point,positive.point);
assert.equal(run("bypass",{mode:"turn",ids:"1189"}).best[0].tick,2);
assert.equal(run("bypass",{mode:"turn",ids:"1190"}).hits,0);
// 1190 then 1189 appears twice in the flat movement log but never within
// a single query. They belong to the lower and upper queries respectively.
assert.equal(run("bypass",{mode:"push",ids:"1190 1189"}).hits,0);
assert.equal(run("bypass",{mode:"push",ids:"1190",radius:24}).hits,1);
assert.equal(run("bypass",{mode:"push",ids:"1190",radius:50}).hits,0);
assert.equal(run("bypass",{mode:"coast"}).best[0].tick,1);
assert.equal(run("bypass",{mode:"coast",earliest:2}).best[0].tick,3);
assert.equal(run("bypass",{mode:"pair",minX:920}).hits,0);
assert.equal(run("bypass",{mode:"pair",minX:919}).hits,1);

const neighbor=run("via1038").best[0];
assert.equal(neighbor.tick,3);
assert.equal(neighbor.point.quarter,4);
assert.equal(neighbor.point.x,921.0626220703125);
assert.deepEqual(neighbor.pushes.map(b=>b.ids),[[903,1038]]);
assert.equal(run("miss").hits,0);
assert.equal(run("miss",{mode:"push",ids:"1038 1038"}).hits,0);
assert.equal(run("miss",{mode:"push",ids:"1189"}).hits,0); // setup only
assert.equal(run("miss",{mode:"turn",ids:"1038"}).hits,1);
const speeds={speed:328.375,until:328.625,speedStep:1/32};
const narrow=run("miss",{...speeds,rank:"slow"});
assert.equal(narrow.starts,9);
assert.equal(narrow.hits,4);
assert.equal(narrow.best[0].start.speed,328.40625);
assert.equal(run("miss",{...speeds,rank:"fast"}).best[0].start.speed,328.5);
assert.equal(run("glance").best[0].point.x,1353.7308349609375);
assert.equal(run("glance",{mode:"turn"}).hits,0);
const unpaired=run("freefall");
assert.equal(unpaired.hits,1);
assert.equal(unpaired.drops,1);
assert.equal(unpaired.pairs,0);
assert.equal(run("freefall",{mode:"launch"}).hits,0);
assert.equal(run("freefall",{mode:"push",ids:"1191"}).hits,0);

// Synthetic counterexamples guard against accidental matching across
// radii, quarters or setup and treating a later drop as a launch.
const fake=api.makeEventFinder((s,flat,observe)=>{
  observe({kind:"push",quarter:1,radius:50,ids:[903,1034]});
  observe({kind:"floor",quarter:1,x:919,z:0,drop:false});
  observe({kind:"floor",quarter:2,x:919,z:0,drop:true});
  return -1;
},api.rows,api.records);
assert.equal(run("via1034",{mode:"pair"},fake).hits,1);
assert.equal(run("via1034",{mode:"launch"},fake).hits,0);
for(const [quarter,radius,ids] of [[0,50,[903,1038]],[1,24,[903,1034]],[3,50,[903,904,1038]]])
  assert.equal(E.pair({quarter,radius,ids}),false);

const sweep=run("sweep1191");
assert.equal(sweep.starts,65536);
assert.equal(sweep.work,826896);
assert.equal(sweep.drops,10254);
assert.equal(sweep.pairs,0);
assert.equal(sweep.launches,0);
assert.equal(sweep.best.length,40);
assert(!sweep.limited);
assert.equal(run("via1034",{x:8192}).missFloor,1);
assert.equal(run("via1034",{speed:2,until:2}).low,1);
assert.equal(run("via1034",{limit:3}).limited,true);
assert.equal(run("via1034",{limit:4}).limited,false);
assert.equal(run("bypass",{until:-317,speedStep:0.1,yaw:32767,spread:1}).starts,9);
assert.throws(()=>run("miss",{speedStep:0}),/Speed step/);
assert.throws(()=>run("miss",{mode:"push",ids:"99999"}),/known wall/);
assert.throws(()=>run("miss",{yawStep:0}),/Facing step/);
console.log("Both T11 triangles, separated contacts, ordinary drop, sweep of 65,536 headings and validation passed.");

assert.match(fields.evTrace.innerHTML,/903 → 1034/);
assert.match(fields.evHit.textContent,/3680 · Q1/);
function start(name) {
  fields.evCase.value=name;
  fields.evCase.onchange();
  fields.evRun.onclick();
}
start("via1038");drain();
assert.match(fields.evTrace.innerHTML,/903 → 1038/);
assert.match(fields.evSummary.innerHTML,/movement transitions/);
if (api.studyResults["via-1198"]) {
  start("simultaneous");drain();
  assert.equal(fields.evJPLoad.hidden,false);
  assert.match(fields.evJPHint.textContent,/differs.*-295\.125946, -28959/);
  fields.evJPLoad.onclick();
  assert.equal(fields.jpLab.hidden,false);
  assert.equal(fields.jpStudy.value,"via-1198");
  assert.equal(fields.jpMoment.value,"110");
  assert.equal(fields.evyaw.value,"-7376");
}
start("miss");drain();
assert.match(fields.evSummary.innerHTML,/0 matching/);
assert.match(fields.evSummary.innerHTML,/movement transitions.*before ruling out/);
assert.equal(fields.evJP.hidden,false);
assert.equal(fields.evJPLoad.hidden,true);
fields.naveventSearch.onclick();
fields.evJPOpen.onclick();
assert.equal(fields.jpLab.hidden,false);
assert.match(fields.evTrace.innerHTML,/Turn 1038/);
start("sweep1191");
fields.evStop.onclick();
drain();
assert.match(fields.evSummary.innerHTML,/Stopped early/);
fields.evlimit.value="1";fields.evRun.onclick();drain();
assert.match(fields.evSummary.innerHTML,/Work limit reached/);
fields.evCopy.onclick();
assert.equal(fields.evx.value,fields.sx.value);
assert.equal(fields.evspread.value,fields.spread.value);
fields.evspeed.value="";
fields.evRun.onclick();
assert.match(fields.evProgress.textContent,/Fill in/);
assert.equal(fields.evJP.hidden,true);
console.log("Event controls, trace selection, copy, cancellation and cap passed.");
