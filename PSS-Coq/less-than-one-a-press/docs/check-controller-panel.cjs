// Unit tests of the generated controller panel. No browser or listener.
const assert = require("node:assert/strict");
const path = require("node:path");
const fs = require("node:fs");
const source = fs.readFileSync(path.resolve(__dirname,"../../../../build/pss-tyler/wall-orders.html"),"utf8");
const ids = Array.from(source.matchAll(/ id="([^"]+)"/g),m=>m[1]);
assert.equal(ids.length,new Set(ids).size);
const code=source.match(/<script>([\s\S]+?)<\/script>/)[1];

function panel(live,fetch) {
  const queue=[];
  const fields=Object.fromEntries(ids.map(k=>[k,{value:"",focus(){},scrollIntoView(){}}]));
  const api=Function("document","setTimeout","fetch",
    code.replace("const jpLive=false;","const jpLive="+live+";")+
    ";return {controllerCases,controllerDemos,studies,studyResults}")(
      {getElementById:k=>fields[k]},cb=>queue.push(cb),fetch);
  while(queue.length)queue.shift()();
  return {...api,fields};
}
function change(field,value) {field.value=value;field.onchange();}
const {controllerCases,controllerDemos,studies,studyResults,fields:f}=panel(false);
assert.equal(Object.keys(controllerCases).length,13);
assert.equal(Object.keys(studies).length,70);
assert.equal(f.jpGo.disabled,true);
assert.equal(f.jpLab.hidden,false);
assert.equal(f.explore.hidden,true);
assert.equal(f.jpWindows.value,"");
assert.equal(f.jpThrough.value,"");
if (controllerDemos["kick-punch"]?.runs[0].transitions) {
  assert.match(f.jpOutcome.innerHTML,/Movement checks · Inherited A/);
  assert.match(f.jpOutcome.innerHTML,/Delayed C-up/);
  assert.match(f.jpOutcome.innerHTML,/Braking with B/);
  assert.match(f.jpOutcome.innerHTML,/3626 · /);
  assert.match(f.jpPick.innerHTML,/Movement match/);
  const rows=controllerDemos["kick-punch"].runs;
  const offset=rows.reduce((total,r)=>total+r.rows.length,0);
  change(f.jpPick,String(offset));
  assert.match(f.jpTrace.innerHTML,/3626/);
  change(f.jpMoment,"2");
  f.jpExtend.onclick();
  assert.equal(f.jpWindows.value,"3");
  assert.equal(f.jpAfter.value,"3");
  assert.equal(f.jpTicks.value,"3");
} else if(controllerDemos["kick-punch"]) {
  assert.match(f.jpOutcome.innerHTML,/Movement checks unavailable/);
}
change(f.jpStart,"prepared-t11");
assert.match(f.jpPrefix.innerHTML,/supplied headings/);
assert.equal(f.jpTicks.value,"174");
if (controllerDemos["prepared-t11"]) {
  assert.match(f.jpOutcome.innerHTML,/pickup 1/);
  assert.match(f.jpTrace.innerHTML,/903 → 1034/);
  assert.match(f.jpTimeline.textContent,/pickup 3853/);
  change(f.jpPick,"1");
  assert.doesNotMatch(f.jpTimeline.textContent,/pickup/);
  change(f.jpPick,"0");
  change(f.jpMoment,"0");
  assert.equal(f.jpTransfer.disabled,false);
  f.jpTransfer.onclick();
  assert.equal(f.eventSearch.hidden,false);
  assert.equal(f.evsample.value,"3679");
  assert.equal(f.evspeed.value,"311.78070068359375");
  f.navjpLab.onclick();
  change(f.jpMoment,"4");
  f.jpExtend.onclick();
  assert.equal(f.jpHistory.value,"held");
  assert.equal(f.jpTicks.value,"5");
  assert.equal(f.jpAfter.value,"5");
  assert.equal(f.jpRows.hidden,true);
  assert.match(f.jpProgram.value,/1 - 0 0$/);
  assert.match(f.jpPrefix.innerHTML,/supplied headings/);
}
for (const [key,t,cu] of [["direct-14485",3674,3607],["repeat-41481",3675,3612],["side-588",3687,3626]]) {
  change(f.jpStudy,"check-"+key);
  assert.equal(f.jpStart.value,"charge-982");
  assert.equal(f.jpAfter.value,String(t-3581));
  assert.equal(f.jpThrough.value,f.jpAfter.value);
  assert.equal(f.jpTicks.value,String(t-3581+12));
  assert.equal(f.jpWindows.value.split(",").length,8);
  const saved=studyResults["check-"+key];
  if(!saved) continue;
  assert.equal(saved.prefix.kind,"controller");
  assert.match(f.jpPick.innerHTML,/Original miss/);
  assert.match(f.jpPick.innerHTML,/Changed action · miss/);
  for (const run of saved.runs) {
    const alt=run.transitions;
    assert.deepEqual([run.hits,alt.tested,alt.hits],[0,192,0]);
    assert.equal(alt.events.pair,undefined);
    assert.equal(alt.samples.find(p=>p.sample===cu).motion,24);
    assert.equal(alt.samples.find(p=>p.sample===cu+1).motion,key==="side-588"?0:1);
    assert.equal(alt.samples.find(p=>p.sample===t).motion,0);
  }
  change(f.jpPick,"1");
  assert.match(f.jpTrace.innerHTML,/class="fail"/);
  f.jpExtend.onclick();
  assert.equal(f.jpThrough.value,"");
  assert.equal(f.jpWindows.value,f.jpTicks.value);
}
for (const [key,landing,hits] of [["direct-14485",3617,17],["repeat-41481",3619,21],["side-588",3633,21]]) {
  change(f.jpStudy,"land-"+key);
  assert.equal(f.jpHistory.value,"held");
  const saved=studyResults["land-"+key];
  if(!saved) continue;
  const run=saved.runs[0], a=run.transitions;
  assert.deepEqual([run.hits,a.tested,a.hits],[0,144,hits]);
  const trace=a.rows[0].trace;
  assert(trace[landing-3582].events.includes("landing"));
  assert(trace[landing+6-3582].horizontal>=306);
  assert.equal(a.events.pair,undefined);
  if(key==="side-588") {
    const row=a.rows.find(r=>r.family==="Sustained stick" && r.variant==="120");
    const p=row.trace[3639-3582];
    assert.equal(p.action,"freefall");
    assert.equal(p.yaw,4096);
    assert(Math.abs(p.speed+334.352)<0.001);
    assert(p.pushes.includes(762));
  }
}
for(const [key,hits,alternates] of [["air-speed-762",441,102],["air-travel-762",0,0]]) {
  change(f.jpStudy,key);
  assert.equal(f.jpThrough.value,"62");
  assert.equal(f.jpTravel.value,hits?"":"306");
  assert.equal(f.jpPhysical.value,"306");
  assert.equal(f.jpExtra.open,true);
  if(!studyResults[key]) continue;
  const [r]=studyResults[key].runs;
  assert.deepEqual([r.tested,r.hits,r.transitions.tested,r.transitions.hits],[1323,hits,120,alternates]);
  if(hits) {
    const path=r.rows[0].trace;
    assert.equal(path[61].action,"backward air kb");
    assert.deepEqual([path[61].x,path[61].z],[path[60].x,path[60].z]);
    assert.equal(path[62].speed,-16);
  }
}
for (const [id,t,wall,speed,yaw,action,up] of [
  ["cost-land-7",3634,735,-323.819427,-32269,"freefall land","braking"],
  ["cost-land-8",3634,735,-304.776276,-32269,"freefall land","turning around"],
  ["cost-405",3629,null,-350.621796,-2051,"braking"],
  ["yaw-exact",3728,1201,-265.358429,-12208,"decelerating","first person"],
  ["yaw-short",3688,1201,298.125092,20156,"decelerating"],
  ["yaw-roll",3605,null,-352.534607,-32269,"backward rollout"],
  ["yaw-crouch",3627,null,-352.991730,-5723,"jump kick","move punching"],
  ["yaw-mouth",3629,null,-359.683838,-2158,"decelerating"]
]) {
  change(f.jpStudy,id);
  assert.equal(f.jpAfter.value,String(t-3581));
  const saved=studyResults[id];
  if (!saved) continue;
  assert.equal(saved.prefix.kind,"controller");
  assert.deepEqual(saved.runs.map(r=>r.held),[true,false]);
  for (const run of saved.runs) {
    const row=run.rows[0],p=row.trace[row.match-1];
    assert.equal(run.transitions.tested,240);
    assert(!run.transitions.events.pair && !run.events.pair);
    assert.equal(p.sample,t);
    if (!run.held && up) { assert.equal(p.action,up); continue; }
    assert.deepEqual([p.action,p.yaw,p.wall],[action,yaw,wall]);
    assert(Math.abs(p.speed-speed)<1e-5);
    if (id.startsWith("cost-land-")) {
      const landing=row.trace.slice(row.match-4,row.match);
      assert.equal(landing[0].sample,3631);
      assert(landing.every(q=>q.z===6475 && q.yaw===p.yaw));
      assert.equal(landing.every(q=>q.speed===p.speed),id==="cost-land-7");
      assert.equal(row.trace[row.match].action,"jump kick");
    }
    if (id==="cost-405") {
      const slide=row.trace[row.match-2], walk=row.trace[row.match-3];
      assert.equal(slide.yaw-walk.yaw,-405);
      assert.equal(slide.action,"crouch slide");
      assert(Math.hypot(p.x-slide.x,p.z-slide.z)>350);
    }
    if (id==="yaw-exact") {
      const next=row.trace[row.match];
      assert.equal(p.yaw+32768,20560);
      assert(Math.abs(next.x-p.x-239.375488)<1e-5 && Math.abs(next.z-p.z+101.310547)<1e-5);
    }
  }
}
for(const [id,t,wall,speed,yaw,x,z] of [
  ["rail-fast",3669,1184,321.783966,8508,99.182167,-6732.611816],
  ["rail-single",3669,1184,321.763733,8508,97.305855,-6732.062988],
  ["rail-wide",3675,1196,312.813904,4600,-258.509064,-6628.105957],
  ["exit-20945",3679,null,310.614502,-4196,1828.857178,-4838.272461],
  ["exit-mirror",3715,1041,-273.183807,-18292,1366.644897,-5119.289063],
  ["exit-delay",3700,1189,285.416321,-6880,1903.334961,-5795.388184],
  ["exit-6828",3683,1041,307.283905,15956,1391.419556,-5012.185547],
  ["exit-791",3674,null,-316.383942,-24158,1751.959351,-5845.389648],
  ["exit-10360",3690,1189,300.305267,-5792,1870.574951,-5850.884766],
  ["exit-tuned",3674,null,315.642700,8508,1206.262695,-5667.058594]
]){
  change(f.jpStudy,id);
  const saved=studyResults[id];
  if(!saved)continue;
  assert.equal(saved.prefix.kind,"controller");
  assert.deepEqual(saved.runs.map(r=>r.held),[true,false]);
  for(const run of saved.runs){
    const row=run.rows[0],p=row.trace[row.match-1];
    assert.deepEqual([p.sample,p.yaw,p.wall],[t,yaw,wall]);
    assert(Math.abs(p.speed-speed)<1e-5 && Math.hypot(x-p.x,z-p.z)<1e-5);
    assert.equal(run.transitions.tested,192);
    assert(!run.transitions.events.pair && !run.events.pair);
  }
}
for (const [id,t,wall,speed,yaw] of [
  ["bend-1",3678,null,312.383942,-4196],
  ["bend-9043",3679,null,310.614197,-4196],
  ["west1511",3687,1038,308.328094,23410],
  ["fork1511",3687,1038,307.251038,23410],
  ["coast1184",3691,1184,288.273712,8508],
  ["coast1189",3713,1189,267.394196,-5792],
]){
  change(f.jpStudy,id);
  const saved=studyResults[id];
  if(!saved)continue;
  assert.equal(saved.prefix.kind,"controller");
  assert.deepEqual(saved.runs.map(r=>r.held),[true]);
  const run=saved.runs[0], p=run.rows[0].trace[t-3582];
  assert.deepEqual([p.sample,p.wall,p.yaw],[t,wall,yaw]);
  assert(Math.abs(p.speed-speed)<1e-5);
  assert.equal(run.transitions.tested,192);
  assert(!run.transitions.events.pair && !run.events.pair);
}
for(const id of ["west-3637","east-3637"]){
  change(f.jpStudy,id);
  const saved=studyResults[id];
  if(!saved)continue;
  const west=id==="west-3637";
  assert.deepEqual(saved.runs.map(r=>r.transitions.hits),[west?13:0,0]);
  const held=saved.runs[0];
  const trace=(held.rows[0]||held.transitions.rows.find(r=>r.reference)).trace;
  const at=t=>trace[t-3582];
  if(west){
    assert.equal(at(3638).yaw,1568);
    assert.equal(at(3651).action,"freefall");
    assert(Math.abs(at(3651).speed+313.623)<.001);
    assert.equal(at(3652).speed,0);
  }else{
    assert(at(3720).pushes.includes(1041));
    assert.equal(at(3720).yaw,1148);
    assert(!at(3720).events.includes("reverse"));
  }
}
change(f.jpStudy,"third");
assert.equal(f.jpStart.value,"lip-landing");
assert.equal(f.jpAfter.value,"17");
assert.match(f.jpProgram.value,/B\+CU -10 120/);
if (studyResults.third) {
  assert.match(f.jpTrace.innerHTML,/29.596/);
  assert.match(f.jpTrace.innerHTML,/327.455/);
  assert.equal(studyResults["lip-rise"].runs[0].hits,53);
  assert.equal(studyResults["third-grid"].runs[0].hits,1250);
  assert.equal(studyResults.slide.runs[0].tested,65536);
  assert.equal(studyResults["1136"].runs[0].hits,0);
  if(studyResults["1136"].runs[0].transitions) {
    change(f.jpStudy,"1136");
    assert.match(f.jpPick.innerHTML,/Original miss/);
    assert.match(f.jpOutcome.innerHTML,/Movement checks/);
  }
  assert.deepEqual(studyResults.pickup.runs.map(r=>[r.tested,r.hits,r.ended]),[[135,15,9],[135,0,9]]);
  assert(studyResults.exit.runs.every(r=>r.tested===1296 && r.rows.length===1));
}
change(f.jpStudy,"clear-698");
assert.match(f.jpProgram.value,/12,13,14 -18/);
assert.equal(f.jpHistory.value,"both");
if (studyResults["clear-698"]) {
  assert.match(f.jpTrace.innerHTML,/359.969/);
  assert.match(f.jpTrace.innerHTML,/97.068/);
  change(f.jpPick,"1");
  assert.match(f.jpTrace.innerHTML,/40.488/);
  assert.equal(studyResults["clear-698"].runs[1].rows[0].trace[1].action,"walking");
}
for(const [key,t,wall,yaw] of [["second-fast",3718,1190,-6958],["second-close",3726,1189,-10708]]) {
  change(f.jpStudy,key);
  if (studyResults[key]) {
    const {trace,match}=studyResults[key].runs[0].rows[0];
    const p=trace[match-1];
    assert.deepEqual([p.sample,p.wall,p.yaw],[t,wall,yaw]);
    assert.equal(f.jpTransfer.disabled,false);
  }
}
change(f.jpStudy,"second-east");
assert.equal(f.jpStart.value,"rear-aim");
if (studyResults["second-east"]) {
  const [held,up]=studyResults["second-east"].runs;
  const [kick,skip]=held.rows;
  assert(kick.trace.every(p=>!p.pushes.includes(698)));
  assert.equal(kick.trace.at(-1).wall,1189);
  assert.equal(kick.trace[48].speed,-343.157470703125);
  assert.equal(skip.trace[48].speed,0);
  assert.equal(up.rows.find(r=>r.number===1).trace[33].action,"move punching");
}
change(f.jpStudy,"east-walk");
if (studyResults["east-walk"]) {
  const [held,up]=studyResults["east-walk"].runs;
  const trace=held.rows[0].trace;
  assert(trace.every(p=>!p.pushes.includes(698)));
  assert.equal(trace[38].speed,-348.1227111816406);
  assert.equal(trace.at(-1).speed,275.1227111816406);
  assert.equal(up.rows[0].trace.at(-1).speed,0);
}
for(const [key,checks] of [
  ["speed-1198",[[3670,"wall",997],[3680,"wall",1198],[3688,"speed",-300.7838439941406]]],
  ["via-1198",[[3689,"wall",1191],[3691,"floor",1508],[3691,"speed",-295.1259460449219],[3692,"yaw",-28959]]],
  ["fast-3618",[[3618,"speed",-371.39373779296875],[3619,"yaw",0]]]
]){
  change(f.jpStudy,key);
  if(!studyResults[key]) continue;
  for(const r of studyResults[key].runs){
    assert(r.rows.length);
    for(const row of r.rows) for(const [sample,field,value] of checks)
      assert.equal(row.trace[sample-3582][field],value);
  }
}
for (const [id,speed,end] of [["aim-770",-357.7838439941406,3677],["near-1508",-355.3896179199219,3678]]) {
  change(f.jpStudy,id);
  if(!studyResults[id])continue;
  for (const branch of studyResults[id].runs) {
    assert.equal(branch.hits,1);
    const path=branch.rows[0].trace;
    const aim=path.find(p=>p.sample===3618);
    assert.equal(aim.yaw,-5720);
    assert.equal(aim.speed,speed);
    assert.deepEqual(path.filter(p=>p.events.includes("reverse")).map(p=>p.wall),
                     [770,779,770,1130,1139,997,1198,1191]);
    assert.equal(path.at(-1).floor,1508);
    assert.equal(path.at(-1).sample,end);
    assert.equal(path.at(-1).yaw,-28856);
  }
}
for (const [id,times,order] of [
  ["turn-5841",[3619,3624,3629,3635,3645],[770,779,770,785,1212]],
  ["order-5841",[3620,3625,3631,3637,3644,3657,3667,3675],[770,779,770,1130,1139,997,1198,1191]],
  ["via-1197",[3619,3624,3629,3635,3644,3656,3666,3673],[770,779,770,785,1140,997,1197,1191]]
]) {
  change(f.jpStudy,id);
  if(!studyResults[id])continue;
  assert.equal(studyResults[id].runs.length,2);
  for (const run of studyResults[id].runs) {
    assert.equal(run.hits,1);
    const path=run.rows[0].trace;
    assert.equal(path[29].yaw,-5841);
    const turns=path.filter(p=>p.events.includes("reverse"));
    assert.deepEqual(turns.map(p=>p.wall),order);
    assert.deepEqual(turns.map(p=>p.sample),times);
    if(id==="via-1197") {
      assert.equal(path.at(-1).floor,1508);
      assert.equal(path.at(-1).speed,-299.67633056640625);
      assert.equal(path.at(-1).yaw,-28977);
    }
  }
}
for(const [id,t,speed,yaw,floor,order] of [
  ["east-3605",3608,-380.0985412597656,-24576,1652,[]],
  ["west-1128",3678,297.88385009765625,7753,1507,[770,779,770,1128,1209,1055,1007,1201,1193]],
  ["west-1001-38",3678,-295.4716491699219,-28809,1508,[770,779,770,1130,1139,1001,1198,1191]],
  ["direct-14485",3674,316.58746337890625,8508,1509,[1135,1007,1204,1015,1201,1026,1184]],
  ["side-588",3687,301.88385009765625,-58,1501,[770,779,770,772,1212,1059,1007,1202,1191]],
  ["repeat-41481",3678,311.72174072265625,-4196,1513,[1136,1008,1200,1193,1188]]
]){
  change(f.jpStudy,id);
  if(!studyResults[id])continue;
  assert.equal(studyResults[id].runs.length,2);
  for(const branch of studyResults[id].runs) {
    assert.equal(branch.hits,1);
    const trace=branch.rows[0].trace;
    const p=trace.at(-1);
    assert.deepEqual([p.sample,p.speed,p.yaw,p.floor],[t,speed,yaw,floor]);
    assert.deepEqual(trace.filter(q=>q.events.includes("reverse")).map(q=>q.wall),order);
  }
}
for (const [id,speed,yaw,order] of [
  ["fast-1001",-371.6427001953125,0,[1135]],
  ["reset-5673",-372.7271423339844,0,[1135]],
  ["west-5673",-355.1895751953125,-5673,[770,779,770,1130,1139,1001,1198,1191]],
  ["west-1001",-355.5087585449219,-5664,[770,779,770,1130,1139,1001,1198,1191]]
]) {
  change(f.jpStudy,id);
  if(!studyResults[id])continue;
  assert.equal(studyResults[id].runs.length,2);
  for(const branch of studyResults[id].runs) {
    assert.equal(branch.hits,1);
    const trace=branch.rows[0].trace;
    const start=trace.find(p=>p.sample===3618);
    assert.equal(start.speed,speed);
    assert.equal(start.yaw,yaw);
    assert.deepEqual(trace.filter(p=>p.events.includes("reverse")).map(p=>p.wall),order);
  }
}
change(f.jpStudy,"side-1508");
if(studyResults["side-1508"]){
  for(const r of studyResults["side-1508"].runs){
    assert.equal(r.tested,4);
    const trace=r.rows[0].trace;
    assert.equal(trace[107].wall,1191);
    assert.equal(trace[109].floor,1508);
    assert.equal(trace[109].yaw,-28883);
    assert.equal(trace[109].speed,-293.3768615722656);
    assert.equal(trace[110].floor,1513);
  }
}
for(const key of ["brake-1410","air-1512","closer-1062","shorter-997"]){
  change(f.jpStudy,key);
  if(!studyResults[key]) continue;
  assert.deepEqual(studyResults[key].runs.map(r=>r.held),[true,false]);
  for(const {rows} of studyResults[key].runs){
    const at=(row,n)=>row.trace[n-3607];
    if(key==="brake-1410"){
      assert.deepEqual(rows.map(r=>at(r,3646).yaw).sort((a,b)=>a-b),[-4966,-4471,-4034]);
      for(const row of rows){
        assert.equal(at(row,3645).floor,1410);
        assert.equal(at(row,3645).speed,-339.1416320800781);
        assert.equal(Math.abs(at(row,3647).speed)<98,at(row,3646).action==="butt slide");
      }
    }else if(key==="air-1512"){
      assert.equal(rows.length,2);
      for(const row of rows){
        assert.equal(at(row,3689).wall,1191);
        assert.equal(at(row,3693).floor,1512);
        assert.equal(at(row,3703).action,"freefall");
        assert.equal(at(row,3704).first,false);
      }
      assert.notEqual(at(rows[0],3704).vx,at(rows[1],3704).vx);
    }else if(key==="closer-1062"){
      assert.equal(at(rows[0],3707).wall,1189);
      assert.equal(at(rows[0],3707).yaw,-8228);
    }else{
      assert.equal(at(rows[0],3676).wall,997);
      assert.equal(at(rows[0],3705).wall,1190);
      assert.equal(at(rows[0],3705).yaw,-10678);
    }
  }
}
change(f.jpStudy,"early-1136");
if (studyResults["early-1136"]) {
  for (const r of studyResults["early-1136"].runs) {
    assert.equal(r.tested,4);
    const trace=r.rows[0].trace;
    assert.deepEqual(trace[27].pad,[8,-40,-112]);
    assert.equal(trace[51].wall,1136);
    assert.deepEqual(trace[55].pushes,[1063,1064]);
    assert.equal(trace[55].yaw,14416);
    assert.equal(trace[56].wall,1062);
    assert.equal(trace[93].wall,1191);
    assert.equal(trace[100].wall,1189);
    assert.equal(trace[100].speed,281.08380126953125);
  }
}
f.jpOptions.oninput();
assert.equal(f.jpStudy.value,"");
assert.equal(f.jpRows.hidden,true);
f.navexplore.onclick();
assert.equal(f.explore.hidden,false);
assert.equal(f.jpLab.hidden,true);
console.log("Offline examples, study selection, histories, branching and ground handoff passed.");

// Split a recorded response across arbitrary stream boundaries.
async function streamTest() {
  let requested;
  const l=panel(true,async (url,init)=>{
    assert.equal(url,"/search");
    requested=JSON.parse(init.body);
    const lines=[{type:"progress",done:0,total:4,phase:"Replaying"},
      controllerDemos["kick-punch"]||{type:"error",error:"Expected sample"}];
    const data=Buffer.from(lines.map(row=>JSON.stringify(row)+"\n").join(""));
    const chunks=[data.subarray(0,5),data.subarray(5,100),data.subarray(100)];
    return {ok:true,body:{getReader:()=>({read:async()=>({done:!chunks.length,value:chunks.shift()})})}};
  }).fields;
  assert.equal(l.jpGo.disabled,false);
  await l.jpGo.onclick();
  assert.equal(requested.program,"1 CU,B+CU -34 -128");
  assert.equal(requested.history,"both");
  if (controllerDemos["kick-punch"]) {
    assert.match(l.jpProgress.textContent,/Live JP result/);
    change(l.jpPick,"1");
    assert.match(l.jpTrace.innerHTML,/jump kick/);
  }
  l.jpTravel.value="4.5";
  l.jpThrough.value="3";
  l.jpWindows.value="1,2";
  await l.jpGo.onclick();
  assert.equal(requested.windows,"1,2");
  assert.equal(requested.through,3);
  assert.equal(requested.travel,4.5);
  const job=l.jpGo.onclick();
  l.jpStop.onclick();
  await job;
  assert.match(l.jpProgress.textContent,/Stopped/);
  l.jpTicks.value="";
  await l.jpGo.onclick();
  assert.match(l.jpOutcome.innerHTML,/Fill/);
  console.log("Streaming, cancellation and input validation passed.");
}
streamTest().catch(e=>{console.error(e);process.exitCode=1;});
