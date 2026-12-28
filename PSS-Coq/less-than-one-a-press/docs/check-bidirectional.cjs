// Offline tests for both the exported viewer and its two search directions.
"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const root=path.resolve(__dirname,"../../../../build/pss-tyler/bidirectional");
const html=fs.readFileSync(process.argv[2]||path.join(root,"expanded/index.html"),"utf8");
assert(!html.includes("@@"));
const elements=Object.fromEntries([...html.matchAll(/ id="([^"]+)"/g)].map(m=>[m[1],{value:"",innerHTML:""}]));
for(const tag of html.matchAll(/<input [^>]*id="([^"]+)"[^>]*>/g)){
  elements[tag[1]].value=tag[0].match(/ value="([^"]+)"/)?.[1]||"";
}
elements.archive.textContent=html.split('id="archive">')[1].split("</script>")[0];
elements.techniques.checked=true;
for(const [id,val] of Object.entries({held:"held",source:"all",viable:"space",goal:"0"}))elements[id].value=val;
Object.defineProperty(elements.params,"innerHTML",{set(markup){
  for(const [,id] of markup.matchAll(/ id="([^"]+)"/g))elements[id]={value:""};
}});
const doc={getElementById:k=>elements[k]};
const code=html.split("<script>")[1].split("</script>")[0];
const api=Function("document","setTimeout",code+"\nreturn {join,render,bank,model,goals,queue,get:()=>report,results};")(doc,fn=>fn());
const {join,goals,model,bank}=api;
assert.ok(api.get(),elements.coverage.textContent);
assert.equal(api.get().stats.limited,false);
const timers=bank.routes.some(r=>r.id==="timer-chain-held");
assert.equal(api.get().stats.branches,timers?1380:510);
assert.equal(api.get().catalog.filter(w=>w.enter.length).length,332);
assert.deepEqual(api.get().catalog.find(w=>w.id===1190).enter,[[-7633,-7618]]);
assert.equal(api.get().catalog.find(w=>w.id===1184).enter.length,0);
assert.equal(join.allowance(-6647,[1042,1189],goals[0]).gap,3928);
assert.equal(join.allowance(-6647,[],goals[0]).gap,7370);
for(const first of [1022,1026]){
  for(const [ids,gap] of [[[969,907,900],26],[[1184,1027,900],104]]){
    const result=join.fixedOrder([first,...ids],goals[0]);
    assert.equal(result.blocked,first);
    assert.equal(result.min,gap);
    assert.equal(result.nearest,-3012);
  }
}
assert.equal(join.fixedOrder([1184],goals[0]).min,4851);
assert.deepEqual(join.fixedOrder([1189],goals[0]).enter,[[-7633,-7618]]);
assert.deepEqual(join.fixedOrder([907,1355,975],goals[0]).enter,[[-2575,-2560]]);
assert.deepEqual(join.fixedOrder([907,1355,1189],goals[0]).enter,[[-2619,-2604]]);
const lead=join.leading(907,-1,[-2575,-2560]);
assert.ok(Math.abs(lead[1][0]+5917)<1e-6);
assert.equal(join.canLead(lead,{x:-258,z:-5623}),false);
assert.equal(join.canLead(lead,{x:-31,z:-5634}),true);
const pair={x:-258.16156005859375,z:-5623.1416015625};
assert.ok(join.canLead(join.leading(1027,-1,[-2541,-2526]),pair));
assert.ok(!join.canLead(join.leading(1027,-1,[-2541,-2526],300),pair));
assert.throws(()=>join.query({target:goals[1],coast1509:true}));
for(const [k,e] of [[5,797],[6,529],[7,196]]){
  const p=join.at("direct-14485-held",3674-k);
  assert.ok(join.extra1509(p,k,goals[0])>e);
}
elements.coast.checked=elements.approach.checked=true;
elements.order.value="1026 969 907 900";
api.render();
assert.deepEqual(api.get().catalog.filter(v=>v.windows.length).map(v=>v.id),[975,976,1189,1190]);
assert.ok(api.get().stats.shortTravel>0);
assert.match(elements.ordinary.textContent,/26 yaw/);
assert.match(elements.ordinary.textContent,/900/);
elements.coast.checked=elements.approach.checked=false;
elements.order.value="1042 1189";
api.render();
assert.ok(api.queue().candidates.length);
assert.match(elements.compare.innerHTML,/268.425/);
assert.match(elements.delta.textContent,/2048/);
assert.match(elements.allow.textContent,/3928/);
assert.ok(api.results.groups["control-held"].joined>0);
assert.equal(join.reflect(-6647,model.rows[1042][0]),-11561);
for(const n of [23664,-10825,-16384]){
  let accepted=0;
  for(let h=-32768;h<32768;h++){
    const r=join.reflect(h,n);
    if(r!==null){assert.equal(join.reflect(r,n),h);accepted++;}
  }
  assert.equal(accepted,43688);
}
const calibration=join.simulate({...model.calibration,action:"decelerating"},1);
assert.deepEqual([calibration.steps[0].wall,calibration.end.x,calibration.end.y,
  calibration.end.z,calibration.end.yaw,calibration.end.speed],
  [1189,model.exit.x,model.exit.y,model.exit.z,model.exit.yaw,model.exit.speed]);
assert.equal(join.query({target:goals[0],limit:1}).stats.limited,true);
assert.throws(()=>join.query({target:goals[0],ticks:21}));
assert.throws(()=>join.query({target:goals[0],lastWalls:[-975]}));
assert.throws(()=>join.query({target:goals[0],lastWalls:[975],maxTurns:0}));
assert.throws(()=>join.query({target:goals[3],lastWalls:[975]}));
elements.held.value="both";elements.outer.onclick();
assert.deepEqual(api.get().lastWalls,[975,976]);
assert.match(elements.railScope.textContent,/48 units/);
assert.equal(api.get().stats.limited,false);
assert.equal(api.get().contacts.filter(c=>c.turn===975||c.turn===976).length,0);
assert.ok(!api.get().hits.length&&!api.get().measured.length);
if(bank.routes.some(r=>r.id==="outer-free-held")){
  for(const side of ["held","up"]){
    const c=api.get().contacts.find(c=>c.route==="outer-free-"+side&&c.sample===3702);
    assert.deepEqual(c.pushes,[974,975]);
    assert.equal(c.before.yaw,c.after.yaw);
    assert.ok(c.before.speed < -280&&c.after.speed < -279&&!c.turn);
    assert.ok(!api.get().contacts.some(c=>c.pushes.includes(976)));
  }
  assert.match(elements.history.innerHTML,/279.236/);
}
elements.held.value="held";
elements.goal.value="1";elements.goal.onchange();
assert.equal(api.get().target.floor,1507);
assert.equal(elements.railScope.textContent,"");
elements.exitPair.onclick();
assert.deepEqual(api.get().penultimate,[1041,1045]);
assert.equal(api.get().turnAtEnd,true);
assert.equal(api.get().turnGap,3);
assert.equal(api.get().stats.limited,false);
assert.deepEqual(api.get().catalog.find(w=>w.id===1189).windows.map(x=>x.delay),[0]);
assert.deepEqual(api.get().catalog.find(w=>w.id===1189).enter,[[-7328,-7328]]);
assert.deepEqual(join.fixedOrder([1045,1189],goals[1]).enter,[[-20696,-20696]]);
// Positive static calibration only. No assisted row goes into the JP bank.
const fixture={x:1586,y:-2170,z:-4977,yaw:-20696,speed:319.6427001953125,floor:1514,
               sample:3670,action:"decelerating",pushes:[],turn:null};
const timed={target:goals[2],lastWalls:[1189],turnAtEnd:true,penultimate:[1042],turnGap:3,ticks:6,maxTurns:2};
const calibration1041=join.simulate(fixture,4);
assert.deepEqual(calibration1041.steps.map(s=>s.wall),[1041,0,0,1189]);
assert.equal(calibration1041.end.speed,goals[1].speed);
assert.equal(calibration1041.end.yaw,-14322);
assert.ok(Math.hypot(calibration1041.end.x-goals[1].x,calibration1041.end.z-goals[1].z)<.5);
const isolated=require("./wall-join.js")(model,{routes:[{id:"isolated",source:"calibration",rows:[fixture]}]},require("./wall-ground.js"));
assert.ok(isolated.query({...timed,penultimate:[1041,1045],approach:true,target:goals[1]})
  .hits.some(r=>r.sample===3670&&r.steps===4&&r.match===null));
for(const d of [0,-2,1.5,6])assert.throws(()=>join.query({...timed,turnGap:d}));
assert.throws(()=>join.query({...timed,lastWalls:[]}));
assert.throws(()=>join.query({...timed,turnAtEnd:false}));
for(const [opts,expected] of [[{},true],[{turnGap:2},false],[{penultimate:[1041]},false]]){
  const result=join.query({...timed,...opts});
  for(const list of [result.hits,result.measured])
    assert.equal(list.some(r=>r.route==="stick-42-held"&&r.sample===3690),expected);
}

elements.goal.value="2";elements.goal.onchange();
assert.ok(api.get().hits.some(r=>r.route==="stick-42-held"&&r.sample===3690&&r.match&&r.walls.join()==="1042,1189"));
assert.equal(api.get().stats.drift,0);
elements.lastWalls.value="1189";api.render();
assert.ok(api.get().hits.some(r=>r.route==="stick-42-held"&&r.sample===3690&&r.match));
assert.ok([...api.get().hits,...api.get().measured,...api.get().budget].every(a=>a.walls.at(-1)===1189));
elements.lastWalls.value="1042";api.render();
assert.ok(!api.get().hits.some(r=>r.route==="stick-42-held"&&r.sample===3690&&r.match));
assert.ok([...api.get().hits,...api.get().measured,...api.get().budget].every(a=>a.walls.at(-1)===1042));
elements.lastWalls.value="";
elements.approach.checked=true;api.render();
assert.ok(api.get().hits.some(r=>r.route==="stick-42-held"&&r.sample===3690&&r.match));
elements.approach.checked=false;
elements.held.value="up";elements.techniques.checked=false;api.render();
assert.equal(api.get().stats.branches,0);
assert.ok(api.get().hits.some(r=>r.route==="stick-42-up"&&r.sample===3690&&r.match));
elements.held.value="both";elements.source.value="1220";elements.techniques.checked=true;api.render();
assert.equal(api.get().stats.routes,timers?15:4);
assert.equal(api.get().stats.branches,timers?450:120);
elements.wall.value="1190";elements.viable.value="all";elements.wall.oninput();
assert.match(elements.windows.innerHTML,/1190/);
const r=bank.routes.find(r=>r.id==="arch-slide-held");
const seq=r.transitions[0],k=seq.branches.findIndex(b=>b.family==="Sustained stick"&&b.pads[0][1]===-120);
const costs=join.edges(r,seq,k);
assert.deepEqual(costs.map(e=>e.yaw),[512,512,512,512]);
assert.equal(costs.reduce((a,b)=>a+b.cost,0),seq.branches[k].delta.loss);
const last=seq.branches[k].rows.at(-1);
const measured={...goals[2],x:last.x,y:last.y,z:last.z,floor:last.floor,action:last.action,
                speed:last.speed,yaw:[last.yaw,last.yaw]};
const options={target:measured,source:"1220",ticks:4,maxTurns:0};
assert.ok(join.query(options).measured.some(x=>x.branch?.index===k&&x.route===r.id&&x.delta.length===4));
assert.ok(!join.query({...options,techniques:false}).measured.length);
elements.goal.value="3";elements.goal.onchange();
assert.equal(api.get().catalog.length,0);
assert.ok(api.queue().candidates.some(c=>c.branch?.index===k&&c.route===r.id));
assert.match(elements.allow.textContent,/measured airborne/);
if(timers){
  elements.held.value="held";
  for(const [index,goal] of [[4,"land1510"],[5,"resetT11"]]){
    elements.goal.value=String(index);
    elements.goal.onchange();
    const r=api.get();
    assert.equal(r.target.id,goal);
    assert.equal(r.techniques.logged,r.stats.rows);
    assert.equal(r.techniques.fast,0);
    assert.ok(r.techniques.near&&r.techniques.reset&&r.techniques.brakeB&&r.techniques.rebuild);
    assert.equal(r.measured.length+r.hits.length,0);
    assert.match(elements.targetNote.textContent,/stored yaw/);
    assert.ok(api.queue().candidates.length);
  }
  const target=goals[4].speed;
  // At +304.25, either pure budget permits the trip. Their combination
  // excludes 8041 units of turn even with all thirty movements available.
  assert.ok(join.airTurn(304.25,30,8040,target));
  assert.ok(!join.airTurn(304.25,30,8041,target));
  assert.ok(!join.airTurn(304.25,30,14216-5400-512,target));
  assert.ok(join.airTurn(target,0,0,target));
  for(const [n,min,peak] of [[25,303.890625,122.22843170166016],[30,303.140655517578125,122.97843933105469]]){
    assert.equal(join.airNeed(target,n),min);
    assert.equal(join.airMax(min,n),target);
    assert.equal(join.airMax(min-2**(-15),n),307.64044189453125);
    assert.equal(join.airMax(118.4783935546875,n),peak);
  }
  const air=join.at("timer-freefall-984-held",3744).slide;
  assert.ok(air.fresh&&air.launch&&!air.reset);
  const d=join.at("timer-chain-held",2069).slide;
  assert.ok(d.fresh&&d.reset&&d.launch&&!d.pair);
  assert.equal(d.timer+d.state,0);
  assert.ok(join.at("timer-rebuild-held",3627).slide.rebuild);
  assert.ok(join.at("timer-rebuild-held",3628).slide.brakeB);
  const id="timer-cross-refined-held", p=join.at(id,549);
  assert.ok(p.slide.land&&!join.at(id,550).slide.reset);
  const test={...goals[4],x:p.x,y:p.y,z:p.z,yaw:[p.yaw,p.yaw],speed:p.speed,
    slide:{land:true,timer:0,state:0,stored:p.slide.stored,sx:p.slide.sx,sz:p.slide.sz}};
  const found=slide=>join.query({target:{...test,slide}}).measured.some(c=>c.route===id);
  assert.ok(found(test.slide));
  for(const [k,v] of Object.entries({land:false,timer:1,state:1,stored:-14216,sx:0,sz:0}))
    assert.ok(!found({...test.slide,[k]:v}),k);
  assert.ok(!found({reset:true}));
}
console.log("Passed controller and assisted controls, positions, angular inverses, costs, query limits, replay queue and offline controls.");
