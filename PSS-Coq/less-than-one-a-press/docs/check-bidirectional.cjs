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
assert.equal(api.get().stats.branches,510);
assert.equal(api.get().catalog.filter(w=>w.enter.length).length,332);
assert.deepEqual(api.get().catalog.find(w=>w.id===1190).enter,[[-7633,-7618]]);
assert.equal(api.get().catalog.find(w=>w.id===1184).enter.length,0);
assert.equal(join.allowance(-6647,[1042,1189],goals[0]).gap,3928);
assert.equal(join.allowance(-6647,[],goals[0]).gap,7370);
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
elements.goal.value="1";elements.goal.onchange();
assert.equal(api.get().target.floor,1507);
elements.goal.value="2";elements.goal.onchange();
assert.ok(api.get().hits.some(r=>r.route==="stick-42-held"&&r.sample===3690&&r.match&&r.walls.join()==="1042,1189"));
assert.equal(api.get().stats.drift,0);
elements.held.value="up";elements.techniques.checked=false;api.render();
assert.equal(api.get().stats.branches,0);
assert.ok(api.get().hits.some(r=>r.route==="stick-42-up"&&r.sample===3690&&r.match));
elements.held.value="both";elements.source.value="1220";elements.techniques.checked=true;api.render();
assert.equal(api.get().stats.routes,4);
assert.equal(api.get().stats.branches,120);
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
console.log("Passed controller and assisted controls, positions, angular inverses, costs, query limits, replay queue and offline controls.");
