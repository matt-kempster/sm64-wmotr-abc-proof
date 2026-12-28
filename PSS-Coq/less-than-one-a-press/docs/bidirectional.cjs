// Batch runner. A route is a replay recipe, never a supplied Mario state.
"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const [out,forward,ticks,turns,mode]=process.argv.slice(2);
const read=p=>JSON.parse(fs.readFileSync(p,"utf8"));
const write=(name,v)=>fs.writeFileSync(path.join(out,name),JSON.stringify(v)+"\n");
const bank=read(forward),model=read(path.join(out,"model.json"));
const api=require("./wall-join.js")(model,bank,require("./wall-ground.js"));
const targets=mode==="timers"?api.timerGoals():api.goals(),jobs=new Map(),results=[];
const config={ticks:+ticks,maxTurns:+turns};
const recipe=(entry,kind=entry.kind)=>{
  const {id,route,sample,steps,walls,target}=entry;
  const old=jobs.get(id);
  if(!old||kind==="join") jobs.set(id,{id,route,sample,steps,walls,target,kind,branch:entry.branch});
};
for(const target of targets){
  // The recovered control contains exactly two turns over six steps.
  const result=api.query(target.id==="control"?{target}:{...config,target});
  const {stats,layer,catalog,hits,measured,budget,closest}=result;
  results.push(result);
  console.log(target.id,JSON.stringify({...stats,actions:undefined,
    lastAngle:catalog.filter(w=>w.enter.length).length,lastSpace:catalog.filter(w=>w.windows.length).length,
    requests:budget.length}),"layers",layer.map(s=>s.nodes));
  console.log("closest",closest.filter(c=>c.held).slice(0,3).map(c=>[c.route,c.end.sample,c.end.speed,c.end.yaw,c.gap.xz]));
  if(target.slide){
    if(stats.rows!==result.techniques.logged)throw Error("Rebuild with timer_routes.py for full action traces");
    console.log(target.id,result.techniques);
    for(const c of measured)recipe(c,"join");
    for(const held of [true,false]){
      const entries=closest.filter(c=>c.held===held&&!c.branch);
      for(const c of [...entries.slice(0,3),...entries.filter(c=>!c.gap.phase).slice(0,2)])
        recipe(c);
    }
    continue;
  }
  if(target.id==="control"){
    if(!stats.limited){
      for(const side of ["held","up"]){
        const p=hits.find(c=>c.route==="stick-42-"+side&&c.sample===3690&&c.steps===6);
        assert.ok(p?.match,"missing 1190 positive control");
        assert.deepEqual(p.walls,[1042,1189]);
        recipe(p,"control");
      }
    }
    continue;
  }
  // Queue every surviving arm, not just the best-scoring example.
  for(const r of [...hits,...measured])recipe(r,"join");
  for(const held of [true,false]){
    for(const a of budget.filter(c=>c.held===held).slice(0,3))recipe(a);
    if(config.maxTurns>2 && target.id==="direct1509"){
      const two=api.query({...config,maxTurns:2,target,held:held?"held":"up"});
      for(const a of two.budget.slice(0,1))recipe(a);
    }
    for(const subset of [closest.filter(c=>c.held===held&&!c.branch).slice(0,3),
                         closest.filter(c=>c.held===held&&c.branch).slice(0,1)])
      for(const a of subset)recipe(a);
    // Include the last unedited polls of each documented assisted finish
    // as diagnostics, including when their angle or speed fails the inverse.
    const direct=target.id==="direct1509",sample=direct?3672:3679;
    const route=(direct?"direct-14485-":"exit-20945-")+(held?"held":"up");
    recipe({id:target.id+"-"+route+"-"+sample+"-reference",route,sample,
        steps:direct?2:5,walls:direct?[]:[1041,1189],target,kind:"near"});
  }
}
if(mode==="timers"){
  // Replay nontrivial examples from the same controls, including a
  // ground handler that has already disappeared at the end of the poll.
  for(const [name,sample,flag] of [["chain",2069,"reset"],["freefall-984",3744,"launch"],
                                  ["rebuild",3628,"brakeB"],["cross-refined",549,"land"]]){
    const route="timer-"+name+"-held",p=api.at(route,sample);
    assert.equal(p.slide[flag],true);
    const target={...targets[0],id:"control",x:p.x,y:p.y,z:p.z,yaw:[p.yaw,p.yaw],
      speed:p.speed,floor:p.floor,action:p.action,slide:{[flag]:true,timer:p.slide.timer,state:p.slide.state}};
    const r=api.query({target,ticks:2,maxTurns:0,held:"held"});
    const match=r.measured.find(m=>m.route===route&&m.end.sample===sample&&!m.branch);
    assert.ok(match,"lost measured "+flag);
    recipe(match,"control");
  }
}else{
// Positive controls for the measured action bridge. These goals are
// observations to recover, not starts or evidence for a box-star route.
for(const side of ["held","up"])for(const [stem,end] of [["lip-984",3746],["corner-1787",3645],["arch-slide",2103]]){
  const route=stem+"-"+side, p=api.at(route,end);
  const target={...targets[2],x:p.x,y:p.y,z:p.z,speed:p.speed,floor:p.floor,action:p.action,yaw:[p.yaw,p.yaw]};
  const test=api.query({target,ticks:2,maxTurns:0,held:side});
  const match=test.measured.find(c=>c.route===route&&c.end.sample===end);
  assert.ok(match,"missing measured control "+route);
  recipe(match,"control");
}
// Requiring this measured branch to survive catches accidental loss of
// the alternative pads, branch ID, or action-specific speed and yaw changes.
for(const held of [true,false]){
  const side=held?"held":"up";
  const target=api.slideGoal(held);
  const test=api.query({target,ticks:4,maxTurns:0,held:side,source:"1220"});
  const hit=test.measured.find(m=>m.route==="arch-slide-"+side&&m.branch?.family==="Sustained stick"&&
    m.delta.length===4&&m.delta[0].pad[1]===-120);
  assert.ok(hit,"alternative controller branch missing");
  recipe(hit,"control");
}
}
write("search.json",{config,results});
write("candidates.json",{schema:1,candidates:[...jobs.values()]});
console.log("JP jobs",jobs.size);
