// Match the new JP controller branches and audit several fixed wiki orders.
"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const base=path.resolve(__dirname,"../../../../build/pss-tyler");
const dir=path.join(base,"bidirectional/rear3668");
const model=require(path.join(base,"bidirectional/expanded/model.json"));
const bank=require(path.join(base,"bidirectional/extended.json"));
const stem=require(path.join(dir,"forward.json")).routes.filter(r=>r.id.startsWith("rear-"));
const steer=require(path.join(base,"steering3668/new.json")).routes;
const walk=require(path.join(base,"steering3668/walk-new.json")).routes;
const make=require("./wall-join.js"),ground=require("./wall-ground.js");
const add=[...stem,...steer,...walk];
assert.deepEqual([bank.routes.length,stem.length,steer.length,walk.length],[952,478,54,272]);
const routes=[...bank.routes,...add];
assert.equal(routes.length,new Set(routes.map(r=>r.id)).size);
const get=id=>routes.find(r=>r.id===id);
const demo=["rear-136-111","rear-118-236","walking-0174"];
const view={...bank,routes:[...bank.routes,...demo.flatMap(n=>["held","up"].map(k=>get(n+"-"+k)))]};
assert.ok(view.routes.every(Boolean));
const save=(name,d)=>fs.writeFileSync(path.join(dir,name+".json"),JSON.stringify(d)+"\n");
save("viewer",view);
const api=make(model,view,ground),target=api.goals()[0];
const totals=[],jobs=new Map();
for(const [coast1509,approach,ticks,minRun] of [[false,false,6,0],[true,true,8,0],[true,true,8,300]]){
  const summary={ticks,coast1509,approach,minRun,histories:routes.length,alternatives:0,rows:0,box:0,angle:0,
    ground:0,recorded:0,requests:0,checks:0,closest:null};
  // Shard by forward records so each backward tree finishes under the
  // existing comparison limit. No controller prefix is discarded.
  for(const group of [bank.routes,steer,walk.slice(0,136),walk.slice(136),...Array.from({length:6},(_,k)=>stem.slice(80*k,80*k+80))]){
    const j=make(model,{routes:group},ground);
    const q=j.query({target,ticks,maxTurns:3,coast1509,approach,extra:120,minRun});
    const s=q.stats;
    assert.ok(!s.limited,"incomplete search in "+group[0].id);
    assert.ok(!summary.reverse||summary.reverse===s.reverse);
    summary.reverse=s.reverse;
    summary.alternatives+=s.branches;summary.rows+=s.rows;summary.checks+=s.checks;
    summary.box+=s.boxMatches;summary.angle+=s.angleMatches;summary.ground+=q.hits.length;
    summary.recorded+=q.measured.length;summary.requests+=q.budget.length;
    if(q.budget.length&&(!summary.closest||summary.closest.deficit>q.budget[0].deficit))
      summary.closest=q.budget[0];
    for(const p of [...q.hits,...q.measured]){
      assert.ok(view.routes.some(r=>r.id===p.route),"save the new controller match in viewer");
      jobs.set(p.id,p);
    }
  }
  totals.push(summary);
  console.log({...summary,closest:summary.closest&&[summary.closest.route,summary.closest.sample,summary.closest.walls,summary.closest.deficit]});
}
// Do not promote a small angle to a controller match. Replay these
// specific failed comparisons too, with all 30 movement alternatives.
for(const side of ["held","up"]){
  for(const [key,sample,walls] of [
    ["direct-14485",3666,[907,1355,975]],["direct-14485",3666,[1027,1355,1189]],
    ["rear-136-111",3668,[969,907,900]],["rear-136-111",3669,[1027,900]],
    ["rear-118-236",3668,[969,907,900]],["walking-0174",3668,[907,1355,1189]],
    ["walking-0174",3666,[907,1355,975]],["walking-0174",3666,[1027,1355,1189]]]){
    const route=key+"-"+side,id="direct1509-"+route+"-"+sample+"-"+walls[0];
    const p=api.at(route,sample);
    jobs.set(id,{id,route,sample,walls,kind:"near",steps:3674-sample,target,
      allowance:api.allowance(p.yaw,walls,target),incoming:api.fixedOrder(walls,target)});
  }
}
const tests=[];
for(const ids of [[1201,1026,1184,1189],[1191,1041,1189],[1198,1191,1189],[1184,1189],
    [1050,890,1048,1183,1044,1186,1041,1189],[1050,890,1048,1185,1044,1186,1041,1189]]){
  const bins=[-14033,-14096,-14322,-13916].map(h=>{
    const lo=Math.floor(h/16)*16;
    return [lo,lo+15];
  });
  const result=bins.flatMap(b=>[b,b.map(x=>x+32768)]).map(yaw=>({yaw,...api.fixedOrder(ids,{yaw})}));
  console.log(ids.join(" "),result.filter(d=>d.enter.length).length,"of 8 bins");
  tests.push({ids,result});
}
save("results",{totals,tests});
save("specific",{candidates:[...jobs.values()]});
