// Require an actual turn on the selected rail within the reverse suffix.
// This also reports air pushes separately, even if the endpoint misses.
"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const base=path.resolve(__dirname,"../../../../build/pss-tyler"),dir=path.join(base,"bidirectional/outer975");
const model=require(path.join(base,"bidirectional/expanded/model.json"));
const bank=require(path.join(base,"bidirectional/extended.json"));
const read=k=>require(path.join(base,k+".json"));
const step=require("./wall-ground.js"),make=require("./wall-join.js");
const rear=read("bidirectional/rear3668/forward").routes.filter(r=>r.id.startsWith("rear-"));
const extras=["steering3668/new","steering3668/walk-new","approach975/walk-new",
  "approach975/reverse-new","approach975/air-new","approach975/probes-new","bidirectional/outer975/continued"].map(read);
for(const extra of extras)for(const r of extra.routes)
  assert.deepEqual(extra.openings[r.opening],bank.openings[r.opening]);
const routes=[...bank.routes,...rear,...extras.flatMap(a=>a.routes)];
const byId=new Map(routes.map(r=>[r.id,r]));
assert.equal(routes.length,byId.size);
const api=make(model,bank,step),target=api.goals()[0];
const sums=[],jobs=new Map(),take=new Set(bank.routes.map(r=>r.id));
for(const side of ["held","up"])for(const name of ["outer-walk77","outer-walk79","outer-air-speed",
  "outer-fast791","outer-bend41481","outer-free","outer-dive","outer-aim","outer-walk77-3702-13","walking-0174","rear-136-111"]){
  const id=name+"-"+side;
  assert.ok(byId.has(id),id);
  take.add(id);
}
const save=(key,val)=>fs.writeFileSync(path.join(dir,key+".json"),JSON.stringify(val)+"\n");
for(const id of [975,976]){
  for(const [ticks,coast1509] of [[6,false],[8,true]]){
    const q={target,ticks,maxTurns:3,lastWalls:[id],coast1509,approach:coast1509};
    const sum={id,ticks,coast1509,records:routes.length,rows:0,checks:0,box:0,yaw:0,ground:0,
      recorded:0,requests:0,contacts:0,negative:0,turns:0,branches:0};
    const requests=[],contacts=[];
    // All shards use the same target and retain the original input histories.
    for(let n=0;n<routes.length;n+=160){
      const r=make(model,{routes:routes.slice(n,n+160)},step).query(q),s=r.stats;
      assert.ok(!s.limited,"partial result");
      assert.ok(!sum.reverse||sum.reverse===s.reverse);
      sum.reverse=s.reverse;sum.rows+=s.rows;sum.checks+=s.checks;sum.branches+=s.branches;
      sum.box+=s.boxMatches;sum.yaw+=s.angleMatches;sum.ground+=s.staticMatches;
      sum.recorded+=s.measured;sum.requests+=r.budget.length;
      const wall=r.catalog.find(w=>w.id===id);
      assert.deepEqual(wall.enter,[[-7589,-7574]]);
      sum.delays=wall.windows.map(w=>w.delay);
      contacts.push(...r.contacts);
      for(const p of [...r.hits,...r.measured,...r.budget]){
        assert.equal(p.walls.at(-1),id);
        if(p.kind==="budget")requests.push(p);
        else enqueue(p);
      }
    }
    sum.contacts=contacts.length;sum.negative=contacts.filter(c=>c.before?.speed<0).length;
    sum.turns=contacts.filter(c=>c.turn===id).length;
    requests.sort((a,b)=>a.deficit-b.deficit||a.score-b.score);
    sum.first=requests[0]?.deficit;
    for(const held of [true,false])for(const p of requests.filter(p=>p.held===held).slice(0,3))enqueue(p);
    console.log(sum);
    sums.push(sum);
    save(id+"-"+ticks,{q,sum,contacts,requests});
  }
}
function enqueue(p){
  take.add(p.route);
  const {route,branch,sample,steps,walls,target,kind}=p;
  const id=p.id+"-"+walls.join("-");
  jobs.set(id,{id,route,branch,sample,steps,walls,target,kind});
}
// Three known controller contacts per A history calibrate measured replay.
// Their endpoints are calibration examples only. None is a ground turn.
for(const side of ["held","up"])for(const [stem,t] of [["outer-free",3702],["outer-dive",3702],["outer-aim",3702]]){
  const route=stem+"-"+side,r=byId.get(route),p=r.rows.find(v=>v.sample===t);
  assert.ok(p.pushes.includes(975)&&!p.turn);
  const {x,y,z,speed,floor,action,yaw}=p;
  const target={...api.goals()[2],x,y,z,speed,floor,action,yaw:[yaw,yaw]};
  const test=make(model,{routes:[r]},step).query({target,ticks:2,maxTurns:0});
  const found=test.measured.find(a=>a.route===route&&a.end.sample===t);
  assert.ok(found);
  enqueue({...found,kind:"control"});
}
save("summary",sums);
save("candidates",{schema:1,candidates:[...jobs.values()]});
save("forward",{...bank,routes:[...take].map(id=>byId.get(id))});
console.log("Replay starts",jobs.size,"viewer",take.size);
