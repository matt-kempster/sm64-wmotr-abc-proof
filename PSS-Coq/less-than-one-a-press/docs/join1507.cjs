// Compare JP input histories with two finishes. Never supply speed or yaw.
// Optional arguments are additional bidirectional_forward.py archives.
"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict"),path=require("node:path");
const base=path.resolve(__dirname,"../../../../build/pss-tyler"),out=path.join(base,"bidirectional/exit1507");
const model=require(path.join(base,"bidirectional/expanded/model.json"));
const read=k=>require(path.join(base,k+".json"));
const save=(k,x)=>fs.writeFileSync(path.join(out,k+".json"),JSON.stringify(x)+"\n");
const bank=read("bidirectional/extended"),make=require("./wall-join.js"),move=require("./wall-ground.js");
const extra=["exit1507/new","exit1507/pair-new","late1509/continued"].map(k=>path.join(base,k+".json")).concat(process.argv.slice(2)).map(p=>JSON.parse(fs.readFileSync(p,"utf8")));
const routes=bank.routes.concat(read("bidirectional/rear3668/forward").routes.filter(r=>r.id.startsWith("rear-")));
const demo=new Set(read("bidirectional/outer975/forward").routes.map(r=>r.id));
for(const part of [...["steering3668/new","steering3668/walk-new","approach975/walk-new","approach975/reverse-new",
  "approach975/air-new","approach975/probes-new","bidirectional/outer975/continued","bidirectional/exit1507/screen"].map(read),...extra]){
  for(const r of part.routes){
    assert.deepEqual(part.openings[r.opening],bank.openings[r.opening]);
    routes.push(r);
    if(part.routes.length<=64&&!r.id.startsWith("outer-"))demo.add(r.id);
  }
}
const index=new Map(routes.map(r=>[r.id,r]));
assert.equal(routes.length,index.size);
const join=make(model,bank,move),[direct,goal,control]=join.goals();
const jobs=new Map(),summary=[];
function add(p,kind=p.kind,target=p.target){
  const {route,branch,walls,sample,steps}=p,id=[kind,route,sample,steps,...walls,target.tail||0,branch?.index??""].join("-");
  jobs.set(id,{route,branch,walls,sample,steps,id,target,kind});demo.add(route);
}
const timed={target:goal,lastWalls:[1189],turnAtEnd:true,approach:true,ticks:8,maxTurns:3};
const exact={...timed,penultimate:[1041,1045],turnGap:3,ticks:12,maxTurns:4};
for(const [tag,q] of [
    ["exit",timed],["feed",exact],
    // This larger tolerance is only a way to queue inputs. Keep the original
    // goal and speed tolerance on the JP validator, including for near misses.
    ["nearSpeed",{...exact,ticks:10,maxTurns:3,target:{...goal,speed_tol:.5}}],
    ["late",{target:direct,ticks:3,maxTurns:2}]]){
  const sum={tag,records:routes.length,rows:0,branches:0,checks:0,boxMatches:0,angleMatches:0,
    staticMatches:0,measured:0,proposals:0};
  const requests=[],hits=[];
  const block=tag==="nearSpeed"?144:512;
  for(let i=0;i<routes.length;i+=block){
    const r=make(model,{routes:routes.slice(i,i+block)},move).query(q);
    assert.ok(!r.stats.limited,"partial search "+tag+" "+i);
    for(const k of ["rows","branches","checks","boxMatches","angleMatches","staticMatches","measured"])sum[k]+=r.stats[k];
    sum.reverse=r.stats.reverse;
    if(r.stats.smallestGap&&(!sum.min||r.stats.smallestGap.yaw<sum.min.yaw))sum.min=r.stats.smallestGap;
    for(const p of [...r.hits,...r.measured,...r.budget]){
      if(q.turnAtEnd)assert.equal(p.walls.at(-1),1189);
      if(q.penultimate)assert.ok(q.penultimate.includes(p.walls.at(-2)));
      if(p.kind==="budget")requests.push(p);
      else {hits.push(p);add(p,"join",tag==="nearSpeed"?goal:q.target);}
    }
  }
  requests.sort((a,b)=>a.deficit-b.deficit||a.score-b.score);
  sum.proposals=requests.length;
  for(const held of [true,false]){
    const keep=new Set();
    for(const p of requests.filter(p=>p.held===held)){
      const key=JSON.stringify([p.sample,p.walls,p.start.x,p.start.z,p.start.speed,p.start.yaw]);
      if(keep.has(key))continue;
      add(p,"budget",tag==="nearSpeed"?goal:q.target);keep.add(key);
      if(keep.size>=3)break;
    }
  }
  if(requests.length){
    const p=requests[0];sum.first=[p.route,p.sample,p.deficit,p.walls,p.start.yaw,p.reverseYaw,p.locked];
  }
  save(tag,{q,sum,requests,hits});summary.push(sum);console.log(JSON.stringify(sum));
}
for(const side of ["held","up"]){
  // The control ends on a real 1189 turn, after 1042 exactly three updates before it.
  add({sample:3690,route:"stick-42-"+side,steps:6,walls:[1042,1189]},"control",control);
  add({sample:3671,route:"direct-14485-"+side,steps:3,walls:[]},"late",direct);
  for(const key of [0,1501,1859]){
    const route="cost1507-"+key+"-"+side;
    for(const start of [3670,3673])add({route,sample:start,steps:3674-start,walls:[1189]},"exactSpeed",goal);
  }
  for(const [key,n] of [[56,3674],[92,3691]]){
    const route="pair-cost1507-"+key+"-"+side;
    add({route,sample:n-3,steps:3,walls:[1189]},"paired",goal);
  }
  for(const [key,n] of [["priorFast1041",3694],["priorNear1041",3715],["priorFast1045",3693]]){
    const route="screen-"+key+"-"+side;
    const p=index.get(route).rows.find(p=>p.sample===n);
    add({route,sample:n-1,steps:4,walls:[p.turn,1189]},"prior",goal);
  }
  for(const [key,n] of [["nearTurn",3707],["aimTurn",3701],["fastTurn",3689],["fastPush",3678],["joint",3695]]){
    const route="screen-"+key+"-"+side;
    if(!index.get(route).rows.some(p=>p.sample===n-3))continue;
    // Keep the original 1189 target. A matching XZ at a different speed is a miss.
    for(const tail of [1189,1041,1512])add({route,sample:n-3,steps:3,walls:[1189]},"screen",{...goal,tail});
  }
}
save("summary",summary);
save("forward",{...bank,routes:[...demo].map(id=>{assert.ok(index.has(id),id);return index.get(id);})});
save("candidates",{schema:1,candidates:[...jobs.values()]});
console.log(demo.size,"histories displayed",jobs.size,"validation starts");
