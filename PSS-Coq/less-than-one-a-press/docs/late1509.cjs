// Project ordinary deceleration from the same controller-derived rows as
// screen3668. Stop at the first drop. Validate the outputs separately in JP.
"use strict";
const fs=require("node:fs"),path=require("node:path");
const root=path.resolve(__dirname,"../../../../build/pss-tyler");
const {parse,files}=require("./screen3668.cjs");
const m=require(path.join(root,"bidirectional/expanded/model.json"));
const step=require("./wall-ground.js")(m.mesh,m.rows,m.sines);
const api=require("./wall-join.js")(m,require(path.join(root,"bidirectional/forward.json")),require("./wall-ground.js"));
const target=api.goals()[0], seen=new Map();
let n=0,steps=0,total=0;
for (const file of files) {
  const rows=fs.readFileSync(path.join(root,file),"utf8").trim().split(/\r?\n/);
  for(const line of rows) {
    const {p,a,sample,off}=parse(file,line);
    n++;
    for(let t=sample+1;t<=sample+160 && Math.abs(p.speed)>=240;t++){
      const w=step(p,null);
      steps++;
      if(w>=0)continue;
      const d=Math.hypot(p.x-target.x,p.z-target.z);
      if(w===-1 && d<=1320){
        total++;
        seen.set(JSON.stringify(p),{file,seed:a.slice(0,off),sample:t,start:p,d});
      }
      break;
    }
  }
}
const all=Array.from(seen.values()).sort((a,b)=>Math.abs(b.start.speed)-Math.abs(a.start.speed));
const out=path.join(root,"late1509");
fs.mkdirSync(out,{recursive:true});
fs.writeFileSync(path.join(out,"drops.json"),JSON.stringify(all)+"\n");
console.log({n,steps,total,poses:all.length,fastest:all[0]});

// Match the base histories in join975.cjs. Ignore overlapping transition
// forks here. Landing requires consecutive recorded rows in one history.
const gate=held=>({held,routes:0,rows:0,near:0,fast:0,lockedFast:0,air:0,land:0,
  fastestLanding:0,fastestClear:0,clearExample:null});
const counts=[gate(false),gate(true)], ids=new Set();
for(const file of ["bidirectional/extended","bidirectional/rear3668/forward","steering3668/new",
                   "steering3668/walk-new","approach975/walk-new","approach975/reverse-new",
                   "approach975/air-new","approach975/probes-new","bidirectional/outer975/continued"]){
  const {routes}=JSON.parse(fs.readFileSync(path.join(root,file+".json"),"utf8"));
  for(const r of routes){
    if(file==="bidirectional/rear3668/forward"&&!r.id.startsWith("rear-"))continue;
    if(ids.has(r.id))throw Error("Duplicate route "+r.id);
    ids.add(r.id);
    const g=counts[+r.held];
    g.routes++;
    for(const [i,p] of r.rows.entries()){
      g.rows++;
      if(Math.hypot(p.x-target.x,p.z-target.z)>1320)continue;
      g.near++;
      if(Math.abs(p.speed)>=306){
        g.fast++;
        if(p.first&&p.request&&p.action==="decelerating")g.lockedFast++;
      }
      if(!p.first&&!p.request&&Math.abs(p.speed)>g.fastestClear){
        g.fastestClear=Math.abs(p.speed);
        g.clearExample=[r.id,p.sample,p.speed,p.yaw,p.action];
      }
      if(p.events.includes("air"))g.air++;
      else if(i>0&&r.rows[i-1].sample===p.sample-1&&r.rows[i-1].events.includes("air")){
        g.land++;g.fastestLanding=Math.max(g.fastestLanding,Math.abs(p.speed));
      }
    }
  }
}
console.log(counts);
fs.writeFileSync(path.join(out,"archive.json"),JSON.stringify(counts,null,2)+"\n");
