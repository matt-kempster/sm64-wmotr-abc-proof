// Screen the same starting tables as front1191.cpp, without changing yaw.
// Calculator trajectories are conditional on continued ground deceleration.
"use strict";
const path=require("node:path"),fs=require("node:fs"),assert=require("node:assert/strict");
const root=path.resolve(__dirname,"../../../../build/pss-tyler");
const model=require(path.join(root,"bidirectional/expanded/model.json"));
const ground=require("./wall-ground.js");
const api=require("./wall-join.js")(model,require(path.join(root,"bidirectional/forward.json")),ground);
const step=ground(model.mesh,model.rows,model.sines);
const target=api.goals()[0], {catalog}=api.query({target,ticks:1,maxTurns:1});
const goals=catalog.filter(w=>w.enter.length&&api.last1509(w.id));
assert.deepEqual(goals.map(w=>w.id),[975,976,1189,1190]);
const watch=new Set(goals.map(w=>w.id));
const files=`fast1001/rows air1044/starts angled-downhill/gen.starts angled-downhill/all.starts
before1190/variants late-branches/short positive-join/kicks positive-join/varied fork-kick/kick
into-1194/new into-1194/delay into-1194/exact access1181/fresh lip-early/starts lip-early/fine
short1190/new short1190/fine short1190/cam short1190/zoom join1041/fresh lip-walk/both
side1026/walk side1026/lip-jump walk1205/aim walk1205/zoom walk1205/lip-attack
walk1205/neighborhood walk1205/other walk1205/outer`.split(/\s+/);
const best={}, counts={rows:0,moves:0,earlyHeading:0,earlyExact:0}, records={};
const inc=k=>counts[k]=(counts[k]||0)+1;

function distance(h,lo,hi){
  if(h>=lo&&h<=hi)return 0;
  return Math.min(Math.abs((h-lo)<<16>>16),Math.abs((h-hi)<<16>>16));
}
function parse(file,line){
  const a=line.split(/\s+/), off=file==="fast1001/rows"?3:file==="lip-walk/both"?6:8;
  const [x,y,z,speed,yaw,floor]=a.slice(off,off+6).map(Number);
  const sample=Number(a[off===3?1:off-1]);
  assert.ok([x,y,z,speed,yaw,floor,sample].every(Number.isFinite),file+" "+a[0]);
  return {p:{x,y,z,speed,yaw,floor},a,sample,off};
}
function trace(file,line){
  const {p,a,sample,off}=parse(file,line),turns=[];
  function put(key,value,t){
    if(best[key]?.value<=value)return;
    best[key]={value,file,seed:a.slice(0,off),sample:t,turns:[...turns],...p};
  }
  for(let t=sample+1;t<=sample+115 && Math.abs(p.speed)>=305;t++){
    const w=step(p,null);
    if(w<0)break;
    counts.moves++;
    if(w)turns.push(w);
    if(watch.has(w)){
      inc("turn"+w);
      const d=distance(p.yaw,...target.yaw);
      if(p.speed>0){
        inc("positive"+w);
        put("fastest"+w,-p.speed,t);
        if(p.speed>=target.speed){
          inc("enough"+w);
          put("angle"+w,d,t);
          if(!d)inc("both"+w);
        }
        if(!d)put("aimed"+w,-p.speed,t);
      }
    }
    if(t===3668&&p.speed<=-322.587463){
      inc("speed3668");
      const d=distance(p.yaw,-3053,-3038),r=Math.hypot(p.x+17.33566,p.z+6544.908);
      if(!d){counts.earlyHeading++;put("early",r,t);if(r<0.01)counts.earlyExact++;}
      if(r<=200){inc("near3668");put("near",d,t);}
    }
    if(p.speed>=target.speed && p.floor===1509){
      inc("fast1509");put("floorAngle",distance(p.yaw,...target.yaw),t);
      if(!distance(p.yaw,...target.yaw))inc("floorFacing");
    }
  }
}
module.exports={parse,files};
if(require.main===module){
for(const f of files){
  const lines=fs.readFileSync(path.join(root,f),"utf8").trim().split(/\r?\n/);
  records[f]=lines.length;
  for(const l of lines){counts.rows++;trace(f,l.trim());}
}
console.log(counts);
for(const [k,p] of Object.entries(best))console.log(k,p.file,p.seed.slice(0,3),p.sample,p.value,p.yaw,p.speed);
fs.writeFileSync(path.join(root,"bidirectional/rear3668/tables.json"),JSON.stringify({counts,best,records},null,2)+"\n");
}
