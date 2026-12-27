// Search unedited forward trajectories. A push is not necessarily a turn.
// Keep the raw upper query, contact order and resulting floor separately.
"use strict";
const path=require("node:path"),fs=require("node:fs"),assert=require("node:assert/strict");
const {parse,files}=require("./screen3668.cjs");
const root=path.resolve(__dirname,"../../../../build/pss-tyler/bidirectional");
const model=require(path.join(root,"expanded/model.json"));
const step=require("./wall-ground.js")(model.mesh,model.rows,model.sines);
const out=path.join(root,"outer975");
fs.mkdirSync(out,{recursive:true});
const totals={rows:0,steps:0,watched:0,outer:{},turns:{},inner:{},seen:0},best={};
const inc=(o,k)=>o[k]=(o[k]||0)+1;
const allDrops=new Map(),pushed=[];
const [nx,,nz,off]=model.mesh[975];
const [[x1,,z1],[x2,,z2]]=model.mesh[975][4],dx=x2-x1,dz=z2-z1;
const width=dx*dx+dz*dz;
function gap(x,z){
  const t=Math.max(0,Math.min(1,((x-x1)*dx+(z-z1)*dz)/width));
  return Math.hypot(x-x1-t*dx,z-z1-t*dz);
}
function angle(h){return h>=-7589&&h<=-7574?0:Math.min(Math.abs(h+7589<<16>>16),Math.abs(h+7574<<16>>16));}
const isOuter=id=>id===975||id===976;
const isInner=id=>id===1189||id===1190;
function scan(file,line){
  const {p,a,off:index,sample}=parse(file,line);
  const turns=[];
  let before,query,t;
  function keep(key,value,obs){
    if(best[key]?.value<=value)return;
    best[key]={file,seed:a.slice(0,index),sample:t,value,before,turns:turns.slice(),obs};
  }
  function record(e){
    if(e.kind==="push"){
      const event={...e,signed:nx*e.rawX+nz*e.rawZ+off};
      query=event;
      if(e.ids.some(isOuter)){
        const label=e.ids.filter(isOuter).join("-")+"@"+e.radius+"/"+(before.speed<0?"neg":"pos");
        inc(totals.outer,label);
        keep("fastest"+label,-Math.abs(before.speed),event);
        if(before.speed<0)keep("angle"+label,angle(before.yaw),event);
      }
      if(e.ids.some(isInner)){
        inc(totals.inner,String(e.radius)+"/"+(before.speed<0?"neg":"pos"));
        if(before.speed<0&&e.radius===50){
          keep("innerFastest",before.speed,event);
          if(before.speed<=-317.58746)keep("innerAim",angle(before.yaw),event);
        }
      }
      return;
    }
    if(e.kind!=="floor")return;
    const last=query;query=null;
    if(!e.quarter||before.speed>=0)return;
    // Raw coordinates for radius 50 are already corrected by radius 24.
    const x=last?.radius===50?last.rawX:e.x,z=last?.radius===50?last.rawZ:e.z;
    if(x<1400||x>2550||z< -6700||z> -5250||e.y< -3440||e.y> -2100)return;
    const g=gap(x,z),h=angle(before.yaw);
    totals.seen++;
    const obs={x,z,floor:e.floor,y:e.y,quarter:e.quarter,drop:e.drop,last};
    keep("anyNegative",g,obs);
    if(before.speed<=-317.58746){
      keep("fastNegative",g,obs);
      if(e.quarter===4)keep("fastQ4",g,obs);
      if(g<=200)keep("fastHeading",h,obs);
      if(h===0)keep("fastAligned",g,obs);
    }
  }
  for(t=sample+1;t<=sample+160&&Math.abs(p.speed)>=240;t++){
    const nearby=p.x>700&&p.x<3100&&p.z> -7250&&p.z< -4600;
    if(nearby){totals.watched++;before={...p};query=null;}
    pushed.length=0;
    const w=step(p,pushed,nearby?record:undefined);
    // Confirm that the detailed observer did not miss any in-motion
    // contact, including non-turning pushes and the drop quarter.
    if(!nearby&&pushed.some(id=>isOuter(id)||isInner(id)))throw Error("Extend window");
    totals.steps++;
    if(isOuter(w)){
      inc(totals.turns,w);
      assert.ok(nearby);
      keep("turn"+w,before.speed,{...p});
    }
    if(w===-1 && p.speed<0 && p.x>700&&p.x<3000&&p.z> -7200&&p.z< -4400){
      inc(totals,"negativeDrops");
      const key=[p.x,p.z,p.y,p.yaw,p.speed].join("/");
      const start={...p};
      keep("dropNear",gap(p.x,p.z),start);
      keep("dropFast",p.speed,start);
      if(!allDrops.has(key))allDrops.set(key,{file,seed:a.slice(0,index),sample:t,start});
    }
    if(w<0)break;
    if(w)turns.push(w);
  }
}
for(const file of files){
  const rows=fs.readFileSync(path.join(root,"..",file),"utf8").trim().split(/\r?\n/);
  for(const line of rows){totals.rows++;scan(file,line.trim());}
  fs.writeFileSync(path.join(out,"tables.json"),JSON.stringify({totals,best},null,2)+"\n");
}
fs.writeFileSync(path.join(out,"drops.json"),JSON.stringify(Array.from(allDrops.values()))+"\n");
console.log(totals,allDrops.size);
for(const [name,p] of Object.entries(best))console.log(name,p.value,p.file,p.seed,p.sample,p.before.speed,p.before.yaw);
