// Follow each unaltered seed to the first drop or the low-speed cutoff.
// Separate a push, a turn and a turn with positive outgoing speed.
"use strict";
const {parse,files}=require("./screen3668.cjs");
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const root=path.resolve(__dirname,"../../../../build/pss-tyler");
const model=require(path.join(root,"bidirectional/expanded/model.json"));
const step=require("./wall-ground.js")(model.mesh,model.rows,model.sines);
const exit=model.exit,c=model.calibration;
const dir=(a,b)=>Math.abs((a-b)<<16>>16);
const dist=(a,b)=>Math.hypot(a.x-b.x,a.z-b.z);
const forward={...c};
assert.equal(step(forward),1189);
for(const k of ["x","y","z","speed","yaw","floor"])assert.equal(forward[k],exit[k]);
const out=path.join(root,"bidirectional/exit1507");
fs.mkdirSync(out,{recursive:true});
const count={rows:0,steps:0},best={},probes=[],pushes=[];
const feed={x:1366.5457763671875,z:-5119.7177734375,speed:-318.6427001953125,yaw:-7328};
const inc=k=>count[k]=(count[k]||0)+1;
function follow(file,line){
  const {p,a,sample,off}=parse(file,line),turns=[];
  count.rows++;
  let t,before,w;
  const event=()=>({file,seed:a.slice(0,off),sample:t,before,wall:w,pushes:[...pushes],end:{...p},turns:turns.slice(-8)});
  function keep(k,v){
    if(best[k]&&best[k].value<=v)return;
    best[k]={value:v,...event()};
  }
  for(t=sample+1;t<=sample+150&&Math.abs(p.speed)>=260;t++){
    const near=p.x>950&&p.x<2900&&p.z> -7150&&p.z< -4500;
    before=near?{...p}:null;pushes.length=0;
    w=step(p,pushes);count.steps++;
    if(w>0)turns.push([t,w]);
    if(w===1041||w===1045||w===898||w===899){
      inc("prior"+w);
      if(p.speed<0){
        inc("priorNegative"+w);
        keep("priorFast"+w,p.speed);
        keep("priorNear"+w,dist(p,feed));
        keep("priorAngle"+w,dir(p.yaw,feed.yaw));
        if(p.speed<=feed.speed){
          inc("priorEnough"+w);
          keep("priorAngleFast"+w,dir(p.yaw,feed.yaw));
        }
      }
    }
    if(p.speed>0&&p.x>700&&p.x<2300&&p.z> -6000&&p.z< -4250){
      inc("roadTowardFeed");
      if(p.speed>=319.6427){
        inc("fastTowardFeed");
        keep("aimPrior",dir(p.yaw,-20696));
      }
    }
    if(pushes.includes(1189)||w===1189){
      assert.ok(before);
      inc("push");inc("decides"+w);
      if(before.speed<0){
        inc("negativeIn");
        keep("fastPush",before.speed);
        keep("aimPush",dir(before.yaw,c.yaw));
        if(w!==1189)inc("lost");
      }
    }
    if(w===1189){
      inc("turn");
      if(p.speed>0){
        inc("positiveOut");
        keep("fastTurn",-p.speed);
        keep("nearTurn",dist(p,exit));
        keep("aimTurn",dir(p.yaw,exit.yaw));
        if(p.speed>=exit.speed)inc("fastPositive");
      }
    }
    if(near&&before.speed<0){
      const gap=dist(before,c),ang=dir(before.yaw,c.yaw),cost=Math.abs(before.speed-c.speed);
      if(gap<=350){
        inc("vicinity");
        keep("angle350",ang);
        if(before.speed<=c.speed){
          inc("enough350");keep("angleFast350",ang);
          keep("nearFast",gap);
        }
        if(ang<=512)keep("speedSteer",-Math.abs(before.speed));
        if(!ang)inc("exactAngle350");
        if(!ang&&cost<0.00001)inc("exactBoth350");
      }
      if(Math.abs(before.speed-c.speed)<0.00001)keep("exactSpeed",gap);
      if(ang<=512&&before.speed<=c.speed)keep("fast512",gap);
      keep("joint",gap+ang/32+cost*8);
      if(w===1189||gap<350&&ang<2049||pushes.includes(1189))
        probes.push(event());
    }
    if(w<0)break;
  }
}
for(const file of files){
  const lines=fs.readFileSync(path.join(root,file),"utf8").trim().split(/\r?\n/);
  for(const line of lines)follow(file,line);
}
fs.writeFileSync(path.join(out,"static.json"),JSON.stringify({count,best,probes})+"\n");
console.log(count);
for(const [tag,{value,file,seed,sample,before:b,end:e,wall:w}] of Object.entries(best))
  console.log(tag,value.toFixed(3),file,seed[0],sample,b.speed,b.yaw,w,e.speed,e.yaw);
