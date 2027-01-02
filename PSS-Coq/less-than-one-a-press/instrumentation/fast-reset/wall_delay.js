// Choose the delayed return from recorded controller prefixes on 982.
// Static 768 crossing, first-air quarter skip, second-air landing on 982,
// ground slide to next launch. Check promising sticks in wall_delay.py.
'use strict';
const fs = require('node:fs'), path = require('node:path'), assert = require('node:assert/strict');
const f=Math.fround, root=path.join(__dirname,'../../build/t11-static');
const trig=fs.readFileSync(path.join(root,'trig_tables.inc.c'),'utf8');
const table=key=>trig.split(key+'[] = {')[1].split('}')[0].split(',').map(t=>f(Number(t.trim().replace(/f$/,''))));
const sin=table('gSineTable'), at=table('gArctanTable');
assert.equal(sin.length,5120); assert.equal(at.length,1025);
const sn=a=>sin[(a&65535)>>4],cs=a=>sin[1024+((a&65535)>>4)];
function angle(z,x){
    const w=Math.abs(x), h=Math.abs(z);
    const index=(y,x)=>x===0?0:at[f(f(f(y/x)*1024)+.5)|0];
    let a=h>=w?index(w,h):16384-index(h,w);
    if(z<0)a=32768-a;
    return x<0?-a:a;
}
const length=(x,z)=>f(Math.sqrt(f(f(x*x)+f(z*z))));
const [_,nx,ny,nz]=fs.readFileSync(path.join(root,'surfaces'),'utf8').split(/\r?\n/)
    .find(row=>row.startsWith('982 ')).split(' ').map(Number);
const acc=f(10*length(nx,nz)),ax=f(acc*sn(angle(nz,nx))),az=f(acc*cs(angle(nz,nx)));
const axis=v=>v<=-8?v+6:v>=8?v-6:0;
function stick(x,y){
    let a=axis(x),b=-axis(y),r=length(a,b);
    if(r>64){const k=f(64/r);a=f(a*k);b=f(b*k);r=64;}
    return {x,y,m:f((r/64)*(r/64)),a:angle(b,a)};
}
const all=[];
for(let x=-128;x<=127;x++)for(let y=-128;y<=127;y++)all.push(stick(x,y));
function air(incoming,cam,face,p){
    const d=p.a+cam-face;
    const s=f(f(f(incoming+f(.35))+f(f(p.m*cs(d))*1.5))+2);
    const side=f(f(p.m*sn(d))*10);
    const vx=f(f(s*sn(face))+f(side*cs(face)));
    const vz=f(f(s*cs(face))-f(side*sn(face)));
    return {s,vx,vz};
}
function ground(vx,vz,cam,slide,p){
    const d=p.a+cam-slide, side=sn(d);
    const loss=f(f(f(p.m*cs(d))*f(.02))+f(.98));
    const n=length(vx,vz);
    vx=f(vx+f(f(f(vz*p.m)*side)*f(.05)));
    vz=f(vz-f(f(f(vx*p.m)*side)*f(.05)));
    const n2=length(vx,vz);
    vx=f(f(f(f(vx*n)/n2)+ax)*loss);
    vz=f(f(f(f(vz*n)/n2)+az)*loss);
    return {s:-length(vx,vz),vx,vz};
}
function candidates(cam,yaw){
    const full=new Map();
    for(const p of all)if(p.m===1){
        const d=((p.a+cam-yaw)&65535)>>4;
        // Full-strength bins between 0 and 90 degrees to the east.
        if(d<=1024&&!full.has(d))full.set(d,p);
    }
    return [...full.values()].sort((a,b)=>((a.a+cam-yaw)&65535)-((b.a+cam-yaw)&65535));
}
function takeoff(x,vx){
    for(let q=1;q<=4;q++){
        x=f(x+f(ny*f(vx*.25))); if(x>-5742)return x;
    }
}
// Ordinary last east-edge slide, all quarter steps pushed to Z -1828.
function fromEdge(s,x,face,firstCamera,cam){
    const slide=face+32768;
    let best=null;
    for(const p of all){
        const u=air(s,firstCamera,face,p);
        if(u.vz>400.000244140625||u.vx>=0)continue;
        const dx=f(u.vx*.25);
        let h=x;
        for(let q=0;q<4;q++){ h=f(h+dx); if(h<=-5742&&h>-5743) break; }
        if(h>-5743||h<=-5838)continue;
        // Fastest first air turn retained. Other turn positions may matter.
        if(!best||u.s<best.s)best={...u,p,h};
    }
    if(!best)return;
    let maxS,maxX,maxBoth;
    const sticks=candidates(cam,slide);
    for(const p of sticks){
        const u=air(best.s,cam,face,p);
        if(u.vx<0 || u.vz>400.000244140625)continue;
        const x2=f(best.h+f(u.vx*.25));
        if(x2>-5742||x2<=-5838)continue;
        for(const g of sticks){
            const v=ground(u.vx,u.vz,cam,slide,g);
            const xe=takeoff(x2,v.vx);
            if(!xe)continue;
            const line=()=>({s:v.s,vx:v.vx,vz:v.vz,landing:[x2,u.vx,u.vz],x:xe,yaw:angle(v.vz,v.vx),pads:[[best.p.x,best.p.y],[p.x,p.y],[g.x,g.y]]});
            if(v.vx>=8.45&&(!maxS||v.s<maxS.s))maxS=line();
            if(v.s<=-400&&(!maxX||v.vx>maxX.vx))maxX=line();
            if(u.vx>=8.45&&v.vx>=8.45&&(!maxBoth||v.s<maxBoth.s))maxBoth=line();
        }
    }
    return {best,maxS,maxX,maxBoth};
}

// Search the last ordinary landing from the wall-assisted run, then the
// delayed landing. Keep takeoffs very close to the edge with a small yaw.
// Only one prior charge timing, westward landings, strong releases and
// full east-steering ground inputs are included. No global optimality claim.
function recharge(s,x,face= -32768,cam=0){
    const fs=candidates(cam,face+32768);
    const ok=[];
    for(const p of all){
        const u=air(s,cam,face,p);
        if(u.vz>400.000244140625||u.vx>=0||u.vz <399.925)continue;
        let h=x;
        for(let q=0;q<4;q++){ h=f(h+f(u.vx*.25)); if(h<=-5742)break; }
        if(h>-5742||h<=-5743)continue;
        for(const g of fs) {
            const v=ground(u.vx,u.vz,cam,face+32768,g);
            if(v.s >-401.03) continue;
            let xe=takeoff(h,v.vx);
            if(!xe)continue;
            const yaw=angle(v.vz,v.vx);
            if(yaw>20 || xe>-5741.994) continue;
            ok.push({s:v.s,x:xe,yaw,pad:[[p.x,p.y],[g.x,g.y]],land:[h,u.vx,u.vz]});
        }
    }
    return ok.sort((a,b)=>a.s-b.s);
}

// After the delayed landing and six further pairs in wall_delay.py,
// choose an ordinary pair at 4074-75 that admits one more landing. The
// narrow 400.850..400.853 range keeps a chance of an almost 400 Z return.
// We assume zero camera yaw here and check it on the recorded result.
function stretch(){
    const fs=candidates(0,0), starts=[];
    for(const p of all){
        const u=air(-400.6991271972656,0,-32768,p);
        if(u.vx >= 0 || u.vz>400.000244140625) continue;
        let h=-5741.99267578125;
        for(let i=0;i<4 && h>-5742;i++)h=f(h+f(u.vx*.25));
        if(h>-5742||h<=-5743)continue;
        for (const g of fs) {
            const v=ground(u.vx,u.vz,0,0,g);
            if(v.vx>.58||v.s>-400.850||v.s< -400.853) continue;
            const x=takeoff(h,v.vx);
            if(x&&x<-5741.95)starts.push({x,s:v.s,yaw:angle(v.vz,v.vx),p:[[p.x,p.y],[g.x,g.y]]});
        }
    }
    assert.equal(starts.length,1);
    const a=[],bins=[candidates(0,0),candidates(0,10)];
    for(const entry of starts){
        const {s,x,yaw}=entry;
        let high;
        for(const p of all){
            const u=air(s,0,yaw-32768,p);
            if(u.vx>=0||u.vz>400.000244140625||u.vz<399.97)continue;
            let h=x;
            for(let i=0;i<4 && h>-5742;i++)h=f(h+f(u.vx*.25));
            if(h>-5742||h<=-5743)continue;
            const base=bins[yaw===0?0:1];
            for (const g of base) {
                const v=ground(u.vx,u.vz,0,yaw,g);
                if(v.vx<2.0||v.s>-400.85)continue;
                const x1=takeoff(h,v.vx),q=angle(v.vz,v.vx);
                if(!x1)continue;
                const e=air(v.s,q,q-32768,stick(0,-128));
                if(e.vz<=400.000244140625)continue;
                if(!high||v.vx>high.vx)high={x:x1,...v,q,p:[...entry.p,[p.x,p.y],[g.x,g.y]],u,e};
            }
        }
        if(high)a.push(high);
    }
    return a.sort((a,b)=>b.vx-a.vx)[0];
}

// At sample 4077, find less easterly launches that project near the
// paired correction 15 air updates later. Use a fixed-camera screen and
// score closeness to z-x=9844 near wall 780. Only a full-pad replay
// establishes actual wall contacts and camera updates.
function aim(){
const plans=new Map();
for(const p of candidates(0,10)){
 const v=ground(-0.5672681927680969,400.0002136230469,0,10,p);
 if(v.vx<=0||v.s> -400.85)continue;
 const x1=takeoff(-5742.11376953125,v.vx),q=angle(v.vz,v.vx);
 if(!x1||!q)continue;
 const face=q-32768;
 for(let X=-95;X<=0;X++){
  const pad=stick(X,-128);
  let s=v.s,x=x1,z=-1828,good=true;
  for(let n=1;n<=15;n++){
   const a=air(s,q,face,pad); s=a.s;
   if(n===1 && a.vz<=400.000244140625){good=false;break}
   for(let i=0;i<4;i++){x=f(x+f(a.vx*.25));z=f(z+f(a.vz*.25))}
  }
  if(!good||x> -5752||x< -5793||z<4068 || z>4094)continue;
  const score=Math.abs(z-x-9844)+.01*Math.abs(z-4086);
  if(!plans.has(q)||plans.get(q).score>score)plans.set(q,{q,score,x,z,vx:v.vx,s:v.s,g:[p.x,p.y],X});
 }
}
for(const v of plans.values())console.log(JSON.stringify(v))
}
function correct(start,face,cam,target) {
    // Two exact raw solutions for one last air update before the turn.
    return all.filter(p=>air(start,cam,face,p).s===target).map(p=>[p.x,p.y]);
}
// First check the original delayed sticks at their new timing.
const air1=air(-400.8934326171875,20,-32727,stick(-42,-64));
const air2=air(air1.s,31,-32727,stick(109,-104));
const slide3=ground(air2.vx,air2.vz,31,41,stick(0,-128));
assert.equal(air2.vx,8.454436302185059);
assert.equal(slide3.s,-399.6881103515625);
const starts=recharge(-400.8634948730469,-5741.99658203125);
const best=starts.find(r=>r.yaw===20);
assert.deepEqual(best.pad,[[-22,-122],[14,-82]]);
const delayed=fromEdge(best.s,best.x,best.yaw-32768,20,20).maxS;
assert.deepEqual(delayed.pads,[[-83,-126],[41,-74],[22,-101]]);
assert.equal(delayed.s,-400.0137634277344);
console.log('Selected five sticks',best.pad,delayed);
const wide=stretch();
assert.deepEqual(wide.p,[[-18,-68],[14,-73],[-12,-116],[27,-88]]);
console.log('Wide launch',wide);
aim();
const turns=correct(-385.2197570800781,-32758,2048,-382.9429931640625);
assert.deepEqual(turns,[[-24,-13],[58,-20]]);
console.log('4096, both match a landing speed of -382.9429931640625',turns);
