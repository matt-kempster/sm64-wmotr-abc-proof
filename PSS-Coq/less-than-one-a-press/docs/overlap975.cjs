// Isolated upper query diagnostics. These are probes, not controller states.
// Run after exporting the expanded bidirectional report.
const assert = require("node:assert/strict");
const model=require("../../../../build/pss-tyler/bidirectional/expanded/model.json");
const make=require("./wall-ground.js");
const {mesh,rows,sines}=model;
const step = make(mesh,rows,sines);
const [nx,,nz,d] = mesh[975];
const has = id => id === 975 || id === 976;
const foot = (x,z,distance) => nx*x+nz*z+d-distance;
let upper,lower,floor;
function observe(e){
  if(e.quarter!==0) return;
  if(e.kind==='floor') floor=e;
  else if(e.radius===50) upper=e;
  else lower=e;
}
function probe(x,y,z){
  // The setup query of the existing ground calculator exposes the 50
  // radius collision independently. Compare its following floor result
  // only if there was no intervening 24-radius push after that collision.
  upper=lower=floor=null;
  step({x,y,z,yaw:-7580,speed:-319.587463},null,observe);
}
for(const [x,y,z,ids,id] of [[1741,-2230,-6267,[975,1189,1190],1507],
                              [1741,-2231,-6267,[975,1190],1176],
                              [1741.1,-2230,-6267,[975],1653]]){
  probe(x,y,z);
  assert.deepEqual(upper.ids,ids);
  assert.equal(lower,null);
  assert.equal(floor.floor,id);
  console.log({upper,floor});
}
const buckets=new Map();
let cases=0,outer=0,other=0,lastOuter=0,worst=1e9,skip=0;
function check(x,y,z){
  ++cases;
  probe(x,y,z);
  if(!upper||!upper.ids.some(has))return;
  ++outer;
  const group=upper.ids.join(",");
  if(!buckets.has(group))buckets.set(group,{n:0,retained:upper.wall,ground:{},first:[x,y,z]});
  const v=buckets.get(group);
  v.n++;
  if(has(upper.wall)){
    ++lastOuter;
    worst=Math.min(worst,foot(upper.x,upper.z,0));
    assert.ok(upper.ids.every(id=>id<=978));
    assert.ok(!lower&&floor.height===-8191);
  } else ++other;
  if(lower){++skip;return;}
  const id=floor.floor??-1;
  if(floor.height>-8191)assert.ok(upper.wall===1189||upper.wall===1190);
  v.ground[id]=(v.ground[id]??0)+1;
}
for(let z=-6338;z<=-5624;z++){
  const left=(-50-d-nz*z)/nx;
  // Interior, top and bottom edges, the 975/976 diagonal and adjacent
  // 973/974 and 966/978 joins. Explicit inward-side subpixel offsets.
  const heights=[];
  for(let y=-3254;y<=-2189;y+=8)heights.push(y);
  const f=(z+6338)/714;
  for(let t of [-3194+f*1065,-2170+f*41,-3194+f*41]){
    for(let e of [-0.001,0,0.001])heights.push(t-60+e);
  }
  for(let y of heights)for(let k=0;k<=23;k++)check(left+k*5,y,z);
  if(z>=-6267&&z<=-6210){
    for(let k=0;k<=24;k++)for(let y=-2335;y<=-2218;y++)check(left+k/200,y,z);
  }
}
console.log({cases,outer,other,lastOuter,worst,skippedLower:skip});
for(let [key,v] of buckets) console.log(key,JSON.stringify(v));
