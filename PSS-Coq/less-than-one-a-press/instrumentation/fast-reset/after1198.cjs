// Ordinary sign-changing turns using normals, sine values and the
// directional transfer test from the offline wall-order calculator.
const assert=require("node:assert/strict");
const path=require("node:path");
const fs=require("node:fs");
const html=fs.readFileSync(path.resolve(__dirname,"../../../../../build/pss-tyler/wall-orders.html"),"utf8");
const elements=Object.fromEntries(Array.from(html.matchAll(/ id="([^"]+)"/g),([_,k])=>[k,{value:""}]));
const code=html.match(/<script>([\s\S]+?)<\/script>/)[1];
const {planner,rows,sines}=Function("document","setTimeout",code+";return {planner,rows,sines};")({getElementById:k=>elements[k]},()=>{});
const wrap=a=>(a<<16)>>16;
function forward(a,walls) {
 for(const w of walls){
  const d=Math.abs(wrap(a-rows[w][0]));
  if(d>=0x2aaa && d<=0x5555) return null;
  a=wrap(2*rows[w][0]-a);
 }
 return a;
}
function runs(s) {
 let out=[];
 for(let h=-32768;h<=32767;h++)if(s.has(h)) {
  if(out.length && out.at(-1)[1]==h-1)out.at(-1)[1]=h;
  else out.push([h,h]);
 }
 return out;
}

const phys=(a,s)=>wrap(a+(s===1?0:32768));
function transfer(w1,w2,a,s){
 const k=(a&65535)>>4;
 return planner.transfer(planner.wallBox(w1,100),planner.wallBox(w2,100),s*sines[k],s*sines[(k+1024)&4095],65536,1e5).cost;
}

// The pure angular exclusion does not impose a spatial allowance.
for (const order of [[1198,1191,1189],[997,1198,1191,1189]]) {
    const exits=new Set();
    for (let h=-32768;h<=32767;h++) {
        const yaw=forward(h,order);
        if (yaw!==null) exits.add(yaw);
    }
    console.log(order, runs(exits));
    assert.deepEqual(runs(exits),order.length===3
      ? [[-13264,-4594],[19503,28175]]
      : [[-11424,-4594],[21345,28175]]);
}
for(const [w,v] of [[1197,1198],[1191,1192],[1189,1190]])
    assert.equal(rows[w][0],rows[v][0]);

// Either sign of incoming speed on 997. The next two legs can
// independently use the entire pair of 100-padded wall rectangles.
const inactive=[1189,1190,1187,1188,1185,1186,1183,1037,1042,1041,1045,1044,1049];
const inputs=new Set(), moves=new Set();
let checked=0, accepted=0, outside=Infinity, minSlope=Infinity;
for(const s of [-1,1])for(let i=-32768;i<=32767;i++){
    const a=forward(i,[997,1198,1191]);
    if(a===null)continue;
    ++checked;
    const x=forward(i,[997]), y=forward(i,[997,1198]);
    const cost=Math.max(transfer(997,1198,x,-s),transfer(1198,1191,y,s));
    const p=phys(a,-s);
    if(p<2539||p>4787)outside=Math.min(outside,cost);
    if(cost>1000)continue;
    ++accepted;
    inputs.add(phys(i,s));
    moves.add(p);
    const k=(a&65535)>>4;
    const dx=-s*sines[k], dz=-s*sines[(k+1024)&4095];
    assert(dz>0 && dx>0.24*dz);
    minSlope=Math.min(minSlope,dx/dz);
    for(const w of inactive) assert.equal(forward(a,[w]),null);
}
console.log({checked,accepted,outside,minSlope},runs(inputs),runs(moves));
assert.equal(checked,36316);
assert.equal(accepted,4496);
assert(outside>1379);
assert.deepEqual(runs(inputs),[[12029,14277]]);
assert.deepEqual(runs(moves),[[2539,4787]]);

// Insert one extra turn between adjacent members of the exact order.
// Work backward from each positive-speed target yaw. Because there are
// five turns, speed is negative into 997 and positive after 997.
for(let gap=1;gap<=3;gap++) {
    const winners=[];
    let angles=0, best=Infinity;
    for(const wall of Object.keys(rows).map(Number)){
        const order=[997,1198,1191,1189];
        order.splice(gap,0,wall);
        const reverse=[...order].reverse();
        let least=Infinity;
        for(let end=-14592;end<=-13984;end++){
            const h=forward(end,reverse);
            if(h===null)continue;
            assert.equal(forward(h,order),end);
            let a=h,max=0;
            for(let j=0;j<4;j++){
                a=forward(a,[order[j]]);
                max=Math.max(max,transfer(order[j],order[j+1],a,j%2?-1:1));
            }
            least=Math.min(least,max);
        }
        if(Number.isFinite(least))++angles;
        if(least<=200)winners.push(wall);
        best=Math.min(best,least);
    }
    console.log({gap,angles,winners,best});
    assert.deepEqual(winners,gap===2 ? [975,976,1189,1190] : []);
}
