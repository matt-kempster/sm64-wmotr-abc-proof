// Screen the side tables with the offline calculator. Verify candidates in JP.
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const dir=path.resolve(__dirname,"../../../../../build/pss-tyler");
const html=fs.readFileSync(path.join(dir,"wall-orders.html"),"utf8");
const elements=Object.fromEntries(Array.from(html.matchAll(/ id="([^"]+)"/g),([_,k])=>[k,{value:""}]));
elements.speed.value="377";
const code=html.match(/<script>([\s\S]+?)<\/script>/)[1];
const {planner:P,records}=Function("document","setTimeout",code+";return {planner,records};")(
    {getElementById:k=>elements[k]},()=>{});
const ref=records.cases.find(c=>c.name==="carry-48");
const arrivals=[];
for(const table of ["entries","delayed"]){
    const data=fs.readFileSync(path.join(dir,"side1198",table),"utf8");
    let exact=0,matched=0;
    for(const [i,line] of data.trim().split(/\r?\n/g).entries()){
        const [x,y,z,speed,yaw,floor]=line.split(/\s+/g).map(Number);
        if(yaw!==-5720)continue;
        exact++;
        const p={x,y,z,speed,yaw,floor};
        let k=0;
        for(let j=1;j<=70;j++){
            const w=P.stepGround(p);
            if(w<0)break;
            if(!w)continue;
            const goal=ref.turns[k++];
            if(w!==goal.wall||p.yaw!==goal.yaw)break;
            if(k===8){
                matched++;
                const v=p.speed;
                if(!P.stepGround(p)&&!P.stepGround(p)&&p.floor===1508){
                    const d=Math.hypot(p.x-ref.end.x,p.z-ref.end.z);
                    arrivals.push({table,id:i+1,v,d,p});
                }
                break;
            }
        }
    }
    console.log(table,exact,matched);
    assert.deepEqual([exact,matched],table==="entries"?[27,0]:[156,6]);
}
const best=arrivals.sort((a,b)=>a.d-b.d)[0];
console.log("nearest",best,"fastest",arrivals.sort((a,b)=>a.v-b.v)[0]);
assert.equal(best.id,14966);
let count=0;
for(let yaw=-7552;yaw<=-7104;yaw+=16){
    for(let u=312*128;u<=320*128;u++){
        const p={...best.p,speed:-u/128,yaw};
        if(P.stepGround(p)!==1189)continue;
        for(let j=1;j<=5;j++){
            const touches=[];
            const w=P.stepGround(p,touches);
            if(w<0){
                if(w===-1&&touches.includes(903)&&(touches.includes(1034)||touches.includes(1038))&&p.x>=919){
                    count++;
                    console.log(-u/128,yaw,j,p.x,p.z);
                }
                break;
            }
        }
    }
}
assert.equal(count,19);
