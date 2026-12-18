// Read approaches made by second-kick.py and use the generated static
// quarter-step calculator for the neutral tail. Compare with the JP tails.
const assert=require("node:assert/strict");
const fs=require("node:fs"),path=require("node:path");
const out=path.resolve(__dirname,"../../../../../build/pss-tyler");
const html=fs.readFileSync(path.join(out,"wall-orders.html"),"utf8");
const code=html.match(/<script>([\s\S]+?)<\/script>/)[1];
const fields=Object.fromEntries(Array.from(html.matchAll(/ id="([^"]+)"/g),([,id])=>[id,{value:""}]));
const {planner,eventFinder}=Function("document","setTimeout",code+";return {planner,eventFinder};")(
  {getElementById:k=>fields[k]},()=>{});
for(const name of ["approaches","east"]) {
  const starts=JSON.parse(fs.readFileSync(path.join(out,"second-kick",name+".json"),"utf8"));
  const first=name==="east"?3656:3655;
  const scores={}, seen=new Set();
  const save=(name,score,data)=>{
    const entry=scores[name]??={hits:0,best:-Infinity};
    entry.hits++;
    if(score>entry.best) Object.assign(entry,{best:score,...data});
  };
  for(const [id,row] of starts.entries()) {
    const s={...row.start}, turns=[],done=new Set();
    seen.add(s.yaw);
    save("mouth",-s.speed,{id,...s});
    for(let t=first;t<first+120;t++) {
      let pair=false;
      const wall=planner.stepGround(s,null,e=>{
        if(e.kind==="push" && eventFinder.pair(e)) pair=true;
      });
      if(pair) save("T11 contact",s.speed,{id,t,...s,turns:turns.slice()});
      if(wall<0) break;
      if(!wall) continue;
      turns.push(wall);
      for(const group of [[1191,1192],[1189,1190],[1055],[1009,1008],[1041,1045],[1034,1038],[997]]) {
        const k=group[0];
        if(!group.includes(wall)) continue;
        const data={id,t,...s,turns:turns.slice()};
        if(!done.has(k)) {
          save("fast "+k,Math.abs(s.speed),data);
          done.add(k);
        }
        if(k===1189 && s.speed>0) {
          const error=Math.abs(((s.yaw+14288)<<16)>>16);
          save("closest facing",-error,data);
          save("closest XZ",-Math.hypot(s.x-1899.43042,s.z+5802.00293),data);
          if(error<=304) {
            save("sector XZ",-Math.hypot(s.x-1899.43042,s.z+5802.00293),data);
            if(!done.has("sector")) {
              save("sector",s.speed,data);
              done.add("sector");
            }
          }
          if(!done.has("positive")) {
            save("positive",s.speed,data);
            done.add("positive");
          }
        }
      }
    }
  }
  console.log(name,starts.length,"mouth states",seen.size,"headings",Math.min(...seen),Math.max(...seen));
  console.log(JSON.stringify(scores,null,2));
  assert.equal(scores["T11 contact"],undefined);
  assert.deepEqual([starts.length,scores["fast 1189"].hits,scores.positive.hits,scores.sector?.hits??0],
                   name==="east"?[68,13,13,0]:[2082,904,848,215]);
  assert.equal(scores.positive.best,name==="east"?268.157470703125:280.2682800292969);
}
