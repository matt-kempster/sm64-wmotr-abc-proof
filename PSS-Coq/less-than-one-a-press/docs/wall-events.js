// Discrete starts on the static road. This uses the same ground step as
// the planner, including the terminal movement that the planner rejects.
function makeEventFinder(step, rows, records) {
  const start1191 = records.cases.find(r=>r.name==="bypass-target");
  const wrap = n=>(n<<16)>>16;
  const modes = ["launch","pair","drop","otherDrop","push","turn","glance","coast"];
  const presets = {
    via1034: [start1191.end, "launch", 4],
    carry48: [records.cases.find(r=>r.name==="exit-48").start,"launch",5],
    carry5766: [records.cases.find(r=>r.name==="exit-5766").start,"launch",5],
    simultaneous: [records.cases.find(r=>r.name==="turn-1508").start,"launch",5],
    return770: [records.cases.find(r=>r.name==="exit-14966").start,"launch",5],
    return1197: [records.cases.find(r=>r.name==="exit-8866").start,"launch",5],
    raise997: [records.cases.find(r=>r.name==="late-997").start,"launch",5],
    raise1001: [records.cases.find(r=>r.name==="late-1001").start,"launch",5],
    carry13292: [records.cases.find(r=>r.name==="exit-13292").start,"launch",5],
    via1038: [{sample:3662,x:1827.20556640625,y:-2260.227783203125,z:-5924.353515625,
               speed:328.783966064453125,yaw:-12784}, "launch", 3],
    miss: [{sample:3662,x:1826.552490234375,y:-2260.350341796875,z:-5925.45947265625,
            speed:328.783966064453125,yaw:-12784}, "launch", 3],
    sweep1191: [start1191.start, "drop", 13, 32768],
    glance: [{sample:3671,x:1358.294921875,y:-2300.054443359375,z:-6423.3779296875,
              speed:-319.7767333984375,yaw:32706}, "glance", 4, 0, "1041"],
    freefall: [{sample:3671,x:1551,y:-2288.53271,z:-6294.90771,
                speed:-319.7767333984375,yaw:25392}, "otherDrop", 3],
    bypass: [{sample:3674,x:1580.274169921875,y:-2264.933349609375,z:-5380.41162109375,
              speed:-316.78070068359375,yaw:-7408}, "launch", 6]
  };
  function preset(name) {
    const [p, mode, ticks, spread=0, ids=""] = presets[name];
    const {x,y,z,sample,speed,yaw}=p;
    return {x,y,z,sample,speed,until:speed,speedStep:0.125,yaw,spread,yawStep:1,
            mode,ticks,earliest:1,ids,radius:0,minX:null,rank:"early",limit:1000000};
  }

  function validate(q) {
    function check(k,name,lo,hi,integer=false) {
      const n=q[k];
      if (!Number.isFinite(n) || n<lo || n>hi || (integer && !Number.isInteger(n)))
        throw Error(name+" must be "+(integer?"an integer ":"")+"between "+lo+" and "+hi+".");
    }
    for (const axis of ["x","y","z"]) check(axis,axis.toUpperCase(),-32768,32767);
    check("sample","Start sample",0,100000000,true);
    check("speed","First speed",-8192,8192);
    check("until","Last speed",-8192,8192);
    check("speedStep","Speed step",1e-8,16384);
    check("yaw","Facing",-32768,32767,true);
    check("spread","Facing range",0,32768,true);
    check("yawStep","Facing step",1,32768,true);
    check("ticks","Last movement",1,256,true);
    check("earliest","First movement",1,q.ticks,true);
    check("limit","Work limit",1,20000000,true);
    if (q.minX!==null) check("minX","Minimum corrected X",-8192,8192);
    if (!modes.includes(q.mode) || !["early","slow","fast"].includes(q.rank) ||
        ![0,24,50].includes(q.radius)) throw Error("Choose an event, rank and radius.");
    const raw = ["push","turn","glance"].includes(q.mode) ? q.ids.trim() : "";
    const ids = raw ? raw.split(/[\s,→]+/).map(Number) : [];
    if (ids.length>32 || ids.some(n=>!Number.isInteger(n)||!Object.hasOwn(rows,n)))
      throw Error("Use up to 32 known wall IDs separated by spaces.");
    const count = Math.floor(Math.abs(q.until-q.speed)/q.speedStep+1e-8)+1;
    if (count>1000000) throw Error("Use at most 1,000,000 speed samples. Increase the speed step.");
    if (Math.max(Math.abs(q.speed),Math.abs(q.until))<2)
      throw Error("Start with at least 2 speed magnitude to keep 1 after deceleration.");
    return {ids,count};
  }

  // Never test across the boundary between radii, quarters or movements.
  const contains = (ids, pattern) => !pattern.length ||
    ids.some((_,i)=>pattern.every((id,j)=>ids[i+j]===id));
  const pair = b => b.quarter>0 && b.radius===50 &&
    b.ids.some((id,i,a)=>id===903 && (a[i+1]===1034 || a[i+1]===1038));

  // A pair and a drop must share the same quarter for the launch filter.
  // The separate pair filter also finds contacts without such a drop.
  function checkEvent(q, ids, batches, floors, result) {
    const last = floors.at(-1);
    for (const p of floors) {
      if (!p.quarter || (q.minX!==null && p.x<q.minX)) continue;
      const pushes=batches.filter(b=>b.quarter===p.quarter);
      const paired=pushes.some(pair), final=p===last;
      const deciding = pushes.find(b=>b.radius===50)?.wall || 0;
      let hit=false;
      switch (q.mode) {
        case "launch": hit = paired && p.drop; break;
        case "pair": hit = paired; break;
        case "drop": hit = p.drop; break;
        case "otherDrop": hit = p.drop && !paired; break;
        case "push": hit = pushes.some(b=>(!q.radius || q.radius===b.radius) && contains(b.ids,ids)); break;
        case "turn": hit = final && result>0 && (!ids.length || ids.includes(result)); break;
        case "glance": hit = final && result===0 && deciding && (!ids.length || ids.includes(deciding)); break;
        case "coast": hit = final && result===0 && !batches.some(b=>b.quarter); break;
      }
      if (hit) return {point:p,pushes,paired};
    }
    return null;
  }

  function* headings(q) {
    yield q.yaw;
    for(let d=q.yawStep;d<=q.spread;d+=q.yawStep) {
      yield wrap(q.yaw-d);
      if(d!==32768) yield wrap(q.yaw+d);
    }
  }
  // Exact starts can always be replayed for the trace, even when the
  // display limit is reached. Keep only the best 40 start/event summaries.
  function search(q) {
    const {ids,count}=validate(q);
    const stats={starts:0,work:0,hits:0,drops:0,missFloor:0,unsupported:0,low:0,
                 pairs:0,launches:0,limited:false,best:[],first:null};
    const order=(a,b)=>{
      const d=Math.abs(a.speed)-Math.abs(b.speed);
      return (q.rank==="slow"?d:q.rank==="fast"?-d:0) ||
        a.tick-b.tick || a.point.quarter-b.point.quarter ||
        Math.abs(wrap(a.start.yaw-q.yaw))-Math.abs(wrap(b.start.yaw-q.yaw)) ||
        Math.abs(a.start.speed-q.speed)-Math.abs(b.start.speed-q.speed);
    };
    function* run() {
      const batches=[], floors=[];
      const observe=item=>(item.kind==="push"?batches:floors).push(item);
      let previous;
      for(let i=0;i<count;i++) {
        const speed=Math.fround(q.speed+i*Math.sign(q.until-q.speed)*q.speedStep);
        if (i && i%4096===0) yield;
        if (speed===previous || Math.abs(speed)<2) continue;
        previous=speed;
        for(const yaw of headings(q)) {
          if (stats.work>=q.limit) {stats.limited=true;return;}
          const start={sample:q.sample,x:Math.fround(q.x),y:Math.fround(q.y),z:Math.fround(q.z),speed,yaw};
          const s={...start};
          stats.starts++;
          if (!stats.first) stats.first=start;
          for (let tick=1;tick<=q.ticks;tick++) {
            if (Math.abs(s.speed)<2) {stats.low++;break;}
            if (stats.work>=q.limit) {stats.limited=true;return;}
            batches.length=floors.length=0;
            const entryYaw=s.yaw;
            const result=step(s,null,observe);
            stats.work++;
            if(result===-1) stats.drops++;
            if(result===-2) stats.missFloor++;
            if(result===-3) stats.unsupported++;
            const match=batches.find(pair);
            if(match) {
              stats.pairs++;
              if(result===-1 && batches.some(b=>b.quarter===floors.at(-1).quarter && pair(b))) stats.launches++;
            }
            const hit=tick>=q.earliest && checkEvent(q,ids,batches,floors,result);
            if(hit) {
              stats.hits++;
              const turn=result>0 && hit.point.quarter===4;
              const event={...hit,start,tick,wall:turn?result:0,
                speed:result>0&&!turn?-s.speed:s.speed,yaw:turn?s.yaw:entryYaw};
              if(stats.best.length<40 || order(event,stats.best.at(-1))<0) {
                stats.best.push(event);
                stats.best.sort(order);
                if(stats.best.length>40) stats.best.pop();
              }
            }
            if (stats.work%1024===0) yield;
            if(hit || result<0) break;
          }
        }
      }
      if(!stats.starts) throw Error("No sampled speed has magnitude at least 2.");
    }
    return {stats,iterator:run()};
  }
  function trace(start,ticks) {
    const p={...start}, movements=[];
    for(let tick=1;tick<=ticks && Math.abs(p.speed)>=2;tick++) {
      const batches=[],floors=[];
      const result=step(p,null,item=>(item.kind==="push"?batches:floors).push(item));
      movements.push({tick,batches,floors,result,state:{...p}});
      if(result<0) break;
    }
    return movements;
  }
  return {preset,search,trace,pair};
}
