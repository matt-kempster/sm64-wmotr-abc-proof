// Finite searches over ordinary sign-changing deceleration turns.
// A yield lets the offline page paint progress and cancel between batches.
function makePlanner(mesh, rows, sines, records) {
  const stepGround = makeGround(mesh, rows, sines);
  const walls = Object.keys(rows).map(Number);
  const local = walls.filter(id => {
    const v = mesh[id][4];
    return [[0,3300], [-2750,-1700], [-7500,-4300]].every(([lo, hi], i) =>
      v.some(p => p[i] >= lo) && v.some(p => p[i] <= hi));
  });
  const angle = (a,b) => Math.abs(wrap(a-b));
  const point = (p,r) => [p.x-r,p.x+r,p.z-r,p.z+r];
  const gap = (a,b) => Math.hypot(Math.max(0,b[0]-a[1],a[0]-b[1]),
                                   Math.max(0,b[2]-a[3],a[2]-b[3]));
  const run = (s,d) => d*s - d*(d+1)/2;
  const eps = 1e-7;
  const wallBox = (id,r) => {
    const v = mesh[id][4], xs = v.map(p=>p[0]), zs = v.map(p=>p[2]);
    return [Math.min(...xs)-r, Math.max(...xs)+r, Math.min(...zs)-r, Math.max(...zs)+r];
  };

  function preset(name) {
    const source = name==="window" ? "5057-1130" : name;
    const c = records.cases.find(r => r.name === (["sector","sweep"].includes(name) ? "bypass-target" : source));
    const start = name==="window" ? c.turns[2] : c.start, end=c.end, ticks=end.sample-start.sample;
    const q = {mode:"ground", start:{...start}, end:{...end}, ticks,
      radius:0, grid:1, spread:0, tolXZ:0.05, tolY:0.05, yawTol:0, speedTol:0.0001,
      minTurns:0, maxTurns:Math.min(64,ticks), pool:"all", last:"",
      distance:Math.ceil(run(Math.abs(start.speed),ticks))+200, wallLow:-32768, wallHigh:32767, pad:100, extra:200, limit:5000000};
    if (name==="natural-997" || name==="5057-1130") {
      q.spread = 256;
      q.last = "1191";
    }
    if (name==="bypass-target" || name==="sector") {
      q.mode = "boxes";
      q.last = "1189 1190";
      if (name==="sector") {
        Object.assign(q.start,{x:1445,z:-6350});
        Object.assign(q.end,{x:1890,z:-5850,yaw:-14288});
        Object.assign(q,{radius:150,spread:32,tolXZ:150,yawTol:304,pool:"local"});
      }
    }
    if (name==="window") {
      Object.assign(q,{mode:"boxes",maxTurns:5,last:"1191 1192",
        pool:"1135 1009 1205 1014 1201 1191 1192 1195 1202 1015 1041 1042 1037 1190 1189"});
    }
    if (name==="sweep") {
      Object.assign(q.end,{speed:Math.abs(start.speed)-7,yaw:-14288});
      Object.assign(q,{spread:32768,tolXZ:150,tolY:150,yawTol:304,speedTol:6,
        ticks:13,maxTurns:13,distance:Math.ceil(run(Math.abs(start.speed),13))+200,last:"1189 1190"});
    }
    return q;
  }

  function ids(raw,empty) {
    const list = raw.trim() ? [...new Set(raw.trim().split(/[\s,→]+/).map(Number))] : [];
    if ((!empty && !list.length) || list.some(id => !Object.hasOwn(rows,id)))
      throw Error("Use known turning wall IDs separated by spaces.");
    return list;
  }

  function check(q) {
    const range = (name, v, lo, hi, int=false) => {
      if (!Number.isFinite(v) || v < lo || v > hi || (int && !Number.isInteger(v)))
        throw Error(name+" must be "+(int?"an integer ":"")+"between "+lo+" and "+hi+".");
    };
    if(!["ground","boxes"].includes(q.mode)) throw Error("Choose a search mode.");
    for (const p of [q.start,q.end]) {
      for (const axis of ["x","y","z"]) range("Position",p[axis],-32768,32767);
      range("Facing",p.yaw,-32768,32767,true);
      range("Speed magnitude",Math.abs(p.speed),1,32767);
    }
    range("First sample",q.start.sample,0,1e8,true);
    range("Update cap",q.ticks,1,256,true);
    range("Maximum turns",q.maxTurns,0,64,true);
    range("Minimum turns",q.minTurns,0,q.maxTurns,true);
    for (const k of ["spread","yawTol"]) range("Yaw range",q[k],0,32768,true);
    for (const k of ["radius","tolXZ","tolY","pad","extra","speedTol"])
      range("Tolerance",q[k],0,32768);
    range("Grid spacing",q.grid,0.001,32768);
    range("Minimum wall Y",q.wallLow,-32768,32767);
    range("Maximum wall Y",q.wallHigh,q.wallLow,32767);
    range("Travel budget",q.distance,0,1e8);
    range("Work limit",q.limit,1,50000000,true);
    const pool = q.pool==="all" ? walls : q.pool==="local" ? local : ids(q.pool,false);
    const last = ids(q.last,true);
    if (last.some(id=>!pool.includes(id))) throw Error("Include every final wall in the wall pool.");
    return {pool,last};
  }

  // Minimum L-infinity correction from the displacement rectangle B-A
  // to the segment [0,U] * (u,v). The separating axes are X, Z, and
  // the perpendicular (v,-u). Retain a superset of possible endpoints.
  function transfer(a,b,u,v,U,allowance) {
    const dx = u*U, dz = v*U;
    const l = a[0]+Math.min(0,dx), r = a[1]+Math.max(0,dx);
    const t = a[2]+Math.min(0,dz), w = a[3]+Math.max(0,dz);
    const ex = allowance+eps;
    let cost = Math.max(0,b[0]-r,l-b[1],b[2]-w,t-b[3]);
    if (cost > ex) return null;
    const x0 = v*(b[0]-a[1]), x1 = v*(b[1]-a[0]);
    const z0 = u*(b[2]-a[3]), z1 = u*(b[3]-a[2]);
    const sep = Math.max(Math.min(x0,x1)-Math.max(z0,z1), Math.min(z0,z1)-Math.max(x0,x1));
    cost = Math.max(cost,sep/(Math.abs(u)+Math.abs(v)));
    if (cost > ex) return null;
    return {cost:Math.max(0,cost-eps),
      box:[Math.max(l-ex,b[0]), Math.min(r+ex,b[1]), Math.max(t-ex,b[2]), Math.min(w+ex,b[3])]};
  }

  // Number of nodes or ground movements is limited, never elapsed wall time.
  function search(q) {
    const {pool,last} = check(q), allowed = new Set(pool);
    const stats = {work:0,starts:0,hits:0,orders:0,unsupported:0,limited:false,
      skip:{speed:0,wall:0,heading:0,position:0,distance:0},shown:[],nearXZ:null,nearYaw:null,eligible:0,byTime:{}};
    const goal = point(q.end,q.tolXZ), initial = point(q.start,q.radius);
    const s = Math.abs(q.mode==="ground"?Math.fround(q.start.speed):q.start.speed);
    const sign = Math.sign(q.start.speed), goalSign = Math.sign(q.end.speed);
    const keySet = new Set();
    const times = [];
    for(let t=1;t<=q.ticks && s-t>=1;t++)
      if(Math.abs(s-t-Math.abs(q.end.speed))<=q.speedTol) times.push(t);
    const lastTime = times.at(-1);
    const finalOK = (w) => !last.length || last.includes(w);
    const aimed = yaw => angle(yaw,q.end.yaw)<=q.yawTol;
    function keep(start,steps,travel,cost) {
      stats.hits++;
      const order = steps.filter(p=>p.wall).map(p=>p.wall);
      const key = order.join(" ");
      if (keySet.has(key)) return;
      keySet.add(key);
      stats.orders++;
      if (stats.orders===10000) {
        stats.limited=true;
        stats.reason="Reached 10,000 distinct orders.";
      }
      if (stats.shown.length<100) stats.shown.push({order,start,steps:[...steps],travel,cost});
    }
    function* headings() {
      yield q.start.yaw;
      for(let d=1;d<=q.spread;d++) {
        yield wrap(q.start.yaw-d);
        if (d!==32768) yield wrap(q.start.yaw+d);
      }
    }
    function* offsets() {
      yield 0;
      for(let i=1;i*q.grid<=q.radius;i++) { yield -i*q.grid; yield i*q.grid; }
    }
    function* ground() {
      const validTime = new Set(times);
      for(const x of offsets()) for(const z of offsets()) for(const yaw of headings()) {
        const start = {x:Math.fround(q.start.x+x), y:Math.fround(q.start.y), z:Math.fround(q.start.z+z),
                       speed:Math.fround(q.start.speed), yaw, sample:q.start.sample};
        const p = {...start}, steps = [];
        let travel = 0;
        stats.starts++;
        for(let t=1;t<=lastTime;t++) {
          if (stats.work>=q.limit) {stats.limited=true; return;}
          if (++stats.work%4096===0) yield;
          const ox=p.x, oz=p.z, wall=stepGround(p);
          if (wall<0) {stats.unsupported++; break;}
          travel += Math.hypot(p.x-ox,p.z-oz);
          if (travel>q.distance) {stats.skip.distance++; break;}
          if (wall && (!allowed.has(wall) || steps.length>=q.maxTurns)) {stats.skip.wall++; break;}
          p.sample++;
          const item = {...p,wall,travel};
          if (wall) steps.push(item);
          if (!validTime.has(t) || steps.length<q.minTurns) continue;
          if (!finalOK(wall)) {stats.skip.wall++;continue;}
          if (Math.sign(p.speed)!==goalSign || Math.abs(p.speed-q.end.speed)>q.speedTol) {
            stats.skip.speed++; continue;
          }
          const dx=Math.abs(p.x-q.end.x), dz=Math.abs(p.z-q.end.z), dy=Math.abs(p.y-q.end.y);
          const miss=Math.hypot(dx,dz), delta=angle(p.yaw,q.end.yaw);
          stats.eligible++;
          stats.byTime[t]=(stats.byTime[t]||0)+1;
          // Retain independent XZ and yaw near misses for a failed replay.
          const nearX = !stats.nearXZ || miss<stats.nearXZ.miss ||
            (miss===stats.nearXZ.miss && delta<stats.nearXZ.delta);
          const nearH = !stats.nearYaw || delta<stats.nearYaw.delta ||
            (delta===stats.nearYaw.delta && miss<stats.nearYaw.miss);
          if (nearX || nearH) {
            const trace={miss,delta,start,travel,steps:wall?[...steps]:steps.concat(item),order:steps.map(t=>t.wall)};
            if (nearX) stats.nearXZ=trace;
            if (nearH) stats.nearYaw=trace;
          }
          if (!aimed(p.yaw)) {stats.skip.heading++; continue;}
          if (dx>q.tolXZ || dz>q.tolXZ || dy>q.tolY) {stats.skip.position++; continue;}
          keep(start,wall?steps:steps.concat(item),travel,0);
          if (stats.limited) return;
        }
      }
    }
    function* boxes() {
      const reach=Math.min(q.distance,1.000001*run(s,lastTime)+Math.SQRT2*q.extra)+eps;
      // Even an intervening wall needs two chords that fit the total
      // displacement budget. Test the whole expanded triangle rectangle.
      const parts=pool.filter(id=>{
        const vs=mesh[id][4];
        return vs.some(p=>p[1]>=q.wallLow) && vs.some(p=>p[1]<=q.wallHigh);
      }).map(id=>({id,n:rows[id][0],box:wallBox(id,q.pad)}))
        .filter(w=>gap(initial,w.box)+gap(w.box,goal)<=reach);
      const leaf = last.length ? parts.filter(w=>last.includes(w.id)) : parts;
      if (!leaf.length && (last.length || q.minTurns)) {
        stats.reason="No permitted turning wall fits the height and travel limits.";
        return;
      }
      // Invert a short suffix once. The incidence guard is symmetric
      // under reflection. Stop building sets when the next one is costly,
      // leaving all longer suffixes unconstrained by this optimization.
      const incoming=[];
      if (q.yawTol<=1024) {
        let target=new Set();
        for(let d=-q.yawTol;d<=q.yawTol;d++) target.add(wrap(q.end.yaw+d));
        for(let i=1;i<=Math.min(q.maxTurns,lastTime);i++) {
          const normals=new Set((i===1?leaf:parts).map(w=>w.n));
          if (target.size*normals.size>200000) break;
          const prev=new Set();
          for(const h of target) for(const n of normals) {
            const a=turn(n,h);
            if (a!==null) prev.add(a);
          }
          incoming[i]=target=prev;
        }
      }
      const steps = [], depths = new Map();
      for(const time of times) {
        const counts=[];
        for(let count=q.minTurns;count<=Math.min(parts.length?q.maxTurns:0,time);count++) {
          if (sign*(count%2?-1:1)===goalSign && (count || !last.length)) counts.push(count);
        }
        if (counts.length) depths.set(time,counts);
      }
      if (!depths.size) {stats.reason="Turn counts conflict with timing, speed sign or final wall.";return;}
      for (const yaw of headings()) {
        stats.starts++;
        const start = {sample:q.start.sample, speed:q.start.speed, yaw, box:initial};
        for (const [time,counts] of depths) {
          const speed = goalSign*(s-time);
          // Reject complete paths that could not cover even the initial chord.
          if (gap(initial,goal)>q.distance+eps) {stats.skip.distance++; return;}
          for(const count of counts) {
            yield* visit(start,0,count,0,0);
            if (stats.limited) return;
          }

          function* visit(p,t,left,travel,cost) {
            const k=(p.yaw&65535)>>>4, dir=Math.sign(p.speed);
            const u=dir*sines[k], v=dir*sines[(k+1024)&4095];
            const end = time-t;
            if (!left) {
              if (stats.work>=q.limit) {stats.limited=true;return;}
              if (++stats.work%4096===0) yield;
              if (!aimed(p.yaw)) {stats.skip.heading++; return;}
              if (!end) {keep(start,steps,travel,cost);return;}
              const leg=transfer(p.box,goal,u,v,run(s-t,end),q.extra-cost);
              if (!leg) {stats.skip.position++; return;}
              const total=travel+gap(p.box,leg.box);
              if (total>q.distance+eps) {stats.skip.distance++; return;}
              keep(start,steps.concat({sample:start.sample+time,wall:0,speed,yaw:p.yaw,
                box:leg.box,travel:total,cost:cost+leg.cost}),total,cost+leg.cost);
              return;
            }

            const final = left===1;
            // At least one movement per remaining turn. A specified final
            // wall must turn on the target update itself (no trailing coast).
            for (let d=final && last.length ? end : 1;d<=end-left+1;d++) {
              const U=run(s-t,d);
              for (const w of final ? leaf : parts) {
                if (stats.work>=q.limit) {stats.limited=true;return;}
                if (++stats.work%4096===0) yield;
                const h=turn(w.n,p.yaw);
                if (h===null || (final && !aimed(h)) ||
                    (incoming[left-1] && !incoming[left-1].has(h))) {
                  stats.skip.heading++; continue;
                }
                let b=w.box;
                if (d===end) {
                  b=[Math.max(b[0],goal[0]),Math.min(b[1],goal[1]),
                     Math.max(b[2],goal[2]),Math.min(b[3],goal[3])];
                  if (b[0]>b[1] || b[2]>b[3]) {stats.skip.position++; continue;}
                }
                const leg=transfer(p.box,b,u,v,U,q.extra-cost);
                if (!leg) {stats.skip.position++;continue;}
                const total=travel+gap(p.box,leg.box), used=cost+leg.cost;
                const remaining=gap(leg.box,goal);
                // Binary32 trig vectors have norm very close to, but not
                // necessarily below, 1. Allow a conservative factor here.
                if (total+remaining>q.distance+eps ||
                    remaining>1.000001*run(s-t-d,end-d)+Math.SQRT2*(q.extra-used)+eps) {
                  stats.skip.distance++;continue;
                }
                const item={sample:start.sample+t+d,wall:w.id,speed:-dir*(s-t-d),
                            yaw:h,box:leg.box,travel:total,cost:used};
                steps.push(item);
                yield* visit(item,t+d,left-1,total,used);
                steps.pop();
                if (stats.limited) return;
              }
            }
          }
        }
      }
    }
    function* execute() {
      if (!times.length) {stats.skip.speed++; stats.reason="No update reaches this speed magnitude.";return;}
      if (q.minTurns>lastTime) {stats.reason="Too few updates for that many turns.";return;}
      if(q.mode==="ground") yield* ground();
      else yield* boxes();
    }
    return {stats,iterator:execute()};
  }
  return {preset,search,local,stepGround,transfer,wallBox};
}
