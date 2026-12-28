// PSS meet-in-the-middle search. Depth counts completed updates, including
// the one that supplies a turning contact. All angles are signed 16-bit.
function makeJoin(model, forward, makeGround) {
  "use strict";
  const {mesh,rows,sines} = model, step = makeGround(mesh,rows,sines);
  const wrap = a => (a<<16)>>16, difference=(a,b)=>Math.abs(wrap(a-b));
  const directions = (start,end) => {
    const n = ((end-start)&65535)+1;
    if(n>256) throw Error("Choose a target window of at most 256 facings");
    return Array.from({length:n},(_,i)=>wrap(start+i));
  };
  const reflect=(yaw,n)=>{
    const a=difference(yaw,n);
    return a<10922 || a>21845 ? wrap(2*n-yaw) : null;
  };
  const walls=Object.entries(rows).map(([key,[normal]])=>{
    const id=+key, v=mesh[id][4];
    return {id,normal,raw:[0,1,2].flatMap(i=>{
      const p=v.map(t=>t[i]);return [Math.min(...p), Math.max(...p)];
    })};
  });
  if(walls.length!==606 || sines.length!==4096) throw Error("Incomplete PSS geometry");
  const routes=forward.routes;
  // An intervention is tied to a specific parent controller history. Keep
  // only its observed edges. The shared entry and earlier controls remain
  // recoverable through the parent, sample and menu index.
  const forks=[];
  for(const r of routes)for(const seq of r.transitions||[]){
    const start=r.rows.find(p=>p.sample===seq.sample-1);
    for(const [index,alt] of (seq.branches||[]).entries()){
      if(!alt.rows.length)continue;
      if(!start||alt.rows[0].sample!==seq.sample)throw Error("Disconnected action branch "+r.id);
      const branch={index,sample:seq.sample,family:alt.family,direction:alt.direction};
      forks.push({id:r.id+"@"+seq.sample+"."+index,route:r.id,source:r.source,held:r.held,
        branch,rows:[start,...alt.rows]});
    }
  }
  const at=(id,t)=>{
    const p=routes.find(a=>a.id===id)?.rows.find(p=>p.sample===t);
    if(!p) throw Error("Missing JP checkpoint "+id+" at "+t);
    return p;
  };
  function goals(){
    const a=at("direct-14485-held",3674), b=at("stick-42-held",3696);
    const goal=(id,p,lo,hi)=>({id,x:p.x,y:p.y,z:p.z,speed:p.speed,yaw:[lo,hi],
      floor:p.floor,action:"decelerating",xz_tol:0.001,y_tol:0.001,speed_tol:0.00001});
    return [
      goal("direct1509",a,-14032,-14017),
      {...goal("exit1189",model.exit,-14322,-14322),xz_tol:0.5,y_tol:1},
      goal("control",b,b.yaw,b.yaw)
    ];
  }
  function slideGoal(held=true){
    const r=routes.find(a=>a.id==="arch-slide-"+(held?"held":"up"));
    const edge=r.transitions[0].branches.find(e=>e.family==="Sustained stick"&&e.pads[0][1]===-120);
    const p=edge.rows.at(-1);
    return {id:"control",x:p.x,y:p.y,z:p.z,speed:p.speed,yaw:[p.yaw,p.yaw],action:p.action,
      floor:p.floor,xz_tol:0.001,y_tol:0.001,speed_tol:0.00001};
  }
  // Benchmarks for the corrected age-12 descent. These are reference
  // measurements, never nodes from which to start a controller history.
  function timerGoals(){
    const base={xz_tol:0.001,y_tol:0.001,speed_tol:0.00001};
    return [
      {...base,id:"land1510",floor:1510,action:"butt slide",speed:307.6404724121094,
       x:993.0001220703125,y:-2369.000244140625,z:-5614.00048828125,yaw:[-14216,-14216],
       slide:{land:true,timer:0,state:0,stored:-14216,sx:-301.0674133300781,sz:63.25408172607422}},
      {...base,id:"resetT11",floor:1653,action:"butt slide air",speed:306.1677551269531,
       x:919.082275390625,y:-2369.000244140625,z:-5597.662109375,yaw:[-14480,-14480],
       slide:{reset:true,pair:true,timer:0,state:0,stored:-14480,sx:-98.33142852783203,sz:18.191551208496094}}
    ];
  }
  // Invert the positive no-wind speed recurrence from RorySteering.tick.
  // Compare binary32 values in bit order (positive finite inputs only).
  // 30 is a search horizon, not a hard lifetime limit near a live floor.
  const bits=new Uint32Array(1),real=new Float32Array(bits.buffer);
  const toBits=v=>{real[0]=v;return bits[0]};
  const fromBits=b=>{bits[0]=b;return real[0]};
  function airMax(v,n){
    const f=Math.fround;
    for(let i=0;i<n;i++)v=f(f(f(v-f(.35))+1.5)-1);
    return v;
  }
  // ReturnAir.budget, scaled by 6400. Use only for an uninterrupted
  // ordinary flight. delta is the distance to the nearest permitted yaw.
  function airTurn(start,n,delta,minimum){
    return start*6400+7424*n-25*delta+1e-7>=minimum*6400;
  }
  function airNeed(speed,n){
    if(!Number.isInteger(n)||n<1||n>30||!(speed>=36&&speed<=512))
      throw Error("Use 1–30 ordinary air movements and a positive speed from 36 through 512");
    let lo=toBits(36),hi=toBits(512);
    while(lo<hi){
      const mid=lo+((hi-lo)>>>1);
      if(airMax(fromBits(mid),n)>=speed)hi=mid;
      else lo=mid+1;
    }
    return fromBits(lo);
  }
  function mismatch(p,t){
    return Object.keys(t.slide||{}).filter(k=>p.slide?.[k]!==t.slide[k]);
  }
  function label(d){
    if(!d)return "unrecorded";
    const flags=[];
    if(d.land)flags.push("fresh landing");
    if(d.rebuild)flags.push("braking rebuild");
    if(d.brakeB)flags.push("braking + B");
    if(d.fresh)flags.push("first butt movement");
    if(d.reset)flags.push("immediate reset");
    else if(d.launch)flags.push("launch");
    if(d.pair)flags.push("Q1 903 → 1034");
    return flags.join(" · ")||"—";
  }
  const has=(a,p)=>a[0]<=p.x&&p.x<=a[1]&&a[2]<=p.y&&p.y<=a[3]&&a[4]<=p.z&&p.z<=a[5];
  const bounds=(p,xz,y)=>[p.x-xz,p.x+xz,p.y-y,p.y+y,p.z-xz,p.z+xz];
  function overlap(a,b) {
    const x=Math.max(a[0],b[0]), X=Math.min(a[1],b[1]);
    if(x>X)return null;
    const z=Math.max(a[4],b[4]), Z=Math.min(a[5],b[5]);
    if(z>Z)return null;
    const y=Math.max(a[2],b[2]), Y=Math.min(a[3],b[3]);
    return y>Y?null:[x,X,y,Y,z,Z];
  }
  // The 60-high upper query uses the Y from before the last quarter.
  // After that contact the supported floor can be 100 below or 78 above
  // the query, plus rounding. XZ padding includes the final wall corrections.
  function contactBox({raw:[x,X,y,Y,z,Z]},pad){
    return [x-pad,X+pad,y-5-60-101,Y+5-60+80,z-pad,Z+pad];
  }
  function ranges(list){
    const a=Array.from(new Set(list)).sort((a,b)=>a-b), out=[];
    for(const h of a){
      const prev=out[out.length-1];
      if(prev&&h===prev[1]+1)prev[1]=h;
      else out.push([h,h]);
    }
    return out;
  }
  const before=(s,turn)=> (turn?-1:1)*(s+Math.sign(s));
  // Grade between 0 and 1. Enclose any displacement along the segment,
  // then add a per-update allowance for pushes and binary32 rounding.
  function back(box,dir,s,opt){
    let a=0,b=0,c=0,d=0;
    for(const h of dir){
      const i=(h&65535)>>4, dx=sines[i]*s,dz=sines[(i+1024)&4095]*s;
      a=Math.min(a,dx);b=Math.max(b,dx);c=Math.min(c,dz);d=Math.max(d,dz);
    }
    const u=opt.correction+opt.target.speed_tol+0.1;
    return [box[0]-b-u,box[1]-a+u,box[2]-404,box[3]+404,box[4]-d-u,box[5]-c+u];
  }
  // Necessary conditions for a final ordinary turn and a bounded coast.
  // Keep this optional: recorded action changes or large pushes need not
  // satisfy the three cumulative correction inequalities in the proof.
  function in1509(t){
    return t.floor===1509 && t.action==="decelerating" && t.speed>t.speed_tol &&
      t.x-t.xz_tol>=1212 && t.x+t.xz_tol<=1232 && t.z-t.xz_tol>=-5677 &&
      t.z+t.xz_tol<=-5657 && directions(...t.yaw).every(h=>h>=-14032 && h<=-14017);
  }
  // From Last900.timing. With the last turn still to come, two chords
  // bound the length. Use the most favorable corner of the requested box.
  function extra1509(p,k,t){
    const required=(84512-24*p.x-7*p.z-24*(t.x+t.xz_tol)+7*(t.z-t.xz_tol))/25;
    return Math.max(0,required-k*(Math.abs(p.speed)-(k+1)/2));
  }
  function last1509(id){
    const v=mesh[id][4];
    return v.some(([x,y,z])=>y<=0) && v.some(([x,y,z])=>x-z>=6649)
      && v.some(([x,y,z])=>x+3*z>=-16299) && v.some(([x,y,z])=>2*x+9*z<=-46742);
  }
  // Invert the entire order through ordinary contacts, without supplying
  // an incoming yaw. Locate the last glancing obstruction if the set empties.
  function fixedOrder(ids,t){
    let dir=directions(...t.yaw);
    for(let i=ids.length-1;i>=0;--i){
      const id=ids[i], n=rows[id]?.[0];
      if(n===undefined)throw Error("Unknown turn "+id);
      const incoming=dir.map(h=>reflect(h,n)).filter(h=>h!==null);
      if(!incoming.length){
        let min=32768,nearest=null;
        // Last allowed values on the four sides of the two forbidden arcs.
        for(const a of [10921,-10921,21846,-21846]){
          const exit=wrap(n+a);
          for(const h of dir){
            const gap=difference(h,exit);
            if(gap<min){min=gap;nearest=exit;}
          }
        }
        return {enter:[],blocked:id,index:i,needed:ranges(dir),nearest,min};
      }
      dir=incoming;
    }
    return {enter:ranges(dir),blocked:null};
  }
  // Optional extra assumption before each turn. Contact endpoints lie
  // within 120 XZ units of the triangle, and displacement up to the next
  // contact is a nonnegative multiple of the signed direction plus at
  // most 80 horizontal units of correction. Each projection must be
  // possible. Passing all is still only a necessary condition.
  const axes=[[1,0],[0,1],[3,1],[3,-1],[1,3],[1,-3],[1,1],[1,-1],[1,4],[1,-4],
    [2,1],[2,-1],[1,2],[1,-2]].map(([a,b])=>[a,b,Math.hypot(a,b)]);
  const projections=new Map(walls.map(({id})=>[id,axes.map(([a,b])=>{
    const v=mesh[id][4].map(([x,y,z])=>a*x+b*z);
    return [Math.min(...v),Math.max(...v)];
  })]));
  function leading(id,sign,dir,minimum=0){
    const source=projections.get(id);
    return axes.map(([a,b,length],j)=>{
      let low=Infinity,high=-Infinity;
      for(const h of dir){
        const i=(h&65535)>>4;
        const dot=(a*sines[i]+b*sines[(i+1024)&4095])*sign;
        low=Math.min(low,dot);
        high=Math.max(high,dot);
      }
      return [high>0?-Infinity:source[j][0]-200*length-1e-7-high*minimum,
              low<0?Infinity:source[j][1]+200*length+1e-7-low*minimum];
    });
  }
  function canLead(test,p,id){
    const from=id?projections.get(id):null;
    for(let i=0;i<axes.length;i++){
      const [a,b,length]=axes[i], [lo,hi]=test[i];
      if(from){
        if(from[i][1]+120*length<lo||from[i][0]-120*length>hi)return false;
      }else{
        const dot=a*p.x+b*p.z;
        if(dot<lo||dot>hi)return false;
      }
    }
    return true;
  }
  function statsForGoal(opt){
    const t=opt.target, dir=directions(...t.yaw);
    let box=bounds(t,t.xz_tol,t.y_tol);
    const all=walls.map(w=>{
      const inDir=dir.map(h=>reflect(h,w.normal)).filter(h=>h!==null);
      return {...w,enter:ranges(inDir),preSpeed:before(t.speed,true),windows:[],
        lastAllowed:(!opt.coast1509 || last1509(w.id))&&
          (!opt.lastWalls?.length||opt.lastWalls.includes(w.id))};
    });
    for(let delay=0;delay<opt.ticks&&(!opt.turnAtEnd||!delay);delay++){
      const speed=t.speed+Math.sign(t.speed)*delay;
      for(const a of all)if(a.enter.length && a.lastAllowed){
        const hit=overlap(contactBox(a,opt.pad),box);
        if(hit&&opt.coast1509)hit[0]=Math.max(hit[0],5282/3);
        if(hit&&hit[0]<=hit[1])a.windows.push({delay,box:hit,speed:before(speed,true),
          minAbs:Math.abs(speed)+1-t.speed_tol});
      }
      box=back(box,dir,speed,opt);
    }
    return all;
  }
  // Measure the cost on the JP prefix, including transitions that do not
  // obey the high-speed deceleration law. Never substitute an intended yaw.
  function transitions(route,until){
    const edits=[];
    for(let i=1;i<route.rows.length;i++){
      const a=route.rows[i-1],b=route.rows[i];
      if(b.sample>until)break;
      if(b.action!==a.action || (!b.turn && b.yaw!==a.yaw))
        edits.push({sample:b.sample,from:a.action,to:b.action,pad:b.pad,
          delta:wrap(b.yaw-a.yaw),loss:Math.abs(a.speed)-Math.abs(b.speed),
          before:a.speed,after:b.speed,floor:b.floor});
    }
    return edits;
  }
  function gaps(p,t,angles=directions(...t.yaw)){
    const angle=angles.reduce((m,h)=>Math.min(m,difference(h,p.yaw)),32768);
    return {xz:Math.hypot(p.x-t.x,p.z-t.z), y:Math.abs(p.y-t.y),
      speed:Math.abs(p.speed-t.speed),angle, missing:mismatch(p,t),
      phase:t.slide?(t.slide.land?!!p.slide?.land:!!p.slide?.reset):true,floor:p.floor===t.floor,action:p.action===t.action};
  }
  const meets=(p,t,g)=>g.xz<=t.xz_tol&&g.y<=t.y_tol&&g.angle===0&&
    g.speed<=t.speed_tol&&g.floor&&g.action&&!g.missing.length;
  const rank=g=>g.xz+3*g.y+8*g.speed+g.angle/40+(g.floor?0:60)+(g.action?0:120)+g.missing.length*60+(g.phase?0:20000);
  function view(p){
    const {x,y,z,speed,yaw,action,floor,sample}=p;
    return {x,y,z,speed,yaw,action,floor,sample,...(p.slide?{slide:p.slide}:{})};
  }
  function simulate(p,n) {
    let end=view(p);
    const steps=[];
    for(let k=0;k<n;k++){
      const pushes=[],wall=step(end,pushes);
      if(wall<0)return null;
      end.sample++;
      steps.push({wall,pushes,...view(end)});
    }
    return {steps,end};
  }
  // Used both for the query-specific steering deficit and for negative tests.
  // Unwind without a guard to obtain a necessary circular budget even if
  // the exact unsteered turns would glance. A steering budget never creates
  // a controller state or relaxes the guard on a claimed ordinary join.
  function allowance(yaw,ids,target){
    let lo=32768;
    for(let h of directions(...target.yaw)){
      for(let i=ids.length-1;i>=0;i--)h=wrap(2*rows[ids[i]][0]-h);
      lo=Math.min(lo,difference(yaw,h));
    }
    return {gap:lo,walk:Math.ceil(lo/2048),slide:Math.ceil(lo/512)};
  }
  function costRecord(p,b) {
    const heading=a=>a.vx||a.vz?wrap(Math.round(Math.atan2(a.vx,a.vz)*32768/Math.PI)):null;
    return {sample:b.sample,pad:b.pad,from:p.action,action:b.action,wall:b.turn,
      pushes:b.pushes,floor:b.floor,request:b.request,first:b.first,
      yaw:wrap(b.yaw-p.yaw),facing:b.yaw,heading:heading(b),speed:b.speed,
      cost:Math.abs(p.speed)-Math.abs(b.speed),dx:b.x-p.x,dy:b.y-p.y,dz:b.z-p.z,
      travel:Math.hypot(b.x-p.x,b.z-p.z),technique:label(b.slide)};
  }
  function edges(r,seq,index){
    const start=r.rows.find(p=>p.sample===seq.sample-1);
    const {rows}=seq.branches[index];
    return rows.map((p,j)=>costRecord(j?rows[j-1]:start,p));
  }
  const defaultQuery={ticks:6,maxTurns:2,pad:170,correction:200,limit:240000,held:"both",source:"all",
    walk:1,slide:1,techniques:true,coast1509:false,extra:120,minRun:0};
  function query(opts){
    const q={...defaultQuery,...opts}, t=q.target;
    if(!t || ![t.x,t.y,t.z,t.speed,t.xz_tol,t.y_tol,t.speed_tol].every(Number.isFinite)||
        !t.yaw.every(h=>Number.isInteger(h)&&Math.abs(h)<=32768) ||
        Math.abs(t.speed)-t.speed_tol<2||Math.abs(t.speed)+q.ticks+t.speed_tol>1024||
        Math.min(t.xz_tol,t.y_tol,t.speed_tol)<0)throw Error("Invalid target or speed interval");
    for(const [key,cap] of Object.entries({ticks:20,maxTurns:6,pad:1000,correction:1000,
                                           limit:300000,walk:8,slide:32}))
      if(!Number.isInteger(q[key])||q[key]<0||q[key]>cap)throw Error("Invalid "+key);
    if(!q.ticks||!q.limit)throw Error("Enter a positive horizon and work budget");
    if(q.coast1509&&!in1509(t))throw Error("The bounded coast applies only to the positive 1509 finish window.");
    if(!Number.isFinite(q.extra)||q.extra<0)throw Error("Enter a nonnegative travel allowance.");
    if(!Number.isFinite(q.minRun)||q.minRun<0||q.minRun>1024)throw Error("Invalid minimum forward travel.");
    const ground=t.action==="decelerating"&&!t.slide;
    // A required last turn must occur inside the compared suffix. A push
    // earlier in the same quarter or in freefall does not establish it.
    const last=new Set(q.lastWalls||[]);
    const previous=new Set(q.penultimate||[]),delay=q.turnGap||0;
    if([...previous].some(id=>!Number.isInteger(id)||!rows[id]))throw Error("Enter valid previous walls.");
    if((previous.size||delay)&&(!q.turnAtEnd||!previous.size||!Number.isInteger(delay)||
       delay<1||delay>=q.ticks||q.maxTurns<2))
      throw Error("For two timed turns, enter both walls, check last update, and set a positive gap shorter than the search.");
    if(q.turnAtEnd&&!last.size)throw Error("Specify a required final wall for a turn on the last update.");
    if([...last].some(id=>!Number.isInteger(id)||!rows[id]))throw Error("Enter valid PSS turning walls.");
    if(last.size&&(!ground||!q.maxTurns))throw Error("Choose a ground target and allow at least one turn.");
    const contacts=[];
    const catalog=ground?statsForGoal(q):[], selected=routes.filter(r=>(q.held==="both"||
      r.held===(q.held==="held"))&&(q.source==="all"||r.source===q.source));
    const selectedIds=new Set(selected.map(r=>r.id));
    const alternatives=q.techniques?forks.filter(r=>selectedIds.has(r.route)):[];
    const stats={routes:selected.length,branches:alternatives.length,edges:0,rows:0,
      actions:{},turns:0,measured:0,reverse:0,coasts:0,
      heightOrPosition:0,glance:0,boxMatches:0,angleMatches:0,staticMatches:0,drift:0,beyondLog:0,limited:false};
    const techniques={logged:0,land:0,reset:0,brakeB:0,rebuild:0,fresh:0,launch:0,pair:0,near:0,fast:0};
    const firstSlides=[];
    const air=t.slide?.land&&t.speed-t.speed_tol>=36&&t.speed<=512?
      Array.from({length:30},(_,i)=>({steps:i+1,minimum:airNeed(t.speed,i+1),
        threshold:airNeed(t.speed-t.speed_tol,i+1),tested:0,available:0,speed:0,angle:0,joint:0,stored:0,
        maxSpeed:null,example:null})):[];
    const initial=bounds(t,t.xz_tol,t.y_tol);
    const envelope=new Map();
    const hits=[], near=[], budget=[], layer=[];
    // Index every measured prefix, including changes to action and velocity.
    // A measured transition is valid only on its own prefix. Non-deceleration
    // endpoints use recorded edges exclusively, never ground extrapolation.
    const indexed=new Map(),real=[];
    const targetAngles=directions(...t.yaw);
    for(const r of [...selected,...alternatives]){
      let best=null,latest=-1;
      for(let i=0;i<r.rows.length;i++){
        if(r.branch&&!i)continue; // fork point already indexed on the parent
        const p=r.rows[i],g=gaps(p,t,targetAngles);
        if(r.branch)stats.edges++;
        stats.rows++; stats.actions[p.action]=(stats.actions[p.action]||0)+1;
        if(p.turn)stats.turns++;
        if(p.slide){
          const d=p.slide;
          techniques.logged++;
          if(p.action==="butt slide air"&&p.speed>=36&&p.speed<=512){
            // Only test expiry on the very next movement. Later heights
            // and any intervening reset require their own observed flight.
            const expires=d.timer>=30&&p.y-p.floorHeight>500;
            for(const b of air){
              b.tested++;
              if(expires)continue;
              b.available++;
              if(b.maxSpeed===null||p.speed>b.maxSpeed){
                b.maxSpeed=p.speed;b.example=[r.route||r.id,p.sample,r.branch];
              }
              if(p.speed<b.threshold)continue;
              b.speed++;
              if(g.angle>b.steps*513)continue;
              b.angle++;
              if(!airTurn(p.speed,b.steps,g.angle,t.speed-t.speed_tol))continue;
              b.joint++;
              if(t.slide.stored===undefined||d.stored===t.slide.stored)b.stored++;
            }
          }
          for(const k of ["land","reset","brakeB","rebuild","fresh","launch","pair"])
            if(d[k])techniques[k]++;
          if(d.fresh&&d.entry){
            const [x,y,z,speed,yaw]=d.entry;
            const dist=Math.hypot(x-993.0001220703125,z+5614.00048828125);
            if(dist<=300&&Math.abs(y+2369)<=100){
              techniques.near++;
              if(Math.abs(speed)>=300)techniques.fast++;
            }
            firstSlides.push({route:r.route||r.id,branch:r.branch,sample:p.sample,held:r.held,
              pad:p.pad,x,y,z,speed,yaw,dist,after:p.action,floor:p.floor,technique:label(d)});
          }
        }
        const where=p.turn?"wall "+p.turn:"floor "+p.floor;
        // Retain the actual paired samples via route ID and sample. Ranges
        // summarize observations only, never a Cartesian product of options.
        const key=[r.source,r.held,where,p.action].join("|");
        if(!envelope.has(key))envelope.set(key,{where,source:r.source,held:r.held,action:p.action,
          lo:[p.x,p.y,p.z,p.speed],hi:[p.x,p.y,p.z,p.speed],yaw:new Set(),count:0,example:r.id+" "+p.sample});
        const e=envelope.get(key);
        e.count++;e.yaw.add(p.yaw);
        [p.x,p.y,p.z,p.speed].forEach((v,j)=>{e.lo[j]=Math.min(e.lo[j],v);e.hi[j]=Math.max(e.hi[j],v)});
        if(i&&p.sample!==r.rows[i-1].sample+1)throw Error("Skipped sample in "+r.id);
        if(p.action==="decelerating"){
          const k=Math.floor(p.speed);
          if(!indexed.has(k))indexed.set(k,[]);
          indexed.get(k).push({r,p,i});
        }
        if(last.size){
          if(p.turn)latest=i;
          if(p.pushes.some(id=>last.has(id))){
            const prev=i?r.rows[i-1]:null;
            contacts.push({route:r.route||r.id,branch:r.branch,held:r.held,sample:p.sample,
              before:prev?view(prev):null,after:view(p),pushes:p.pushes,turn:p.turn||null});
          }
          // The window can also contain other actions. Only count a
          // measured join if the required last ordinary turn is present.
          if((q.turnAtEnd&&i!==latest)||latest<=0||i-latest>=q.ticks||!last.has(r.rows[latest].turn))continue;
          if(previous.size&&(i<=delay||!previous.has(r.rows[i-delay].turn)||
            r.rows.slice(i-delay+1,i).some(x=>x.turn)))continue;
        }
        if(!i)continue;
        const exact=meets(p,t,g);
        if(!best||rank(g)<best.score)best={r,i,p,g,score:rank(g)};
        if(exact)real.push({r,i,p,g});
      }
      if(best)near.push(best);
    }
    function pack(r,i,n,kind,end,ids,extra={}){
      const p=r.rows[i],g=gaps(end,t);
      return {id:t.id+"-"+r.id+"-"+p.sample+"-"+n,kind,route:r.route||r.id,branch:r.branch,source:r.source,
        sample:p.sample,steps:n,held:r.held,target:t,walls:ids,start:view(p),end:view(end),
        gap:g,score:rank(g),steering:allowance(p.yaw,ids,t),...extra};
    }
    // Reverse measured action changes exactly (including cost and stick).
    // Keep these rows distinct from the hypothetical steering envelopes.
    function recorded({r,i,p},kind,n=Math.min(i,q.ticks)){
      const chain=r.rows.slice(i-n+1,i+1),from=r.rows[i-n];
      const ids=chain.filter(row=>row.turn).map(row=>row.turn);
      if(last.size&&ids.length>q.maxTurns)return null;
      const ordinary=from.action==="decelerating"&&chain.every(x=>x.action==="decelerating");
      const edits=transitions(r,p.sample).filter(x=>x.sample>from.sample);
      if((!ordinary||t.slide)&&!q.techniques)return null;
      const delta=chain.map((b,k)=>costRecord(k?chain[k-1]:from,b));
      return pack(r,i-n,n,kind,p,ids,{method:ordinary?"JP ground":"JP actions",edits,delta});
    }
    const measured=real.map(x=>recorded(x,"measured")).filter(Boolean);
    stats.measured=measured.length;
    const closest=near.map(x=>recorded(x,"near")).filter(Boolean).sort((a,b)=>a.score-b.score);
    const active=catalog.map(w=>({...w,box:contactBox(w,q.pad)}));
    const cache=new Map();
    function inverseYaw(dir,w){
      const key=w.normal+":"+dir[0]+":"+dir.at(-1)+":"+dir.length;
      if(!cache.has(key))cache.set(key,dir.map(h=>reflect(h,w.normal)).filter(y=>y!==null));
      return cache.get(key);
    }
    function parents(n,turn,count,collection){
      const nextSpeed=before(n.s,turn),signSpeed=turn?-n.s:n.s;
      const dir=turn?inverseYaw(n.dir,turn):n.dir;
      if(!dir.length){stats.glance++;return;}
      let contact=turn?overlap(n.box,turn.box):n.box;
      if(turn&&contact&&n.leading&&!canLead(n.leading,null,turn.id)){
        stats.away++;return;
      }
      if(turn&&contact&&q.coast1509&&n.count===0)contact[0]=Math.max(contact[0],5282/3);
      if(!contact||contact[0]>contact[1]){stats.heightOrPosition++;return;}
      if(stats.reverse>=q.limit){stats.limited=true;return;}
      stats.reverse++;
      if(!turn)stats.coasts++;
      // The wall's post-update box is intersected BEFORE stepping back.
      const node={box:back(contact,dir,signSpeed,q),s:nextSpeed,dir,count,
        wall:turn?.id||0,next:n,
        leading:q.approach&&turn?leading(turn.id,Math.sign(nextSpeed),dir,q.minRun):n.leading};
      collection.push(node);
    }
    const pathOf=n=>{
      const steps=[];
      for(;n.next;n=n.next)steps.push(n.wall);
      return steps;
    };
    const nearest=new Map();
    stats.checks=0;stats.shortTravel=0;stats.away=0;
    let level=[{box:initial,s:t.speed,dir:directions(...t.yaw),count:0}];
    for(let k=1;ground&&k<=q.ticks;k++){
      const next=[];
      for(const n of level){
        // With a fixed gap, take exactly one previous turn at that depth.
        if((!q.turnAtEnd||k>1)&&(!previous.size||k!==delay+1))parents(n,null,n.count,next);
        if(previous.size&&k>1&&k<=delay)continue;
        if(n.count<q.maxTurns)
          for(const wall of active){
            if(n.count===0&&!wall.lastAllowed)continue;
            if(previous.size&&k===delay+1&&!previous.has(wall.id))continue;
            if(!overlap(n.box,wall.box)){stats.heightOrPosition++;continue;}
            parents(n,wall,n.count+1,next);
            if(stats.limited)break;
          }
        if(stats.limited)break;
      }
      const slots={};
      for(const sign of [-1,1]){
        const v=sign*(Math.abs(t.speed)+k),bag=[];
        for(let j=Math.floor(v-t.speed_tol);j<=Math.floor(v+t.speed_tol);j++)
          for(const mark of indexed.get(j)||[])
            if(Math.abs(mark.p.speed-v)<=t.speed_tol)bag.push(mark);
        slots[sign]=bag;
      }
      const line={steps:k,nodes:next.length,positive:slots[1].length,negative:slots[-1].length,
        speed:Math.abs(t.speed)+k-t.speed_tol,joins:0,projections:0};
      // A very broad speed tolerance could otherwise request billions of
      // comparisons. A capped scan is always reported as partial.
      const eligible={};
      for(const sign of [-1,1]){
        eligible[sign]=q.coast1509?slots[sign].filter(({p})=>extra1509(p,k,t)<=q.extra+1e-6):slots[sign];
        stats.shortTravel+=slots[sign].length-eligible[sign].length;
      }
      const compareNodes=last.size?next.filter(n=>n.count>=(previous.size?2:1)):next;
      compare: for(const n of compareNodes)for(const {r,p,i} of (n.count?eligible:slots)[Math.sign(n.s)]){
        if(++stats.checks>30000000 || hits.length>=5000){stats.limited=true;break compare;}
        if(!has(n.box,p))continue;
        if(n.leading&&!canLead(n.leading,p)){stats.away++;continue;}
        stats.boxMatches++;
        let deficit=32768;
        for(const a of n.dir)deficit=Math.min(deficit,difference(p.yaw,a));
        if(!stats.smallestGap||deficit<stats.smallestGap.yaw){
          stats.smallestGap={yaw:deficit,route:r.id,sample:p.sample,steps:k,from:p.yaw,
            required:ranges(n.dir),walls:pathOf(n).filter(Boolean)};
        }
        if(deficit){
          // A bounded change is a request, not an available controller move.
          if(!q.techniques||deficit>q.walk*2048+q.slide*512)continue;
          const old=nearest.get(r.id);
          if(!old || deficit<old.deficit)nearest.set(r.id,{r,i,k,deficit,n});
          continue;
        }
        stats.angleMatches++;line.joins++;
        // Intersected a reverse box. Check full trajectory, turns, heights
        // and push order from the unmodified controller checkpoint.
        const steps=pathOf(n), projection=simulate(p,k);
        if(!projection||projection.steps.some((z,j)=>z.wall!==steps[j]))continue;
        const {end}=projection,g=gaps(end,t);
        if(!meets(end,t,g))continue;
        stats.staticMatches++;line.projections++;
        const onTape=r.rows[i+k],match=!!onTape&&meets(onTape,t,gaps(onTape,t))&&
          steps.every((w,j)=>(r.rows[i+j+1].turn||0)===w);
        if(!onTape)stats.beyondLog++;else if(!match)stats.drift++;
        hits.push(pack(r,i,k,"join",end,steps.filter(Boolean),{method:"ground",match:onTape?match:null,
          reverseYaw:ranges(n.dir),reverseBox:n.box,trace:projection.steps}));
      }
      layer.push(line);level=next;
      if(stats.limited||!level.length)break;
    }
    for(const {r,i,k,deficit,n} of nearest.values()){
      const p=r.rows[i],end=r.rows[i+k];
      // Requests require the real end as a cost comparison, unlike actual
      // state joins, which can be replayed with centered continuations.
      if(!end)continue;
      const ids=pathOf(n).filter(Boolean);
      budget.push(pack(r,i,k,"budget",end,ids,{deficit,reverseYaw:ranges(n.dir),reverseBox:n.box,
        method:"angle request",positiveWalk:p.speed>0,locked:p.first&&p.request}));
    }
    budget.sort((a,b)=>a.deficit-b.deficit||a.score-b.score);
    const observed=Array.from(envelope.values(),e=>({...e,yaw:ranges(e.yaw)}));
    firstSlides.sort((a,b)=>a.dist-b.dist);
    return {target:t,techniques,firstSlides,air,turnAtEnd:!!q.turnAtEnd,lastWalls:[...last],penultimate:[...previous],turnGap:delay,contacts,stats,layer,catalog,observed,budget,hits,measured,closest};
  }
  return {query,goals,slideGoal,timerGoals,label,airNeed,airMax,airTurn,at,transitions,reflect,allowance,defaultQuery,simulate,costRecord,edges,fixedOrder,last1509,in1509,extra1509,leading,canLead};
}
if(typeof module!=="undefined"&&module.exports)module.exports=makeJoin;
