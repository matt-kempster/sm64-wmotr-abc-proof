// The two geometry panels can refer back to an actual pad history. Match
// the input center only. Never construct a JP state from a geometry result.
function controllerAt(start) {
  let best;
  for(const [field,cache] of [["jpStudy",studyResults],["jpStart",controllerDemos]]) {
    for(const [key,data] of Object.entries(cache)) {
      if(data.prefix.kind!=="controller" || controllerCases[data.query.start]?.kind!=="controller") continue;
      let index=-1;
      for(const run of data.runs) for(const row of run.rows) {
        index++;
        const i=start.sample-run.initial.sample;
        const p=i===0?run.initial:row.trace[i-1];
        if(!p || p.sample!==start.sample || p.x!==start.x || p.y!==start.y || p.z!==start.z) continue;
        const same=p.yaw===start.yaw && p.speed===start.speed;
        const score=(same?2:0)+(run.held?1:0);
        if(!best || score>best.score) best={field,key,index,i,p,same,score};
      }
    }
  }
  return best;
}

function offerJP(id,start) {
  const ref=start && controllerAt(start);
  const open=()=>{
    switchTool("jpLab");
    el("jpLab").scrollIntoView?.({block:"start"});
  };
  el(id).hidden=false;
  el(id+"Open").onclick=open;
  el(id+"Load").hidden=!ref;
  el(id+"Hint").textContent=ref?
    "Saved controller replay at the center position on "+ref.p.sample+
      (ref.same?" with the same speed and facing.":" differs in speed or facing (recorded "+ref.p.speed.toFixed(6)+", "+fmt(ref.p.yaw)+").")+
      " Loading replaces the JP form with the original inputs.":
    "Choose an earlier controller start in JP. Geometry inputs stay here.";
  el(id+"Load").onclick=ref?()=>{
    el(ref.field).value=ref.key;
    el(ref.field).onchange();
    el("jpPick").value=String(ref.index);
    el("jpPick").onchange();
    el("jpMoment").value=String(ref.i);
    el("jpMoment").onchange();
    open();
  }:null;
}

// Interactive view of the finite wall planner.
function wallPanel() {
  const labels = {
    "natural-997":"The center start follows a controller replay from 3627 to 3699. Nearby headings are hypothetical. The target here is the 1191 exit.",
    "side-1198":"Controller row 34004 reaches floor 1508 on 3691 at −295.126, facing −28959. Compare with the next example to see the missing velocity change.",
    "turn-1508":"Same controller position on 3691. Supply −315.84375 and yaw −7376 together. The resulting 1189 exit leads to a prepared pickup with inherited A.",
    "side-1001":"Controller row 14755 at +317.390 before contact. The turn on 1001 leads to 1198 and 1191.",
    "speed-997":"Same position and facing as row 14755. Supplying +336.625 changes the first turn to 997 and saves one movement. A later turn on 1508 is still required.",
    "aim-4949":"Earlier 982 charge. The controller holds −5720 on 3618 and reaches 1191 at −300.784. Compare all eight turns with the prepared row 48.",
    "aim-14966":"The second controller approach at −5720 arrives on 1508 on 3678. The next example supplies the missing speed and direction.",
    "exit-14966":"Supply speed −316.4140625 and yaw −7312 together at the row 14966 arrival. See the matching drop example for T11.",
    "order-5841":"Exact −5841 at −357.783844 on 3618. The contact at Z 2307.916 is late. Mario still follows the eight original turns to 1191.",
    "aim-8866":"Row 8866 turns at Z 2421.542 and saves two movements through 1197. The controller arrives on 1508 at −299.676331 and yaw −28977.",
    "exit-8866":"After row 8866 on 3676 supply −314.378357 and yaw −7536 together. The matching drop example follows the prepared velocity to T11.",
    "raise-997":"At the requested X and Z, supply −371 and yaw −5740. The original eight turns now reach 1191 on 3671. The next example changes only facing.",
    "late-997":"After the prepared −371 run supply yaw −7392 on 3673, retaining −316. See the matching T11 drop.",
    "raise-1001":"Supply Z 2256 with the matching height, −368.75 and yaw −5664 at the row 8866 X. The game queries the new floor on 3619. Turn six is now 1001.",
    "late-1001":"After the prepared −368.75 run supply yaw −7616 on 3673, retaining −313.75. See the matching T11 drop.",
    "west-1001":"Controller only. The west walk sets yaw −5664 on 3618 and follows all eight turns. Speed −355.508759 is 13.241241 short in magnitude on 3618.",
    "actual-13292":"Controller only. Speed −371.642700 on 3618 gives 2.892700 more magnitude than requested. The sidestep resets yaw to 0, so 1135 comes first.",
    "carry-13292":"At the row 13292 controller position, change only yaw from 0 to −5673 on 3618. This is 9 units from the requested −5664. Turn on 1001 on 3653.",
    "exit-13292":"After supplying −5673 on 3618, supply yaw −7328 on 3673. Keep the actual −316.642700 speed. See the matching T11 drop.",
    "carry-48":"Row 48 uses actual controller speed and position. Supply yaw −5720 after 3618. Follow eight turns through 997, 1198 and 1191 to 1508.",
    "exit-48":"From the preceding 1508 arrival, supply yaw −7344. Look for T11 under the matching drop example.",
    "carry-5766":"Row 5766 uses actual controller speed and position. Supply yaw −5472 after 3614. The fourth and fifth turns move to 785 and 1140.",
    "exit-5766":"From row 5766 on 1508 supply yaw −7168 after 3672. The exit is one movement earlier than on row 48.",
    "5057-1130":"This prepared run begins at 3629 with a supplied +1130 heading. Look for six turns through 1009 to 1191.",
    "window":"From the prepared 1205 exit, search 15 candidate walls and up to five turns. Compare a surviving order with ground replay from that same start.",
    "5057-unchanged":"Five updates after the prepared 1191 exit, with no further change of facing. The unchanged run coasts.",
    "bypass-target":"Try to reach the prepared 3676 exit from 3671. The original run supplied yaw −7408 on 3674. The calculator does not supply it.",
    "sector":"Search a wider region around the prepared 1191 exit. Try 65 initial headings and the full −14592…−13984 final sector on 1189 or 1190.",
    "sweep":"Start at the prepared position after 1191. Try every heading for up to 13 updates and seek the −14592…−13984 sector with positive speed on 1189 or 1190."
  };
  const common = ["radius","spread","grid","ticks","tolXZ","tolY","yawTol","speedTol",
    "minTurns","maxTurns","distance","wallLow","wallHigh","pad","extra","limit"];
  const fields = ["x","y","z","speed","yaw"];
  const count = n => n.toLocaleString("en-US");
  let current, generation=0, routes=[], config, chosen;
  function resetView() {
    generation++;
    current=null;
    el("cancel").disabled=true;
    el("matches").hidden=true;
    el("wallJP").hidden=true;
    el("summary").innerHTML="";
    el("runInfo").textContent="Ready to search";
    const ground=el("method").value==="ground";
    for(const id of ["sy","ey","tolY","grid"]) el(id).disabled=!ground;
    el("boxTools").hidden=ground;
    el("listed").hidden=el("which").value!=="custom";
    el("modelNote").textContent=ground ?
      "Ground replay tries the center and grid offsets within each X and Z range, at the same starting Y. X, Y and Z are tested independently at the exit." :
      "Regional search sweeps all turn timings and headings. X and Z use continuous ranges. Only turning walls are filtered by height. Each leg may use less than full speed for displacement. Corrections share a single budget.";
  }
  function loadExample() {
    const name=el("scenario").value, q=planner.preset(name);
    for(const key of common) el(key).value=String(q[key]);
    for(const key of fields) {
      el("s"+key).value=String(q.start[key]);
      el("e"+key).value=String(q.end[key]);
    }
    el("ssample").value=String(q.start.sample);
    el("method").value=q.mode;
    el("last").value=q.last;
    el("which").value=["all","local"].includes(q.pool)?q.pool:"custom";
    el("custom").value=el("which").value==="custom"?q.pool:"";
    el("provenance").textContent=labels[name];
    resetView();
  }
  function settings() {
    const number=id=>{
      const raw=el(id).value.trim();
      if(!raw) throw Error("Fill all active number fields before searching.");
      return Number(raw);
    };
    const q={mode:el("method").value, pool:el("which").value==="custom"?el("custom").value:el("which").value,
      last:el("last").value, start:{sample:number("ssample")}, end:{}};
    for(const key of common) {
      const inactive = q.mode==="ground" ? ["wallLow","wallHigh","pad","extra"] : ["tolY","grid"];
      q[key]=inactive.includes(key)?1:number(key);
    }
    for(const key of fields) {
      const ignore=key==="y" && q.mode==="boxes";
      q.start[key]=ignore?0:number("s"+key);
      q.end[key]=ignore?0:number("e"+key);
    }
    return q;
  }

  function progress(stats) {
    el("runInfo").textContent=count(stats.starts)+" starts · "+count(stats.work)+
      (config.mode==="ground"?" movements":" checks")+" · "+count(stats.orders)+" orders";
  }
  function finish(stats,stopped) {
    current=null;
    el("cancel").disabled=true;
    progress(stats);
    const partial=stopped||stats.limited, ground=config.mode==="ground";
    const state=stopped?"Stopped early":stats.limited?"Limit reached":"Finished";
    const title=state+" · "+count(stats.orders)+(ground?" matching":" candidate")+" wall order"+(stats.orders===1?"":"s");
    const text=[stats.reason||""];
    if(partial) text.push("Partial search. Untested branches remain.");
    if(stats.hits) text.push(count(stats.hits)+" matching start and timing "+(stats.hits===1?"combination.":"combinations.")+" Showing the first example of each of up to 100 orders.");
    if(ground) {
      text.push(count(stats.eligible)+" "+(stats.eligible===1?"exit met":"exits met")+" the wall, time, speed and travel requirements.");
      if(config.last && stats.eligible && Object.keys(stats.byTime).length<=6)
        text.push(Object.entries(stats.byTime).map(([t,n])=>count(n)+" on update "+t).join(", ")+".");
      if(stats.unsupported) text.push(count(stats.unsupported)+" starts stopped on unsupported ground steps.");
      if (!stats.orders && stats.eligible)
        text.push(count(stats.skip.heading)+" missed the heading and "+count(stats.skip.position)+" more missed the position. Inspect the closest misses below.");
    } else {
      text.push("Rejected branches included "+count(stats.skip.heading)+" angle failures, "+
        count(stats.skip.position)+" position failures and "+count(stats.skip.distance)+" travel failures.");
      text.push("Passing regions can still fail in gameplay.");
    }
    text.push("Geometry only. Check movement transitions with JP controller inputs "+
      (stats.orders?"to test access.":"before ruling out this route."));
    el("summary").innerHTML='<aside class="'+(!stats.orders||partial?"bad":"")+'"><b>'+title+
      '</b><br>'+text.filter(Boolean).join(" ")+'</aside>';
    offerJP("wallJP",ground?config.start:null);
    routes=stats.shown;
    if (!routes.length && stats.eligible) {
      routes=[{...stats.nearXZ,label:"Closest XZ miss"}, {...stats.nearYaw,label:"Closest facing miss"}];
    }
    el("matches").hidden=!routes.length;
    if(!routes.length) return;
    el("choice").innerHTML=routes.map((r,i)=>'<option value="'+i+'">'+
      (r.label||"Order "+(i+1))+" · "+(r.order.join(" → ")||"Coast")+" · start "+fmt(r.start.yaw)+'</option>').join("");
    el("choice").value="0";
    showTrace();
  }
  function begin() {
    resetView();
    const gen=generation;
    try {
      config=settings();
      current=planner.search(config);
    } catch(e) {
      el("summary").innerHTML='<aside class="bad">'+e.message+'</aside>';
      el("runInfo").textContent="Check inputs";
      return;
    }
    el("cancel").disabled=false;
    el("runInfo").textContent="Searching…";
    function batch() {
      if(gen!==generation) return;
      const deadline=performance.now()+20;
      do {
        if(current.iterator.next().done) {finish(current.stats,false);return;}
      } while(performance.now()<deadline);
      progress(current.stats);
      setTimeout(batch,0);
    }
    setTimeout(batch,0);
  }

  // Plot actual sample endpoints in replay. Boxes show regions only.
  function plot(r) {
    const region=config.mode==="boxes", path=[r.start,...r.steps];
    const goal=[config.end.x-config.tolXZ,config.end.x+config.tolXZ,
                config.end.z-config.tolXZ,config.end.z+config.tolXZ];
    const bounds=[goal,...path.map(p=>p.box||[p.x,p.x,p.z,p.z])];
    const pts=[];
    if(!region) {
      const p={...r.start};
      pts.push([p.x,p.z]);
      for(let i=p.sample;i<r.steps.at(-1).sample;i++) {
        planner.stepGround(p);
        pts.push([p.x,p.z]);
        bounds.push([p.x,p.x,p.z,p.z]);
      }
    }
    const l=Math.min(...bounds.map(b=>b[0])), right=Math.max(...bounds.map(b=>b[1]));
    const top=Math.min(...bounds.map(b=>b[2])), bottom=Math.max(...bounds.map(b=>b[3]));
    const scale=Math.min(746/Math.max(1,right-l),212/Math.max(1,bottom-top));
    const x=a=>400+(a-(l+right)/2)*scale, z=a=>130+(a-(top+bottom)/2)*scale;
    const square=(b,color)=>'<rect x="'+(x(b[0])-1)+'" y="'+(z(b[2])-1)+'" width="'+
      (2+scale*(b[1]-b[0]))+'" height="'+(2+scale*(b[3]-b[2]))+'" stroke="'+color+'" fill="'+color+'" fill-opacity=".1"/>';
    const mark=(a,b,c,n)=>'<circle cx="'+x(a)+'" cy="'+z(b)+'" r="5" fill="'+c+
      '" stroke="white"><title>'+n+'</title></circle>';
    const lines=[];
    for(const id of new Set(r.order)) {
      const vs=mesh[id][4].map(p=>[x(p[0]),z(p[2])].join(","));
      lines.push('<polygon points="'+vs.join(" ")+'" fill="none" stroke="#91a9b2" stroke-width="3"><title>Wall '+id+'</title></polygon>');
    }
    lines.push(square(goal,"#b9501c"),mark(config.end.x,config.end.z,"#c3511e","Exit target"));
    if (!region) {
      lines.push('<polyline points="'+pts.map(([a,b])=>x(a)+","+z(b)).join(" ")+
        '" stroke="#0f7765" stroke-width="2.5" fill="none"/>');
    }
    for(const [i,p] of path.entries()) {
      if(region) lines.push(square(p.box,i?"#0f7765":"#304aa5"));
      const a=region?(p.box[0]+p.box[1])/2:p.x, b=region?(p.box[2]+p.box[3])/2:p.z;
      lines.push(mark(a,b,i?"#0f7765":"#304aa5",(p.wall||"Sample")+" · "+p.sample));
    }
    el("plot").innerHTML='<svg viewBox="0 0 800 260" role="img" aria-label="Top view of turning walls and exit target">'+
      lines.join("")+'</svg><p class="hint">+X right · +Z down · Blue start · Orange target · Gray turning walls · '+
      (region?"Green contact regions. Dots mark box centers.":"Green movement between sample endpoints.")+'</p>';
  }
  function showTrace() {
    const r=chosen=routes[+el("choice").value], region=config.mode==="boxes", end=r.steps.at(-1);
    const fixed=(v,k=3)=>v.toFixed(k);
    const pos=(p,axis,i)=>region ? fixed(p.box[i],2)+" … "+fixed(p.box[i+1],2) : fixed(p[axis],6);
    const header=["Sample","Turn","Speed","Facing","X",...(region?[]:["Y"]),"Z",
      ...(region?["Travel ≥","Correction ≥"]:["XZ travel"])];
    el("traceHead").innerHTML="<tr>"+header.map(h=>"<th>"+h+"</th>").join("")+"</tr>";
    el("trace").innerHTML=[r.start,...r.steps].map((p,i)=>{
      const row=[p.sample,i?p.wall||"Coast":"Start",p.speed>0?"+"+fixed(p.speed,6):fixed(p.speed,6),fmt(p.yaw),
        pos(p,"x",0),...(region?[]:[fixed(p.y,6)]),pos(p,"z",2),fixed(p.travel||0),...(region?[fixed(p.cost||0)]:[])];
      return "<tr>"+row.map(x=>"<td>"+x+"</td>").join("")+"</tr>";
    }).join("");
    const message=region?"Travel and correction are lower bounds. These rectangles need not share a single trajectory.":
      (r.label?"Near miss. ":"")+"XZ error "+fixed(Math.hypot(end.x-config.end.x,end.z-config.end.z),6)+
      " · Y error "+fixed(Math.abs(end.y-config.end.y))+" · Facing error "+
      Math.abs(wrap(end.yaw-config.end.yaw))+" from center · "+(end.sample-r.start.sample)+" updates";
    el("explainTrace").textContent=message;
    el("replayOne").hidden=!region;
    el("sendOrder").hidden=!r.order.length;
    plot(r);
  }
  el("sendOrder").onclick=()=>{
    el("order").value=chosen.order.join(" ");
    el("yaw").value=String(chosen.steps.at(-1).yaw);
    draw();
    switchTool("angles");
    el("order").scrollIntoView({block:"center"});
  };
  el("replayOne").onclick=()=>{
    el("syaw").value=String(chosen.start.yaw);
    el("spread").value=el("radius").value="0";
    el("method").value="ground";
    el("provenance").textContent="Replaying the selected starting heading from the center. The ground model chooses its own wall order.";
    begin();
  };
  el("go").onclick=begin;
  el("cancel").onclick=()=>{if(current){generation++;finish(current.stats,true);}};
  el("choice").onchange=showTrace;
  el("scenario").onchange=el("resetPlan").onclick=loadExample;
  el("method").onchange=resetView;
  el("searchInputs").oninput=()=>{
    el("provenance").textContent="Custom search based on this example. Edited states may be unreachable.";
    resetView();
  };
  el("which").onchange=resetView;
  el("scenario").value="natural-997";
  loadExample();
  begin();
}
wallPanel();
