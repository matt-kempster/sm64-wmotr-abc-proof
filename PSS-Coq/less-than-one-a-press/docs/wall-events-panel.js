const eventFinder = makeEventFinder(planner.stepGround, rows, records);

function eventPanel() {
  const e = name=>el("ev"+name);
  const fixed = n=>n.toFixed(6);
  const count = n=>n.toLocaleString("en-US");
  const speed = n=>fmt(fixed(n));
  const notes = {
    via1034:"Prepared 5057 exit on 1189 after the two supplied heading changes. The pair occurs on movement four, quarter one.",
    carry48:"After supplying yaw −5720 on 3618 and −7344 on 3673. All speed comes from the controller route and the ground updates.",
    carry5766:"After supplying yaw −5472 on 3614 and −7168 on 3672. Turn on 1189, then drop on movement five.",
    simultaneous:"Controller row 34004 reaches this point on 1508. Speed −315.84375 and yaw −7376 are supplied together.",
    return770:"The controller obtained −5720 on 3618. At the 3678 arrival on 1508, supply speed −316.4140625 and yaw −7312 together.",
    return1197:"Row 8866 took two five-movement crossings with controller inputs. Supply speed −314.378357 and yaw −7536 on 1508 after 3676.",
    raise997:"After the prepared first turn at Z 2038.775, supply yaw −7392 on 1508 and keep −316.",
    raise1001:"After the prepared first turn at Z 1942.549, supply yaw −7616 on 1508 and keep −313.75.",
    carry13292:"Two supplied headings on row 13292, −5673 on 3618 and −7328 on 3673. Position and speed come from the movement replay.",
    via1038:"Prepared position shifted along 1190. The +328.783966 speed is from the fast return. Look for the neighboring triangle on movement three.",
    miss:"Same speed and heading at the original 1190 position. Compare the 1038 contacts on movement three.",
    bypass:"Prepared 5057 at sample 3674 after the second heading change. The replay must turn on 1189 before reaching the pair.",
    sweep1191:"Prepared 5057 immediately after 1191. Test all 65,536 facings for a drop within 13 updates. Change the event to check for the T11 pair.",
    glance:"A prepared departure on 1191. The final upper contact on 1041 leaves the speed sign and facing unchanged.",
    freefall:"A prepared 1191 departure loses support on the third movement without the paired query."
  };
  const keys = Object.keys(eventFinder.preset("via1034"));
  let job, token=0, config, shown=[];
  function fill(q) {
    for(const k of keys) e(k).value=q[k]===null?"":String(q[k]);
  }
  function settings() {
    const q={};
    for(const k of keys) {
      const raw=e(k).value.trim();
      if (["mode","ids","rank"].includes(k)) q[k]=raw;
      else if (!raw && k==="minX") q[k]=null;
      else if (!raw) throw Error("Fill in all required numbers.");
      else q[k]=Number(raw);
    }
    return q;
  }
  function reset() {
    token++; job=null;
    e("Stop").disabled=true;
    e("Progress").textContent="Ready to search";
    e("Result").hidden=true;
    e("JP").hidden=true;
    e("Summary").innerHTML="";
    const mode=e("mode").value;
    e("Filter").hidden=!["turn","glance","push"].includes(mode);
    e("radius").disabled=mode!=="push";
    e("Meaning").textContent=mode==="push"?
      "The listed IDs must appear consecutively in the same movement query, in this order." :
      ["turn","glance"].includes(mode)?
      "Match any listed deciding wall in the last upper query. A previous push can be on a different wall." :
      "A T11 pair is 903 immediately followed by 1034 or 1038 in a single upper query at radius 50. The drop filter can also find unrelated departures.";
  }
  function load() {
    const name=e("Case").value;
    fill(eventFinder.preset(name));
    reset();
    e("Note").textContent=notes[name];
  }
  function fail(err) {
    reset();
    e("Progress").textContent=err.message;
  }
  function progress(s) {
    e("Progress").textContent=count(s.starts)+" starts · "+count(s.work)+" movements · "+count(s.hits)+" matches";
  }
  function inspect() {
    const hit=shown[Number(e("Pick").value)], p=hit.start;
    const moves=eventFinder.trace(p,hit.tick||hit.tested);
    const trace=[];
    let prev=p;
    for(const m of moves) {
      const ending=m.floors.at(-1);
      for(const pt of m.floors) {
        const q=pt.quarter;
        const groups=m.batches.filter(b=>b.quarter===q);
        if(!q && !groups.length && pt.floor!==undefined) continue;
        const lower=groups.find(b=>b.radius===24), upper=groups.find(b=>b.radius===50);
        const last=pt===ending, matched=m.tick===hit.tick && q===hit.point.quarter;
        const turned=last && m.result>0;
        const what=pt.floor===undefined?"No floor":!q?"Setup":pt.drop?"Drop":
          last && m.result===-3?"Unsupported":turned?"Turn "+m.result:
          last && upper?"Glance":groups.length?"Push":last?"Coast":"—";
        const y=q && !pt.drop && pt.floor!==undefined?pt.height:pt.y;
        const v=!q?prev.speed:!last && m.result>0?-m.state.speed:m.state.speed;
        const row=[(p.sample+m.tick)+(q?" · Q"+q:" · setup"),
          lower?.ids.join(" → ")||"—",upper?.ids.join(" → ")||"—",
          (groups.some(eventFinder.pair)?"Pair · ":"")+what,
          fixed(pt.x),fixed(y),fixed(pt.z),pt.floor??"—",pt.height===null?"—":fixed(pt.height),
          speed(v),fmt(turned?m.state.yaw:prev.yaw)];
        trace.push((matched?'<tr class="route">':"<tr>")+row.map(t=>"<td>"+t+"</td>").join("")+"</tr>");
      }
      prev=m.state;
    }
    const selected=hit.tick?"Matched sample "+(p.sample+hit.tick)+" · Q"+hit.point.quarter+
      " at ("+fixed(hit.point.x)+", "+fixed(hit.point.z)+") in XZ. ":"First tested start, no match. ";
    e("Hit").textContent=selected+"Start speed "+speed(p.speed)+" and facing "+fmt(p.yaw)+
      ". The table includes the full final movement up to any stop.";
    e("Trace").innerHTML=trace.join("");
    const pane=e("Trace").closest?.(".scroll");
    if (pane) pane.scrollTop=pane.scrollHeight;
  }
  function finish(s,stopped=false) {
    job=null;
    e("Stop").disabled=true;
    progress(s);
    const partial=stopped || s.limited;
    const title=stopped?"Stopped early":s.limited?"Work limit reached":"Finished";
    const lines=[title+" · "+count(s.hits)+" matching starts."];
    if(partial) lines.push("Partial search. Untested starts or movements remain.");
    lines.push(count(s.drops)+" drops, "+count(s.pairs)+" movements with a T11 pair, "+
      count(s.launches)+" with a drop on that pair’s quarter.");
    if(s.missFloor || s.unsupported || s.low)
      lines.push(count(s.missFloor)+" missing floor, "+count(s.unsupported)+" unsupported turn, "+
        count(s.low)+" below the speed range.");
    lines.push("Counts cover tested movement through the first match or stop.");
    if(s.hits) lines.push("Showing the best "+s.best.length+" by the selected ranking.");
    lines.push("Ground replay only. Check movement transitions with JP controller inputs "+
      (s.hits?"to test access.":"before ruling out this route."));
    e("Summary").innerHTML=(s.hits&&!partial?"<aside>":'<aside class="bad">')+lines.join(" ")+"</aside>";
    offerJP("evJP",config);
    shown=s.best.length?s.best:(s.first?[{start:s.first,tested:Math.min(s.work,config.ticks)}]:[]);
    if(!shown.length) return;
    e("Result").hidden=false;
    e("Pick").innerHTML=shown.map((r,i)=>'<option value="'+i+'">'+
      (r.tick ? (i+1)+" · Move "+r.tick+" Q"+r.point.quarter+" · "+speed(r.speed)+" at event":
        "Inspect first start")+
      " · Start "+speed(r.start.speed)+" / "+fmt(r.start.yaw)+"</option>").join("");
    e("Pick").value="0";
    inspect();
  }
  function run() {
    reset();
    const current=token;
    try {
      config=settings();
      job=eventFinder.search(config);
    } catch(err){fail(err);return;}
    e("Stop").disabled=false;
    function batch() {
      if(current!==token) return;
      try {
        const done=job.iterator.next().done;
        if(done) finish(job.stats);
        else {progress(job.stats);setTimeout(batch,0);}
      } catch(err){fail(err);}
    }
    batch();
  }
  e("Case").onchange=e("Reload").onclick=load;
  e("Copy").onclick=()=>{
    for(const k of ["x","y","z","sample","speed","yaw"]) e(k).value=el("s"+k).value;
    e("spread").value=el("spread").value;
    e("until").value=e("speed").value;
    e("yawStep").value="1";
    reset();
    e("Note").textContent="Copied the route search center and facing range. Ground replay uses this Y even if the other search ignores height.";
  };
  e("Fields").oninput=()=>{
    reset();
    e("Note").textContent="Custom comparison. These starting states may be unreachable.";
  };
  e("mode").onchange=reset;
  e("Pick").onchange=inspect;
  e("Stop").onclick=()=>{if(job) {token++;finish(job.stats,true);}};
  e("Run").onclick=run;
  e("Case").value="via1034";
  load();
  run();
}
eventPanel();
