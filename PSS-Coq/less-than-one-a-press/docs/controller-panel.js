// Page navigation. Keep each search and its results when switching tools.
function switchTool(which) {
  for(const k of ["jpLab","eventSearch","explore","angles"]) {
    el(k).hidden=k!==which;
    el("nav"+k).className=k===which?"primary":"";
    el("nav"+k).onclick=()=>switchTool(k);
  }
}
function controllerPanel() {
  const get=k=>el("jp"+k);
  const formFields=["History","Program","After","Through","Windows","Ticks","Release","Tail","Event","Rank","Order",
    "Action","Floor","Min","Max","Physical","Travel","X","Z","Radius","Yaw","Angle","Limit","Keep"];
  const strings=["History","Program","Windows","Tail","Event","Rank","Order","Action"];
  const names=["B","Z","L","R","CU","CD","CL","CR"];
  const masks=[16384,8192,32,16,8,4,2,1];
  const pad=b=>names.filter((key,i)=>b&masks[i]).join("+")||"-";
  const fixed=n=>n.toFixed(3);
  const html=s=>String(s).replaceAll("&","&amp;").replaceAll("<","&lt;").replaceAll(">","&gt;");
  const cap=s=>s.toLocaleString("en-US");
  const mode=(held,q)=>held?(q.release?"A released on update "+q.release:"Inherited A"):"A up";
  let result,branches=[],abort=null,serial=0;
  function clear() {
    if (abort) abort.abort();
    abort=null;
    serial++;
    result=null;
    get("Rows").hidden=true;
    get("Outcome").innerHTML="";
    get("Stop").disabled=get("Results").disabled=true;
    get("Progress").textContent="";
  }
  function input(q) {
    const full={history:"held",program:"",event:"",tail:"base",rank:"physical",ticks:4,limit:4096,keep:5,after:1,...q};
    for (const k of formFields) get(k).value=String(full[k.toLowerCase()]??"");
    get("Start").value=q.start;
    const c=controllerCases[q.start];
    get("Prefix").className=c.kind==="prepared"?"bad":"";
    get("Prefix").innerHTML="<b>"+(c.kind==="prepared"?"Prepared comparison · two supplied headings":"Controller only from the window warp")+
      " · after sample "+c.sample+"</b><br>"+html(c.description);
    get("Extra").open=!!(q.action||q.physical||q.travel||q.floor||q.yaw!=null||q.x!=null);
  }
  function settings() {
    const q={start:get("Start").value};
    for(const k of formFields) {
      const v=get(k).value.trim();
      if (v || k==="Program") q[k.toLowerCase()]=strings.includes(k)?v:Number(v);
    }
    for(const k of ["after","ticks","limit","keep"]) if(!(k in q)) throw Error("Fill the update, trial and result limits.");
    return q;
  }
  function load() {
    clear();
    const key=get("Start").value;
    get("Study").value="";
    input(controllerCases[key].query);
    if (controllerDemos[key]) render(controllerDemos[key],true);
  }
  function study() {
    const key=get("Study").value;
    if(!key) {load();return;}
    clear();
    input(studies[key].query);
    get("Prefix").innerHTML+="<br><b>Study</b> · "+html(studies[key].description);
    if(studyResults[key]) render(studyResults[key],true);
  }
  function coverage(run,q) {
    const t=run.transitions;
    if(!t) return '<p>Movement checks unavailable in this saved example. Run a live JP search to test transitions.</p>';
    const observed=Object.keys(t.observed).map(html).join(", ")||"none";
    const table=(title,entries)=>{
      const head=[title,"Tried","Matches","Motion Δ","At target Δ","Action Δ","Flags Δ","Takeoff","Unlock","Pair","Pickup"];
      const rows=entries.map(([name,v])=>{
        const cells=[html(name),v.tested,v.hits,v.motion,v.atTarget,v.actions,v.flags,
          ...["takeoff","unlock","pair","pickup"].map(k=>v.events[k]||0)];
        return "<tr>"+cells.map(c=>"<td>"+c+"</td>").join("")+"</tr>";
      });
      return '<div class="scroll"><table><thead><tr>'+head.map(c=>"<th>"+c+"</th>").join("")+
        "</tr></thead><tbody>"+rows.join("")+"</tbody></table></div>";
    };
    const target=run.initial.sample+(q.through||q.ticks||4);
    const detail=t.samples.map(s=>[s.sample+" · "+s.distinct,s]);
    const skipped=t.skipped.length?" Parent ended before requested updates "+t.skipped.join(", ")+".":"";
    return '<details><summary>Movement checks · '+mode(run.held,q)+" · "+cap(t.hits)+" of "+cap(t.tested)+
      " matched · "+cap(t.motion)+" changed motion · "+cap(t.actions)+" changed action</summary>"+
      "<p>Starting from original schedule #"+t.parent+". Each trial replaces up to four inputs, then resumes those pads. "+
      "Δ compares against the original at any shared update from the intervention onward. At target compares motion on sample "+target+
      ". Matches must occur at or after the intervention, inside the scoring window.</p>"+
      table("Input family",Object.entries(t.families))+table("First sample · distinct schedules",detail)+
      "<p>Actions entered during trials · "+observed+". Flags cover camera request, first person and neutral. "+
      "Event columns count trials where the event occurred, including events shared with the original.</p>"+
      "<p>"+t.shortened+" attempts ended before all replacement inputs ran. "+t.ended+" ended before the replay limit."+skipped+
      " Several attempts can produce the same pads. Counts include these repeats.</p></details>";
  }
  function render(data,stored) {
    result=data;
    const q=data.query;
    get("Stop").disabled=true;
    get("Results").disabled=false;
    get("Progress").textContent=(stored?"Saved JP example":"Live JP result")+" · "+(data.partial?"Partial search":"Completed");
    const lines=[];
    branches=[];
    for(const run of data.runs) {
      const actions=Object.entries(run.actions).map(([a,n])=>html(a)+" × "+cap(n)).join(", ");
      const outcomes=["takeoff","launch","clear","landing","box","child","pickup"].filter(k=>run.events[k])
          .map(k=>k+" "+cap(run.events[k])).join(" · ");
      lines.push('<b>'+mode(run.held,q)+" · "+cap(run.hits)+" of "+cap(run.tested)+
        " schedules matched</b><br>Final actions · "+actions+(outcomes?"<br>"+outcomes:""));
      for(const row of run.rows) branches.push({run,row});
    }
    // Retain stable indices for the original traces and geometry handoff.
    const originals=branches.length;
    for(const run of data.runs) for(const row of run.transitions?.rows||[]) branches.push({run,row});
    const tested=data.runs.some(r=>r.transitions?.tested);
    const hits=data.runs.some(r=>r.transitions?.hits);
    const suffix=data.partial?"Stopped at "+cap(data.perHistory)+" of "+html(data.size)+" schedules per history. Untested inputs remain.":"";
    get("Outcome").innerHTML='<aside class="'+(data.partial||(!originals&&!hits)?"bad":"")+'">'+lines.join("<br><br>")+
      (suffix?"<br>"+suffix:"")+'</aside>'+data.runs.map(run=>coverage(run,q)).join("")+
      (tested?'<p class="hint">Movement checks sample one original schedule per history. A miss leaves other timings, inputs and routes open.</p>':"");
    get("Rows").hidden=!branches.length;
    if(!branches.length) return;
    get("Pick").innerHTML=branches.map(({run,row},i)=>{
      const p=row.trace[row.match-1], first=row.trace[0];
      const title=row.reference?"Original miss":row.diagnostic?"Changed action · miss":row.family?"Movement match":"Original match";
      const trial=row.family?row.family+" "+row.variant+" at "+(run.initial.sample+row.start):
        pad(first.pad[0])+" ("+first.pad.slice(1).join(", ")+")";
      const label=mode(run.held,q)+" · "+title+" #"+row.number+" · "+trial+" → "+
        p.action+" · "+fixed(p.speed)+" at "+p.sample;
      return '<option value="'+i+'">'+html(label)+'</option>';
    }).join("");
    get("Pick").value="0";
    inspect();
  }
  function inspect() {
    const {run,row}=branches[+get("Pick").value];
    const events={};
    const trace=[run.initial,...row.trace];
    get("Trace").innerHTML=trace.map((p,i)=>{
      const prev=trace[i-1];
      const moved=i?fixed(Math.hypot(p.x-prev.x,p.z-prev.z)):"–";
      if(p.index) for(const ev of p.events) if(!Object.hasOwn(events,ev)) events[ev]=p.sample;
      const flags=[p.request?"R":"",p.first?"F":"",p.neutral?"N":""].join("")||"–";
      const keys=p.pad?[p.held?"A":"",p.pad[0]?pad(p.pad[0]):""].filter(Boolean).join("+")||"–":"Start";
      const cells=[p.sample,keys,p.pad?p.pad.slice(1).join(", "):"–",p.action,fixed(p.speed),fixed(p.horizontal),moved,
        fmt(p.yaw),p.floor??"–",p.pushes.join(" → ")||"–",flags,...[p.x,p.y,p.z,p.vx,p.vy,p.vz].map(fixed),
        fmt(p.cam),p.events.join(", ")];
      return '<tr class="'+(p.index===row.match?(row.diagnostic||row.reference?"fail":"route"):"")+'">'+cells.map(c=>"<td>"+html(c)+"</td>").join("")+"</tr>";
    }).join("");
    get("Timeline").textContent=Object.entries(events).map(([k,v])=>k+" "+v).join(" · ")||"No tagged event.";
    get("Moment").innerHTML=trace.map(p=>'<option value="'+p.index+'">'+p.sample+" · "+html(p.action)+" · "+fixed(p.speed)+'</option>').join("");
    get("Moment").value=String(row.match);
    sync();
  }
  function selected() {
    const {run,row}=branches[+get("Pick").value];
    const i=+get("Moment").value;
    return {run,row,i,p:i?row.trace[i-1]:run.initial};
  }
  function sync() {
    const {p,i}=selected();
    get("Transfer").disabled=p.action!=="decelerating" || !p.first || Math.abs(p.speed)<2;
    get("Help").textContent="Extending fixes the actual input sequence through the chosen sample, then adds one editable poll. "+
      "Ground contact search accepts first-person deceleration with speed magnitude at least 2.";
    get("Extend").disabled=i>=256;
  }
  function extend() {
    const {run,row,i}=selected();
    const blocks=[];
    for(const p of row.trace.slice(0,i)) {
      const controls=pad(p.pad[0])+" "+p.pad[1]+" "+p.pad[2];
      if(blocks.length && blocks.at(-1).controls===controls) blocks.at(-1).n++;
      else blocks.push({n:1,controls});
    }
    const program=blocks.map(b=>b.n+" "+b.controls).concat("1 - 0 0").join("\n");
    const q={start:result.query.start,history:run.held?"held":"up",program,after:i+1,ticks:i+1,windows:String(i+1)};
    if(run.held && result.query.release && result.query.release<=i+1) q.release=result.query.release;
    clear();input(q);get("Study").value="";
    get("Progress").textContent="Fixed the first "+i+" updates. Edit the final line to branch. Add three more updates for full movement checks.";
    get("Program").focus();
    get("Program").scrollTop=get("Program").scrollHeight;
  }
  function transfer() {
    const {p}=selected();
    switchTool("eventSearch");
    for(const key of ["x","y","z","speed","yaw","sample"]) el("ev"+key).value=String(p[key]);
    el("evuntil").value=String(p.speed);
    el("evspread").value="0";
    el("evFields").oninput();
    el("evNote").textContent="Copied sample "+p.sample+" from "+
      (result.prefix.kind==="prepared"?"a prepared":"a controller-only")+" JP replay. Any varied states are hypothetical.";
    el("eventSearch").scrollIntoView({block:"start"});
  }
  function save(data,name) {
    const url=URL.createObjectURL(new Blob([JSON.stringify(data,null,2)],{type:"application/json"}));
    const a=document.createElement("a");
    a.href=url;a.download=name+".json";a.click();
    setTimeout(()=>URL.revokeObjectURL(url),1000);
  }
  function error(message) {
    get("Progress").textContent="Search stopped";
    get("Outcome").innerHTML='<aside class="bad">'+html(message)+'</aside>';
    get("Stop").disabled=true;
  }
  async function run() {
    clear();
    if(!jpLive) {
      get("Progress").textContent="Use start-wall-search.cmd for live JP replays.";
      return;
    }
    const id=serial;
    try {
      const q=settings();
      abort=new AbortController();
      get("Stop").disabled=false;
      get("Progress").textContent="Starting JP replay…";
      const res=await fetch("/search",{method:"POST",headers:{"Content-Type":"application/json"},
        body:JSON.stringify(q),signal:abort.signal});
      if(!res.ok) throw Error("The local runner returned "+res.status+".");
      const reader=res.body.getReader(),decoder=new TextDecoder();
      let buffer="";
      while(id===serial) {
        const {value,done}=await reader.read();
        if(id!==serial) return;
        buffer+=decoder.decode(value,{stream:!done});
        const lines=buffer.split("\n");
        buffer=done?"":lines.pop();
        for(const line of lines) {
          if(!line.trim()) continue;
          const item=JSON.parse(line);
          if(item.type==="error") throw Error(item.error);
          if(item.type==="result") {render(item,false);return;}
          get("Progress").textContent=item.phase+" · "+cap(item.done)+" / "+cap(item.total)+" schedules";
        }
        if(done) throw Error("Incomplete replay. Check the local runner.");
      }
    } catch(ex) {
      if(id===serial) error(ex.message);
    } finally {
      if(id===serial) abort=null;
    }
  }
  get("Status").textContent=jpLive?"JP REPLAY · LIVE ON THIS COMPUTER":"JP REPLAY · OFFLINE EXAMPLES";
  get("Offline").hidden=jpLive;
  get("Go").disabled=!jpLive;
  get("Go").onclick=run;
  get("Start").innerHTML=Object.entries(controllerCases).map(([key,c])=>
    '<option value="'+key+'">'+c.sample+' · '+html(c.title)+'</option>').join("");
  get("Start").value="kick-punch";
  get("Study").innerHTML='<option value="">Choose a study or edit the schedule below</option>'+
    Object.entries(studies).map(([key,c])=>'<option value="'+key+'">'+html(c.title)+'</option>').join("");
  get("Study").onchange=study;
  get("Start").onchange=get("Example").onclick=load;
  get("Options").oninput=get("History").onchange=()=>{
    clear();
    get("Study").value="";
    const c=controllerCases[get("Start").value];
    get("Prefix").innerHTML="<b>"+(c.kind==="prepared"?"Prepared comparison · two supplied headings":"Controller only from the window warp")+
      " · after sample "+c.sample+"</b><br>Edited schedule · "+html(c.description);
  };
  get("Stop").onclick=()=>{clear();get("Progress").textContent="Stopped. No complete result.";};
  get("Save").onclick=()=>{
    try { save(settings(),"pss-search"); } catch(e) {error(e.message);}
  };
  get("Results").onclick=()=>save(result,"pss-results");
  get("Pick").onchange=inspect;
  get("Moment").onchange=sync;
  get("Extend").onclick=extend;
  get("Transfer").onclick=transfer;
  load();
}
controllerPanel();
switchTool("jpLab");
