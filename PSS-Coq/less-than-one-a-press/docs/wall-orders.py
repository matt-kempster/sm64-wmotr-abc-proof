"""Build the offline PSS search from the Rocq report, static mesh and JP checks."""
import csv
import json
import re
from pathlib import Path
import sys

from wall_geometry import read_mesh, read_sines

PSS = Path(__file__).resolve().parents[1]
DOCS = PSS / "docs"
sys.path.insert(0, str(PSS/"instrumentation/fast-reset"))
from controller_cases import cases
from transition_routes import studies as study_catalog
OUT = PSS.parents[2] / "build" / "pss-tyler"
REPORT = PSS / "proofs" / "WallOrders.table.out"
COLUMNS = ["wall", "normal_yaw", "min_x", "min_z", "max_z"] + [
    f"cap_{v}_{kind}" for v in (360, 377) for kind in ("direct", "five", "nine")
]


def ceiling(c, distance):
    for k in range(64, 0, -1):
        if k <= c and 20000000 + 50000 * k * (2*c-k+1) < distance:
            return c-k
    return c


def read_table():
    if not REPORT.exists():
        raise SystemExit("Build proofs/WallOrders.vo using the PSS pipeline first.")
    text = REPORT.read_text(encoding="utf8")
    if "None" in text or text.count("Some") != 606:
        raise ValueError("Incomplete wall table")
    nums = [int(n) for n in re.findall(r"(-?\d+)\)?%Z", text)]
    if len(nums) != 606 * len(COLUMNS):
        raise ValueError("Unexpected Rocq pretty-print layout")
    rows = {}
    for i in range(0, len(nums), len(COLUMNS)):
        k, n, u, b, w, *caps = nums[i:i+len(COLUMNS)]
        distances = (100000*max(u+5740, 4067-w),
                     828365388 + 99270*(u+4716) + 11990*(b+3712),
                     1413200000 + 97609*(u-620) + 21735*(b+5702))
        if k in rows or caps != [ceiling(c,d) for c in (360,377) for d in distances]:
            raise ValueError(f"Bad row {k}")
        rows[k] = [n, u, b, w, *caps]
    return rows


PAGE = r"""<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>PSS · Controller and wall searches</title>
<style>
*{box-sizing:border-box}body{margin:0;background:#f3f5f4;color:#182d39;font:16px/1.5 system-ui,sans-serif}
main{max-width:1070px;margin:auto;padding:32px 18px}h1,h2,p{margin:0 0 12px}
h1{font-size:clamp(32px,5vw,48px);line-height:1.1;letter-spacing:-.04em}
h2{font-size:22px;letter-spacing:-.02em}.tag{font-size:12px;font-weight:bold;letter-spacing:.13em;color:#11675c}
section{background:white;border:1px solid #d5e1df;padding:22px;margin-top:21px;border-radius:14px}
aside{padding:13px 16px;border-left:4px solid #24736a;background:#e6f5ee;margin:14px 0}
aside.bad{border-color:#ad4a22;background:#fff0e5}
.grid{display:grid;grid-template-columns:3fr 1fr;gap:10px}label{font-size:14px;font-weight:600}
input,select,button{font:inherit;color:inherit;padding:9px;border:1px solid #a8babf;border-radius:7px;background:white}
input,select{display:block;width:100%;margin:4px 0 6px}button{font-size:14px;cursor:pointer;background:#f5faf9;margin:3px 4px 8px 0}
button:hover{background:#deeee9}a{color:#12605b}.hint{color:#486070;font-size:14px}.scroll{overflow:auto;max-height:450px}
table{width:100%;border-collapse:collapse;font-variant-numeric:tabular-nums;white-space:nowrap;font-size:14px}
td,th{text-align:right;padding:9px 12px;border-bottom:1px solid #e2eaea}
th{position:sticky;top:0;background:#1f414e;color:white}td:first-child,th:first-child{text-align:left}
.fail{background:#fff1e4;color:#98360c}.route{background:#e3f3f0}
@media(max-width:650px){.grid{grid-template-columns:1fr}section{padding:14px}}
#explore [hidden]{display:none}
.pair,.triple,.presets,.limits{display:grid;gap:8px 12px;align-items:end}
.pair{grid-template-columns:repeat(2,minmax(0,1fr));align-items:start}
.triple{grid-template-columns:repeat(3,minmax(0,1fr))}
.presets{grid-template-columns:1.3fr 1fr auto}
.limits{grid-template-columns:1fr 1fr 1.35fr 1.5fr 1.45fr;margin:12px 0 6px}
#explore label,#explore fieldset{min-width:0}
#explore input,#explore select{min-width:0;font-variant-numeric:tabular-nums;font-weight:400}
fieldset{margin:0;padding:10px 14px;border:1px solid #d5e1df;border-radius:9px}
legend{font-weight:650;padding:0 5px;color:#195c57}
#explore details{background:#f3f7f7;border-radius:8px;padding:8px 12px;font-size:14px}
summary{cursor:pointer;color:#145e55;font-weight:600}
#explore details p{margin:10px 0}.runbar{margin-top:12px}
button.primary{background:#146455;color:white;padding-inline:20px}
button:disabled{cursor:default;opacity:.55}
#plot svg{background:#f4f8f8;border:1px solid #d5e1df;border-radius:9px;width:100%;height:250px}
#matches select{max-width:100%}#sendOrder{margin-top:12px}
@media(max-width:760px){.pair,.presets{grid-template-columns:1fr}.limits{grid-template-columns:1fr 1fr}.triple{grid-template-columns:repeat(2,minmax(0,1fr))}#explore input,#explore select{padding:7px}.presets button{justify-self:start}}
[hidden]{display:none!important}
nav{display:flex;flex-wrap:wrap;gap:4px;margin-top:18px}
nav button{font-weight:600;margin:0;padding:10px 15px}
#jpLab label,#jpLab fieldset,#eventSearch label,#eventSearch fieldset{min-width:0}
#jpLab input,#jpLab select,#eventSearch input,#eventSearch select{font-size:14px;font-weight:400;min-width:0;max-width:100%}
#jpLab details{margin:8px 0;background:#f3f7f7;border-radius:8px;padding:9px 12px;font-size:14px}
#jpLab details p{margin:8px 0}#jpLab aside{font-size:14px}#jpLab .presets{margin-top:12px}
#jpLab textarea{font:15px/1.55 Consolas,monospace;color:#12384a;background:#f8fafb;resize:vertical;padding:10px;border:1px solid #a8babf;border-radius:7px;width:100%;display:block;margin:6px 0}
#jpTimeline{padding:6px 0 12px}#jpTrace tr.route{font-weight:600}#jpProgress{display:inline-block}
#jpLab td:nth-child(4){text-align:left}
#jpLab .scroll{max-height:360px}
@media(max-width:760px){nav button{flex:1 1 40%}#jpLab .triple{grid-template-columns:repeat(2,minmax(0,1fr))}}
</style><main>
<p class="tag">PRINCESS’S SECRET SLIDE &nbsp; / &nbsp; T11 RESEARCH</p>
<h1>Find a route to T11</h1>
<p>Try controller inputs in JP, inspect quarter-frame contacts or search for a sequence of wall turns. The wall searches use geometry shared by JP and US.</p>
__RANGES__
<nav aria-label="Search tools">
<button id="navjpLab">Controller inputs</button>
<button id="naveventSearch">Contacts &amp; drops</button>
<button id="navexplore">Wall orders</button>
<button id="navangles">Angles &amp; speed caps</button>
</nav>
__PLANNER__
<div id="angles"><section><h2>Check a wall order</h2>
<button id="example0">997 approach</button><button id="example1">1009 approach</button><button id="example2">1037 bypass</button><button id="example3">Last turn</button>
<div class="grid"><label>Turning walls in travel order<input id="order" value="1201 1191 1037 1189" spellcheck="false"></label>
<label>Final signed facing<input id="yaw" value="-14048" type="number" min="-32768" max="32767"></label></div>
<div id="verdict" aria-live="polite"></div>
<div class="scroll"><table><thead><tr><th>Wall</th><th>Normal</th><th>Facing in</th><th>Facing out</th><th>Incidence</th><th>Angle test</th></tr></thead><tbody id="turns"></tbody></table></div>
<p class="hint">Angles are in game units. An absolute incidence of 10922–21845 glances. Red rows invalidate the order. Earlier rows still show the angles the algebra would require. A pass leaves speed, actual contact, displacement and controller access open. If speed is negative, travel points half a turn away from facing.</p>
</section>
<section><h2>Find a missing turn</h2>
<button id="first">Sample 3629</button><button id="second">Sample 3674</button><button id="known">Working angle on 1189</button>
<div class="grid"><label>Initial signed facing<input id="a" value="-32044" type="number" min="-32768" max="32767"></label>
<label>Desired facing<input id="b" value="-7408" type="number" min="-32768" max="32767"></label></div>
<div id="results" aria-live="polite"></div>
<p class="hint">Each group lists interchangeable wall angles. One turn reverses the speed sign. Two preserve it. The search includes every wall on the slide regardless of location, so a match still needs an actual trajectory. Only the specific cases documented in the report have Rocq proofs.</p></section>
<section><h2>Conditional speed ceilings</h2>
<p>These are upper bounds on speed magnitude, not reachable maxima. Use a column only when the route satisfies its assumptions by the selected wall. The speed is measured on the contact update after deceleration.</p>
<div class="grid"><label>Find a wall by number<input id="find" type="search" placeholder="All walls"></label>
<label>Crossing cap<select id="speed"><option>377</option><option>360</option></select></label></div>
<p id="count" class="hint"></p>
<div class="scroll"><table><thead><tr><th>Wall</th><th>Normal</th><th>Direct bound</th><th>Five cuts</th><th>Nine cuts</th></tr></thead><tbody id="walls"></tbody></table></div>
<p class="hint">Highlighted walls belong to the order above. Each bound counts the first movement across Z = 4067, assumes at least one unit of loss per subsequent movement, and permits up to 200 units of total extra travel. The endpoint must satisfy the mesh limits in the CSV. Direct assumes a crossing at X ≤ −5740. The other columns require the indicated road sections in order. Nine cuts generally cannot be assumed near 997.</p>
<a href="wall-caps.csv" download>Download all 606 rows as CSV</a></section>
</div><p class="hint">nim identified T11. Kieran developed the reference recordings. The finite searches are separate from the conditional Rocq results in PSS.Proofs.WallOrders.</p></main>
<script>
"use strict";
const rows=__WALLS__;
const el=id=>document.getElementById(id);
const wrap=x=>(x<<16)>>16;
const fmt=x=>x>0?"+"+x:String(x);
function orderOf(ids,h){
 const turns=[];
 for(const id of [...ids].reverse()){
   const n=rows[id][0],a=wrap(2*n-h),d=Math.abs(wrap(n-a));
   turns.unshift({id,n,a,h,d,ok:d<10922||d>21845});
   h=a;
 }
 return turns;
}
const groups=new Map();
for(const [id,[n]] of Object.entries(rows)){
 if(!groups.has(n))groups.set(n,[]);
 groups.get(n).push(id);
}
function turn(n,x){
 const d=Math.abs(wrap(n-x));
 return d>=10922&&d<=21845?null:wrap(2*n-x);
}
function search(a,b){
 const one=[],two=[];
 for(const [n,ids] of groups){
   const k=turn(n,a);
   if(k===null)continue;
   if(k===b)one.push(ids.join(" / "));
   for(const [m,next] of groups)
     if(turn(m,k)===b)two.push(ids.join(" / ")+" → "+next.join(" / ")+" (intermediate facing "+fmt(k)+")");
 }
 return {one,two};
}
function compare(){
 const args=["a","b"].map(k=>el(k).value.trim());
 const res=el("results");
 if(args.some(k=>!k||!Number.isInteger(Number(k))||Number(k)<-32768||Number(k)>32767)){
   res.innerHTML="<aside>Enter two signed 16-bit facings.</aside>";return;
 }
 const {one,two}=search(...args.map(Number));
 const line=(label,matches)=>"<p><b>"+label+" · "+matches.length+" groups</b></p>"+matches.map(s=>"<p>"+s+"</p>").join("");
 res.innerHTML=one.length||two.length?"<aside class='scroll'>"+line("One turn",one)+line("Two turns",two)+"</aside>":
   "<aside class='bad'>No one- or two-wall reflection gives this exact facing.</aside>";
}
for(const [name,a,b] of [["first",0,1130],["second",-32044,-7408],["known",-7408,-14242]]){
 el(name).onclick=()=>{el("a").value=String(a);el("b").value=String(b);compare()};
}
el("a").oninput=el("b").oninput=compare;
compare();
function draw(){
 const raw=el("order").value.trim(),target=el("yaw").value.trim();
 const ids=raw.split(/[\s,→]+/).map(Number), h=Number(target);
 const valid=raw && target && Number.isInteger(h) && h>=-32768 && h<=32767 && ids.length<=64 &&
    ids.every(i=>Number.isInteger(i) && Object.hasOwn(rows,i));
 const turns=valid?orderOf(ids,h):[],bad=turns.filter(t=>!t.ok);
 const msg=!valid?"Enter 1 to 64 known wall numbers and a facing from −32768 to 32767.":
   bad.length?"Glancing contact at "+bad.map(t=>t.id).join(", ")+". This order cannot give the requested exit using ordinary turns.":
   "Passes the angle test. Required first facing "+fmt(turns[0].a)+". Speed sign "+(ids.length%2?"reverses.":"is preserved.");
 el("verdict").innerHTML='<aside class="'+(!valid||bad.length?'bad':'')+'">'+msg+'</aside>';
 el("turns").innerHTML=turns.map(t=>'<tr class="'+(t.ok?'':'fail')+'">'+
   [t.id,fmt(t.n),fmt(t.a),fmt(t.h),t.d,t.ok?"Turn":"Glance"].map(x=>'<td>'+x+'</td>').join("")+'</tr>').join("");
 const f=el("find").value.trim(),base=el("speed").value==="360"?4:7;
 const keys=Object.keys(rows).filter(k=>k.includes(f));
 el("count").textContent=keys.length+" of 606 walls";
 el("walls").innerHTML=keys.map(k=>'<tr class="'+(ids.includes(+k)?'route':'')+'">'+
   [k,fmt(rows[k][0]),...rows[k].slice(base,base+3)].map(x=>'<td>'+x+'</td>').join("")+'</tr>').join("");
}
[["1054 1156 997 1205 1014 1201",20516],["1135 1009 1205 1014 1201 1191",-32044],
 ["1201 1191 1037 1189",-14048],["1189",-14242]].forEach(([ids,h],i)=>{
 el("example"+i).onclick=()=>{el("order").value=ids;el("yaw").value=String(h);draw()};
});
for(const id of ["order","yaw","find","speed"])el(id).oninput=draw;
draw();
__KERNEL__
const mesh=__MESH__, sines=__SINES__, records=__RECORDS__;
const planner = makePlanner(mesh,rows,sines,records);
const jpLive=false;
const controllerCases=__CASES__,controllerDemos=__DEMOS__;
const studies=__STUDIES__, studyResults=__STUDY_RESULTS__;
__INTERFACE__
</script></html>"""


if __name__ == "__main__":
    walls = read_table()
    OUT.mkdir(parents=True, exist_ok=True)
    with (OUT/"wall-caps.csv").open("w", newline="", encoding="utf8") as f:
        writer = csv.writer(f)
        writer.writerow(COLUMNS)
        writer.writerows([i, *r] for i, r in walls.items())
    mesh = read_mesh()
    if {k for k, t in mesh.items() if abs(t[1]) <= 0.01} != set(walls):
        raise ValueError("Mesh disagrees with Rocq wall inventory")
    for i, (_, lo, z0, z1, *_) in walls.items():
        v = mesh[i][4]
        if [min(p[0] for p in v)-100, min(p[2] for p in v)-100, max(p[2] for p in v)+100] != [lo, z0, z1]:
            raise ValueError(f"Mesh bounds disagree on {i}")
    studies = study_catalog()
    examples = cases()
    cache = OUT/"controller-demos.json"
    demos = json.loads(cache.read_text(encoding="utf8")) if cache.exists() else {}
    study_cache = OUT/"controller-studies.json"
    saved = json.loads(study_cache.read_text(encoding="utf8")) if study_cache.exists() else {}
    study_results = {key: item for key, item in saved.items()
                     if key in studies and item["query"] == studies[key]["query"]}
    # Only attach replay results whose input recipe still matches this version.
    demos = {key: record for key, record in demos.items()
             if key in examples and record["query"] == examples[key]["query"]}
    atlas = '<a href="wall-ranges/index.html">Facing and travel by wall · JP replays and turn limits</a>'
    links = [atlas] if (OUT/"wall-ranges/index.html").is_file() else []
    for part in ("bidirectional/expanded/index.html", "bidirectional/index.html"):
        if (OUT/part).is_file():
            links.append(f'<a href="{part}">Bidirectional search · turn windows and measured steering costs</a>')
            break
    page = PAGE.replace("__RANGES__", "<br>".join(links))
    for key, data in (("CASES", examples), ("DEMOS", demos),
                      ("STUDIES", studies), ("STUDY_RESULTS", study_results),
                      ("WALLS", walls), ("MESH", mesh), ("SINES", read_sines()),
                      ("RECORDS", json.loads((DOCS/"wall-checkpoints.json").read_text(encoding="utf8")))):
        page = page.replace(f"__{key}__", json.dumps(data, separators=(",", ":"), allow_nan=False).replace("<","\\u003c"))
    for key, files in (("KERNEL", ["wall-ground.js", "wall-events.js", "wall-search.js"]),
                       ("PLANNER", ["controller.html", "wall-events.html", "wall-search.html"]),
                       ("INTERFACE", ["wall-panel.js", "wall-events-panel.js", "controller-panel.js"])):
        page = page.replace(f"__{key}__", "\n".join((DOCS/f).read_text(encoding="utf8") for f in files))
    (OUT/"wall-orders.html").write_text(page, encoding="utf8")

    launcher = (DOCS/"start-wall-search.cmd").read_text(encoding="ascii")
    (OUT/"start-wall-search.cmd").write_bytes(launcher.replace("\n","\r\n").encode("ascii"))
    print(f"{len(walls)} walls, {len(demos)} JP examples and {len(study_results)} studies in {OUT}")
