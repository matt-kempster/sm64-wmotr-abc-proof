"""Vary the last three air sticks on the even-speed JP approach to wall 758."""
from collections import Counter
from hashlib import sha256
from itertools import product
from math import hypot
from pathlib import Path
import csv
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import bidirectional_forward as fw
from compareEven import PADS, GOALS, V
from controller_starts import UP, MOVE, CENTER, tick
from controller_transitions import alternatives
OUT=Path("build/pss-tyler/escape758")
GOAL=V-56
LAND=-378.3113098144531
WALKS=[(-42,-17),(-120,0),(120,0),(9,-31),(16,-74),(0,-120),(-25,-126),
       (13,-90),(19,-85),(-5,-120),(-12,-128),(-16,-128),(20,-128),(25,-128)]
KEYS=("x","y","z","speed","yaw","floor")


def save(name,obj):
    (OUT/(name+".json")).write_text(json.dumps(obj,separators=(",",":"),allow_nan=False),encoding="utf8")


def table(g):
    snap=g.save_state()
    speed=g.read("gMarioState.forwardVel")
    found={}
    for x,y in product(range(-128,128,3),range(-128,128,3)):
        g.load_state(snap)
        tick(g,(0,x,y),True)
        delta=g.read("gMarioState.forwardVel")-speed
        vx=g.read("gMarioState.vel[0]")
        if delta<=2:
            found[delta]=min(found.get(delta,(99,None)),(vx,(0,x,y)))
    g.load_state(snap)
    return found


def airsets(movie,wide=False):
    g,s=fw.opening(movie,True,"982")
    for pad in front_pads(wide):
        tick(g,pad,True)
    start=g.save_state()
    speed=g.read("gMarioState.forwardVel")
    tables=[]
    for pad in PADS[16:19]:
        tables.append(table(g))
        tick(g,pad,True)
    A,B,C=tables
    print("air tables",len(A),len(B),len(C),flush=True)
    results=[]
    for w in ([1] if wide else [1,2,3]):
        goal=LAND-(w-1)*0.100006103515625
        opts=[]
        for a,(vx,pa) in A.items():
            if goal-speed-a<1.69:
                continue
            for b,(vy,pb) in B.items():
                cand=C.get(goal-speed-a-b)
                if cand:
                    vz,pc=cand
                    opts.append((vx+vy+3.75*vz,pa,pb,pc))
        print("walks",w,"triples",len(opts),flush=True)
        picks=sorted(opts)
        choices=picks[:28]+picks[28::max(1,len(picks)//12)]+picks[-2:]
        for _,*trial in choices:
            g.load_state(start)
            for pad in trial+PADS[19:22]:
                tick(g,pad,True)
            p=fw.observe(g,s)
            if p["speed"]==goal:
                results.append((w,trial,p["x"]))
        print("verified",len(results),"west",min((x for i,_,x in results if i==w),default=None),flush=True)
    save("wide-air" if wide else "air",results)
    return results


def endings(w):
    for a in WALKS:
        if w==1:
            yield [(UP,*a),PADS[-1]]
        else:
            for b in WALKS:
                yield [(0,*a)]*(w-1)+[(UP,*b),MOVE]


def front_pads(wide):
    return PADS[:7]+[MOVE,MOVE]+PADS[9:16] if wide else PADS[:16]


def screen(movie,air,wide=False):
    g,s=fw.opening(movie,True,"982")
    for pad in front_pads(wide):
        tick(g,pad,True)
    start=g.save_state()
    fast={}
    counts=Counter()
    for w,a,_ in air:
        g.load_state(start)
        front=a+PADS[19:22]
        for pad in front:
            tick(g,pad,True)
        root=g.save_state()
        for seq in endings(w):
            g.load_state(root)
            for pad in seq:
                tick(g,pad,True)
            counts["tried"+str(w)]+=1
            p=fw.observe(g,s)
            if p["action"]!="decelerating" or p["speed"]!=GOAL-7+w:
                continue
            counts["release"+str(w)]+=1
            key=tuple(p[k] for k in KEYS)
            if key in fast:
                continue
            fast[key]=dict(w=w,seq=front+seq,state={k:p[k] for k in KEYS})
    save("wide-starts" if wide else "starts",list(fast.values()))
    print("release",counts,len(fast),flush=True)
    save("goals",GOALS)
    save("wide-counts" if wide else "counts",counts)


def suffix():
    tail=[]
    with (HERE.parent/"incoming-1189/finishes.csv").open() as f:
        for r in csv.DictReader(f):
            if r["route"]=="turn":
                tail.extend([(int(r["buttons"]),int(r["x"]),int(r["y"]))]*int(r["count"]))
    assert len(tail)==173
    return tail


def js(wide=False):
    import subprocess
    subprocess.run(["node","-e",JS,str(OUT),str(fw.DOCS),"wide-" if wide else "orig"],check=True)


JS=r"""
const path=require("path"),fs=require("fs"),dir=path.resolve(process.argv[1]),docs=path.resolve(process.argv[2]);
const pre=process.argv[3]==="orig"?"":process.argv[3];
const data=require(path.join(dir,pre+"starts.json")),goals=require(path.join(dir,"goals.json"));
const m=require(path.join(dir,"../bidirectional/expanded/model.json"));
const step=require(path.join(docs,"wall-ground.js"))(m.mesh,m.rows,m.sines);
const best={},stats={},angles={},diversity=[null,new Set(),new Set(),new Set()];
function inc(o,k){o[k]=(o[k]||0)+1;}
for(const [i,r] of data.entries()){
 let p={...r.state},turns=[],lip=null;
 const w=r.w;
 for(let n=3608+w;n<=3670;n++){
  let pushes=[];
  const t=step(p,pushes);
  if(t<0)break;
  if(t)turns.push(t);
  if(n===3614){
   lip={...p,pushes};
   diversity[w].add([p.x,p.y,p.z,p.yaw,p.speed].join());
   if(p.x < -5895)inc(stats,w+"west");
  }
  if(n!==3670||p.speed!==-314.2113037109375)continue;
  const d=Math.min(...goals.map(([x,z])=>Math.hypot(p.x-x,p.z-z)));
  const a=Math.abs(((p.yaw+7554)<<16)>>16);
  function rank(k,score){
    if(best[k]&&best[k].score<=score)return;
    best[k]={i,w,d,a,score,...p,turns,lip};
  }
  inc(stats,w+"speed");inc(angles,p.yaw);
  rank(w+"nearest",d);rank(w+"yaw",a);rank(w+"west",lip.x);
  if(lip.x < -5895)rank(w+"past758",d);
  if(lip.x !== -5895 || lip.z !== 3863.36328125){
   rank(w+"different",d);
   if(p.floor===1508){rank(w+"differentFloor",d);inc(stats,w+"newFloor");}
  }
  if(p.floor===1508)inc(stats,w+"floor");
 }
}
const output={best,stats,angles,unique:diversity.slice(1).map(s=>s.size)};
fs.writeFileSync(path.join(dir,pre+"screen.json"),JSON.stringify(output));
console.log(stats,angles,output.unique);
for(const [k,t] of Object.entries(best))console.log(k,t.i,t.yaw,t.floor,t.d,t.lip.x,t.lip.z);
"""
def replay(movie):
    bank=json.loads(fw.OUT.read_bytes())
    openings={k:v for k,v in bank["openings"].items() if v["source"]=="982"}
    histories=[]
    logs=[]
    for prefix in ("","wide-"):
        starts=json.loads((OUT/(prefix+"starts.json")).read_bytes())
        screen=json.loads((OUT/(prefix+"screen.json")).read_bytes())
        cases={v["i"]:v for v in screen["best"].values()}
        for i,expected in sorted(cases.items()):
            move=starts[i]["seq"]
            seq=front_pads(bool(prefix))+move
            seq += [CENTER]*(3675-3584-len(seq)) + suffix()
            for held in (True,False):
                side="held" if held else "up"
                token=f"escape758-{prefix}{i}-{side}"
                g,s=fw.opening(movie,held,"982")
                rows=list(fw.run_suffix(g,s,held,3585,seq))
                for n,check in ((3614,expected["lip"]),(3670,expected)):
                    p=rows[n-3585]
                    assert all(p[k]==check[k] for k in KEYS),(token,n,p,check)
                assert rows[3614-3585]["speed"]==GOAL
                pads=seq[:len(rows)]
                opening="982-"+side
                histories.append(dict(id=token,source="982",controller=True,held=held,
                    opening=opening,history=dict(first=3585,pads=pads),rows=rows,
                    padSHA256=sha256(fw.encoded(openings[opening]["pads"]+pads,held)).hexdigest(),
                    transitions=[],exited=len(rows)<len(seq)))
                print(token, rows[29]["x"],rows[29]["z"],rows[29]["pushes"],
                      rows[85]["yaw"],rows[85]["floor"],flush=True)
                # Include both an early walking choice and late attempts to turn.
                if i!=screen["best"]["1west"]["i"]:
                    continue
                for n in (3607,3608,3613,3614,3669,3670):
                    g,s=fw.opening(movie,held,"982")
                    for pad in seq[:n-3585]:
                        tick(g,pad,held)
                    root=g.save_state()
                    for j,(family,label,replacement) in enumerate(alternatives(seq[n-3585])):
                        g.load_state(root)
                        track=[]
                        for q in fw.run_suffix(g,s,held,n,replacement+seq[n-3585+len(replacement):]):
                            track.append(q)
                            if q["sample"]==3679 and not any("pair" in v["events"] for v in track):
                                break
                        p=next((q for q in track if q["sample"]==3670),None)
                        events=[(q["sample"],q["events"]) for q in track if
                                {"pair","box","child","pickup"}.intersection(q["events"])]
                        gap=min(hypot(p["x"]-x,p["z"]-z) for x,z in GOALS) if p and p["speed"]==V else None
                        logs.append(dict(route=token,sample=n,index=j,family=family,label=label,
                                         choice=replacement,events=events,at=p,gap=gap))
    save("new",dict(schema=1,openings=openings,routes=histories))
    save("trials",logs)
    fw.validate(movie,json.loads((OUT/"new.json").read_bytes()))
    print("verified",len(histories),"extra attempts",len(logs),"events",sum(bool(p["events"]) for p in logs),
          "minimum gap",min(p["gap"] for p in logs if p["gap"] is not None),flush=True)
    interval()


def interval():
    import subprocess
    subprocess.run(["node","-e",INTERVAL,str(OUT),str(fw.DOCS)],check=True)


INTERVAL=r"""
const path=require("path"),fs=require("fs"),dir=path.resolve(process.argv[1]),docs=path.resolve(process.argv[2]);
const goals=require(path.join(dir,"goals.json")),m=require(path.join(dir,"../bidirectional/expanded/model.json"));
const step=require(path.join(docs,"wall-ground.js"))(m.mesh,m.rows,m.sines);
const report={count:0,nearest:null,farthest:null,orders:{}};
for(let i=0;i<=28*2048;i++){
 const start=-5923+i/2048;
 let p={x:start,y:-4587,z:6098.7890625,speed:-376.2113037109375,yaw:0,floor:1794};
 const turns=[];
 for(let n=3609;n<=3670;n++){
  let w=step(p,[]);
  if(w<0)throw Error("early exit at "+start);
  if(n===3614 && (p.x!==start||p.y!==-4567.50048828125||p.z!==3863.36328125||
     p.speed!==-370.2113037109375||p.yaw!==0||p.floor!==782))throw Error("lip "+start);
  if(w)turns.push(w);
 }
 const d=Math.min(...goals.map(([x,z])=>Math.hypot(p.x-x,p.z-z)));
 if(!report.nearest||report.nearest.d>d)report.nearest={start,d,...p};
 if(!report.farthest||report.farthest.d<d)report.farthest={start,d,...p};
 if(p.floor!==1508||p.speed!==-314.2113037109375||p.yaw!==-24158)throw Error("check "+start);
 report.orders[turns]=(report.orders[turns]||0)+1;
 report.count++;
}
fs.writeFileSync(path.join(dir,"interval.json"),JSON.stringify(report));
console.log(report);
"""

if __name__=="__main__":
    movie=Path(sys.argv[1])
    OUT.mkdir(exist_ok=True,parents=True)
    if len(sys.argv)==2 or sys.argv[2]=="--wide":
        wide=len(sys.argv)>2
        screen(movie,airsets(movie,wide),wide)
        js(wide)
    elif sys.argv[2]=="--replay":
        replay(movie)
    else:
        raise SystemExit("Use no option, then --wide, then --replay.")
