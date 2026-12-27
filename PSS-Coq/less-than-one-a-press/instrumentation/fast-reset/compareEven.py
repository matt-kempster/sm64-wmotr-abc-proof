"""JP check of paired 3602 and 3603 sticks on the even 1189 route."""
from pathlib import Path
import json
import csv
import sys
import runpy
import subprocess
from math import hypot
from hashlib import sha256
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import bidirectional_forward as fw
from controller_starts import tick, CENTER, UP
from controller_transitions import alternatives
OUT = Path("build/pss-tyler/compareEven")
OPT = HERE.parent/"even-1189"
PADS=[]
with (HERE.parent/"incoming-1189/inputs.csv").open() as f:
    for row in csv.DictReader(f):
        if row["route"]=="turn":
            PADS.extend([(int(row["buttons"]),int(row["x"]),int(row["y"]))]*int(row["count"]))
assert len(PADS)==24
PADS[17:19]=[(0,-75,-74),(0,11,-98)]
with (OPT/"finishes.csv").open() as f:
    GOALS = [(float(p["start_x"]),float(p["start_z"])) for p in csv.DictReader(f) if p["pickup"]]
assert len(GOALS)==255
V = -314.2113037109375

def save(name,obj):
    (OUT/(name+".json")).write_text(json.dumps(obj,separators=(",",":")),encoding="utf8")


def generate(movie):
    g,s=fw.opening(movie,True,"982")
    for pad in PADS[:17]:
        tick(g,pad,True)
    base=g.save_state()
    v=g.read("gMarioState.forwardVel")
    def lut():
        start=g.save_state()
        speed=g.read("gMarioState.forwardVel")
        table={}
        for x in range(-128,128,3):
            for y in range(-128,128,3):
                g.load_state(start)
                tick(g,(0,x,y),True)
                table.setdefault(g.read("gMarioState.forwardVel")-speed,(0,x,y))
        g.load_state(start)
        return table
    one=lut()
    tick(g,PADS[17],True)
    two=lut()
    pairs=[PADS[17:19]]
    for cost,a in one.items():
        b=two.get(-378.3113098144531-v-cost)
        if b is not None:
            pairs.append([a,b])
    print("pairs",len(pairs),flush=True)
    lookup=runpy.run_path(str(HERE.parent/"rear-walk/walk.py"))
    sticks=lookup["sticks"](g)
    wrap=lookup["wrap"]
    sources={}
    for a,b in pairs:
        g.load_state(base)
        for pad in (a,b,*PADS[19:22]):
            tick(g,pad,True)
        if g.read("gMarioState.forwardVel")!=-378.3113098144531:
            continue
        cp=g.save_state()
        cam=g.read("gMarioState.area.camera.yaw")
        face=g.read("gMarioState.faceAngle[1]")
        opts={}
        for angle,xy in sticks.items():
            h=wrap(face+min(2048,max(-2048,wrap(angle+cam-face))))
            opts.setdefault((h & 65535)>>4,(UP,*xy))
        for u in [PADS[22],*opts.values()]:
            g.load_state(cp)
            tick(g,u,True)
            tick(g,PADS[23],True)
            p=fw.observe(g,s)
            if p["action"]!="decelerating" or p["speed"]!=V-62:
                continue
            state={k:p[k] for k in ("x","y","z","speed","yaw","floor")}
            sources.setdefault(tuple(state.values()),dict(a=a,b=b,u=u,state=state))
    print("sources",len(sources),flush=True)
    save("starts",list(sources.values()))
    save("goals",GOALS)
    subprocess.run(["node","-e",JS,str(OUT),str(fw.DOCS)],check=True)


JS=r"""
const fs=require("fs"),path=require("path");
const dir=path.resolve(process.argv[1]),docs=path.resolve(process.argv[2]);
const data=require(path.join(dir,"starts.json")),goals=require(path.join(dir,"goals.json"));
const model=require(path.join(dir,"../bidirectional/expanded/model.json"));
const step=require(path.join(docs,"wall-ground.js"))(model.mesh,model.rows,model.sines);
const counts={},best={},angles={},accept=[],reached=[];
const inc=(o,k)=>o[k]=(o[k]||0)+1;
for(const [i,r] of data.entries()){
  let p={...r.state},turns=[],sequence=[];
  for(let n=3609;n<=3675;n++){
    const pushes=[],w=step(p,pushes);
    if(w<0){inc(counts,"stop"+w);break;}
    if(w)turns.push(w);
    sequence.push([p.x,p.y,p.z,p.speed,p.yaw,p.floor].join());
    if(n!==3670||p.speed!==-314.2113037109375)continue;
    inc(counts,"speed");
    const d=Math.min(...goals.map(([x,z])=>Math.hypot(p.x-x,p.z-z)));
    const offset=Math.hypot(p.x-1811.275390625,p.z+5657.0029296875);
    const a=Math.abs(((p.yaw+7554)<<16)>>16);
    function rank(k,score){
      if(best[k]&&best[k].score<=score)return;
      best[k]={i,d,a,offset,score,...p,turns:turns.slice()};
    }
    if(p.floor===1508 && d>1.12484)rank("different",d);
    rank("all",d); rank("shift",offset); rank("angle",a);
    if(p.floor===1508){
      reached.push(sequence);rank("later",-i);
      inc(angles,p.yaw);rank("floor",d);rank("angleFloor",a);
      if(d<1.124839)accept.push(i);
    }
    if(i===0)rank("original",d);
  }
}
const distinct=reached[0].map((v,k)=>new Set(reached.map(q=>q[k])).size);
console.log(counts,angles,best,accept.length,distinct);
fs.writeFileSync(path.join(dir,"screen.json"),JSON.stringify({counts,angles,best,accept,distinct}));
"""

def replay(movie):
    starts=json.loads((OUT/"starts.json").read_bytes())
    best=json.loads((OUT/"screen.json").read_bytes())["best"]
    tail=[]
    with (HERE.parent/"incoming-1189/finishes.csv").open() as f:
        for r in csv.DictReader(f):
            if r["route"]=="turn":
                tail.extend([(int(r["buttons"]),int(r["x"]),int(r["y"]))]*int(r["count"]))
    assert len(tail)==173
    logs=[]
    bank = json.loads(fw.OUT.read_bytes())
    extras=[]
    for k in sorted({p["i"] for p in best.values()}):
        a=starts[k]
        seq=PADS[:17]+[a["a"],a["b"]]+PADS[19:22]+[a["u"],PADS[23]]+[CENTER]*67+tail
        for held in (True,False):
            g,s=fw.opening(movie,held,"982")
            rows=list(fw.run_suffix(g,s,held,3585,seq))
            p=rows[3670-3585]
            expected=next(v for v in best.values() if v["i"]==k)
            assert all(p[h]==expected[h] for h in ("x","y","z","floor","speed","yaw"))
            side="held" if held else "up"
            opening=next(v["opening"] for v in bank["routes"] if v["id"]=="direct-14485-"+side)
            pads=seq[:len(rows)]
            extras.append(dict(id=f"paired-even-{k}-{side}",held=held,source="982",
                  opening=opening,controller=True,history=dict(first=3585,pads=pads),
                  padSHA256=sha256(fw.encoded(bank["openings"][opening]["pads"]+pads,held)).hexdigest(),
                  rows=rows,transitions=[],exited=len(rows)<len(seq)))
            print(k,held,p["x"],p["z"],p["yaw"],p["speed"],p["floor"],flush=True)
            for n in (3607,3608,3665,3669,3670):
                g,s=fw.opening(movie,held,"982")
                for pad in seq[:n-3585]:
                    tick(g,pad,held)
                root=g.save_state()
                for j,(family,label,choice) in enumerate([("Original","base",[]),*alternatives(seq[n-3585])]):
                    g.load_state(root)
                    track=[]
                    for q in fw.run_suffix(g,s,held,n,list(choice)+seq[n-3585+len(choice):]):
                        track.append(q)
                        if q["sample"]==3679 and not any("pair" in r["events"] for r in track):
                            break
                    point=next((r for r in track if r["sample"]==3670),None)
                    d=min(hypot(point["x"]-x,point["z"]-z) for x,z in GOALS) if point and point["speed"]==V else None
                    events=[(q["sample"],q["events"]) for q in track if {"pair","box","child","pickup"}.intersection(q["events"])]
                    logs.append(dict(i=k,held=held,start=n,choice=j,position=point,gap=d,events=events))
    save("results",logs)
    save("new",dict(schema=1,routes=extras,openings={k:v for k,v in bank["openings"].items() if v["source"]=="982"}))
    fw.validate(movie,json.loads((OUT/"new.json").read_bytes()))
    print("tested",len(logs),min(p["gap"] for p in logs if p["gap"] is not None),
          sum(bool(p["events"]) for p in logs))


if __name__=="__main__":
    OUT.mkdir(exist_ok=True,parents=True)
    if len(sys.argv)==2:
        generate(Path(sys.argv[1]))
    else:
        subprocess.run(["node","-e",JS,str(OUT),str(fw.DOCS)],check=True)
    replay(Path(sys.argv[1]))
