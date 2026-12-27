"""JP experiments on the way to 1008. No Mario fields are supplied."""
import argparse
from collections import Counter
from hashlib import sha256
from math import hypot
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import bidirectional_forward as fw
from compareEven import PADS
from controller_starts import CENTER, MOVE, UP, B, tick
from controller_transitions import MOTION, alternatives

BASE=Path("build/pss-tyler")
OUT=BASE/"before1008"
V=317.2113037109375
YAW=-20470
KEYS=("x","y","z","speed","yaw","action","floor","sample","request","first","wall","pushes","vx","vz")
TAGS={"pair","box","child","pickup"}


def save(name,obj):
    (OUT/(name+".json")).write_text(json.dumps(obj,separators=(",",":"),allow_nan=False),encoding="utf8")


def thin(p):
    return {k:p[k] for k in KEYS}


def run_menu(movie):
    controls=json.loads((BASE/"escape758/new.json").read_bytes())
    controls["routes"]+=json.loads((BASE/"compareEven/new.json").read_bytes())["routes"]
    for held in (True,False):
        side="held" if held else "up"
        data=[]
        for route in ("paired-even-0","escape758-wide-1"):
            r=next(r for r in controls["routes"] if r["id"]==route+"-"+side)
            base={p["sample"]:p for p in r["rows"]}
            fixed=r["history"]["pads"]
            windows={}
            # Original line for every poll, wider line for the rear, first
            # reflection and the passage leading up to 1008.
            for n in range(3601,3654):
                if route.startswith("escape") and not (3605<=n<=3609 or 3635<=n<=3638 or n>=3646):
                    continue
                g,s=fw.restore(movie,r,n-1)
                snap=g.save_state()
                start=n-3585
                counter=Counter()
                for j,(family,label,seq) in enumerate(alternatives(fixed[start])):
                    g.load_state(snap)
                    path=seq+fixed[start+len(seq):]
                    prev=base[n-1]
                    tags=set()
                    events=[]
                    marks={}
                    for p in fw.run_suffix(g,s,held,n,path):
                        t=p["sample"]
                        if t<=3667:
                            if any(p[k]!=base[t][k] for k in MOTION):
                                tags.add("motion")
                                if t==3667:
                                    tags.add("changed67")
                                if abs(p["speed"])>=V and hypot(p["x"]-prev["x"],p["z"]-prev["z"])>=V:
                                    tags.add("fast")
                                    if p["yaw"]!=base[t]["yaw"]:
                                        tags.add("fastTurn")
                            if p["action"]!=base[t]["action"]:
                                tags.add("action")
                            if p["first"]!=base[t]["first"] or p["request"]!=base[t]["request"]:
                                tags.add("lock")
                            if p["yaw"]!=base[t]["yaw"]:
                                tags.add("yaw")
                            if t==3667:
                                if p["speed"]==V:
                                    tags.add("signed")
                                if abs(p["speed"])==V:
                                    tags.add("mag")
                                if p["yaw"]==YAW:
                                    tags.add("angle")
                        if t in (n,3608,3651,3652,3667):
                            marks[t]=thin(p)
                        if TAGS.intersection(p["events"]):
                            events.append((t,p["events"]))
                        if t>=3677 and not events:
                            break
                        prev=p
                    counter.update(["tests",*tags])
                    data.append(dict(route=r["id"],n=n,j=j,seq=seq,family=family,label=label,
                                     tags=sorted(tags),events=events,marks=marks))
                windows[n]=counter
            totals=sum(windows.values(),Counter())
            late={k:max(n for n,v in windows.items() if v[k]) for k in totals}
            print(route,side,totals,late,flush=True)
        save("menu-"+side,data)
        print("events",sum(bool(r["events"]) for r in data),flush=True)


def load(name):
    return json.loads((OUT/(name+".json")).read_bytes())


def early_starts(movie):
    """Take two earlier polls and buy back the extra steering costs in the air."""
    from controller_starts import begin
    from walk3605 import east
    from itertools import product
    from random import Random
    import runpy
    from bisect import bisect
    rng=Random(1622335)
    g,s,_=begin(movie,True,"charge-982")
    walk=runpy.run_path(str(HERE.parent/"rear-walk/walk.py"))
    sticks=walk["sticks"](g)
    wrap=walk["wrap"]
    angles=sorted(sticks)
    def aim(delta,mask):
        a=wrap(g.read("gMarioState.faceAngle[1]")+delta-g.read("gMarioState.area.camera.yaw"))
        i=bisect(angles,a)
        angle=min(angles[i-1],angles[i%len(angles)],key=lambda x:abs(wrap(x-a)))
        return mask,*sticks[angle]
    old=east()
    prior=old[:3599-3582]
    for pad in prior:
        tick(g,pad,True)
    anchor=g.save_state()
    speed=g.read("gMarioState.forwardVel")
    tables=[]
    for _ in range(3):
        cp=g.save_state()
        v=g.read("gMarioState.forwardVel")
        table={}
        for x,y in product(range(-128,128,5),repeat=2):
            g.load_state(cp)
            tick(g,(0,x,y),True)
            dv=g.read("gMarioState.forwardVel")-v
            table.setdefault(dv,(0,x,y))
        tables.append(list(table.items()))
        g.load_state(cp)
        tick(g,MOVE,True)
    # Each of w walking polls costs 1.100006. A standard deceleration update
    # costs 1. Use actual forward speed to decide if each trial qualifies.
    A,D,E=tables
    A=A[::9]
    E=dict(E)
    result={}
    count={}
    for w in range(1,10):
        goal=-V-63-w*0.100006103515625
        triples=[]
        for a,pa in A:
            for d,pd in D:
                pe=E.get(goal-speed-a-d)
                if pe:
                    triples.append([pa,pd,pe])
        rng.shuffle(triples)
        c=Counter(pairs=len(triples))
        for trip in triples[:18]:
            g.load_state(anchor)
            air=prior+trip+[CENTER]*3
            for pad in air[len(prior):]:
                tick(g,pad,True)
            if g.read("gMarioState.forwardVel")!=goal or g.read("gMarioState.pos[2]")!=6475:
                continue
            c["land"]+=1
            root=g.save_state()
            for j in range(32):
                g.load_state(root)
                planned=[]
                first=rng.randint(-2048,2048)
                for k in range(w-1):
                    delta=(first if not k else -8192) if j<16 else rng.choice([-8192,-8192,8192,rng.randint(-2048,2048)])
                    if j==0:
                        delta=-8192
                    pad=aim(delta,0)
                    planned.append(pad)
                    tick(g,pad,True)
                if w>1 and g.read("gMarioState.action")!=0x04000440:
                    continue
                ready=g.save_state()
                for d in (-8192,8192,rng.randint(-2048,2048),rng.randint(-2048,2048)):
                    g.load_state(ready)
                    u=aim(d,UP)
                    tick(g,u,True)
                    tick(g,MOVE,True)
                    p=fw.observe(g,s)
                    c["tried"]+=1
                    if p["action"]!="decelerating" or p["speed"]!=-V-62+w:
                        continue
                    c["exact"]+=1
                    if p["yaw"]!=0:
                        c["yaw"]+=1
                    state={k:p[k] for k in ("x","y","z","speed","yaw","floor")}
                    result.setdefault(tuple(state.values()),dict(seq=air+planned+[u,MOVE],state=state,
                                                                w=w,start=3605+w))
        print("walks",w,c,"unique",len(result),flush=True)
        count[w]=c
        save("early",list(result.values()))
        save("early-count",count)


def ground():
    import subprocess
    subprocess.run(["node","-e",JS,str(OUT),str(fw.DOCS)],check=True)


JS=r"""
const path=require("path"),fs=require("fs"),dir=path.resolve(process.argv[1]),docs=path.resolve(process.argv[2]);
const m=require(path.join(dir,"../bidirectional/expanded/model.json"));
const step=require(path.join(docs,"wall-ground.js"))(m.mesh,m.rows,m.sines);
const report={};
for(const key of ["old","early","lip"]){
 let data=[];
 if(key==="old")data=require(path.join(dir,"../escape758/starts.json")).concat(require(path.join(dir,"../escape758/wide-starts.json")));
 else if(fs.existsSync(path.join(dir,key+".json")))data=require(path.join(dir,key+".json"));
 else continue;
 const stats={},best={},angles={},approach=[];
 const inc=(d,k)=>d[k]=(d[k]||0)+1;
 for(let [i,r] of data.entries()){
  let p={...r.state},walls=[],push=false;
  for(let n=(r.start||3607+r.w)+1;n<=3718;n++){
   const before={...p},hits=[],t=step(p,hits);
   if(t<0)break;
   if(hits.includes(1008)){
    if(!push)approach.push({i,n,before,after:{...p},turn:t,hits});
    push=true;
   }
   if(t)walls.push(t);
   if(n===3667){
    inc(stats,"reached");
    if(Math.abs(p.speed)===317.2113037109375)inc(stats,"magnitude");
    if(p.speed===317.2113037109375){inc(stats,"exact");inc(angles,p.yaw);}
    if(push)inc(stats,"contact");
   }
   if(p.speed<=0)continue;
   const d=Math.hypot(p.x-1622.33544921875,Math.max(0,-5041.17431640625-p.z,p.z+5040.7373046875));
   const a=Math.abs(((p.yaw+20470)<<16)>>16);
   function rank(k,score){
     if(best[k]&&best[k].score<=score)return;
     best[k]={i,n,d,a,score,turns:walls.slice(),push,...p};
   }
   if(n===3667&&p.speed===317.2113037109375){
    rank("nearest",d);rank("angle",a);
    if(push){rank("touch",d);rank("touchAngle",a);inc(stats,"exactTouch");}
    if(walls.includes(1008)){rank("turn",d);inc(stats,"exactTurn");}
   }
   if(p.speed>=300){
     rank("fast",d);
     if(push)rank("fastTouch",d);
   }
   if(p.speed>=250&&p.x>0&&p.z < -4300){
     rank("shift",a);
     rank("close",d);
     if(push)rank("closeTouch",d);
   }
  }
 }
 report[key]={stats,best,angles,approach};
 console.log(key,stats,angles);
 for(let [k,t] of Object.entries(best))console.log(k,t.i,t.n,t.d,t.yaw,t.speed,t.turns.join(" "));
}
fs.writeFileSync(path.join(dir,"screen.json"),JSON.stringify(report));
"""


def lip(movie):
    import runpy
    old=runpy.run_path(str(HERE/"lip-timing.py"))
    front=old["A"]["FAST"]+[(0,*xy) for xy in old["WALK_PADS"]]
    assert len(front)==39
    g,s=fw.opening(movie,True,"982")
    for pad in front:
        tick(g,pad,True)
    snap=g.save_state()
    stick=old["W"]["sticks"](g)
    wrap=old["wrap"]
    candidates={}
    stats=Counter()
    for mask in (B|UP,B):
        for last in range(-100,101,8):
            kick=[(mask if not i else 0,*xy) for i,xy in enumerate(old["KICK_PADS"])]
            kick[-1]=(0,last,110)
            g.load_state(snap)
            for pad in kick+[CENTER]*3:
                tick(g,pad,True)
            p=fw.observe(g,s)
            if p["action"]!="freefall land":
                continue
            stats["land"]+=1
            aim={}
            for a,xy in stick.items():
                h=wrap(p["yaw"]+max(-2048,min(2048,wrap(a+p["cam"]-p["yaw"]))))
                if -1600<=h<=200:
                    aim.setdefault(h,xy)
            root=g.save_state()
            for xy in aim.values():
                g.load_state(root)
                tick(g,(UP,*xy),True)
                yaw=g.read("gMarioState.faceAngle[1]")
                tick(g,MOVE,True)
                stats["tests"]+=1
                if g.read("gMarioState.action")!=old["DECEL"]:
                    continue
                q=fw.observe(g,s)
                if q["yaw"]!=yaw or abs(q["speed"])<340:
                    continue
                stats["retained"]+=1
                state={k:q[k] for k in ("x","y","z","speed","yaw","floor")}
                inputs=front+kick+[CENTER]*3+[(UP,*xy),MOVE]
                assert 3584+len(inputs)==3639
                candidates.setdefault(tuple(state.values()),dict(seq=inputs,state=state,start=3639))
    print("lip",stats,"distinct",len(candidates),flush=True)
    save("lip",list(candidates.values()))
    save("lip-count",stats)

def read_starts():
    old=json.loads((BASE/"escape758/starts.json").read_bytes())
    ext=json.loads((BASE/"escape758/wide-starts.json").read_bytes())
    from escape758 import front_pads
    for wide,items in ((False,old),(True,ext)):
        for r in items:
            r["seq"]=front_pads(wide)+r["seq"]
    return {"old":old+ext,"early":load("early"),"lip":load("lip")}


def archive(movie):
    from controller_starts import begin
    import runpy
    starts=read_starts()
    screen=load("screen")
    west=runpy.run_path(str(HERE.parent/"skip-1008/verify.py"))["sequences"]()["west"]
    records=[]
    controls=[]
    bank=json.loads(fw.OUT.read_bytes())
    openings={}
    tests=[]
    for held in (True,False):
        side="held" if held else "up"
        name="982-"+side
        original=bank["openings"][name]
        # A new archive checkpoint through 3581, before either release.
        opening={**original,"pads":original["pads"][:-3]}
        openings[name]=opening
        g,s,_=begin(movie,held,"charge-982")
        root=g.save_state()
        for key in ("early","old","lip","west"):
            if key=="west":
                cases=[0]
            else:
                cases={q["i"] for q in screen[key]["best"].values()}
                if key=="early":
                    cases.update((752,869))
                cases=sorted(cases)
            for i in cases:
                a=west if key=="west" else starts[key][i]["seq"]
                seq=([] if key=="early" else original["pads"][-3:])+a
                seq=seq+[CENTER]*(3720-3581-len(seq))
                g.load_state(root)
                rows=list(fw.run_suffix(g,s,held,3582,seq))
                points={p["sample"]:p for p in rows}
                token=f"before1008-{key}-{i}-{side}"
                if key!="west" and (held or key!="lip"):
                    for ref in screen[key]["best"].values():
                        if ref["i"]!=i:
                            continue
                        p=points[ref["n"]]
                        assert all(p[k]==ref[k] for k in ("x","y","z","speed","yaw","floor")),(token,ref,p)
                pads=seq[:len(rows)]
                records.append(dict(id=token,held=held,source="982",controller=True,opening=name,
                                    history=dict(first=3582,pads=pads),rows=rows,transitions=[],
                                    padSHA256=sha256(fw.encoded(opening["pads"]+pads,held)).hexdigest(),
                                    exited=len(pads)<len(seq)))
                events=[(p["sample"],p["events"]) for p in rows if TAGS.intersection(p["events"])]
                controls.append(dict(route=token,events=events))
                windows=[]
                if key=="west":
                    windows=[3640,3641,3652,3653]
                elif key=="early" and i==549:
                    windows=[3637,3638,3652,3653,3654]
                elif key=="lip" and i==958 and held:
                    windows=[3638,3639,3667]
                    windows.extend(p["sample"] for p in rows if p["turn"]==1008)
                for n in windows:
                    g.load_state(root)
                    for pad in seq[:n-3582]:
                        tick(g,pad,held)
                    snap=g.save_state()
                    for j,(group,label,alt) in enumerate(alternatives(seq[n-3582])):
                        g.load_state(snap)
                        path=alt+seq[n-3582+len(alt):]
                        tags=set()
                        for p in fw.run_suffix(g,s,held,n,path):
                            t=p["sample"]
                            if t>max(n+4,3670) or t not in points:
                                break
                            if any(p[k]!=points[t][k] for k in MOTION):
                                tags.add("motion")
                            if p["yaw"]!=points[t]["yaw"]:
                                tags.add("yaw")
                            if p["action"]!=points[t]["action"]:
                                tags.add("action")
                            if TAGS.intersection(p["events"]):
                                tags.add("event")
                        tests.append(dict(route=token,n=n,index=j,family=group,label=label,tags=sorted(tags)))
        print("histories",len(records),"probes",len(tests),flush=True)
    save("new",dict(schema=1,openings=openings,routes=records))
    save("tests",tests)
    print("events",sum(bool(r["events"]) for r in controls),flush=True)
    # Verify serialized inputs without assuming the default 3584 checkpoint.
    raw=load("new")
    driver=fw._driver()["E"]
    for name,opening in raw["openings"].items():
        held=opening["held"]
        g=driver["STAGE"]["enter_slide"](held)
        for b,x,y in opening["pads"]:
            driver["advance"](g,held,(b|(0x8000 if held else 0),x,y))
        s={g.address(f"sSurfacePool[{i}]"):683+i+sum(i>=c for c in (968,970,972,974,1094))
             for i in range(1126)}
        root=g.save_state()
        for r in raw["routes"]:
            if r["opening"]!=name:
                continue
            g.load_state(root)
            observed=list(fw.run_suffix(g,s,held,3582,r["history"]["pads"]))
            assert observed==r["rows"],r["id"]
    print("replay verified",len(records),flush=True)

def exact_angle(movie):
    """Can we obtain the actual facing, even if the sign or timing is wrong?"""
    import runpy
    old=runpy.run_path(str(HERE/"lip-timing.py"))
    g,s=fw.opening(movie,True,"982")
    sticks=old["W"]["sticks"](g)
    wrap=old["wrap"]
    prefix=load("lip")[279]["seq"][:-6]
    assert len(prefix)==3633-3584
    for pad in prefix[:-1]:
        tick(g,pad,True)
    anchor=g.save_state()
    hits=[]
    from itertools import product
    for dx,mask in product(range(-90,30,3),(0,1,2,4,16)):
        g.load_state(anchor)
        first=(mask,dx,110)
        tick(g,first,True)
        before=g.save_state()
        for x in range(-90,-25,2):
            g.load_state(before)
            seg=[(0,x,110)]+[CENTER]*3
            for u in seg:
                tick(g,u,True)
            theta=wrap(-1040-g.read("gMarioState.area.camera.yaw"))
            if theta not in sticks:
                continue
            short=seg+[(UP,*sticks[theta]),MOVE]
            for u in short[-2:]:
                tick(g,u,True)
            if g.read("gMarioState.faceAngle[1]")!=-1040 or g.read("gMarioState.action")!=old["DECEL"]:
                continue
            seq=prefix[:-1]+[first]+short+[CENTER]*(3710-3639)
            for p in fw.run_suffix(g,s,True,3640,[CENTER]*(3710-3639)):
                if p["yaw"]==YAW:
                    hits.append(dict(seq=seq,first=thin(p),last=(dx,x)))
                    break
        if hits:
            break
    print("exact",len(hits),hits[0]["first"] if hits else None,flush=True)
    logs=[]
    tests=[]
    archive_data=dict(routes=[],schema=1,openings={})
    if hits:
        seq=hits[0]["seq"]
        for held in (True,False):
            g,s=fw.opening(movie,held,"982")
            rows=list(fw.run_suffix(g,s,held,3585,seq))
            print("exact angle",held,[(p["sample"],p["yaw"],p["speed"],p["turn"]) for p in rows
                                       if p["turn"] or 1008 in p["pushes"] or p["sample"] in (3624,3638,3667)],flush=True)
            logs.append(dict(held=held,seq=seq,rows=rows))
            assert not any(TAGS.intersection(p["events"]) for p in rows)
            side="held" if held else "up"
            key="982-"+side
            op=fw.prefix(movie,held,"982")
            archive_data["openings"][key]=op
            pads=seq[:len(rows)]
            archive_data["routes"].append(dict(id="lip-angle-1008-"+side,source="982",held=held,
                controller=True,opening=key,history=dict(first=3585,pads=pads),rows=rows,transitions=[],
                padSHA256=sha256(fw.encoded(op["pads"]+pads,held)).hexdigest(),exited=len(rows)<len(seq)))
            if not held:
                continue
            assert all(rows[t-3585]["yaw"]==YAW for t in range(3680,3684))
            for n in range(3680,3685):
                g,s=fw.opening(movie,held,"982")
                for u in seq[:n-3585]:
                    tick(g,u,held)
                root=g.save_state()
                for group,label,choice in alternatives(CENTER):
                    g.load_state(root)
                    actual=list(fw.run_suffix(g,s,held,n,choice+[CENTER]*(3688-n-len(choice)+1)))
                    changed=any(p[k]!=rows[p["sample"]-3585][k] for p in actual
                                for k in (*MOTION,"action"))
                    tests.append(dict(n=n,group=group,label=label,choice=choice,changed=changed))
    save("angle",logs)
    save("angle-tests",tests)
    save("angle-new",archive_data)
    fw.validate(movie,load("angle-new"))
    print("late changes",sum(t["changed"] for t in tests),"in",len(tests),"schedules")

if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("movie",type=Path)
    cli.add_argument("--mode",choices=("menu","early","ground","lip","verify","angle"),default="menu")
    args=cli.parse_args()
    OUT.mkdir(exist_ok=True,parents=True)
    if args.mode=="menu":
        run_menu(args.movie)
    elif args.mode=="early":
        early_starts(args.movie)
        ground()
    elif args.mode=="lip":
        lip(args.movie)
        ground()
    elif args.mode=="verify":
        ground()
        archive(args.movie)
    elif args.mode=="angle":
        exact_angle(args.movie)
    else:
        ground()
