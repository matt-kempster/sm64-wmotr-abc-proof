"""Aim at the exact 1189 speed with JP controller sticks and check the return.

Kieran supplied the opening and nim identified T11. All in-course controls
are raw pads with A held throughout or up throughout. No state is supplied.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from math import hypot
from pathlib import Path
import runpy
import sys
import subprocess

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import bidirectional_forward as fw
from bidirectional_verify import finish
from controller_starts import CENTER, MOVE, UP, tick
from controller_transitions import alternatives, MOTION
from front1191 import routes

OUT = Path("build/pss-tyler/exit1507")
BASE = routes()["direct"]
SPEED = 315.6427001953125
TARGET = (1903.3892822265625, -5795.29638671875)
HITS = {"pair", "box", "child", "pickup"}
LAND = {-384.1427307128906:5, -384.24273681640625:6}


def write(name, obj):
    (OUT/(name+".json")).write_text(json.dumps(obj,separators=(",",":")),encoding="utf8")


def landing(movie, held):
    """Census on the final freefall poll. Keep the speed exact in binary32."""
    g, s = fw.opening(movie,held,"982")
    for pad in BASE[:18]:
        tick(g,pad,held)
    before = g.save_state()
    found = []
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(before)
            tick(g,(0,x,y),held)
            v = g.read("gMarioState.forwardVel")
            if v in LAND:
                assert not g.read("gMarioState.controller.buttonPressed") & 0x8000
                found.append([LAND[v],x,y,v])
    print("exact landing sticks", held, Counter(p[0] for p in found), flush=True)
    write("land-"+("held" if held else "up"),found)
    return found


def generate(movie):
    # Vary the exact-speed release, then rank the ordinary ground projections.
    # Both A histories are replayed in JP for the selected candidates.
    found = landing(movie,True)
    assert found == landing(movie,False)
    g,s = fw.opening(movie,True,"982")
    held = True
    lookup = runpy.run_path(str(HERE.parent/"rear-walk/walk.py"))
    sticks = lookup["sticks"](g)
    wrap = lookup["wrap"]
    walk = lookup["WALK"]
    for pad in BASE[:18]:
        tick(g,pad,held)
    before = g.save_state()
    trials = Counter()
    releases = {}
    # Group air sticks by landing motion surviving through 3606.
    starts = {}
    for n,x,y,v in found:
        g.load_state(before)
        prefix = [(0,x,y)] + BASE[19:22]
        for pad in prefix:
            tick(g,pad,held)
        assert g.read("gMarioState.forwardVel") == v
        key = (n,*g.read("gMarioState.pos"),*g.read("gMarioState.vel"))
        starts.setdefault(key, prefix)
    print("landing groups",len(starts),flush=True)
    # Include full negative turns, then walks that start less obliquely.
    for (n,*_), prefix in starts.items():
        g.load_state(before)
        for pad in prefix:
            tick(g,pad,held)
        base = g.save_state()
        for j in range(9):
            g.load_state(base)
            path = []
            for k in range(n-1):
                pad = (0,-120,-45)
                if j and k==0:
                    pad = (0,-32+7*j,-120)
                if j>5 and k==1:
                    pad = (0,-53+6*(j-6),-110)
                tick(g,pad,held)
                path.append(pad)
            if g.read("gMarioState.action") != walk:
                continue
            opt = {}
            face = g.read("gMarioState.faceAngle[1]")
            cam = g.read("gMarioState.area.camera.yaw")
            for a,xy in sticks.items():
                h = wrap(face+min(2048,max(-2048,wrap(a+cam-face))))
                opt.setdefault((h & 65535) >> 4, xy)
            start = g.save_state()
            for x,y in opt.values():
                trials["attempts"] += 1
                g.load_state(start)
                u = (UP,x,y)
                tick(g,u,held)
                if g.read("gMarioState.action") != walk:
                    continue
                tick(g,MOVE,held)
                assert not g.read("gMarioState.controller.buttonPressed") & 0x8000
                p = fw.observe(g,s)
                if p["action"]!="decelerating" or p["speed"]!=-(SPEED+3674-(3607+n)):
                    continue
                trials["speed"] += 1
                fields = ("x","y","z","speed","yaw","floor")
                state = {k:p[k] for k in fields}
                key = tuple(state.values())
                releases.setdefault(key,dict(sample=3607+n, state=state,
                       pads=BASE[:18]+prefix+path+[u,MOVE]))
        print("walk",n,prefix[0],trials,len(releases),flush=True)
    write("starts",list(releases.values()))


SCREEN = r"""
const fs=require('fs'),path=require('path');
const dir=process.argv[1], docs=path.resolve(process.argv[2]);
const model=require(path.resolve(dir,'../bidirectional/expanded/model.json'));
const step=require(path.join(docs,'wall-ground.js'))(model.mesh,model.rows,model.sines);
const starts=require(path.resolve(dir,'starts.json'));
const goal=model.exit;
const stats={},best={},wallCounts={},speeds={},angles={};
const inc=(o,k)=>o[k]=(o[k]||0)+1;
for(const [id,r] of starts.entries()){
  const p={...r.state},turns=[];
  for(let sample=r.sample+1;sample<=3704;sample++){
    const pushed=[],turn=step(p,pushed);
    inc(stats,'steps');
    if(turn<0){inc(stats,'stop'+turn);break;}
    if(turn)turns.push(turn);
    const d=Math.hypot(p.x-goal.x,p.z-goal.z);
    const a=Math.abs(((p.yaw-goal.yaw)<<16)>>16);
    const rank=(key,score)=>{
      if(best[key]&&best[key].score<=score)return;
      best[key]={id,sample,score,d,a,turns:turns.slice(),...p,pushed};
    };
    if(pushed.includes(1189))inc(stats,'push');
    if(turn===1189&&p.speed>0){
      inc(stats,'turn'); inc(angles,p.yaw);inc(speeds,sample);
      rank('turnSpeed',-p.speed);rank('turnGap',d);rank('turnYaw',a);
    }
    if(turn===1041&&p.speed<0){
      inc(stats,'feed');rank('feed',Math.hypot(p.x-1366.55,p.z+5119.72));
    }
    if(sample===3674){
      inc(stats,'arrived'); inc(wallCounts,turns.join('-'));
      if(p.speed===goal.speed){
        inc(stats,'sign');rank('positive',d);
        if(p.floor===1507){
          inc(stats,'floor');rank('positive1507',d);rank('angle1507',a);
        }
      }else rank("negative",d);
      if(pushed.includes(1189))rank('push',d);
      if(p.floor===1507)rank('floor',d);
      if(p.speed===goal.speed&&p.yaw===goal.yaw)rank('yaw',d);
    }
  }
}
const result={count:starts.length,stats,best,wallCounts,speeds,angles};
fs.writeFileSync(path.resolve(dir,'screen.json'),JSON.stringify(result));
console.log(result.count,stats,speeds,angles);
for(const [k,v] of Object.entries(best))console.log(k,v.id,v.sample,v.d,v.speed,v.yaw,v.floor,v.turns.join('-'));
"""


def replay(movie, compare, paired_inputs=False):
    bank = json.loads(fw.OUT.read_bytes())
    prefix = "pair-" if paired_inputs else ""
    starts = json.loads((OUT/(prefix+"starts.json")).read_bytes())
    screen = json.loads((OUT/(prefix+"screen.json")).read_bytes())
    selected = {v["id"] for v in screen["best"].values()}
    if not paired_inputs:
        selected.update((0,1501,1859))
    selected = sorted(selected)
    parent = screen["best"]["turnGap" if paired_inputs else "negative"]["id"]
    end = screen["best"]["turnGap"]["sample"] if paired_inputs else 3674
    results, saved = [], []
    for held in (True,False):
        label = "held" if held else "up"
        root = next(p for p in bank["routes"] if p["id"]=="direct-14485-"+label)
        opening = bank["openings"][root["opening"]]["pads"]
        def keep(name, seq, rows):
            pads = list(seq[:len(rows)])
            saved.append(dict(id=prefix+"cost1507-"+str(name)+"-"+label,source="982",held=held,
            controller=True,opening=root["opening"],padSHA256=sha256(fw.encoded(opening+pads,held)).hexdigest(),
            history=dict(first=3585,pads=pads), rows=rows, transitions=[], exited=len(rows)<len(seq)))
        for i in selected:
            entry = starts[i]
            release = entry["sample"]
            g,s = fw.opening(movie,held,"982")
            seq = entry["pads"]+[CENTER]*(3704-release)
            rows = list(fw.run_suffix(g,s,held,3585,seq))
            actual = {p["sample"]:p for p in rows}
            for label2,v in screen["best"].items():
                if v["id"]==i:
                    p = actual[v["sample"]]
                    assert all(p[k]==v[k] for k in ("x","y","z","speed","yaw","floor")), (label2,p,v)
            keep(i,seq,rows)
            p = actual[3674]
            print(label,i,subset(p),flush=True)
            if not compare or i!=parent:
                continue
            tests = {3603,3606,3607,release-2,release-1,release,release+1,3669,3670,3671,3673,3674}
            if paired_inputs:
                tests.update({3677,3680,3683,3687,3688,3689,3690,3691})
            tests = sorted(tests)
            g,s = fw.opening(movie,held,"982")
            snaps = {}
            for n in range(3585,end+1):
                if n in tests:
                    snaps[n]=g.save_state()
                tick(g,seq[n-3585],held)
            for n in tests:
                for j,(family,side,pads) in enumerate([("Original","base",[]),*alternatives(seq[n-3585])]):
                    g.load_state(snaps[n])
                    path = seq[:]
                    path[n-3585:n-3585+len(pads)] = pads
                    remain = max(0,n+len(pads)-(end+1))
                    path[end-3584+remain:] = list(finish("exit1189"))[remain:]
                    track = []
                    for point in fw.run_suffix(g,s,held,n,path[n-3585:]):
                        track.append(point)
                        # Keep each high-speed candidate through the launch check.
                        # End a failed attempt eight polls after the target if the T11 pair was absent.
                        if point["sample"]==end+8 and not any("pair" in p["events"] for p in track):
                            break
                    at = next((p for p in track if p["sample"]==end),None)
                    turns = [(p["sample"],p["turn"]) for p in track if p["turn"]]
                    tags = [(p["sample"],p["events"]) for p in track if HITS.intersection(p["events"])]
                    match = hit(at)
                    changed = at is None or any(at[k]!=actual[end][k] for k in MOTION+("act",))
                    if tags or match:
                        keep(f"{i}-{n}-{j}",path,rows[:n-3585]+track)
                    results.append(dict(route=i,held=held,start=n,choice=j,family=family,
                        side=side,pads=pads,changed=changed,hit=match,turns=turns,
                        endpoint=subset(at),events=tags))
    if compare:
        write(prefix+"trials",results)
    data = dict(schema=1,openings={k:v for k,v in bank["openings"].items() if v["source"]=="982"},routes=saved)
    write(prefix+"new",data)
    fw.validate(movie,json.loads((OUT/(prefix+"new.json")).read_bytes()))
    print("Validated",len(saved),"routes",len(results),"tests")
    for held in (True,False):
        part = [p for p in results if p["held"]==held]
        print(held,Counter(r["start"] for r in part if r["changed"]),
            sum(r["hit"] for r in part),sum(bool(r["events"]) for r in part))


def subset(p):
    if p is None:
        return None
    return {k:p[k] for k in ("sample","x","y","z","speed","yaw","floor","action","turn","pushes")}


def hit(p):
    return bool(p and p["turn"]==1189 and p["speed"]==SPEED and p["yaw"]==-14322 and
                p["floor"]==1507 and p["action"]=="decelerating" and
                hypot(p["x"]-TARGET[0],p["z"]-TARGET[1])<=.5 and abs(p["y"]+2252.484375)<=1)


def paired(movie):
    """Match measured changes on two air polls, then replay each matching pair."""
    g,s = fw.opening(movie,True,"982")
    for pad in BASE[:17]:
        tick(g,pad,True)
    base = g.save_state()
    before = g.read("gMarioState.forwardVel")
    lut = {}
    for x in range(-128,128,4):
        for y in range(-128,128,4):
            g.load_state(base)
            tick(g,(0,x,y),True)
            lut.setdefault(g.read("gMarioState.forwardVel")-before,(0,x,y))
    g.load_state(base)
    tick(g,BASE[17],True)
    late = g.save_state()
    mid = g.read("gMarioState.forwardVel")
    other = {}
    for x in range(-128,128,4):
        for y in range(-128,128,4):
            g.load_state(late)
            tick(g,(0,x,y),True)
            other.setdefault(g.read("gMarioState.forwardVel")-mid,(0,x,y))
    # Pick each desired landing speed by inverting the existing walking cost.
    from struct import pack, unpack
    def f(v):
        return unpack("f",pack("f",v))[0]
    releases = {}
    freq = Counter()
    select = {}
    for n in range(1,7):
        speed = -(SPEED+68-n)
        for _ in range(n):
            speed=f(speed-f(1.1))
        for delta, p in lut.items():
            q=other.get(speed-before-delta)
            if q is None:
                continue
            g.load_state(base)
            for pad in (p,q,*BASE[19:22]):
                tick(g,pad,True)
            if g.read("gMarioState.forwardVel")!=speed or g.read("gMarioState.pos[2]")!=6475:
                continue
            freq[n]+=1
            select.setdefault(n,[]).append((p,q))
    print("paired landing counts",freq,flush=True)
    written = Counter()
    for n,paths in select.items():
        for p,q in paths[:6]:
            for j in range(1 if n==1 else 8):
                g.load_state(base)
                path = [p,q,*BASE[19:22]]
                if n>=2:
                    path.append((0,-75+18*j,-120))
                path.extend([(0,-120,-45)]*max(0,n-2))
                for pad in path:
                    tick(g,pad,True)
                snap=g.save_state()
                for x in range(-128,128,4):
                    g.load_state(snap)
                    u=(UP,x,-120)
                    tick(g,u,True)
                    tick(g,MOVE,True)
                    assert not g.read("gMarioState.controller.buttonPressed") & 0x8000
                    p0=fw.observe(g,s)
                    if p0["action"]!="decelerating" or p0["speed"]!=-(SPEED+3674-(3607+n)):
                        continue
                    state = {k:p0[k] for k in ("x","y","z","speed","yaw","floor")}
                    key = tuple(state.values())
                    if key in releases:
                        continue
                    releases[key]=dict(sample=3607+n,state=state,pads=BASE[:17]+path+[u,MOVE])
                    written[n]+=1
        print("paired starts",written,flush=True)
    write("pair-starts",list(releases.values()))
    subprocess.run(["node","-e",SCREEN.replace("starts.json","pair-starts.json").replace("screen.json","pair-screen.json"),str(OUT),str(fw.DOCS)],check=True)


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True,parents=True)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    parser.add_argument("mode",choices=("generate","export","compare","paired","pair-compare","pair-export"))
    a = parser.parse_args()
    if a.mode=="generate":
        generate(a.movie)
        subprocess.run(["node","-e",SCREEN,str(OUT),str(fw.DOCS)],check=True)
    elif a.mode=="paired":
        paired(a.movie)
    else:
        replay(a.movie,a.mode.endswith("compare"),a.mode.startswith("pair-"))
