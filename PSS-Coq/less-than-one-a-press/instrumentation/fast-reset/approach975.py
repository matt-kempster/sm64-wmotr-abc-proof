"""JP controller reachability at the lower face of the outer guardrail."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from math import hypot
import argparse
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import bidirectional_forward as fw
from controller_starts import tick, CENTER, B, Z, UP, MOVE
from controller_transitions import alternatives, MOTION

OUT = Path("build/pss-tyler/approach975")
RAIL = {975,976}
GOAL = {"pair","box","child","pickup"}


def save(name,obj):
    (OUT/(name+".json")).write_text(json.dumps(obj,separators=(",",":")),encoding="utf8")


def archive(data,r,pads,rows,name):
    opening = r["opening"]
    shared = data["openings"][opening]["pads"]
    held = r["held"]
    first = r["history"]["first"]
    assert first+len(pads)==rows[-1]["sample"]+1
    return dict(id="outer-"+name+("-held" if held else "-up"),source="982",held=held,
                controller=True,opening=opening,padSHA256=sha256(fw.encoded(shared+pads,held)).hexdigest(),
                history=dict(first=first,pads=pads),rows=rows,transitions=[],exited=False)


def distance(p):
    # XZ distance to the entire vertical strip, not the height-clipped triangle.
    x,z = p["x"]-1757,p["z"]+6338
    t = min(1.,max(0.,(423*x+714*z)/(423**2+714**2)))
    return hypot(x-423*t,z-714*t)


def info(p):
    return {k:p[k] for k in ("sample","x","y","z","yaw","speed","action","floor","turn","pushes","pad")}


def walk(movie,data,r):
    held = r["held"]
    side = "held" if held else "up"
    g,s = fw.restore(movie,r,3626)
    snap = g.save_state()
    fields = ["gMarioState."+k for k in ("action","faceAngle[1]","forwardVel","pos[0]","pos[1]","pos[2]")]
    reps = {}
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(snap)
            tick(g,(UP,x,y),held)
            tick(g,MOVE,held)
            assert not g.read("gMarioState.controller.buttonPressed") & 0x8000
            reps.setdefault(tuple(g.read(k) for k in fields),[x,y])
    print("release",side,len(reps),flush=True)
    out,stats,nearest,contacts = [], Counter(), {}, []
    before = r["history"]["pads"][:3627-r["history"]["first"]]
    for (act,h,v,a,b,c),(x,y) in reps.items():
        g.load_state(snap)
        suffix = [[UP,x,y],MOVE]+[CENTER]*(3738-3628)
        rows = []
        for p in fw.run_suffix(g,s,held,3627,suffix):
            rows.append(p)
            if p["sample"]>=3628 and abs(p["speed"])<225:
                break
        assert tuple(rows[1][k] for k in ("act","yaw","speed","x","y","z")) == (act,h,v,a,b,c)
        name = f"walk-{x+128:03}-{y+128:03}"
        item = archive(data,r,before+suffix[:len(rows)],rows,name)
        out.append(item)
        tags = set()
        for i,p in enumerate(rows[1:],1):
            prev = rows[i-1]
            tags.update(GOAL.intersection(p["events"]))
            for w in RAIL.intersection(p["pushes"]):
                tags.add("wall"+str(w))
                if prev["speed"]<0:
                    tags.add("negative"+str(w))
                if p["turn"]==w:
                    tags.add("turn"+str(w))
                contacts.append([name,w,info(prev),info(p)])
            if p["speed"]<0:
                d = distance(p)
                for tag,gate in (("all",True),("negative300",p["speed"]<=-300),
                                 ("negative318",p["speed"]<=-318),
                                 ("facing",-7589<=p["yaw"]<=-7574)):
                    if gate and (tag not in nearest or d<nearest[tag][0]):
                        nearest[tag] = d,name,info(p)
        stats.update(tags)
    save("walk-"+side,dict(reps=len(reps),stats=stats,contacts=contacts,nearest=nearest))
    print(side,len(out),stats,nearest,flush=True)
    return out


def approach(data,r,g,s,name,seq,last=3740):
    pads = list(seq)+[CENTER]*(last-3584-len(seq))
    rows = list(fw.run_suffix(g,s,r["held"],3585,pads))
    return archive(data,r,pads[:len(rows)],rows,name)


def sources():
    from controller_starts import _driver
    from front1191 import routes
    rec = routes()
    a = _driver()["S"]["paths"]()["close"].copy()
    a[3621-3585] = (0,-85,34)
    a[-2] = (UP,-38,-87)
    b = rec["high"][:]
    b[-2] = (UP,-27,-126)
    return {"air32418":a,"fast791":b,"bend41481":rec["repeat"]}


def air(movie,data,r):
    held = r["held"]
    side = "held" if held else "up"
    out = []
    g,s = fw.opening(movie,held,"982")
    route = approach(data,r,g,s,"air32418",sources()["air32418"])
    g,s = fw.restore(movie,route,3700)
    snap = g.save_state()
    base = route["rows"][3700-3585]
    assert (base["action"],base["yaw"],base["speed"])==("freefall",-9205,-279.95135498046875)
    observations = Counter()
    best = {}
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(snap)
            p = fw._step(g,s,held,3701,(0,x,y),base)
            observations[p["action"],p["yaw"],tuple(p["pushes"]),p["floor"]] += 1
            for key,score in (("speed",p["speed"]),("distance",distance(p)),("reverse",p["vx"])):
                if key not in best or score < best[key][0]:
                    best[key] = score,p
    for key,(_,p) in best.items():
        g,s = fw.opening(movie,held,"982")
        seq = route["history"]["pads"][:3701-3585]+[p["pad"]]
        saved = approach(data,r,g,s,"air-"+key,seq,3800)
        assert saved["rows"][3701-3585] == p
        out.append(saved)
    save("air-"+side,dict(observations=[[*k,v] for k,v in observations.items()],best=best))
    print("air",side,len(observations),observations.most_common(6),
          [(k,u,p["pad"]) for k,(u,p) in best.items()],flush=True)
    return out


def probes(movie,data,r):
    """Transition comparisons around both negative air lines and the fast ground passes."""
    out = []
    held = r["held"]
    side = "held" if held else "up"
    scripts = sources()
    scripts["walk77"] = r["history"]["pads"][:3627-3585] + [[UP,-51,-126],MOVE]
    scripts["walk79"] = r["history"]["pads"][:3627-3585] + [[UP,-49,-121],MOVE]
    scripts["original"] = r["history"]["pads"][:3629-3585]
    focuses = {"air32418":3701,"walk77":3702,"walk79":3702,"original":3713,
               "fast791":3673,"bend41481":3678}
    for name,seq in scripts.items():
        t = focuses[name]
        g,s = fw.opening(movie,held,"982")
        root = approach(data,r,g,s,name,seq,t+100)
        first = root["history"]["first"]
        material = {p["sample"]:p for p in root["rows"]}
        assert material[t]["speed"]<0 or name=="bend41481"
        if name in ("fast791","bend41481"):
            expected = (-317.3839416503906,1507) if name=="fast791" else (311.72174072265625,1513)
            assert (material[t]["speed"],material[t]["floor"])==expected
        else:
            assert material[t]["pushes"]==[974,975] and material[t]["action"]=="freefall"
        out.append(root)
        result = []
        for start in (t-2,t-1,t,t+1):
            g,s = fw.restore(movie,root,start-1)
            trial = g.save_state()
            choices = [("Original","unchanged",[]),*alternatives(CENTER)]
            if start==t:
                choices.extend([("Tap",label,[(b,0,0)]) for label,b in
                                (("Z",Z),("B",B),("B+Z",B|Z),("C-up",UP))])
                choices.extend([("Full stick",str((x,y)),[(0,x,y)])
                                for x in (-128,-96,-64,-32,0,32,64,96,127)
                                for y in (-128,-96,-64,-32,0,32,64,96,127)
                                if max(abs(x),abs(y))>=120])
            seen = {}
            for j,(family,label,pads) in enumerate(choices):
                g.load_state(trial)
                path = list(pads)+[CENTER]*(t+6-start-len(pads))
                rows = list(fw.run_suffix(g,s,held,start,path))
                assert rows and rows[-1]["sample"]==t+5
                key = tuple((p["x"],p["y"],p["z"],p["speed"],p["yaw"],p["act"],tuple(p["pushes"])) for p in rows)
                # Carry through the later fall for each tested input. Taps after the drop
                # can change the eventual landing even when the wall query is the same.
                rest = list(fw.run_suffix(g,s,held,t+6,[CENTER]*95))
                rows.extend(rest)
                taps = [info(p) for p in rows if RAIL.intersection(p["pushes"])]
                land = next((info(p) for p in rows if p["sample"]>t and "air" not in p["events"]),None)
                changes = [p["sample"] for p in rows if p["sample"] not in material or
                         any(p[k]!=material[p["sample"]][k] for k in (*MOTION,"act"))]
                events = [(p["sample"],p["events"]) for p in rows if GOAL.intersection(p["events"])]
                at = rows[t-start] if start<=t else material[t]
                rec = dict(start=start,index=j,family=family,label=label,choices=pads,at=info(at),
                           firstChanged=changes[0] if changes else None,taps=taps,land=land,events=events,
                           end=info(rows[-1]))
                if start==t and j==0:
                    g.load_state(trial)
                    tick(g,CENTER,held)
                    rec["pushLog"] = [dict(wall=s[g.address(f"sSurfacePool[{e['surface']}]")],
                            origin=e["from"],end=e["to"]) for e in g.frame_log() if e["type"]=="FLT_WALL_PUSH"]
                result.append(rec)
                if j and (events or any(976 in p["pushes"] for p in rows) or
                          (j<=34 and (key not in seen) and start in (t-1,t))):
                    seq = root["history"]["pads"][:start-first]+[p["pad"] for p in rows]
                    out.append(archive(data,r,seq,rows,f"{name}-{start}-{j}"))
                seen.setdefault(key,j)
        print(name,side,len(result),sum(x["firstChanged"] is not None for x in result),
              Counter((x["at"]["action"],tuple(x["at"]["pushes"])) for x in result).most_common(6),
              Counter((x["land"]["floor"] if x["land"] else None) for x in result),
              sum(bool(x["events"]) for x in result),flush=True)
        save(name+"-"+side,result)
    return out


def reverse(movie,data,r):
    """Try preserving the speed-sign reversal after B on the 975 contact."""
    from itertools import product
    held = r["held"]
    side = "held" if held else "up"
    seq = r["history"]["pads"][:3627-3585]+[[UP,-51,-126],MOVE]+[CENTER]*(3701-3628)
    routes = []
    result = {}
    for tag,button,x,y in (("free",0,-84,127),("dive",B,0,0),("aim",B,-84,127)):
        g,s = fw.opening(movie,held,"982")
        route = approach(data,r,g,s,tag,seq+[(button,x,y)],3802)
        routes.append(route)
        at = route["rows"][3702-3585]
        following = route["rows"][3703-3585]
        assert at["pushes"]==[974,975] and at["yaw"]==-9206
        item = dict(contact=at,after=following)
        result[tag] = item
        assert not any(GOAL.intersection(p["events"]) for p in route["rows"])
        if not button:
            assert at["speed"]==-279.2361755371094
            continue
        assert at["action"]=="backward air kb" and at["vx"]<0
        assert following["x"]>at["x"] and following["speed"]==-16
        g,s = fw.restore(movie,route,3702)
        cp = g.save_state()
        tested = 0
        for buttons in (0,Z,B,Z|B):
            for mask,dx,dy in product(range(64),(-120,0,120),(-120,0,120)):
                g.load_state(cp)
                pad = buttons|mask,dx,dy
                p = fw._step(g,s,held,3703,pad,at)
                assert all(p[k]==following[k] for k in (*MOTION,"act")), (tag,pad,p)
                tested += 1
        item["tested"] = tested
    save("reverse-"+side,result)
    print("reverse",side,[(k,v["contact"]["speed"],v["after"]["speed"],v.get("tested")) for k,v in result.items()])
    return routes


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("mode",choices=["walk","air","probes","reverse"])
    args = ap.parse_args()
    OUT.mkdir(parents=True,exist_ok=True)
    data = json.loads(fw.OUT.read_bytes())
    routes = []
    for side in ("held","up"):
        r = next(a for a in data["routes"] if a["id"]=="drop-2728-"+side)
        if args.mode=="walk":
            routes.extend(walk(args.movie,data,r))
        if args.mode=="air":
            routes.extend(air(args.movie,data,r))
        if args.mode=="probes":
            routes.extend(probes(args.movie,data,r))
        if args.mode=="reverse":
            routes.extend(reverse(args.movie,data,r))
    bundle = dict(schema=1,openings={k:v for k,v in data["openings"].items() if k.startswith("982-")},routes=routes)
    save(args.mode+"-new",bundle)
    fw.validate(args.movie,json.loads((OUT/(args.mode+"-new.json")).read_bytes()))
    print("validated",args.mode,len(routes),flush=True)


if __name__=="__main__":
    main()
