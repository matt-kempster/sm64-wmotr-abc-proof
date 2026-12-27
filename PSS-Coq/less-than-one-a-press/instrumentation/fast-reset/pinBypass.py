"""JP controller-only continuations around the 1541 return and upper approach."""
from collections import Counter
import argparse
import json
from math import hypot
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from controller_starts import B, CENTER, Z, _driver, tick
from controller_transitions import alternatives
from controller_observe import observe
from movement1512 import advance
from rory_arch import check_a
from rory_bounces import aim
import rory890, rory_approach, rory_access
from air_landing import air_sticks
OUT=Path("build/pss-tyler/pinBypass")
OUT.mkdir(exist_ok=True)
GOAL=(1480,-2786.16)

def paths():
    seen=set()
    def new(pads):
        key=tuple(sorted(pads.items()))
        if key in seen:
            return False
        seen.add(key)
        return True
    for name in rory890.CASES:
        pads,_,t,_=rory890.plan(name)
        if new(pads):
            yield "890-"+name,pads,t
    for name,_,pads,t in rory_access.cases():
        if new(pads):
            yield "road-"+name,pads,t
    for name,_,pads,t,_ in rory_approach.rows():
        if new(pads):
            yield name,pads,t

    from third_late import cases
    from third_end import CASES
    from drop_checks import plan
    for (batch,row),pads,_,_ in cases():
        if new(pads):
            yield f"1690-{batch}-{row}",pads,3739
    for batch,k,name,length,changes,t in CASES:
        _,pads=plan(dict(template=name,length=length,changes=changes,
                         final=(k//256-128,k%256-128)))
        if new(pads):
            yield f"894-{batch}",pads,t
    _,_,pads,t,_=next(rory_approach.rows())
    route={**pads,3602:(0,-23,-118)}
    if new(route):
        yield "1188-early",route,t
    route={**pads,3604:(0,8,0),3605:(0,-34,-128)}
    if new(route):
        yield "1188-close",route,3690

def options():
    yield "center",[],None
    for _,_,pads in alternatives(CENTER):
        yield "movement",pads,None
    for off in range(0,65536,4096):
        yield "stick",[],off
    for i in (1,3,6,9,12,18,24,30):
        for mask in (B,Z):
            yield "delayB" if mask==B else "delayZ",[CENTER]*i+[(mask,0,0)],None

def brief(p):
    return [p[k] for k in ("action","floor","x","y","z","speed","yaw","vx","vy","vz","pushes")]

def fast(movie,held):
    g,s=_driver()["S"]["start"](movie,held)
    root=g.save_state()
    stats=Counter()
    results={}
    best={}
    def add(name,metric,summary):
        if name not in best or metric>best[name][0]:
            best[name]=metric,summary
    for name,pads,t in paths():
        g.load_state(root)
        for n in range(3585,t+10):
            p=advance(g,s,pads.get(n,CENTER),held)
            check_a(g,held)
            if n>=t and p["action"]=="freefall":
                break
        assert p["action"]=="freefall",(name,p)
        ref=g.save_state()
        stats["starts"]+=1
        land=Counter()
        for k,(label,seq,off) in enumerate(options()):
            g.load_state(ref)
            hist=[]
            stats["trials"]+=1
            for i in range(1,66):
                pad=seq[i-1] if i<=len(seq) else aim(g,off) if off is not None else CENTER
                q=advance(g,s,pad,held)
                if q is None:
                    break
                check_a(g,held)
                hist.append(pad)
                if q["y"] < -4670:
                    break
                if q["action"]=="butt slide air":
                    stats["air slide polls"]+=1
                if any(e in q["events"] for e in ("box","child","pickup")):
                    stats["box events"]+=1
                if q["vx"]<0 and q["vz"]<0 and abs(q["speed"])>=150:
                    add("west_down",abs(q["speed"]),[name,k,n,i,hist[:],brief(q)])
                if "air" not in q["events"]:
                    land[(q["action"],q["floor"])]+=1
                    stats["nonair"]+=1
                    case=[name,k,label,n,i,hist[:],brief(q)]
                    add("speed",abs(q["speed"]),case)
                    add("height",q["y"],case)
                    add("floor "+str(q["floor"]),abs(q["speed"]),case)
                    if abs(q["speed"])>100:
                        stats["contact>100"]+=1
                        cp=g.save_state()
                        for j,offset in enumerate((None,0,16384,32768,49152)):
                            g.load_state(cp)
                            first=CENTER if offset is None else aim(g,offset)
                            for h,pad in enumerate([first,CENTER,CENTER]):
                                v=advance(g,s,pad,held)
                                if not v:
                                    break
                                check_a(g,held)
                                if v["action"]=="butt slide air":
                                    stats["postland slide"]+=1
                                    add("postland",abs(v["speed"]),case+[j,h,pad,brief(v)])
                                    break
                    break
            else:
                stats["timeout"]+=1
        results[name]=dict(drop=n,start=brief(p),landings=[[a,f,c] for (a,f),c in land.items()])
        print(name,n,brief(p),land,flush=True)
    print("fast",held,stats,{k:round(v[0],3) for k,v in best.items()},flush=True)
    (OUT/f"fast-{held}.json").write_text(json.dumps(dict(stats=stats,best=best,results=results),indent=2))

def early(movie,held):
    # Follow action transitions past the short selection window of west1193_rory.
    from west1193_rory import approach
    g,s,pads,cp,base=approach(movie,held)
    stats=Counter()
    best={}
    for t in range(3602,3612):
        menu=[seq for _,_,seq in alternatives(pads.get(t,CENTER))]
        menu += [[(pads.get(t,CENTER)[0],x,y)] for _,x,y in air_sticks()]
        assert len(menu)==95
        for k,seq in enumerate(menu):
            g.load_state(cp[t])
            stats["trials"]+=1
            flags=set()
            slow=0
            for n in range(t,3751):
                pad=seq[n-t] if n-t<len(seq) else pads.get(n,CENTER)
                tick(g,pad,held)
                check_a(g,held)
                speed=abs(g.read("gMarioState.forwardVel"))
                slow=slow+1 if speed<180 else 0
                if slow>=4:
                    flags.add("slow")
                    break
                x,y,z=g.read("gMarioState.pos")
                if n==3615:
                    o=observe(g,s)
                    flags.add("3615 "+o["action"])
                if y < -2060:
                    continue
                p=observe(g,s)
                if p["action"]=="freefall":
                    flags.add("high fall")
                if p["action"]=="butt slide air":
                    flags.add("high slide")
                if 1100<=x<=2500 and -3000<=z<=-1300 and y>=-2024:
                    flags.add("road")
                    markers=["fastest"]
                    if p["vz"]<0:
                        flags.add("down")
                        markers.append("down")
                        if p["vx"]<0:
                            flags.add("west down")
                            markers.append("west down")
                    if p["action"]!="decelerating":
                        flags.add("other")
                        markers.append("other")
                    if "air" in p["events"]:
                        flags.add("air")
                        markers.append("air")
                    for key in markers:
                        if key not in best or speed>best[key][0]:
                            best[key]=[speed,t,k,n,seq,brief(p)]
                    distance=hypot(x-GOAL[0],z-GOAL[1])
                    if "closest" not in best or distance<best["closest"][0]:
                        best["closest"]=[distance,t,k,n,seq,brief(p)]
            stats.update(flags)
        print("early",held,t,stats,flush=True)
    print("best",held,best,flush=True)
    (OUT/f"early-{held}.json").write_text(json.dumps(dict(stats=stats,best=best),indent=2))

def land(movie,held):
    # Check each floor's fastest first contact found in the real JP runs.
    best=json.loads((OUT/f"fast-{held}.json").read_text())["best"]
    g,s=_driver()["S"]["start"](movie,held)
    root=g.save_state()
    routes={name:pads for name,pads,_ in paths()}
    data={}
    for key,(_,record) in best.items():
        if not key.startswith("floor "):
            continue
        name,k,label,t,delta,air,expected=record
        g.load_state(root)
        for i in range(3585,t+1):
            tick(g,routes[name].get(i,CENTER),held)
            check_a(g,held)
        for pad in air:
            tick(g,pad,held)
            check_a(g,held)
        assert brief(observe(g,s))==expected
        start=g.save_state()
        menu=[seq for _,_,seq in alternatives(CENTER)]
        menu.extend([[pad] for pad in air_sticks()])
        menu.extend([[(B,x,y)] for _,x,y in air_sticks()])
        stats=Counter()
        launches=[]
        for j,seq in enumerate(menu):
            g.load_state(start)
            for i in range(5):
                pad=seq[i] if i<len(seq) else CENTER
                p=advance(g,s,pad,held)
                check_a(g,held)
                if not i:
                    stats["first "+p["action"]]+=1
                if p["action"]=="butt slide air":
                    launches.append([p["speed"],j,i,seq,brief(p)])
                    stats["launched"]+=1
                    break
                if i==4:
                    stats["five "+p["action"]]+=1
        out=data[key]=dict(stats=stats)
        if launches:
            row=max(launches)
            out["best"]=row
            g.load_state(start)
            for j in range(row[2]+1):
                seq=row[3]
                p=advance(g,s,seq[j] if j<len(seq) else CENTER,held)
                check_a(g,held)
            cp=g.save_state()
            for offset in (16384,-16384,0):
                g.load_state(cp)
                trace=[]
                for i in range(1,41):
                    pad=aim(g,offset)
                    p=advance(g,s,pad,held)
                    if not p:
                        break
                    check_a(g,held)
                    trace.append([pad,brief(p)])
                    if p["action"]!="butt slide air" or p["y"] < -4670:
                        break
                out[str(offset)]=trace
        print("land",held,key,stats,"peak",out.get("best"),flush=True)
    (OUT/f"land-{held}.json").write_text(json.dumps(data,indent=2))

def upper(movie,held):
    # Can Mario turn west of 894 by leaving the road a little earlier?
    from rory_downhill import E,A,UP
    g=E["STAGE"]["enter_slide"](held)
    s={g.address(f"sSurfacePool[{i}]"):683+i+sum(i>=c for c in (968,970,972,974,1094))
       for i in range(1126)}
    for n,(b,x,y) in E["inputs"](E["pads"](movie)[:479],held):
        tick(g,(b & ~A,x,y),held)
        check_a(g,held)
    assert n==479
    root=g.save_state()
    best={}
    stats=Counter()
    seen=set()
    def add(name,score,payload):
        if name not in best or score>best[name][0]:
            best[name]=[score,payload]
    for x in range(-120,-51,2):
        for y in (44,52,60,68,76):
            g.load_state(root)
            stats["starts"]+=1
            for n in range(480,502):
                tick(g,(B if n==480 else 0,x,y),held)
            cp=g.save_state()
            for u in (-110,-48,-12,0):
                stats["trials"]+=1
                g.load_state(cp)
                tick(g,(0,u,127),held)
                p=advance(g,s,(UP,0,0),held)
                if p["action"]!="braking":
                    continue
                key=p["x"],p["z"],p["yaw"]
                if key in seen:
                    continue
                seen.add(key)
                stats["brake"]+=1
                for n in range(504,555):
                    near=p["x"]<1515 and -2860<p["z"]<-1950
                    if near:
                        q=g.save_state()
                    p=advance(g,s,CENTER,held)
                    if near and (p["action"]=="freefall" or 894 in p["pushes"]):
                        g.load_state(q)
                        stats["edge"]+=1
                        for pad in list(air_sticks())[::4]:
                            g.load_state(q)
                            launch=(B,*pad[1:])
                            a=advance(g,s,launch,held)
                            check_a(g,held)
                            stats["releases"]+=1
                            if a["action"]!="butt slide air":
                                continue
                            stats["launch"]+=1
                            air=g.save_state()
                            for off in (-16384,0,16384):
                                g.load_state(air)
                                trace=[]
                                for i in range(1,18):
                                    ctrl=aim(g,off)
                                    r=advance(g,s,ctrl,held)
                                    check_a(g,held)
                                    trace.append([ctrl,brief(r)])
                                    if r["action"]!="butt slide air":
                                        break
                                case=[x,y,u,n,launch,brief(a),off,trace]
                                add("duration",i,case)
                                if i>=3:
                                    stats["steer2"]+=1
                                    add("steer2",a["speed"],case)
                                if any(v[1][2]<1405 and v[1][4]<-2810 and v[1][0]=="butt slide air" for v in trace):
                                    stats["outside"]+=1
                                    add("outside",a["speed"],case)
                        break
                    if p["action"]!="braking" or p["z"]<-2900:
                        break
    print("upper",held,stats,[(k,v[0],v[1][:7]) for k,v in best.items()],flush=True)
    (OUT/f"upper-{held}.json").write_text(json.dumps(dict(stats=stats,best=best),indent=2))

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("mode",choices=("fast","early","land","upper","falls"))
    a=ap.parse_args()
    for held in (True,False):
        if a.mode=="upper":
            upper(a.movie,held)
        if a.mode in ("fast","falls"):
            fast(a.movie,held)
        if a.mode=="early":
            early(a.movie,held)
        if a.mode in ("land","falls"):
            land(a.movie,held)
