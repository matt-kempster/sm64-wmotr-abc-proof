"""JP controller branches from the downhill approach to Rory's corner."""
import argparse
from collections import Counter
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from rory_arch import E,A,check_a
from rory_bounces import aim
from controller_starts import tick,CENTER,UP,B,Z
from movement1512 import advance

OUT=Path("build/pss-tyler/early544")


def enter(movie,held,base=461):
    g=E["STAGE"]["enter_slide"](held)
    s={g.address(f"sSurfacePool[{i}]"):683+i+sum(i>=c for c in (968,970,972,974,1094))
       for i in range(1126)}
    pads={n:(b&~A,x,y) for n,(b,x,y) in E["inputs"](E["pads"](movie)[:535],held)}
    for n in range(min(pads),base+1):
        tick(g,pads[n],held)
        check_a(g,held)
    return g,s,pads


AIR="butt slide air"


def step(g,s,held,pad):
    p=advance(g,s,pad,held)
    assert p is not None
    check_a(g,held)
    return p


def scan(g,s,held):
    root=g.save_state()
    hist=Counter()
    records={}
    for dive in range(-25,-14):
        g.load_state(root)
        for _ in range(18):
            step(g,s,held,(0,dive,127))
        on_dive=g.save_state()
        for roll in range(-24,121,6):
            g.load_state(on_dive)
            for n in range(480,502):
                p=step(g,s,held,(B if n==480 else 0,roll,127))
            hist["rollouts"]+=1
            if p["action"]!="freefall land stop" or p["speed"]<94:
                continue
            hist["landings"]+=1
            step(g,s,held,(0,0,-120))
            step(g,s,held,(UP,0,0))
            for n in range(504,526):
                start=g.save_state()
                p=step(g,s,held,CENTER)
                if p["action"]!="braking" or p["z"] < -2760:
                    break
            if p["action"]!="freefall" or p["z"] > -1760:
                continue
            hist["edges"]+=1
            for release in (-120,-60,-20,0,20,50,90,120):
                g.load_state(start)
                a=step(g,s,held,(B,release,127))
                if a["action"]!=AIR or 894 in a["pushes"]:
                    continue
                hist["launches"]+=1
                launch=g.save_state()
                for turn in (-16384,-12288,-8192,-4096,0,4096,8192,12288,16384):
                    hist["air paths"]+=1
                    g.load_state(launch)
                    for m in range(n+1,n+15):
                        q=step(g,s,held,aim(g,turn))
                        if q["action"]!=AIR or 894 in q["pushes"]:
                            break
                        if q["z"]>=-2810:
                            continue
                        if q["x"]<1405:
                            key="outside"
                        elif q["floor"]==1584:
                            key="road"
                        else:
                            break
                        hist[key]+=1
                        candidate=(q["speed"],dive,roll,n,release,turn,m,q["x"],q["y"],q["z"],a["speed"])
                        if key not in records or records[key][0]<q["speed"]:
                            records[key]=candidate
                            print(held,key,candidate,flush=True)
                        break
    print(held,hist,records,flush=True)
    return dict(records=records,counts=hist)


def faster(g,s,held):
    root=g.save_state()
    hist=Counter()
    best={}
    for early in range(-24,20,2):
        g.load_state(root)
        for _ in range(9):
            step(g,s,held,(0,early,127))
        fork=g.save_state()
        for late in range(-100,-8):
            g.load_state(fork)
            for _ in range(9):
                step(g,s,held,(0,late,127))
            hist["dives"]+=1
            if not -32500<=g.read("gMarioState.faceAngle[1]")<=-31500:
                continue
            hist["rollouts"]+=1
            for i in range(480,502):
                p=step(g,s,held,(B if i==480 else 0,0,127))
            if p["action"]!="freefall land stop" or p["speed"]<103:
                continue
            step(g,s,held,(0,0,-120))
            step(g,s,held,(UP,0,0))
            for i in range(504,526):
                p=step(g,s,held,CENTER)
                if p["action"]!="braking" or p["z"] < -2760:
                    break
            if p["action"]!="freefall" or p["z"]>-1800:
                continue
            hist["edges"]+=1
            key="late edge" if p["z"]<-2330 else "early edge"
            val=(p["speed"],early,late,i,p["x"],p["z"],p["yaw"])
            if key not in best or best[key]<val:
                best[key]=val
                print(held,key,val,flush=True)
    print(held,hist,best)
    return dict(entries=best,counts=hist)


def prefix(n, early, late):
    if n < 480:
        return (0, early if n <= 470 else late, 127)
    if n < 502:
        return (B if n == 480 else 0, 0, 127)
    if n == 502:
        return (0, 0, -120)
    if n == 503:
        return (UP, 0, 0)
    return CENTER


def replay(g, s, held, pads):
    root=g.save_state()
    traces={}
    # Dive sticks, B poll, B stick X, relative aim, first poll past Z -2810.
    for name,early,late,n,x,rel,end in (
            ("outside",16,-46,519,-120,8192,524),
            ("road",-24,-10,522,84,-7168,523),
            ("road2",-24,-9,522,12,-14336,523),
            ("single",-17,-17,521,0,-16384,523),
            ("crouch",0,0,526,0,16384,532)):
        g.load_state(root)
        trace=[]
        for i in range(462,545):
            if i > n:
                pad=aim(g, rel if i <= end else 0)
            elif name=="crouch":
                if i < 480:
                    pad=pads[i]
                elif i < 502:
                    pad=(B if i==480 else 0,-120,44)
                else:
                    pad=(Z if i==502 else 0,-32,127)
            else:
                pad=prefix(i,early,late) if i<n else (B,x,127)
            p=step(g,s,held,pad)
            trace.append(dict(sample=i,pad=pad,**p))
            if i==501:
                assert p["action"]=="freefall land stop"
                if name=="road":
                    landed=g.save_state()
                    walk=step(g,s,held,(0,-110,127))
                    print("walk control",held,walk["action"],walk["speed"],walk["yaw"])
                    assert walk["action"]=="walking" and walk["speed"]==48
                    g.load_state(landed)
            if i==502:
                assert p["action"]==("crouch slide" if name=="crouch" else "turning around")
            if i==503 and name!="crouch":
                assert p["action"]=="braking"
            if n<=i<=end:
                assert p["action"]==AIR and 894 not in p["pushes"]
            if i==end:
                assert p["z"]<-2810
                if name in ("outside","crouch"):
                    assert p["x"]<1405
                else:
                    assert p["floor"]==1584
                print(held,name,i,p["speed"],p["x"],p["y"],p["z"],p["yaw"],flush=True)
            if i>end and p["action"]!=AIR:
                break
        if name == "road":
            assert trace[531-462]["floor"] == 1584 and trace[531-462]["vy"] == 18
            assert trace[-1]["sample"] == 544 and trace[-1]["speed"] > 121
        traces[name]=trace
    return traces


def best(g,s,held,root,early,late,i):
    g.load_state(root)
    for n in range(462,i):
        step(g,s,held,prefix(n,early,late))
    shot=g.save_state()
    best={}
    for x in range(-120,121,12):
        g.load_state(shot)
        p=step(g,s,held,(B,x,127))
        if p["action"]!=AIR or 894 in p["pushes"]:
            continue
        air=g.save_state()
        for r in range(-16384,16385,1024):
            g.load_state(air)
            for m in range(i+1,i+13):
                q=step(g,s,held,aim(g,r))
                if q["action"]!=AIR or 894 in q["pushes"]:
                    break
                if q["z"]<-2810:
                    key="outside" if q["x"]<1405 else "road" if q["floor"]==1584 else "?"
                    val=(q["speed"],x,r,m,q["x"],q["z"],p["speed"])
                    if key not in best or val>best[key]:
                        best[key]=val
                    break
    print(held,early,late,i,best,flush=True)
    return best


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("movie",type=Path)
    parser.add_argument("--search",action="store_true",help="Repeat both finite input grids.")
    args=parser.parse_args()
    OUT.mkdir(parents=True,exist_ok=True)
    for held in (True,False):
        g,s,pads=enter(args.movie,held)
        root=g.save_state()
        result=dict(traces=replay(g,s,held,pads))
        if args.search:
            g.load_state(root)
            result["constant"]=scan(g,s,held)
            g.load_state(root)
            result["split"]=faster(g,s,held)
            result["release"]=[best(g,s,held,root,*params) for params in (
                (16,-46,519),(-24,-10,522),(-24,-9,522),(-12,-21,523))]
        file=OUT/("replay-held.json" if held else "replay-up.json")
        file.write_text(json.dumps(result,indent=2),encoding="utf-8")
