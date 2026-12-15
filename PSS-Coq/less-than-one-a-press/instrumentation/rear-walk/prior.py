"""Vary the stick immediately before C-up, then check the actual returns."""
from collections import Counter
import argparse
from pathlib import Path
import runpy

R = runpy.run_path(str(Path(__file__).with_name("walk.py")))
S, E, ENTRY, N = (R[k] for k in ("S","E","ENTRY","N"))


def run(movie,held):
    g,floors = S["start"](movie,held)
    fast = S["paths"]()["fast44"]
    read = lambda k:g.read("gMarioState."+k)
    tick = lambda p=N:S["tick"](g,p,held)
    for pad in fast[:40]:
        tick(pad)
    cp = g.save_state()
    # Equal walking yaw can still produce different camera yaw.
    # Keep one example per observed key, with no claim of future equivalence.
    trials = {}
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(cp)
            tick((0,x,y))
            if read("action")!=R["WALK"]:
                continue
            key = (read("faceAngle[1]"),read("area.camera.yaw"),*read("pos"),
                   read("actionState"),read("actionArg"),read("forwardVel"),floors[read("floor")])
            trials.setdefault(key,(x,y))
    print("held",held,"3625 headings",len({k[0] for k in trials}),
          "with camera and contact",len(trials),flush=True)
    counts = Counter()
    best = {}
    seen = set()
    for key0,(x,y) in trials.items():
        g.load_state(cp)
        tick((0,x,y))
        state = g.save_state()
        for cu in (fast[41],(8,-34,-128),(8,-55,-122),(8,-26,-127),(8,-39,-128),(8,-27,-128)):
            g.load_state(state)
            tick(cu)
            tick(fast[42])
            px,py,pz = read("pos")
            if not (read("action")==E["DECEL"] and abs(read("forwardVel"))>=310
                    and -6869<=px<=-5845 and py>-4600 and pz<=4067):
                continue
            counts["mouth"]+=1
            yaw = read("faceAngle[1]")
            v = read("forwardVel")
            seen.add((px,py,pz,yaw,v,floors[read("floor")]))
            best["mouth"] = max(best.get("mouth",()),(abs(v),x,y,cu,yaw,px,pz))
            for n in range(3628,3801):
                before = v
                tick()
                if ENTRY["pair"](g):
                    raise AssertionError(("pair",held,n,x,y,cu,read("pos")))
                v = read("forwardVel")
                if read("action")!=E["DECEL"] or abs(v)<275:
                    break
                if v*before>=0:
                    continue
                wall = ENTRY["pushes"](g)[-1]["surface"]+683
                yaw = read("faceAngle[1]")
                if wall not in (1044,1186,1041,1189,1190):
                    continue
                keys = [str(wall)]
                if v>0 and wall==1186 and -32768<yaw<-16384:
                    keys.append("1186 decreasing XZ")
                if v>0 and wall in (1189,1190) and -16384<yaw<0:
                    keys.append("1189/90 decreasing X increasing Z")
                for key in keys:
                    counts[key]+=1
                    best[key] = max(best.get(key,()),(abs(v),x,y,cu,n,v,yaw,*read("pos")))
    print("held",held,"distinct mouth states",len(seen),counts)
    assert "1189/90 decreasing X increasing Z" in best
    for k in sorted(best):
        print(k,best[k])


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    args = ap.parse_args()
    for held in (True,False):
        run(args.movie,held)
