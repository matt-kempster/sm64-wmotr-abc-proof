"""Controller changes before the fork. See fork3638.md for assumptions."""
import argparse
from pathlib import Path
import runpy
from collections import Counter
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import bidirectional_forward as fw
from controller_transitions import alternatives, MOTION

P = Path(__file__).resolve().parents[1]
road = runpy.run_path(str(P/"skip-1008/budget.py"))
pads = road["R"]["sequences"]()["fork"]
TARGET = 325.2113037109375
PT = (2223,-4064)


def at(n):
    return pads[n-3585] if n-3585 < len(pads) else fw.CENTER


def margin(q):
    x,z,v = q["x"],q["z"],abs(q["speed"])
    assert x < -465 and v >= TARGET
    need = road["BEND"]["shortest"]((x,z),PT)
    if x < -2003:
        need = max(need,-2003-x+float(road["length"](PT,6)))
    return road["BEND"]["budget"](v,int(v-TARGET))-need


def compare(movie):
    g,s = fw.opening(movie,True,"982")
    early = g.save_state()
    for label,stick in [("fork",(13,-47)),("1135",(-128,-128))]:
        g.load_state(early)
        cps,base = {},{}
        for n in range(3585,3655):
            if 3609<=n<=3649:
                cps[n] = g.save_state()
            pad = (8,*stick) if n==3607 else at(n)
            q = next(fw.run_suffix(g,s,True,n,[pad]))
            base[n] = q
            if n in (3614,3637,3638,3648,3649,3652) and q["x"] < -465:
                print(label,n,q["x"],q["z"],q["speed"],q["yaw"],q["pushes"],margin(q))
        if label=="fork":
            assert margin(base[3637])>0>margin(base[3638])
        else:
            assert all(margin(base[n])>0 for n in range(3637,3649))
            assert margin(base[3649])<0
        changes = Counter()
        starts = list(range(3634,3639)) if label=="fork" else list(range(3634,3650))
        for n in starts:
            # Camera pulse, then a movement sequence, then center.
            for button in (0,1,2,4,8,16,17,18,20,24):
                for family,key,path in alternatives(fw.CENTER):
                    g.load_state(cps[n])
                    seq = [(button,0,0)] + path + [fw.CENTER]*(5-len(path))
                    trial = list(fw.run_suffix(g,s,True,n,seq))
                    assert len(trial)==6
                    changes["trials"] += 1
                    for kind,keys in [("motion",MOTION),("camera",("cam","mode")),
                                      ("action",("action",)),("yaw",("yaw",))]:
                        if any(any(r[k]!=base[r["sample"]][k] for k in keys) for r in trial):
                            changes[kind] += 1
        print(label,changes,flush=True)

    # Earlier influence through the landing. Keep every grid point.
    g.load_state(early)
    for n in range(3585,3603):
        next(fw.run_suffix(g,s,True,n,[at(n)]))
    snap = g.save_state()
    groups = Counter()
    best = None
    for x in range(-128,128,7):
        for y in range(-128,128,7):
            g.load_state(snap)
            for n in range(3603,3650):
                b,i,j = (0,x,y) if n==3603 else (8,-128,-128) if n==3607 else at(n)
                assert not b&32768
                road["E"]["advance"](g,True,(b|32768,i,j))
                if n==3608 and abs(g.read("gMarioState.forwardVel"))<378:
                    break
                if n==3638:
                    yaw = g.read("gMarioState.faceAngle[1]")
            else:
                q = fw.observe(g,s)
                groups[yaw,q["yaw"]] += 1
                if abs(q["speed"])>=TARGET:
                    candidate = (margin(q),x,y,q["speed"],q["x"],q["z"])
                    best = max(best,candidate) if best else candidate
    print("landing grid",groups,best)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    compare(parser.parse_args().movie)
