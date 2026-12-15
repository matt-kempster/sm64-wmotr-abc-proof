"""Controller trials for the gap near the shared endpoints of 1129 and 1136."""
import argparse
from collections import Counter
from pathlib import Path
import runpy

W = runpy.run_path(str(Path(__file__).resolve().parents[1]/"rear-walk/walk.py"))
S, E, ENTRY, N, wrap = (W[k] for k in ("S","E","ENTRY","N","wrap"))


def run(movie,held):
    g,_ = S["start"](movie,held)
    sticks = W["sticks"](g)
    def tick(p=N):
        S["tick"](g,p,held)
    def rd(k):
        return g.read("gMarioState."+k)

    def attempts():
        cam,face = rd("area.camera.yaw"),rd("faceAngle[1]")
        reps = {}
        for raw,xy in sticks.items():
            delta = wrap(raw+cam-face)
            h = wrap(face+min(2048,max(-2048,delta)))
            reps.setdefault(h,xy)
        return reps

    for pad in S["paths"]()["fast44"][:38]:
        tick(pad)
    start = g.save_state()
    for mode in ("ordinary","delayed"):
        g.load_state(start)
        if mode=="ordinary":
            for pad in S["paths"]()["fast44"][38:41]:
                tick(pad)
        cp = g.save_state()
        counts = Counter()
        best = None
        for h,(x,y) in attempts().items():
            g.load_state(cp)
            if mode=="ordinary":
                tick((8,x,y))
                n=3626
            else:
                tick((0,x,y))
                for _ in range(3):
                    tick((0,-128,-128))
                tick((8,-128,-128))
                n=3627
            facing = rd("faceAngle[1]")
            if rd("action")!=W["WALK"] or (mode=="ordinary" and facing!=h):
                counts["other"]+=1
                continue
            tick((0,0,-120))
            if rd("action")!=E["DECEL"]:
                if rd("action")==0x00840452:
                    counts["slide"]+=1
                    if facing<=-9188:
                        counts["slide at yaw <= -9188"]+=1
                else:
                    counts["other"]+=1
                continue
            px,py,pz = rd("pos")
            if not (-6869<=px<=-5845 and py>-4600 and pz<=4067 and rd("forwardVel")<-310):
                counts["miss"]+=1
                continue
            counts["cross"]+=1
            row = (rd("faceAngle[1]"),rd("forwardVel"),x,y,px,pz)
            best = row if best is None else min(row,best)
            for j in range(n+2,n+79):
                tick()
                assert not ENTRY["pair"](g)
                if any(w["surface"]+683 in (1135,1136,1139) for w in ENTRY["pushes"](g)):
                    counts["bend"]+=1
                    break
                if rd("action")!=E["DECEL"]:
                    print("exit",mode,x,y,j,hex(rd("action")),rd("pos"),rd("forwardVel"))
                    counts["exit"]+=1
                    break
                if rd("pos[2]")<=-4473:
                    counts["depth"]+=1
                    break
            else:
                counts["timeout"]+=1
        print(held,mode,counts,"lowest crossing yaw",best,flush=True)
        if mode=="ordinary":
            assert counts["cross"]==354


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    args = ap.parse_args()
    for held in (True,False):
        run(args.movie,held)
