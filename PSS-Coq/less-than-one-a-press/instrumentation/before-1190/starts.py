"""Enumerate each of two independent controller changes on route 30480."""
import argparse
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
V = runpy.run_path(str(HERE.parent/"air-1190/arrivals.py"))
S, E = V["S"], V["E"]


def generate(movie, out):
    pads = V["pads_for"](30480)
    g, floors = S["start"](movie,True)
    read = lambda k:g.read("gMarioState."+k)
    states = {}
    for t,p in enumerate(pads,3585):
        if t in (3621,3626):
            states[t] = g.save_state()
        S["tick"](g,p)
    assert t==3627 and read("forwardVel")==-361.6604919433594
    seen = set()
    with out.open("w") as f:
        for n in (3626,3621):
            count = 0
            for x,y in product(range(-128,128),repeat=2):
                g.load_state(states[n])
                S["tick"](g,(pads[n-3585][0],x,y))
                for p in pads[n+1-3585:]:
                    S["tick"](g,p)
                if read("action")!=E["DECEL"] or abs(read("forwardVel"))<314:
                    continue
                count += 1
                key = (*read("pos"),read("forwardVel"),read("faceAngle[1]"),floors[read("floor")])
                if key not in seen:
                    seen.add(key)
                    u,v = (x,y) if n==3626 else pads[-2][1:]
                    print(50000+len(seen),"30480",n,x,y,u,v,3627,*key,file=f)
            print(n,count,len(seen),flush=True)


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("out",type=Path)
    args = ap.parse_args()
    generate(args.movie,args.out)
