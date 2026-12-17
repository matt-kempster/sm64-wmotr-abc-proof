"""Earlier controller variations around the 6249 rear-wall approach."""
from collections import Counter
from itertools import product
from math import pi,sin,cos
from pathlib import Path
import argparse
import runpy

HERE = Path(__file__).resolve().parent
C = runpy.run_path(str(HERE/"early1194-controls.py"))
S,N = C["S"],C["N"]


def collect(movie,out):
    g,floors = S["start"](movie,True)
    r = lambda k:g.read("gMarioState."+k)
    def tick(p):
        S["tick"](g,p,True)
    for pad in C["inputs"]()[:19]:
        tick(pad)
    assert r("forwardVel")==-381.657135009765625 and r("action")==S["E"]["LAND"]
    roots = {}
    for k in range(3604,3611):
        roots[k] = g.save_state()
        tick(N)

    # Use the same two following inputs on every branch.
    seen = set()
    sticks = sorted({(round(h*cos(i*pi/32)),round(h*sin(i*pi/32)))
                      for i,h in product(range(64),(16,48,120))} | {(0,0),(8,-29)})
    totals = Counter()
    headings = Counter()
    with out.open("w") as fp:
        for first,cp in roots.items():
            before = len(seen)
            for b,(x,y) in product((8,0x2008,0x4008,0x6008),sticks):
                g.load_state(cp)
                for k,p in enumerate(((b,x,y),(0,0,-120),N),first):
                    tick(p)
                    speed = r("forwardVel")
                    if r("action")==S["E"]["DECEL"] and abs(speed)>=330 and r("input")&16:
                        key = (*r("pos"),speed,r("faceAngle[1]"),floors[r("floor")])
                        totals["qualifying"] += 1
                        if key not in seen:
                            seen.add(key)
                            headings[key[-2]]+=1
                            print(first,b,x,y,k,*key,file=fp)
                        break
                else:
                    totals[hex(r("action")),abs(speed)>=330] += 1
            print(first,"new",len(seen)-before,flush=True)
    print("trials",len(roots)*4*len(sticks),"counts",totals)
    print("states",len(seen),"facings",len(headings),headings.most_common(15))

    # Densify the first walking update, with and without an intervening kick.
    K = runpy.run_path(str(HERE.parent/"fast-reset/kick-return.py"))
    g.load_state(roots[3607])
    face,cam = r("faceAngle[1]"),r("area.camera.yaw")
    reps = {max(-2048,min(2048,K["wrap"](h+cam-face))):xy
            for h,xy in K["W"]["sticks"](g).items()}
    counts = Counter()
    with out.open("a") as fp:
        def save(x,y,delay,which,k,kind):
            counts[kind+" trials"] += 1
            if r("action")!=S["E"]["DECEL"] or r("forwardVel")>=-345 or not r("input")&16:
                return
            key = (*r("pos"),r("forwardVel"),r("faceAngle[1]"),floors[r("floor")])
            if key not in seen:
                counts[kind+" added"] += 1
                seen.add(key)
                print(delay,which,x,y,k,*key,file=fp)

        for x,y in reps.values():
            g.load_state(roots[3607])
            tick((8,x,y))
            tick((0,0,-120))
            save(x,y,3607,8,3608,"walk")
            if not K["prepare"](g,roots[3607],(x,y)):
                continue
            counts["kick land"] += 1
            land = g.save_state()
            for i,xy in enumerate(K["STICKS"]):
                g.load_state(land)
                for delay in range(6):
                    if r("pos[2]")<=4067 or r("forwardVel")>=-350:
                        break
                    cp = g.save_state()
                    tick((8,*xy))
                    tick((0,0,-120))
                    save(x,y,delay,i,3623+delay,"kick")
                    g.load_state(cp)
                    tick((0,*xy))
                    if r("action")!=K["G"]["WALK"]:
                        break
    print("representatives",len(reps),"counts",counts,"total",len(seen))

if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("movie",type=Path)
    p.add_argument("out",type=Path)
    args = p.parse_args()
    collect(args.movie,args.out)
