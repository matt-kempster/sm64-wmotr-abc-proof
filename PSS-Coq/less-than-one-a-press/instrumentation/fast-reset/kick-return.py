"""Controller-only jump kick, another C-up press on the walk, then a return."""
from pathlib import Path
from math import cos, sin, tau
from random import Random
from collections import Counter
import argparse
import runpy

HERE = Path(__file__).resolve().parent
G = runpy.run_path(str(HERE/"other-actions.py"))
S, W, N, wrap = (G[k] for k in ("S","W","N","wrap"))
STICKS = [(0,127), (-127,0), (127,0), (0,-127)]
CASES = [
    (307,(-19,-127),4,0,3700,(1338.847656,-5718.319824,294.922485,14494)),
    (309,(-19,-127),1,1,3689,(1219.526123,-5861.233887,306.222504,23410)),
    (1163,(8,-60),0,3,3679,(95.797455,-6502.159180,316.330475,21564)),
]


def prepare(g, before, raw):
    g.load_state(before)
    tick = lambda pad=N: S["tick"](g,pad,True)
    r = lambda k:g.read("gMarioState."+k)
    tick((0,*raw))
    a = r("faceAngle[1]")
    for j in range(11):
        theta = tau*(a+32768-r("area.camera.yaw"))/65536
        tick((0x4008 if j==0 else 0,round(112*sin(theta)),round(-112*cos(theta))))
    if r("action")!=G["LAND"]:
        return False
    for _ in range(3):
        tick()
    if r("action")!=G["LAND"] or r("pos[2]")<=4067 or r("forwardVel")>=-352:
        return False
    assert not g.read("gCameraMovementFlags")&0x2000 and not r("input")&16
    return True


def replay(movie):
    g, floors = S["start"](movie,True)
    r = lambda k:g.read("gMarioState."+k)
    for pad in S["paths"]()["fast44"][:22]:
        S["tick"](g,pad,True)
    cp = g.save_state()
    for row,raw,delay,i,end,expected in CASES:
        assert prepare(g,cp,raw)
        turns = []
        for n in range(3622,end+1):
            pad = (8 if n==3622+delay else 0,*STICKS[i]) if n<=3622+delay else (
                (0,0,-120) if n==3623+delay else N)
            old = r("forwardVel")
            S["tick"](g,pad,True)
            walls = [e["surface"]+683 for e in S["ENTRY"]["pushes"](g)]
            assert not any(a==903 and b in (1034,1038) for a,b in zip(walls,walls[1:]))
            if n>=3623+delay:
                assert r("action")==G["DECEL"]
                if walls and old*r("forwardVel")<0:
                    turns.append((n,walls[-1]))
        actual = r("pos[0]"),r("pos[2]"),r("forwardVel"),r("faceAngle[1]")
        print(row,turns,n,actual)
        assert all(abs(x-y)<0.001 for x,y in zip(actual,expected))

    # Nearest row in the separate varied-walk batch.
    assert prepare(g,cp,(-20,-114))
    for n in range(3622,3690):
        pad = {3622:(0,-127,91),3623:(8,-14,115),3624:(0,0,-120)}.get(n,N)
        S["tick"](g,pad,True)
        if n>=3624:
            assert r("action")==G["DECEL"]
        if n==3688:
            assert S["ENTRY"]["pushes"](g)[-1]["surface"]+683==1038
    assert (r("pos[0]"),r("pos[2]"),r("forwardVel"),r("faceAngle[1]"))==(
        1219.63720703125,-5861.17431640625,306.2236022949219,23410)


def screen(movie,out):
    g,floors = S["start"](movie,True)
    r = lambda k:g.read("gMarioState."+k)
    tick = lambda pad=N:S["tick"](g,pad,True)
    fast = S["paths"]()["fast44"]
    sticks = W["sticks"](g)
    prev = 3584
    counts = Counter()
    seen = set()
    with out.open("w") as f:
        for n in (3607,3623):
            for pad in fast[prev-3584:n-3585]:
                tick(pad)
            prev = n-1
            before = g.save_state()
            a,cam = r("faceAngle[1]"),r("area.camera.yaw")
            reps = {max(-2048,min(2048,wrap(h+cam-a))):xy for h,xy in sticks.items()}
            print(n,a,cam,len(reps),flush=True)
            for raw in reps.values():
                if not prepare(g,before,raw):
                    continue
                counts[(n,"land")] += 1
                land = g.save_state()
                for i,xy in enumerate(STICKS):
                    g.load_state(land)
                    for delay in range(6):
                        if r("pos[2]")<=4067 or r("forwardVel")>=-350:
                            break
                        cp = g.save_state()
                        tick((8,*xy))
                        tick((0,0,-120))
                        counts[(n,"starts")] += 1
                        if r("action")==G["DECEL"] and r("forwardVel")<-345:
                            state = (*r("pos"),r("forwardVel"),r("faceAngle[1]"),floors[r("floor")])
                            if state not in seen:
                                seen.add(state)
                                counts[(n,"saved")] += 1
                                print(len(seen),"kick",n,*raw,delay,i,n+16+delay,*state,file=f)
                        g.load_state(cp)
                        tick((0,*xy))
                        if r("action")!=G["WALK"]:
                            break
            f.flush()
            g.load_state(before)
    print(counts)


def vary_walk(movie,out):
    """One to four independently aimed walk updates after the first kick."""
    g,floors = S["start"](movie,True)
    r = lambda k:g.read("gMarioState."+k)
    tick = lambda p=N:S["tick"](g,p,True)
    for pad in S["paths"]()["fast44"][:22]:
        tick(pad)
    before = g.save_state()
    a,cam = r("faceAngle[1]"),r("area.camera.yaw")
    angles = W["sticks"](g)
    reps = {max(-2048,min(2048,wrap(h+cam-a))):xy for h,xy in angles.items()}
    rng = Random(11843674)
    sticks = list(angles.values())
    seen = set()
    count = 0
    with out.open("w") as f:
        for raw in reps.values():
            if not prepare(g,before,raw):
                continue
            land = g.save_state()
            for j in range(96):
                g.load_state(land)
                walk = [rng.choice(sticks) for _ in range(j%4+1)]
                for x,y in walk[:-1]:
                    tick((0,x,y))
                    if r("action")!=G["WALK"]:
                        break
                else:
                    tick((8,*walk[-1]))
                    tick((0,0,-120))
                    count += 1
                    if r("action")==G["DECEL"] and r("forwardVel")<-345:
                        state = (*r("pos"),r("forwardVel"),r("faceAngle[1]"),floors[r("floor")])
                        if state not in seen:
                            seen.add(state)
                            seq = ":".join(f"{x},{y}" for x,y in walk)
                            print(len(seen),seq,3607,*raw,*walk[-1],3622+len(walk),*state,file=f)
    print("varied walk",count,len(seen))


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--out",type=Path)
    ap.add_argument("--varied",type=Path)
    args = ap.parse_args()
    replay(args.movie)
    if args.out:
        screen(args.movie,args.out)
    if args.varied:
        vary_walk(args.movie,args.varied)
