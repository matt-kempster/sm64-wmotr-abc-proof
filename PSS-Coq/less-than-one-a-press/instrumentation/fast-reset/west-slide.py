"""Matched JP controller tests at the west wall after the 982 charge."""
import argparse
from collections import Counter
from math import hypot
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
S = runpy.run_path(str(HERE.parent / "air-1044/starts.py"))
WALK, SLIDE, AIR = 0x04000440, 0x00840452, 0x0100088c
WEST = [(-55,-126), (-42,-127), (-24,-124), (-20,-125), (-64,-119),
        (-34,-125), (-22,-126), (40,-97), (13,-28), (12,-23), (39,-56)]


def run(movie, held, sweep):
    # Replay from the castle window with the same controls as fast44.
    g, ids = S["start"](movie, held)
    def m(k):
        return g.read("gMarioState." + k)

    def tick(pad=(0,0,0)):
        S["tick"](g, pad, held)

    def show(n):
        vx, _, vz = m("vel")
        walls = [w['surface'] + 683 for w in S["ENTRY"]["pushes"](g)]
        print(held, n, hex(m("action")), ids.get(m("floor")), *m("pos"),
              m("forwardVel"), m("faceAngle[1]"), vx, vz, hypot(vx, vz),
              hypot(m("slideVelX"), m("slideVelZ")), hex(m("input")),
              bool(g.read("gCameraMovementFlags") & 0x2000), walls, flush=True)

    fast = S["paths"]()["fast44"]
    assert m("action") == AIR and m("forwardVel") < -401
    assert abs(hypot(m("slideVelX"), m("slideVelZ"))-100) < .001
    show(3584)
    tick(fast[0])
    assert m("action") == AIR and m("forwardVel") < -400
    assert hypot(m("vel[0]"), m("vel[2]")) > 400
    show(3585)
    for pad in fast[1:38]:
        tick(pad)
    show(3622)
    for n, (x,y) in enumerate(WEST, 3623):
        tick((8 if n==3633 else 0, x, y))
        assert m("action") == WALK
        if n >= 3632:
            show(n)
    assert n==3633 and ids[m("floor")]==778 and m("pos[0]")==-6819
    assert g.read("gCameraMovementFlags") & 0x2000 and not m("input") & 0x10
    cp = g.save_state()
    for x in (120,-120):
        g.load_state(cp)
        tick((0,x,0))
        show(3634)
        tick()
        show(3635)
    if not sweep:
        return
    bounds = {}
    def add(k,v):
        a,b=bounds.get(k,(v,v))
        bounds[k]=min(a,v),max(b,v)
    ends = Counter()
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(cp)
            tick((0,x,y))
            assert m("action")==SLIDE and m("pos[1]")==m("floorHeight")
            assert m("input") & 0x18 == 0x18 and g.read("gCameraMovementFlags") & 0x2000
            px,_,pz=m("pos")
            add("X",px)
            add("Z",pz)
            add("speed",m("forwardVel"))
            add("vx",m("vel[0]"))
            add("stored",hypot(m("slideVelX"),m("slideVelZ")))
            first=ids[m("floor")]
            tick()
            assert m("action")==SLIDE and m("pos[1]")==m("floorHeight")
            assert not m("input") & 0x10 and not g.read("gCameraMovementFlags") & 0x2000
            ends[first,ids[m("floor")],px==-6819]+=1
            add("next magnitude",hypot(m("vel[0]"),m("vel[2]")))
    print("west",held,ends,bounds,flush=True)
    assert ends == {(778,778,True):39741, (778,778,False):25795}
    assert sum(ends.values())==65536 and bounds["X"][0]==-6819 and bounds["next magnitude"][1]<100


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    parser.add_argument("--sweep",action="store_true")
    args=parser.parse_args()
    for held in (False,True):
        run(args.movie,held,args.sweep)
