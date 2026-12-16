"""JP comparison of 903 -> 1038 and 903 -> 1034 after supplied motion changes."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
C = runpy.run_path(str(HERE/"late-controls.py"))
P,S,E,N = (C[k] for k in ("P","S","E","N"))
T90 = runpy.run_path(str(HERE/"late-finish90.py"))["TAIL"]
T91 = [(0,*s) for s in runpy.run_path(str(HERE/"late-finish91.py"))["STICKS"]]
T91 += [(0x2000,0,0)] + [N]*114
T90_ALT = list(T91)
for j,xy in {6:(91,-56),10:(108,-6),11:(61,87),13:(-68,12),15:(-13,93),16:(-42,99),
             17:(-128,101),19:(-86,66),20:(-69,4),34:(-81,58),39:(-102,45)}.items():
    T90_ALT[j-1] = (0,*xy)

# Last two columns are offsets in binary32 steps below the grid point.
# 'split' is the first sampled 1038 after a 1034. 'edge' precedes a miss.
LINES = {
    1190: [(320.203125,-6512,-13824,T90,133,4981),
           (319.0390625,-6576,-13744,T90_ALT,None,108)],
    1191: [(318.09375,-6416,-13936,T91,73,531),
           (317.6875,-6432,-13952,T91,None,123)],
}


def replay(movie,held):
    g = P["early"](movie,held)
    r = lambda k:g.read("gMarioState."+k)
    put = lambda k,v:g.write("gMarioState."+k,v)
    tick = lambda pad=N:S["tick"](g,pad,held)
    pushes = lambda:S["ENTRY"]["pushes"](g)
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior")==g.address("bhvExclamationBox")
            and g.read(p+".oPosX")==-6385 and g.read(p+".oPosZ")==5770]
    star = g.address("bhvSpawnedStar")
    start = g.save_state()
    for wall,lines in LINES.items():
        g.load_state(start)
        pads = P["pads"](*C["CASES"][wall])
        for k in range(3583,3678):
            tick(pads[k-3583] if k-3583<len(pads) else N)
        assert pushes()[-1]["surface"]+683==wall
        assert r("forwardVel")=={1190:-308.985321044921875,1191:-308.556365966796875}[wall]
        base = g.save_state()
        for speed,a,b,tail,split,edge in lines:
            tests = [(edge,1038,1),(edge+1,None,1),(edge,1038,-1)]
            if split:
                tests += [(split-1,1034,1),(split,1038,1)]
            else:
                tests += [(0,1038,1)]
            for drop,inner,sign in tests:
                g.load_state(base)
                v = speed-drop/32768
                shift = 32768 if sign<0 else 0
                put("forwardVel",sign*v)
                put("faceAngle[1]",a+shift)
                for k in range(3678,3682):
                    if k==3680:
                        put("faceAngle[1]",b+shift)
                    tick()
                    if k==3679:
                        turn = r("pos")
                    if k==3680:
                        assert r("floor")==g.address("sSurfacePool[828]")  # 1511
                events = pushes()
                walls = [p["surface"]+683 for p in events]
                print(wall,held,sign*v,turn,walls,r("pos"),r("forwardVel"))
                if inner is None:
                    assert 903 not in walls
                    continue
                assert walls==[903,inner] and events[0]["to"]==events[1]["from"]
                assert r("action")==E["AIR"] and r("forwardVel")==sign*(v-4)
                child = None
                times = {}
                for k,pad in enumerate(tail,3682):
                    tick(pad)
                    if k==3683:
                        assert r("action")==E["LAND"] and r("floor")==g.address("sSurfacePool[350]")
                    if g.read(box+".oAction")==3:
                        times.setdefault("break",k)
                    if "break" in times and child is None:
                        kids = [g.address(p) for p in pool if g.read(p+".behavior")==star
                                and g.read(p+".parentObj")==g.address(box)]
                        if kids:
                            child, = kids
                            times["spawn"]=k
                    if child is not None and r("usedObj")==child and r("action")==0x1904:
                        times.setdefault("pickup",k)
                print("events",times,hex(r("action")),g.read(box+".oAction"))
                if held and sign>0:
                    assert times=={"break":3742,"spawn":3751,"pickup":3854}
                    assert r("usedObj")==child and r("action")==0x1904
                else:
                    assert not times and g.read(box+".oAction")==2


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    args = ap.parse_args()
    for held in (True,False):
        replay(args.movie,held)
