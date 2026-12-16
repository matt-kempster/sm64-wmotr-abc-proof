"""JP replay from the actual 1190 departure with two optional changes of motion."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
C = runpy.run_path(str(HERE/"late-controls.py"))
P,S,E,N = (C[k] for k in ("P","S","E","N"))
TAIL = list(runpy.run_path(str(HERE.parent/"lower-t11/verify.py"))["TAILS"]["matched"])
for j,xy in {4:(64,-84),7:(84,-44),8:(46,-109),9:(98,-12),11:(54,83),12:(24,99),
             13:(18,102),15:(-13,105),16:(-73,127),19:(9,80),20:(-92,36)}.items():
    TAIL[j-1] = (0,*xy)


def replay(movie,held):
    g = P["early"](movie,held)
    r = lambda k:g.read("gMarioState."+k)
    put = lambda k,v:g.write("gMarioState."+k,v)
    tick = lambda pad=N:S["tick"](g,pad,held)
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior")==g.address("bhvExclamationBox")
            and g.read(p+".oPosX")==-6385 and g.read(p+".oPosZ")==5770]
    star = g.address("bhvSpawnedStar")
    pads = P["pads"](*C["CASES"][1190])
    for k in range(3583,3678):
        tick(pads[k-3583] if k-3583<len(pads) else N)
        assert not S["ENTRY"]["pair"](g)
    assert r("pos")==[1662.9776611328125,-2277.100830078125,-6202.560546875]
    assert r("forwardVel")==-308.985321044921875 and r("faceAngle[1]")==20476
    assert [p["surface"]+683 for p in S["ENTRY"]["pushes"](g)]==[1190,1190]
    base = g.save_state()
    for case in ("unchanged","second_only","both_angles","first_only","negative","positive"):
        g.load_state(base)
        if case in ("first_only","positive"):
            put("forwardVel",320.203125)
            put("faceAngle[1]",-6512)
        if case=="negative":
            put("forwardVel",-320.203125)
        if case in ("both_angles","negative"):
            put("faceAngle[1]",26256)
        full = case in ("negative","positive")
        for k in range(3678,3682):
            if k==3680 and case not in ("unchanged","first_only"):
                put("faceAngle[1]",-13824 if case=="positive" else 18944)
            tick()
            assert S["ENTRY"]["pair"](g)==(full and k==3681)
            if full:
                print(held,case,k,r("pos"),r("forwardVel"),r("faceAngle[1]"))
            if full and k==3679:
                assert r("pos")==[1295.624267578125,-2338.82373046875,-5692.6787109375]
            if full and k==3680:
                assert r("floor")==g.address("sSurfacePool[828]")  # 1511
        if not full:
            print(held,case,"no pair by 3681",r("pos"),r("forwardVel"))
            continue
        assert r("action")==E["AIR"] and abs(r("forwardVel"))==316.203125
        assert [p["surface"]+683 for p in S["ENTRY"]["pushes"](g)]==[903,1034]
        assert r("pos")==[920.61212158203125,-2369.357666015625,-5599.0732421875]
        child = None
        events = {}
        for k,pad in enumerate(TAIL,3682):
            tick(pad)
            if k==3683:
                print(held,case,k,r("pos"),r("forwardVel"),hex(r("action")))
                assert r("action")==E["LAND"] and r("floor")==g.address("sSurfacePool[350]")
            if g.read(box+".oAction")==3:
                events.setdefault("box",k)
            if "box" in events and child is None:
                kids = [g.address(p) for p in pool if g.read(p+".behavior")==star
                        and g.read(p+".parentObj")==g.address(box)]
                if kids:
                    child, = kids
                    events["spawn"]=k
            if child is not None and r("usedObj")==child:
                events.setdefault("pickup",k)
        print("events",held,case,events,hex(r("action")),g.read(box+".oAction"))
        if held and case=="positive":
            assert events=={"box":3742,"spawn":3751,"pickup":3854}
            assert r("action")==0x1904 and r("usedObj")==child
        else:
            assert not events and g.read(box+".oAction")==2


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    args = ap.parse_args()
    for held in (True, False):
        replay(args.movie,held)
