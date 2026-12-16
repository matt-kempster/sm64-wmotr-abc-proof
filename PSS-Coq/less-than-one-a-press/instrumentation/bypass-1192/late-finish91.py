"""JP prepared pickup at the fast 1191 controller position.

Change speed and heading after 3677, then heading alone after 3679.
No position, camera, action or later motion changes. Test the unchanged
prefix, negative-speed equivalent, A up and the local positive speed edge.
"""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
C = runpy.run_path(str(HERE/"late-controls.py"))
S, P, E, N = (C[k] for k in ("S","P","E","N"))
STICKS = [
    (-36,-101), (-49,-96), (-26,-104), (85,-67), (87,-65), (92,-57),
    (98,-46), (64,-88), (106,-13), (105,-21), (61,90), (24,104),
    (21,105), (-19,105), (-23,105), (-41,100), (-59,91), (-57,92),
    (-77,76), (-88,64), (-91,59), (-100,41), (-75,78), (-69,84),
    (-71,82), (-69,84), (-64,87), (-68,85), (-71,82), (-69,84),
    (-74,79), (-79,74), (-84,69), (-87,64), (-90,60), (-90,60),
    (-84,69), (-84,69), (-96,49), (-49,-96), (-55,-93), (-51,-95),
    (-53,-94), (-52,-95), (-45,-98), (-83,-70), (-90,-61), (-89,-62),
    (-73,-80), (-78,-75), (-84,-69), (-86,-66), (-84,-68), (-81,-72),
    (-83,-70), (-84,-69), (-85,-67), (-86,-66),
]


def verify(movie,held):
    g=P["early"](movie,held)
    floors={g.address(f"sSurfacePool[{i}]"):683+i+sum(i>=c for c in (968,970,972,974,1094))
            for i in range(1126)}
    pool=[f"gObjectPool[{i}]" for i in range(240)]
    box,=[p for p in pool if g.read(p+".behavior")==g.address("bhvExclamationBox")
          and g.read(p+".oPosX")==-6385 and g.read(p+".oPosZ")==5770]
    star=g.address("bhvSpawnedStar")
    tick=lambda p=N:S["tick"](g,p,held)
    r=lambda k:g.read("gMarioState."+k)
    put=lambda k,v:g.write("gMarioState."+k,v)
    pads=P["pads"](*C["CASES"][1191])
    for n in range(3583,3678):
        tick(pads[n-3583] if n-3583<len(pads) else N)
        assert not S["ENTRY"]["pair"](g)
    assert S["ENTRY"]["pushes"](g)[-1]["surface"]+683==1191
    assert r("pos")==[1654.664306640625,-2278.462646484375,-6197.65478515625]
    assert (r("forwardVel"),r("faceAngle[1]"))==(-308.556365966796875,29856)
    print("controller",held,3677,r("pos"),r("forwardVel"),r("faceAngle[1]"))
    base=g.save_state()
    for mask in range(7):
        g.load_state(base)
        if mask&1:
            put("forwardVel",318.09375)
        if mask&2:
            put("faceAngle[1]",-6416)
        for k in range(4):
            if mask&4 and k==2:
                put("faceAngle[1]",-13936)
            tick()
            assert not S["ENTRY"]["pair"](g)

    def trial(drop,positive):
        g.load_state(base)
        speed=318.09375-drop/32768
        put("forwardVel",speed if positive else -speed)
        put("faceAngle[1]",-6416 if positive else 26352)
        for k in range(4):
            if k==2:
                put("faceAngle[1]",-13936 if positive else 18832)
            tick()
            if k<3:
                assert not S["ENTRY"]["pair"](g)
        if drop==73:
            assert not S["ENTRY"]["pair"](g)
            assert [e["surface"]+683 for e in S["ENTRY"]["pushes"](g)]==[903,1038]
            print("adjacent 1038 launch, see late-neighbor.py",speed)
            return
        assert S["ENTRY"]["pair"](g) and r("action")==E["AIR"]
        assert r("forwardVel")==((speed-4) if positive else -(speed-4))
        if drop in (0,72):
            print("pair",3681,r("pos"),r("forwardVel"),r("faceAngle[1]"))
        child=None
        for j in range(1,174):
            tick((0,*STICKS[j-1]) if j<=58 else (0x2000,0,0) if j==59 else N)
            if j==2:
                assert r("action")==E["LAND"] and floors[r("floor")]==1033
                if drop in (0,72):
                    print("land",3683,r("pos"),r("forwardVel"))
            if not positive:
                assert g.read(box+".oAction")==2
                if r("pos[1]") < -5500:
                    print("negative fall",3681+j)
                    return
                continue
            if j==3:
                assert r("action")==0x300088e
            if not held:
                assert g.read(box+".oAction")==2
                continue
            if j<61:
                assert g.read(box+".oAction")==2
            if j==61:
                assert g.read(box+".oAction")==3
            if 61<=j<70:
                assert not any(g.read(p+".behavior")==star and g.read(p+".parentObj")==g.address(box)
                               for p in pool)
            if j==70:
                child,=[g.address(p) for p in pool if g.read(p+".behavior")==star
                        and g.read(p+".parentObj")==g.address(box)]
            if child is not None and j<173:
                assert r("usedObj")!=child or r("action")!=0x1904
        assert positive
        if held:
            assert child is not None and r("usedObj")==child and r("action")==0x1904
            if drop in (0,72):
                print("pickup",3854,speed)
        else:
            print("A up, box intact",3854,speed)

    trial(0,False)
    for drop in (range(74) if held else (0,72,73)):
        trial(drop,True)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    args=ap.parse_args()
    for held in (True,False):
        verify(args.movie,held)
