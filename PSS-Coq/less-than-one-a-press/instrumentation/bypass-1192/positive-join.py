"""JP replay at two 1184 returns. Only the assisted cases change yaw after 3674."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
S = runpy.run_path(str(HERE.parent/"air-1044/starts.py"))
N = S["N"]
# Start ID in air1044/starts, 3602 stick, 3607 stick, measured X/Z/speed, second wall.
CASES = [
    (36145, (61,-71), (-76,-51), 1220.0712890625, -5667.7265625, 316.32989501953125, 1034),
    (36437, (97,-114), (-116,23), 1220.1029052734375, -5667.73046875, 316.33154296875, 1038),
]
STICKS = [
    (-64, -92), (-100, -41), (-101, -57), (-12, -72), (24, -104), (-27, -128),
    (45, -98), (-23, -106), (127, -91), (67, -85), (127, 78), (60, 85),
    (92, 96), (64, 88), (59, 93), (46, 98), (32, 110), (21, 120),
    (-4, 106), (0, 79), (-31, 103), (-50, 96), (-123, 127), (-17, 105),
    (-33, 102), (-44, 96), (-50, 96), (-65, 87), (-71, 82), (-69, 83),
    (-97, 44), (-79, 74), (-84, 69), (-79, 62), (-85, 67), (-85, 67),
    (-80, 73), (-81, 72), (-101, 48), (-52, -95), (-57, -92), (-53, -94),
    (-54, -93), (-53, -94), (-46, -98), (-83, -69), (-90, -61), (-89, -62),
    (-73, -80), (-78, -75), (-84, -69), (-84, -69), (-82, -71), (-79, -75),
    (-80, -73), (-81, -72), (-83, -70), (-84, -69),
]
TAIL = [(0,*xy) for xy in STICKS] + [(0x2000,0,0)] + [N]*114


def verify(movie, held, sweep):
    g,floors = S["start"](movie,held)
    base = g.save_state()
    r = lambda k:g.read("gMarioState."+k)
    tick = lambda pad=N:S["tick"](g,pad,held)
    pushes = lambda:S["ENTRY"]["pushes"](g)
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior")==g.address("bhvExclamationBox")
            and g.read(p+".oPosX")==-6385 and g.read(p+".oPosZ")==5770]
    star = g.address("bhvSpawnedStar")
    for case,j,c,x,z,s,inner in CASES:
        g.load_state(base)
        pads = S["paths"]()["fork"].copy()
        pads[17] = (pads[17][0],*j)
        pads[-2] = (8,*c)
        assert len(pads)==24
        for n in range(3585,3675):
            tick(pads[n-3585] if n<=3608 else N)
            if n==3669:
                assert pushes()[-1]["surface"]+683==1184
            if n>=3669:
                print(case,held,n,*r("pos"),r("forwardVel"),r("faceAngle[1]"),floors[r("floor")])
        assert (r("pos[0]"),r("pos[2]"),r("forwardVel"),r("faceAngle[1]"))==(x,z,s,8508)
        assert floors[r("floor")]==1509 and r("action")==S["E"]["DECEL"]
        cp = g.save_state()
        if held and sweep:
            hits = []
            for yaw in range(-32768,32768,16):
                g.load_state(cp)
                g.write("gMarioState.faceAngle[1]",yaw)
                tick()
                events = pushes()
                if any(a["surface"]==220 and b["surface"] in (351,355) and a["to"]==b["from"]
                       for a,b in zip(events,events[1:])) and r("action")==S["E"]["AIR"]:
                    hits.append((yaw,r("pos[0]")))
            print("airborne pairs",case,hits)
        for yaw in [None,*range(-14000,-13984)]:
            g.load_state(cp)
            if yaw is not None:
                g.write("gMarioState.faceAngle[1]",yaw)
            tick()
            if yaw is None:
                print("unchanged",case,held,r("pos"),r("forwardVel"),r("faceAngle[1]"))
                assert not pushes() and r("action")==S["E"]["DECEL"]
            else:
                events = pushes()
                assert [p["surface"]+683 for p in events]==[903,inner]
                assert events[0]["to"]==events[1]["from"] and r("action")==S["E"]["AIR"]
                assert r("forwardVel")==s-1
            child = None
            times = {}
            for n,pad in enumerate(TAIL,3676):
                tick(pad)
                if n==3677 and yaw is not None:
                    assert r("action")==S["E"]["LAND"] and floors[r("floor")]==1033
                if g.read(box+".oAction")==3:
                    times.setdefault("break",n)
                if "break" in times and child is None:
                    kids = [g.address(p) for p in pool if g.read(p+".behavior")==star
                            and g.read(p+".parentObj")==g.address(box)]
                    if kids:
                        child, = kids
                        times["spawn"]=n
                if child is not None and r("usedObj")==child and r("action")==0x1904:
                    times.setdefault("pickup",n)
            print("end",case,held,yaw,times,hex(r("action")),g.read(box+".oAction"))
            if held and yaw is not None:
                assert times=={"break":3736,"spawn":3745,"pickup":3848}
                assert r("usedObj")==child and r("action")==0x1904
            else:
                assert not times and g.read(box+".oAction")==2


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--sweep",action="store_true")
    args = ap.parse_args()
    for held in (True,False):
        verify(args.movie,held,args.sweep)
