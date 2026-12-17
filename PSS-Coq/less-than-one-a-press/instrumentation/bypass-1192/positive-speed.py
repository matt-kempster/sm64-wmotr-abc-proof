"""A change only to speed, with controller position, camera and yaw intact."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
A = runpy.run_path(str(HERE/"angled-downhill.py"))
S, N = A["S"], A["N"]
STICKS = [
    (16, -106), (-16, -106), (91, 58), (103, -31), (102, -28), (104, -18),
    (123, -42), (58, -83), (101, 54), (89, -28), (38, 127), (14, 119),
    (-29, 105), (-90, 43), (-50, 78), (-84, 38), (-79, -14), (-84, 63),
    (-122, 18), (-97, -24), (-100, 39), (-98, 31), (-75, 71), (-128, -3),
    (-70, 83), (-69, 82), (-63, 88), (-128, 127), (-72, 83), (-66, 86),
    (-89, 51), (-75, 48), (-68, 81), (-66, 86), (-91, -48), (-76, 78),
    (-107, 20), (-87, 74), (-125, 42), (-56, -93), (-60, -90), (-61, -95),
    (-56, -92), (-54, -94), (-47, -97), (-84, -69), (-92, -62), (-89, -61),
    (-66, -86), (-74, -79), (-80, -74), (-83, -70), (-84, -69), (-83, -70),
    (-86, -66), (-88, -63),
]
TAIL = [(0,*xy) for xy in STICKS] + [(0x2000,0,0)] + [N]*117


def verify(movie,held):
    g,floors = S["start"](movie,held)
    r = lambda k:g.read("gMarioState."+k)
    tick = lambda pad=N:S["tick"](g,pad,held)
    pushes = lambda:S["ENTRY"]["pushes"](g)
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior")==g.address("bhvExclamationBox")
            and g.read(p+".oPosX")==-6385 and g.read(p+".oPosZ")==5770]
    star = g.address("bhvSpawnedStar")
    pads = A["prefix"]("short",0,3626)+[(8,-23,-77),A["MOVE"]]
    pads[18] = (0,40,27)
    for n in range(3585,3705):
        tick(pads[n-3585] if n-3585<len(pads) else N)
        if n==3702:
            assert pushes()[-1]["surface"]+683==1189
    assert r("pos")==[1326.428955078125,-2333.166015625,-5713.15625]
    assert r("forwardVel")==281.64654541015625 and r("faceAngle[1]")==-13562
    cp = g.save_state()
    for speed in (None,346.046875,346.0625):
        g.load_state(cp)
        if speed is not None:
            g.write("gMarioState.forwardVel",speed)
        tick()
        tick()
        events = pushes()
        if speed is None:
            assert [p["surface"]+683 for p in events]==[1038]*5
        else:
            assert [p["surface"]+683 for p in events]==[903,1038]
            assert events[0]["to"]==events[1]["from"]
            assert r("action")==S["E"]["AIR"] and r("forwardVel")==speed-2
        print(held,speed,r("pos"),r("forwardVel"),r("faceAngle[1]"))
        child = None
        times = {}
        for n,pad in enumerate(TAIL,3707):
            tick(pad)
            if n==3707 and speed is not None:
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
        print("end",held,speed,times,hex(r("action")),g.read(box+".oAction"))
        if held and speed is not None:
            assert times=={"break":3765,"spawn":3774,"pickup":3880}
            assert r("usedObj")==child and r("action")==0x1904
        else:
            assert not times and g.read(box+".oAction")==2




if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    args = ap.parse_args()
    for held in (True,False):
        verify(args.movie,held)
