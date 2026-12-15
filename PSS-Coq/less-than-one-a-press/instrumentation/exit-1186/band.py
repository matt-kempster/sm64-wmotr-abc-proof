"""Check the fixed 1186 motion on the 1630 camera history, with A inherited."""
import argparse
from collections import Counter
from ctypes import c_float
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
R = runpy.run_path(str(HERE.parent/"before-1190/eight.py"))
S,E,N,ENTRY = (R[k] for k in ("S","E","N","ENTRY"))
SPEED,YAW = 319.6961669921875,-20519
LO,HI = -9795608,-9794961


def f(x):
    return c_float(x).value


def plane(z):
    x = f(f(f(50-2399.85009765625)-f(.03115370310842991*z))/-.999514639377594)
    y = f(-f(f(f(-.014518188312649727*int(x))+f(-.11817804723978043*int(z)))+1638.3104248046875)/.9928862452507019)
    return x,y,z


def box_check(g):
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior")==g.address("bhvExclamationBox")
            and g.read(p+".oPosX")==-6385 and g.read(p+".oPosZ")==5770]
    star = g.address("bhvSpawnedStar")
    def finish(floors,sticks,held=True):
        read = lambda k:g.read("gMarioState."+k)
        assert len(sticks)==58 and read("action")==E["AIR"] and ENTRY["pair"](g)
        events = []
        child = None
        for j in range(1,174):
            S["tick"](g,(0,*sticks[j-1]) if j<=58 else (0x2000,0,0) if j==59 else N,held)
            if j==2 and floors.get(read("floor"))==1033 and read("action")==E["LAND"]:
                events.append("land")
            if j==61 and g.read(box+".oAction")==3:
                events.append("break")
            if j==70 and "break" in events:
                child, = [g.address(p) for p in pool if g.read(p+".behavior")==star
                          and g.read(p+".parentObj")==g.address(box)]
                events.append("child")
        if child is not None and read("usedObj")==child and read("action")==0x1904:
            events.append("pickup")
        return tuple(events)
    return finish


def verify(movie):
    g,floors = S["start"](movie,True)
    finish = box_check(g)
    read = lambda k:g.read("gMarioState."+k)
    put = lambda k,v:g.write("gMarioState."+k,v)
    pads = S["paths"]()["via1136"].copy()
    pads[18] = (pads[18][0],65,82)
    pads[-2] = (8,118,6)
    for n in range(3585,3687):
        S["tick"](g,pads[n-3585] if n-3585<len(pads) else N)
    # First assistance, matching the previously published 1630 finish.
    put("forwardVel",323.6961669921875)
    put("faceAngle[1]",-19971)
    for n in range(3687,3691):
        S["tick"](g)
    assert read("pos")==[2201.919189453125,-2187.04150390625,-4782.7236328125]
    assert read("forwardVel")==SPEED and read("faceAngle[1]")==YAW
    assert floors[read("floor")]==1621 and ENTRY["pushes"](g)[-1]["surface"]+683==1186
    cp = g.save_state()
    counts = Counter()
    for i in range(LO-1,HI+2):
        g.load_state(cp)
        # Vary the point on the prepared wall plane. Keep the same floor.
        xyz = plane(i/2048)
        for j,v in enumerate(xyz):
            put(f"pos[{j}]",v)
        put("floorHeight",xyz[1])
        for j in range(1,11):
            S["tick"](g)
            if LO<=i<=HI and j in (3,6):
                w = [p["surface"]+683 for p in ENTRY["pushes"](g)]
                assert w[-1]==(1041 if j==3 else 1189)
        pair = ENTRY["pair"](g) and read("action")==E["AIR"]
        if i<LO or i>HI:
            print("outside",i,xyz,read("pos"),pair)
            assert not pair
        else:
            assert pair
            counts[finish(floors,R["LATE"])]+=1
    print(counts)
    assert counts=={("land","break","child","pickup"):648}


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    parser.add_argument("--planes",type=Path)
    args = parser.parse_args()
    if args.planes:
        out = [tuple(map(int,row.split()[:2])) for row in args.planes.read_text().splitlines()]
        assert sorted(out)==([(1044,i) for i in range(-8938542,-8937895)] +
                             [(1186,i) for i in range(LO,HI+1)])
    verify(args.movie)
