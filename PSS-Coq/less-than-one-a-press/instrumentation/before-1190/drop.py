"""Compare the prepared last ground quarter from 1040 with starting on 1516.

The rail trial puts the isolated quarter first in a fresh ground update.
The road trial supplies a different point after 3693, with the same camera
history. Neither is a controller route into the supplied checkpoint.
"""
import argparse
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
A = runpy.run_path(str(HERE.parent/"air-1190/arrivals.py"))
S,E,ENTRY,N = (A[k] for k in ("S","E","ENTRY","N"))
RAIL = (1317.99169921875,-2150.27490234375,-5103.35107421875)
ROAD = (1369.63720703125,-2258.747802734375,-5162.1201171875)
TARGET = (1781.3131103515625,-2262.933349609375,-5630.57958984375)
SPEED = -314.6961669921875
STICKS = [
    (107,23), (72,83), (30,106), (96,-54), (98,-50), (103,-39),
    (107,-25), (80,-75), (110,2), (110,-5), (48,99), (4,110),
    (7,110), (-26,107), (-26,107), (-46,100), (-66,88), (-65,89),
    (-88,66), (-98,50), (-101,43), (-106,31), (-75,81), (-68,86),
    (-71,84), (-71,84), (-67,87), (-71,84), (-75,81), (-74,81),
    (-80,76), (-82,73), (-88,67), (-85,70), (-97,51), (-93,59),
    (-84,72), (-83,72), (-103,38), (-48,-99), (-54,-96), (-49,-98),
    (-52,-97), (-49,-98), (-42,-102), (-84,-71), (-91,-61), (-90,-63),
    (-73,-83), (-78,-78), (-84,-71), (-86,-68), (-84,-71), (-81,-74),
    (-84,-71), (-85,-70), (-86,-69), (-87,-68),
]


def verify(movie,held,sweep):
    g,floors = S["start"](movie,held)
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior")==g.address("bhvExclamationBox")
            and g.read(p+".oPosX")==-6385 and g.read(p+".oPosZ")==5770]
    star = g.address("bhvSpawnedStar")
    read = lambda k:g.read("gMarioState."+k)
    put = lambda k,v:g.write("gMarioState."+k,v)

    def tick(p=N):
        S["tick"](g,p,held)

    def show(n):
        print(n,*read("pos"),read("forwardVel"),read("faceAngle[1]"),
              floors.get(read("floor")),hex(read("action")))

    pads = A["pads_for"](30480)
    for n in range(3585,3694):
        tick(pads[n-3585] if n-3585<len(pads) else N)
    assert read("action")==E["DECEL"]
    assert [p["surface"]+683 for p in ENTRY["pushes"](g)]==[1042,1042]
    orig = g.save_state()

    def prepare(p,idx,speed):
        g.load_state(orig)
        for j,v in enumerate(p):
            put(f"pos[{j}]",v)
        put("floor",g.address(f"sSurfacePool[{idx-683}]"))
        put("floorHeight",p[1])
        put("forwardVel",speed)
        put("faceAngle[1]",-7505)

    print("Inherited A",held)
    prepare(RAIL,1040,SPEED-3)
    tick()
    show("rail exit")
    assert not ENTRY["pushes"](g) and read("action")==E["AIR"]
    assert sum(e["type"]=="FLT_BEGIN_MOVEMENT_STEP" for e in g.frame_log())==1
    assert read("pos")==[ROAD[0],RAIL[1],ROAD[2]] and read("forwardVel")==SPEED-2
    assert floors[read("floor")]==1516 and read("floorHeight")==ROAD[1]
    air = g.save_state()
    for j in range(1,4):
        tick()
        show(f"air+{j}")
        if j==2:
            assert read("pos[1]")>TARGET[1]+108
        if j==3:
            assert read("action")==E["LAND"] and floors[read("floor")]==1177
    if sweep:
        grid = (-128,-96,-64,-32,0,32,64,96,127)
        low = 0
        for p,q in product(product((0,0x4000,0x2000,0x6000),grid,grid),repeat=2):
            g.load_state(air)
            tick(p)
            tick(q)
            low = min(low,read("pos[1]"))
        print("minimum Y after two moves",low)
        assert low>TARGET[1]

    prepare(ROAD,1516,SPEED-2)
    for n in range(3694,3701):
        tick()
        show(n)
        if n==3695:
            assert tuple(read("pos"))==TARGET and floors[read("floor")]==1508
            assert read("forwardVel")==SPEED and read("faceAngle[1]")==-7505
        if n==3696:
            assert [p["surface"]+683 for p in ENTRY["pushes"](g)]==[1190,1189,1190,1189]
    assert ENTRY["pair"](g) and read("action")==E["AIR"] and len(STICKS)==58
    for j in range(1,174):
        tick((0,*STICKS[j-1]) if j<=58 else (0x2000,0,0) if j==59 else N)
        if j in (2,3,58,61,70,173):
            show(3700+j)
        if j==2:
            assert floors[read("floor")]==1033 and read("action")==E["LAND"]
        if held and j==61:
            assert g.read(box+".oAction")==3
        if held and j==70:
            child, = [g.address(p) for p in pool if g.read(p+".behavior")==star
                      and g.read(p+".parentObj")==g.address(box)]
    if held:
        assert read("usedObj")==child and read("action")==0x1904
    else:
        assert read("action")!=0x1904


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--sweep",action="store_true")
    args = ap.parse_args()
    for held in (True,False):
        verify(args.movie,held,args.sweep)
