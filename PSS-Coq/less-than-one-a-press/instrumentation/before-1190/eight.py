"""JP assisted eight-turn bypass ending at the requested speed, yaw and timing.

Supply the state before 1050 at 3674 or just speed and yaw before 1044. At 3695 only the movement matches
the question, with a different position and camera. No later state edits.
"""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
D = runpy.run_path(str(HERE/"drop.py"))
A,S,E,ENTRY,N = (D[k] for k in ("A","S","E","ENTRY","N"))
STICKS = [
    (-58,-93), (-13,-109), (14,-109), (-105,32), (-99,48), (-95,56),
    (-91,62), (-27,107), (-81,74), (-60,92), (-110,4), (-108,-21),
    (-110,4), (-110,-7), (-109,15), (-109,15), (-109,12), (-104,35),
    (-107,25), (-106,28), (-104,36), (-106,30), (-75,80), (-70,85),
    (-73,83), (-72,83), (-68,86), (-72,83), (-75,80), (-75,81),
    (-80,75), (-82,73), (-88,66), (-85,70), (-98,51), (-93,58),
    (-84,71), (-84,71), (-103,37), (-47,-100), (-53,-96), (-48,-99),
    (-51,-97), (-48,-99), (-41,-102), (-84,-72), (-91,-62), (-90,-64),
    (-72,-83), (-77,-78), (-84,-71), (-86,-69), (-84,-72), (-81,-74),
    (-84,-72), (-85,-70), (-85,-69), (-86,-68),
]
LATE = [
    (110,-5), (53,-96), (-108,-21), (-45,-100), (-60,-92), (-68,-86),
    (-74,-81), (-109,-16), (-78,-77), (-95,-55), (-18,-108), (15,-109),
    (-15,-109), (0,-110), (-22,-108), (-23,-108), (-22,-108), (-44,-101),
    (-38,-103), (-41,-102), (-54,-96), (-54,-96), (-96,-54), (-102,-41),
    (-103,-38), (-105,-32), (-108,-20), (-109,-18), (-109,-15), (-110,-7),
    (-110,-7), (-110,-3), (-110,-3), (-110,7), (-110,-7), (-110,2),
    (-109,18), (-108,22), (-110,-3), (-12,-109), (-26,-107), (-29,-106),
    (-40,-102), (-47,-100), (-46,-100), (-84,-71), (-91,-62), (-90,-63),
    (-74,-81), (-79,-77), (-85,-70), (-87,-68), (-85,-70), (-82,-73),
    (-84,-71), (-85,-70), (-86,-69), (-87,-68),
]
TURNS = {3675:1050,3678:890,3681:1048,3684:1183,3687:1044,3690:1186,3693:1041,3696:1189}


def verify(movie,held,late):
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

    if late:
        pads = S["paths"]()["via1136"].copy()
        pads[18] = (pads[18][0],65,82)
        pads[-2] = (8,118,6)
        sample = 3686
        sticks = LATE
    else:
        pads = A["pads_for"](30480)
        sample = 3674
        sticks = STICKS
    for n in range(3585,sample+1):
        tick(pads[n-3585] if n-3585<len(pads) else N)
    assert read("action")==E["DECEL"]
    print("Inherited A",held,"late",late)
    show("controller")
    if late:
        assert read("pos")==[1487.043212890625,-2126.255615234375,-4239.21337890625]
        assert read("forwardVel")==-301.38873291015625 and read("faceAngle[1]")==29856
        put("forwardVel",323.6961669921875)
        put("faceAngle[1]",-19971)
    else:
        for i,v in enumerate((1770,-1962.8228759765625,-2952.7255859375)):
            put(f"pos[{i}]",v)
        put("floor",g.address("sSurfacePool[901]"))
        put("floorHeight",read("pos[1]"))
        put("forwardVel",335.6961669921875)
        put("faceAngle[1]",-19727)
        assert floors[read("floor")]==1584
    show("prepared")
    for n in range(sample+1,3701):
        before = read("forwardVel")
        tick()
        walls = [e["surface"]+683 for e in ENTRY["pushes"](g)]
        assert (before*read("forwardVel")<0)==(n in TURNS)
        if n in TURNS:
            assert walls[-1]==TURNS[n]
            show(n)
        if n==3695:
            show(n)
            assert read("pos")==([1769.95703125,-2263.5908203125,-5623.90625] if late else
                                 [1769.9608154296875,-2263.5908203125,-5623.8896484375])
            assert read("forwardVel")==D["SPEED"] and read("faceAngle[1]")==-7505
        if n==3696:
            assert walls==[1189,1190,1189]
    show(3700)
    assert ENTRY["pair"](g) and read("action")==E["AIR"] and len(sticks)==58
    for j in range(1,174):
        tick((0,*sticks[j-1]) if j<=58 else (0x2000,0,0) if j==59 else N)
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
    args = ap.parse_args()
    for held in (True,False):
        for late in (False,True):
            verify(args.movie,held,late)
