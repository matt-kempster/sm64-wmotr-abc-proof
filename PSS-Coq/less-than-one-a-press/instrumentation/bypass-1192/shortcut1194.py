"""JP replay of supplied 1038 departures through 1190."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
C = runpy.run_path(str(HERE/"early1194-controls.py"))
R = runpy.run_path(str(HERE/"road-west.py"))
S,N = C["S"],C["N"]
TRIALS = [
    (1032,-2368.74561,-5649.67383,-10801),
    (1035,-2368.23291,-5648.03516,-10785),
    (1038,-2367.58691,-5646.39746,-10769),
    (1041,-2366.94067,-5644.75977,-10753)
]

EVEN = [
    (1033.9375,-2368.48584,-5648.61572,-10784),
    (1033.96875,-2368.48584,-5648.59814,-10784),
    (1036.96875,-2367.8396,-5646.96045,-10768),
    (1037,-2367.71338,-5646.94336,-10768),
    (1040,-2367.20068,-5645.30566,-10752),
]

PADS = [
    (21, -119), (-109, -53), (-106, -58), (-103, -64), (-100, -69), (-96, -73),
    (-92, -78), (-89, -83), (-84, -87), (-80, -91), (71, 98), (56, 107),
    (40, 114), (22, 119), (5, 121), (-13, 120), (-30, 117), (-47, 111),
    (-63, 103), (-78, 93), (-90, 80), (-101, 66), (-110, 51), (-116, 34),
    (-120, 17), (-121, -1), (-120, -19), (-119, -22), (-119, -19), (-120, -13),
    (-121, -7), (-121, -1), (-121, 5), (-121, 5), (-121, 3), (-121, 0),
    (-121, -3), (-121, 4), (-121, 0), (-121, -2), (-88, 83), (-102, 65),
    (60, 105), (-99, 69), (88, 83), (-99, 70), (94, 76), (-99, 70),
    (96, 74), (-99, 70), (-98, 71), (-98, 71), (-98, 71), (-98, 71),
    (-98, 72),
]
TAIL = [N,N]+[(0,*p) for p in PADS]+[(8192,0,0)]+[N]*125


def check(movie,held):
    g,floors = S["start"](movie,held)
    tick = lambda pad=N:S["tick"](g,pad,held)
    read = lambda key:g.read("gMarioState."+key)
    put = lambda key,v:g.write("gMarioState."+key,v)
    walls = lambda:[p["surface"]+683 for p in S["ENTRY"]["pushes"](g)]
    for p in C["inputs"]():
        tick(p)
    for k in range(3609,3669):
        tick()
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior")==g.address("bhvExclamationBox")
            and g.read(p+".oPosX")==-6385 and g.read(p+".oPosZ")==5770]
    star = g.address("bhvSpawnedStar")
    base = g.save_state()
    assert read("action")==R["E"]["DECEL"]
    for x,y,z,k in TRIALS+EVEN:
        speed=360.55712890625 if k%2 else 359
        g.load_state(base)
        for i,v in enumerate((x,y,z)):
            put(f"pos[{i}]",v)
        put("floor",next(p for p,t in floors.items() if t==1510))
        put("floorHeight",y)
        put("forwardVel",-speed)
        put("faceAngle[1]",k)
        for j in range(1,7):
            tick()
            if j==3:
                assert walls()[-1]==1190 and read("faceAngle[1]")==-21650-k
                assert read("forwardVel")==speed-3
        assert walls()[-2:]==[903,1038] and read("action")==R["E"]["AIR"]
        assert read("forwardVel")==speed-6
        print("pair",held,x,read("pos"),read("forwardVel"),walls())
        events={}
        child=None
        tail = TAIL.copy()
        if not k%2:
            tail[3] = (0,-60,-70)
        for j,pad in enumerate(tail,1):
            tick(pad)
            if j==2:
                assert floors[read("floor")]==1032 and read("action")==R["E"]["LAND"]
            if j in (2,3,39,57,58) and x==1032:
                print(j,floors[read("floor")],read("pos"),read("forwardVel"),read("vel[1]"))
            if g.read(box+".oAction")==3:
                events.setdefault("break",j)
            if "break" in events and child is None:
                kids = [g.address(p) for p in pool if g.read(p+".behavior")==star
                        and g.read(p+".parentObj")==g.address(box)]
                if kids:
                    child, = kids
                    events["child"]=j
            if child is not None and read("usedObj")==child and read("action")==0x1904:
                events.setdefault("pickup",j)
        print("finish",held,x,events)
        expected = {1032:172,1035:175,1033.9375:172,1033.96875:172,1036.96875:172,1037:172}.get(x)
        assert events==({"break":60,"child":69,"pickup":expected} if held and expected else {})


if __name__=="__main__":
    p = argparse.ArgumentParser()
    p.add_argument("movie",type=Path)
    args = p.parse_args()
    for held in (True,False):
        check(args.movie,held)
