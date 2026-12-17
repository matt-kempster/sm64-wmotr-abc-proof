"""Isolate the predicted 1177 drops as the first quarter of a fresh JP update.

The rail starts are supplied. They test the local calculation, not access.
"""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
P = runpy.run_path(str(HERE/"positive-join.py"))
S,N = P["S"],P["N"]
B = runpy.run_path(str(HERE/"positive-reverse.py"))["B"]
CASES = [
    (3679,1978.634,-5851.58,317.683746337890625,-13952),
    (3674,1982.88,-5845.18,318.32989501953125,-14000),
    (3704,1987.22,-5896.02,347.046875,-13562),
]


def test(movie,held):
    g,floors = S["start"](movie,held)
    _,j,c,*_ = P["CASES"][0]
    pads = S["paths"]()["fork"].copy()
    pads[17] = (pads[17][0],*j)
    pads[-2] = (8,*c)
    tick = lambda pad=N:S["tick"](g,pad,held)
    r = lambda k:g.read("gMarioState."+k)
    put = lambda k,v:g.write("gMarioState."+k,v)
    for n in range(3585,3675):
        tick(pads[n-3585] if n<=3608 else N)
    assert r("action")==S["E"]["DECEL"]
    start = g.save_state()
    for label,x,z,speed,yaw in CASES:
        g.load_state(start)
        floor,y = B["floor"]((int(x),int(z)))
        assert floor==1177
        for i,v in enumerate((x,y,z)):
            put(f"pos[{i}]",v)
        put("floor",g.address("sSurfacePool[494]"))
        put("floorHeight",y)
        put("forwardVel",speed+1)
        put("faceAngle[1]",yaw)
        tick()
        print(label,held,r("pos"),r("forwardVel"),floors[r("floor")],y-r("floorHeight"))
        assert r("action")==S["E"]["AIR"] and r("forwardVel")==speed
        assert not S["ENTRY"]["pushes"](g) and r("pos[1]")==y
        assert floors[r("floor")]==1507 and y-r("floorHeight")>100
        assert sum(e["type"]=="FLT_BEGIN_MOVEMENT_STEP" for e in g.frame_log())==1
        drop = g.save_state()
        for k in range(1,6):
            tick()
            print(k,r("pos"),r("forwardVel"),floors[r("floor")],hex(r("action")),
                  [p["surface"]+683 for p in S["ENTRY"]["pushes"](g)])
            assert r("action")==S["E"]["AIR"] and not S["ENTRY"]["pushes"](g)
            if k==3:
                assert floors[r("floor")]==1033
                assert r("pos[1]")-r("floorHeight")>113
                print("clearance",r("pos[1]")-r("floorHeight"))
        for at in range(1,5):
            for b in (0x4000,0x2000,0x6000):
                g.load_state(drop)
                for k in range(1,24):
                    tick((b,0,0) if k==at else N)
                    if r("pos[1]")<=r("floorHeight") or S["ENTRY"]["pushes"](g):
                        print("contact",at,b,k,r("pos"),floors[r("floor")],r("forwardVel"),hex(r("action")))
                        assert abs(r("forwardVel"))<39
                        if (at==3 and b&0x4000) or (at==4 and b==0x2000):
                            assert floors[r("floor")]==1033 and r("pos[1]")==r("floorHeight")
                        break
                else:
                    assert at==4 and b&0x4000


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    args = ap.parse_args()
    for held in (True,False):
        test(args.movie,held)
