"""JP controller comparisons and separate supplied launch checks for floor 1033."""
import argparse
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
A = runpy.run_path(str(HERE.parent / "bypass-1192/angled-downhill.py"))
P = runpy.run_path(str(HERE.parent / "bypass-1192/positive-join.py"))
S, N = A["S"], A["N"]
# Supplied grid rows. Fields give floor, x, y, z, initial speed and yaw,
# full air updates including the landing update, landing speed, X and Z.
CASES = [
    (1173,672.75,-2249.428955,-6784.666504,316,2109,4,309.6,921.71167,-5562.47363),
    (1174,654.791687,-2253.24292,-6858.208496,316,2040,4,309.6,911.39612,-5557.74658),
    (1268,1458,-940.558655,4334,371,-32512,29,330.84982,919.73816,-5546.65430),
    (1510,999.208313,-2368.909668,-5619.875,346,-13783,1,343.65,716.81683,-5755.16455),
]


def replay(movie, held, axes):
    g, floors = S["start"](movie,held)
    base = g.save_state()
    r = lambda k:g.read("gMarioState."+k)
    tick = lambda pad=N:S["tick"](g,pad,held)
    pushes = lambda:[e["surface"]+683 for e in S["ENTRY"]["pushes"](g)]

    # Original short and east crossings. No changes to game variables.
    for name,cam,k0,u,v,x,y,last,_,_,_,end in A["CASES"][:2]:
        g.load_state(base)
        pads = A["prefix"](name,cam,3626)+[(8,x,y),A["MOVE"]]
        pads[k0-3585] = (0,u,v)
        for k in range(3585,last+1):
            tick(pads[k-3585] if k<=3627 else N)
        print("controller",held,name,last,r("pos"),r("forwardVel"),r("faceAngle[1]"),flush=True)
        assert (r("pos[0]"),r("pos[2]"))==end and r("action")==S["E"]["AIR"]
        assert floors[r("floor")]==1653
        drop = g.save_state()
        samples = range(-128,128) if axes else (-120,0,120)
        for a,b in product(samples,repeat=2):
            g.load_state(drop)
            tick((0,a,b))
            assert floors[r("floor")]==1653 and r("action")==S["E"]["AIR"], (a,b)
        print("same action and floor after one update",len(samples)**2,flush=True)

    # Separate diagnostic. Keep action, camera and timing from 36145 after
    # 3674. Supply position, floor, height, speed and facing once per case.
    g.load_state(base)
    _,j,c,*_ = P["CASES"][0]
    pads = S["paths"]()["fork"].copy()
    pads[17] = (pads[17][0],*j)
    pads[-2] = (8,*c)
    for k in range(3585,3675):
        tick(pads[k-3585] if k<=3608 else N)
    assert r("action")==S["E"]["DECEL"]
    start = g.save_state()
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior")==g.address("bhvExclamationBox")
            and g.read(p+".oPosX")==-6385 and g.read(p+".oPosZ")==5770]
    for floor,x,y,z,speed,yaw,n,s,ex,ez in CASES:
        g.load_state(start)
        put = lambda k,v:g.write("gMarioState."+k,v)
        for i,t in enumerate((x,y,z)):
            put(f"pos[{i}]",t)
        put("floor",next(ptr for ptr,id_ in floors.items() if id_==floor))
        put("floorHeight",y)
        put("forwardVel",speed)
        put("faceAngle[1]",yaw)
        tick()
        assert r("action")==S["E"]["AIR"]
        print("supplied",held,floor,r("pos"),r("forwardVel"),pushes())
        if floor==1510:
            assert pushes()==[903,1034]
        for k in range(1,n+1):
            tick()
            if k<n:
                assert r("action")==S["E"]["AIR"]
        print("landing",n,r("pos"),r("forwardVel"),r("vel"),pushes())
        assert floors[r("floor")]==1033 and r("action")==S["E"]["LAND"]
        assert abs(r("forwardVel")-s)<.001 and abs(r("pos[0]")-ex)<.001 and abs(r("pos[2]")-ez)<.001
        landing = g.save_state()
        for label,tail in [("neutral",[N]*80),("reference",P["TAIL"][2:82])]:
            g.load_state(landing)
            for k,pad in enumerate(tail,1):
                tick(pad)
                if k in (1,5):
                    print(label,k,r("pos"),r("forwardVel"),hex(r("action")),pushes())
                assert g.read(box+".oAction")!=3, (floor,label,k)


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--axes",action="store_true",help="Test all 65,536 raw axis pairs on each first freefall poll")
    args = ap.parse_args()
    for held in (True,False):
        replay(args.movie,held,args.axes)
