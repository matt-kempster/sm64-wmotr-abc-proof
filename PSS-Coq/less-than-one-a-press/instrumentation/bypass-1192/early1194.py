"""Prepared early turns on row 6249. All interventions named explicitly below."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
C = runpy.run_path(str(HERE/"early1194-controls.py"))
R = runpy.run_path(str(HERE/"road-west.py"))
S,N = C["S"],C["N"]
E,ENTRY = R["E"],R["ENTRY"]
TAIL = R["TAIL"].copy()
TAIL[38:42] = [(0,-118,0)]*4
SINGLE = ENTRY["controls"]("finishes.csv",1)["single"]


def check(movie,held):
    g,floors = S["start"](movie,held)
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior")==g.address("bhvExclamationBox")
            and g.read(p+".oPosX")==-6385 and g.read(p+".oPosZ")==5770]
    star = g.address("bhvSpawnedStar")

    def tick(pad=N):
        S["tick"](g,pad,held)

    def read(key):
        return g.read("gMarioState."+key)

    def yaw(value):
        g.write("gMarioState.faceAngle[1]",value)

    def walls():
        return R["A"]["BASE"]["walls"](g)

    def pair():
        p = ENTRY["pushes"](g)
        return any(a["surface"]==220 and b["surface"] in (351,355) and a["to"]==b["from"]
                   for a,b in zip(p,p[1:]))

    def show(k):
        print(k,read("pos"),read("forwardVel"),read("faceAngle[1]"),
              floors.get(read("floor")),read("slideYaw"),walls())

    def finish(single=False):
        tail = SINGLE if single else TAIL
        child = None
        moments = {}
        for j,pad in enumerate(tail,1):
            tick(pad)
            if j==(1 if single else 2):
                assert read("action")==E["LAND"] and floors[read("floor")]==1033
                assert read("slideYaw")==-32180
            if not held:
                assert g.read(box+".oAction")==2
                continue
            if g.read(box+".oAction")==3:
                moments.setdefault("box",j)
            if "box" in moments and child is None:
                kids = [g.address(p) for p in pool if g.read(p+".behavior")==star
                        and g.read(p+".parentObj")==g.address(box)]
                if kids:
                    child, = kids
                    moments["child"] = j
            if child is not None and read("usedObj")==child:
                moments.setdefault("pickup",j)
        if held:
            assert moments==({"box":57,"child":66,"pickup":172} if single
                             else {"box":61,"child":70,"pickup":173}),moments
            assert read("action")==0x1904 and read("usedObj")==child

    def turns(a):
        g.load_state(start)
        if a is not None:
            yaw(a)
        last = 3671 if a==-6858 else 3672
        observed = []
        for k in range(3655,last+1):
            old = read("forwardVel")
            tick()
            assert not pair() and read("action")==E["DECEL"]
            if old*read("forwardVel")<0:
                observed.append((k,walls()[-1]))
                if a in (-6650,-6641,-6858):
                    show(k)
        if a is not None:
            assert observed==[(3664,1194),(3668,1038),(last,1189)]
            assert read("faceAngle[1]")==-13820-a
            assert read("forwardVel")==333.55712890625-(last-3654)
        else:
            assert observed[0]==(3655,1204)

    def attempt(b,success):
        if b is not None:
            yaw(b)
        for j in range(1,5):
            tick()
            assert pair()==(success and j==4)
        if success:
            assert walls()==[903,1034] and read("action")==E["AIR"]
            assert read("forwardVel")==311.55712890625
            finish()

    pads = C["inputs"]()
    for k in range(3585,3655):
        tick(pads[k-3585] if k<=3608 else N)
    assert read("pos")==[-1510.15087890625,-3000.885986328125,-4324.123046875]
    assert read("forwardVel")==-333.55712890625 and read("faceAngle[1]")==9468
    start = g.save_state()

    # Controls with the first or second substitution omitted.
    turns(None)
    normal = g.save_state()
    for b in (None,-14352,-14336):
        g.load_state(normal)
        attempt(b,False)
    for a in range(-6650,-6640):
        turns(a)
        base = g.save_state()
        first = -14336 if a==-6641 else -14352
        attempt(None,False)
        for b in range(first,first+16):
            g.load_state(base)
            attempt(b,True)
        print("two headings",held,a,first,first+15,flush=True)

    # A separate comparison with the earlier -6858 shortcut.
    turns(-6858)
    base = g.save_state()
    for speed,b in [(None,-14033),(338.09375,None),(338.09375,-14064),
                    (338.08819580078125,-14064),(338.25,-14048)]:
        g.load_state(base)
        if speed is not None:
            g.write("gMarioState.forwardVel",speed)
        if b is not None:
            yaw(b)
        success = speed is not None and b is not None
        for j in range(1,4 if success else 5):
            tick()
            show(3671+j)
            if speed==338.08819580078125:
                if j<3:
                    assert not walls()
                else:
                    assert ENTRY["pushes"](g)[0]["from"]==[918.999755859375,-2308.776123046875,-5600.24365234375]
            assert pair()==(success and j==3)
        if success:
            assert walls()==[903,1034] and read("action")==E["AIR"]
            assert read("forwardVel")==speed-3
            finish(True)
    print("verified",held,flush=True)


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("movie",type=Path)
    args = p.parse_args()
    for held in (True,False):
        check(args.movie,held)
