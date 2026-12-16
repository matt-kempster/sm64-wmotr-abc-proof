"""JP prepared rail approaches immediately before the drop onto 1507."""
import csv
from collections import Counter
from ctypes import c_float
from math import hypot
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
L = runpy.run_path(str(HERE / "brake-local.py"))
R, BRAKE, ENTRY = (L[k] for k in ("R","BRAKE","ENTRY"))
F = lambda x:c_float(x).value


def test(held):
    g = R["enter_slide"](held)

    def tick(pad=(0,0,0)):
        b,x,y = pad
        assert not b & 0x8000
        R["advance"](g,b|(0x8000 if held else 0),x,y)
        assert not g.read("gPlayer1Controller.buttonPressed") & 0x8000

    def r(k):
        return g.read("gMarioState."+k)

    with (L["BRAKING"] / "braking-inputs.csv").open() as stream:
        rows = [tuple(map(int,row)) for row in list(csv.reader(stream))[1:]]
    for pad in [row[1:] for row in rows for _ in range(row[0])][:160]:
        tick(pad)
    assert r("action")==BRAKE and g.read("gCameraMovementFlags")==0x2000
    base = g.save_state()
    pool = {g.address(f"sSurfacePool[{i}]"):i+683+sum(i>=k for k in (968,970,972,974,1094))
            for i in range(1126)}

    def show(j):
        print(held,j,hex(r("action")),pool.get(r("floor")),*r("pos"),r("forwardVel"),
              r("faceAngle[1]"),*r("vel"),r("pos[1]")-r("floorHeight"),
              [w["surface"]+683 for w in ENTRY["pushes"](g)])

    for x,z,v in [(2030.2841796875,-5805.48095703125,304.4825439453125),
                  (2029.50,-5805.32,304.305908203125),
                  (2030.2841796875,-5805.48095703125,316.0)]:
        g.load_state(base)
        key = "sSurfacePool[494]"
        normal = g.read(key+".normal")
        a,h,b = (normal[k] for k in "xyz")
        y = F(-F(F(F(a*int(x))+F(b*int(z)))+g.read(key+".originOffset"))/h)
        accel = F(F(5.3)*F(hypot(a,b)))
        for i,val in enumerate([x,y,z]):
            g.write(f"gMarioState.pos[{i}]",val)
        g.write("gMarioState.floor",g.address(key))
        g.write("gMarioState.floorHeight",y)
        g.write("gMarioState.forwardVel",F(F(v-accel)+F(.4)))
        g.write("gMarioState.faceAngle[1]",-14480)
        print("prepared",held,x,y,z,r("forwardVel"))
        before = g.save_state()
        if v==316.0:
            counts,best = Counter(),{}
            for sx in range(-128,128):
                for sy in range(-128,128):
                    g.load_state(before)
                    tick((0x4000,sx,sy))
                    counts[hex(r("action"))]+=1
                    if r("action")!=0x300088e:
                        continue
                    speed1 = r("forwardVel")
                    tick()
                    speed2 = hypot(r("vel[0]"),r("vel[2]"))
                    counts["air2"]+=r("action")==0x300088e
                    counts["over309"]+=speed2>309
                    for name,value in [("fast",speed2),("low",-speed2),("left",-r("faceAngle[1]")),("right",r("faceAngle[1]"))]:
                        if value>best.get(name,(-1e6,))[0]:
                            best[name]=value,sx,sy,speed1,speed2,r("faceAngle[1]")
            print("all sticks",held,counts,best,flush=True)
            for _,sx,sy,*_ in best.values():
                g.load_state(before)
                for j in range(1,12):
                    tick((0x4000,sx,sy) if j==1 else (0,0,0))
                    assert not ENTRY["pair"](g)
                    if j in (1,2,5):
                        show(j)
            continue
        for p in [(0x4000,0,0),(0x4000,-120,0),(0x4000,120,0)]:
            g.load_state(before)
            print("B before leaving",p)
            for j in range(1,7):
                tick(p if j==1 else (0,0,0))
                assert not ENTRY["pair"](g)
                if j<=2 or j==5:
                    show(j)
                if j<=2:
                    assert r('action')==0x300088e and r('forwardVel')>290
        g.load_state(before)
        for j in range(1,12):
            tick()
            assert not ENTRY["pair"](g)
            if j==1:
                assert r("action")==0x100088c and r("forwardVel")==v
                assert pool[r("floor")]==1507 and r("pos[1]")-r("floorHeight")>104.5
            if j in (1,4,5):
                show(j)
            if j==5:
                assert pool[r("floor")]==1653
            if j<=5:
                state = g.save_state()
                for button in (0x4000,0x2000):
                    g.load_state(state)
                    for k in range(1,32):
                        tick((button,0,0) if k==1 else (0,0,0))
                        assert not ENTRY["pair"](g)
                        if r("pos[1]")<=r("floorHeight"):
                            print("land",j+1,hex(button),k,pool.get(r("floor")),*r("pos"),r("forwardVel"))
                            break
                g.load_state(state)


if __name__=="__main__":
    for held in (True,False):
        test(held)
