"""JP Wafel transfers from the supplied floor-868 braking setup.

The only in-stage placement is the tick-160 comparison in braking.c.
Subsequent actions use pad input alone. Air ticks start one update
AFTER the transition into airborne butt slide.
"""
import csv
import math
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
PSS = HERE.parents[1]
R = runpy.run_path(str(PSS / "normal-entry/replay.py"))
BRAKE, SLIDE, AIR_SLIDE, FALL, HARD = 0x04000445, 0x00840452, 0x0300088e, 0x0100088c, 0x00020460


def stick(angle):
    radians = angle * math.pi / 32768
    def axis(x):
        u = round(100*x)
        return u + (6 if u>0 else -6 if u<0 else 0)
    return axis(math.sin(radians)), axis(-math.cos(radians))


def verify(held):
    g = R["enter_slide"](held)
    floors = {g.address(f"sSurfacePool[{i}]"):683+i+sum(i>=c for c in (968,970,972,974,1094))
              for i in range(1126)}
    def read(k):
        return g.read("gMarioState."+k)
    def floor():
        return floors[read("floor")]
    def tick(buttons=0,x=0,y=0):
        assert not buttons & 0x8000
        R["advance"](g,buttons | (0x8000 if held else 0),x,y)
        assert not g.read("gPlayer1Controller.buttonPressed") & 0x8000
    def show(tag):
        print(held,wait,tag,hex(read("action")),floor(),read("forwardVel"),
              read("faceAngle[1]"),*read("pos"),read("vel[1]"))

    with (HERE.parent / "braking-inputs.csv").open() as stream:
        rows = [tuple(map(int,row)) for row in list(csv.reader(stream))[1:]]
    for pad in [r[1:] for r in rows for _ in range(r[0])][:160]:
        tick(*pad)
    assert read("action")==BRAKE and g.read("gCameraMovementFlags")&0x2000
    # Mirror the negative-Z comparison. No other field is supplied.
    pos = (-4048.533333,4107.389160,3182.3)
    for i,v in enumerate(pos):
        g.write(f"gMarioState.pos[{i}]",v)
    g.write("gMarioState.floor",g.address("sSurfacePool[185]"))
    g.write("gMarioState.floorHeight",pos[1])
    g.write("gMarioState.faceAngle[1]",32176)
    g.write("gMarioState.forwardVel",35.)
    assert floor()==868
    seed = g.save_state()
    for wait,launch,landing,target in (
        (40,6,47 if held else 38,1576 if held else 1577),
        (88,11,90,1510),
        (91,12,89,1507),
    ):
        g.load_state(seed)
        for _ in range(wait):
            tick()
            assert read("action")==BRAKE and floor()==868
        show("last-brake")
        for n in range(1,launch+1):
            tick(0x4000 if n==1 else 0)
            assert read("action")==(AIR_SLIDE if n==launch else SLIDE)
        show("launch")
        for t in range(1,landing+6):
            if wait==88 and 2<=t<=8:
                tick()
            else:
                offset = -16384 if wait==40 else -6200 if wait==88 and t==1 else 0
                tick(0,*stick(read("faceAngle[1]")+offset-read("area.camera.yaw")))
            if t<landing:
                assert read("action")==(AIR_SLIDE if wait==40 or t<=30 else FALL)
            if wait==40 and t==24:
                assert floor()==1079 and read("vel[1]")==37.5
                show("bounce")
            if t>=landing:
                assert read("action")==(SLIDE if wait==40 else HARD)
                assert read("pos[1]")==read("floorHeight") and floor() not in (1652,1653)
            if t==landing:
                assert floor()==target
                if wait!=40:
                    assert read("forwardVel")>107
            if t==landing+1 and wait!=40:
                assert 30<read("forwardVel")<33
            if t in (landing-1,landing,landing+1,landing+5):
                show(t)


if __name__=="__main__":
    for held in (False,True):
        verify(held)
