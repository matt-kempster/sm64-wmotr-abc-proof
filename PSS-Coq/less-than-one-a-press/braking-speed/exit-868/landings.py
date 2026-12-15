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


def check_flight(rows):
    # Row 0 is the transition, 1..89 are full air updates, 90 lands.
    # Use the integer XZ queries for the two triangle projections.
    def projected(index, x, z):
        points = (runpy.run_path(str(HERE.parent / "access-868/access.py"))["TARGET"]
                  if index == 868 else
                  ((1375,-2280,-5309),(1142,-2369,-5755),(993,-2369,-5614)))
        weights = [(az-z)*(bx-ax)-(ax-x)*(bz-az)
                   for (ax,_,az),(bx,_,bz) in zip(points,points[1:]+points[:1])]
        assert min(weights) >= 0 and sum(weights) > 0
        h = sum(w*p[1] for w,p in zip(weights,points[2:]+points[:2])) / sum(weights)
        return x,h,z

    assert len(rows) == 91
    assert rows[0][3] == 105.25799560546875
    assert rows[-1] == (1184.9512939453125,-2347.401611328125,-5633.658203125,
                        107.99878692626953,26528)
    start = projected(868,-3945,1861)
    end = projected(1510,int(rows[-1][0]),int(rows[-1][2]))
    assert abs(rows[0][1]-start[1]) < 1 and abs(rows[-1][1]-end[1]) < 1
    assert start[1]-end[1] <= 2+684+75*(89-18)
    assert rows[0][1]-rows[19][1] == 684
    assert all(rows[k][1]-rows[k+1][1] <= 75 for k in range(90))
    yaw = rows[-1][4]
    angle = yaw*math.pi/32768
    def dot(p):
        return p[0]*math.sin(angle)+p[2]*math.cos(angle)
    assert all(row[4]==yaw for row in rows[31:])
    assert max(rows[i][3]-rows[i-1][3] for i in range(31,91)) <= 0.16
    assert max(rows[i][3]-dot(rows[i])+dot(rows[i-1]) for i in range(31,90)) <= 1
    travel = dot(rows[89])-dot(rows[32])
    assert travel <= dot(end)-dot(start)+300
    assert travel <= dot(end)-dot(rows[32])+200
    assert max(abs(rows[32][k]) for k in (0,2)) <= 8192
    print("last 57 full updates, projected travel",travel,"yaw",yaw)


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
        assert read("forwardVel")=={40:230.6639404296875,88:465.4608154296875,
                                    91:480.1356201171875}[wait]
        show("last-brake")
        for n in range(1,launch+1):
            tick(0x4000 if n==1 else 0)
            assert read("action")==(AIR_SLIDE if n==launch else SLIDE)
        show("launch")
        def row():
            return (*read("pos"),read("forwardVel"),read("faceAngle[1]"))
        rows = [row()]
        for t in range(1,landing+6):
            if wait==88 and 2<=t<=8:
                tick()
            else:
                offset = -16384 if wait==40 else -6200 if wait==88 and t==1 else 0
                tick(0,*stick(read("faceAngle[1]")+offset-read("area.camera.yaw")))
            if wait==88:
                rows.append(row())
                if t==landing:
                    check_flight(rows)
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
                expected = {40:38.924564361572266 if held else 51.090660095214844,
                            88:107.99878692626953,91:118.9999771118164}
                assert read("forwardVel")==expected[wait]
            if t==landing+1 and wait!=40:
                assert read("forwardVel")=={88:32.95833206176758,91:31.18994140625}[wait]
            if t in (landing-1,landing,landing+1,landing+5):
                show(t)


if __name__=="__main__":
    for held in (False,True):
        verify(held)
