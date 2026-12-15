"""Neutral exits with different supplied headings from two prepared JP starts."""
import csv
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
BASE = runpy.run_path(str(HERE / "landings.py"))
BRAKE, FALL, HARD, R = (BASE[key] for key in ("BRAKE", "FALL", "HARD", "R"))

NEGATIVE = (-4048.533333,4107.389160,3182.3)
POSITIVE = (-3934.233333,4113.002441,1154.6)
LAND = 0x04000471
# Position, supplied yaw, departure update, landing update, action, floor.
CASES = [
    (NEGATIVE,31696,10,34,LAND,1088),
    (NEGATIVE,31872,19,130,HARD,1442),
    (POSITIVE,1504,9,33,LAND,1580),
    (POSITIVE,4096,5,30,LAND,1581),
]


def verify(held):
    g = R["enter_slide"](held)
    floors = {g.address(f"sSurfacePool[{i}]"):683+i+sum(i>=c for c in (968,970,972,974,1094))
              for i in range(1126)}
    def tick(buttons=0,x=0,y=0):
        assert not buttons & 0x8000
        R["advance"](g,buttons | (0x8000 if held else 0),x,y)
        assert not g.read("gPlayer1Controller.buttonPressed") & 0x8000
    def read(k):
        return g.read("gMarioState."+k)

    with (HERE.parent / "braking-inputs.csv").open() as stream:
        rows = [tuple(map(int,row)) for row in list(csv.reader(stream))[1:]]
    for pad in [r[1:] for r in rows for _ in range(r[0])][:160]:
        tick(*pad)
    assert read("action")==BRAKE and g.read("gCameraMovementFlags")&0x2000
    seed = g.save_state()
    for pos,yaw,leave,land,action,target in CASES:
        g.load_state(seed)
        for i,v in enumerate(pos):
            g.write(f"gMarioState.pos[{i}]",v)
        g.write("gMarioState.floor",g.address("sSurfacePool[185]"))
        g.write("gMarioState.floorHeight",pos[1])
        g.write("gMarioState.faceAngle[1]",yaw)
        g.write("gMarioState.forwardVel",35.)
        for n in range(1,land+2):
            tick()
            a = read("action")
            f = floors[read("floor")]
            if n<leave:
                assert a==BRAKE and f==868
            elif n<land:
                assert a==FALL
            elif n==land:
                assert a==action and f==target and read("pos[1]")==read("floorHeight")
            if n in (leave,land,land+1):
                print(held,yaw,n,hex(a),f,read("forwardVel"),*read("pos"))


if __name__=="__main__":
    for held in (False,True):
        verify(held)
