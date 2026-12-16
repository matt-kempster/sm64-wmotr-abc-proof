"""Controller-only climbs at the PSS tunnel exit. Counts are completed polls."""
import argparse
import csv
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
A = runpy.run_path(str(HERE / "access.py"))
R = A["R"]
ROOT = A["ROOT"]
FIELDS = ("tick","action","speed","x","y","z","floor_y","face_yaw","floor","camera_yaw")


def inputs(name):
    with (ROOT / name).open(newline="") as stream:
        return [(b,x,y) for n,b,x,y in (map(int,r) for r in list(csv.reader(stream))[1:])
                for _ in range(n)]


def moves(parts):
    return [(0,x,y) for n,x,y in parts for _ in range(n)]


corner = inputs("normal-entry/corner-inputs.csv")
braking = inputs("braking-speed/braking-inputs.csv")[:272] + [(0x4000,0,0)]
routes = {
    "climb": braking + moves([
        (57,0,98),(19,-64,-74),(20,-97,-10),(12,97,10),(8,50,-84),(7,35,-91),
        (7,85,-49),(4,95,-25),(5,98,-5),(16,97,14),(4,97,-15)]),
    "under": corner[:247] + moves([(36,85,67),(14,90,-61),(15,-29,-103),
                                     (3,-98,-45),(4,-24,-104)]),
    "return": corner[:247] + moves([(36,83,70),(13,82,-71),(14,-12,-106),
                                      (3,-105,19),(5,41,-100)]),
    "same": braking + moves([(57,0,98),(19,-64,-74),(20,-97,-10),(12,96,20),(14,44,-87)]),
    "narrow": corner[:244] + moves([(28,-100,0),(4,60,-35)]),
}
# First and last completed poll and exact gain on the monotone segment.
windows = {
    "climb": (380,432,151.79248046875),
    "under": (306,319,9.676025390625),
    "return": (305,318,3.789306640625),
    "same": (381,395,33.7314453125),
    "narrow": (276,276,0.),
}


def verify(held, export):
    game = R["enter_slide"](held)
    seed = game.save_state()
    floors = {game.address(f"sSurfacePool[{i}]"):683+i+sum(i>=b for b in (968,970,972,974,1094))
              for i in range(1126)}
    def read(k):
        return game.read("gMarioState."+k)

    def sample(i):
        return (i,f'{read("action"):08x}',read("forwardVel"),*read("pos"),read("floorHeight"),
                read("faceAngle[1]"),floors.get(read("floor"),-1),read("area.camera.yaw"))

    s = "sSurfacePool[185]."
    normal = game.read(s+"normal")
    top = A["plane"](A["TARGET"],[normal[k] for k in "xyz"],game.read(s+"originOffset"))
    for name,pads in routes.items():
        game.load_state(seed)
        start,end,gain = windows[name]
        assert len(pads)==end
        rows = [sample(0)]
        overhead = {}
        record = export and not held and name in ("climb","under")
        sequence = pads + [(0,0,0)]*(35 if record else 0)
        for i,(buttons,sx,sy) in enumerate(sequence,1):
            assert not buttons & 0x8000
            R["advance"](game,buttons | (0x8000 if held else 0),sx,sy)
            assert not game.read("gPlayer1Controller.buttonPressed") & 0x8000
            row = sample(i)
            rows.append(row)
            if i>end:
                continue
            assert row[8]!=868
            if name in ("climb","same"):
                if i==272:
                    assert row[1:3]==("04000445",131.33587646484375)
                if i==273:
                    assert row[1]=="00840452"
            if i<start:
                continue
            _,action,speed,x,y,z,h,yaw,floor,_ = row
            assert action=="00840452" and y==h and read("vel[1]")==0
            if i>start:
                assert y>rows[i-1][4],(name,i,y,rows[i-1][4])
            overhead[i] = top(int(x),int(z))
            if name in ("under","return","narrow"):
                assert overhead[i] is not None
            if name=="under":
                assert floor==(1581 if i<=308 else 1571 if i<=313 else 820)
            if name=="return" and i>310:
                assert floor==1571 and overhead[i]<overhead[i-1]
        assert rows[end][4]-rows[start][4]==gain
        if name=="climb":
            assert rows[start][8]==1580 and rows[end][8]==1523
            assert overhead[393] and overhead[394] and overhead[432] is None
        if name in ("same","return"):
            assert (int(x),int(z),floor)==(-3934,1724,1571)
            assert overhead[end]-y==533.2802734375
        if name=="narrow":
            assert (int(x),int(z),floor)==(-3934,1725,1571)
            assert overhead[end]-y==532.30224609375
        print(held,name,rows[start],rows[end],"rise",gain,"868 Y",overhead[end])
        if record:
            export.mkdir(exist_ok=True,parents=True)
            with (export/(name+".csv")).open("w",newline="") as out:
                w=csv.writer(out,lineterminator="\n")
                w.writerow(["frames","buttons","stick_x","stick_y"])
                w.writerows((1,*p) for p in sequence)
            with (export/(name+".trace.csv")).open("w",newline="") as out:
                w=csv.writer(out,lineterminator="\n")
                w.writerow(FIELDS)
                w.writerows(rows)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export",type=Path,help="optional A-up inputs and traces for filming")
    args=parser.parse_args()
    for held in (False,True):
        verify(held,args.export)
