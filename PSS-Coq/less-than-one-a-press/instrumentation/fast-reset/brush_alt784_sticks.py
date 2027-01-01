"""Next raw stick from the slow 784 contact, after a continuous window replay."""
import csv
import sys
from pathlib import Path
from collections import Counter

sys.path.insert(0,str(Path(__file__).resolve().parent))
from brush_alt784 import history,origin,tick,observe,A


def test(name):
    path=Path("build/brush_alt784-belly-"+name+".csv")
    if name=="trim":path=Path(__file__).with_name("brush784_trim.csv")
    with path.open() as fh:
        rows=list(csv.DictReader(fh))
    t=int(rows[0]["sample"])-1
    g,surf,_=origin(history("belly"),[t])
    for i,row in enumerate(rows,t+1):
        assert i==int(row["sample"])
        tick(g,(A,int(row["sx"]),int(row["sy"])))
        assert tuple(g.read("gMarioState.pos"))==tuple(float(row[a]) for a in ("x","y","z"))
    p=observe(g,surf)
    assert "child" in p["events"] and "pickup" not in p["events"]
    assert p["wall"]==784
    print("at",name,t,i,p["x"],p["y"],p["z"],p["yaw"],p["vx"],p["vz"],flush=True)
    r=lambda k:g.read("gMarioState."+k)
    saved=g.save_state()
    nexts=Counter()
    vx,vz=[],[]
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(saved)
            tick(g,(A,x,y))
            nexts[(surf.get(r("wall")),r("action"),r("faceAngle[1]"))]+=1
            vx.append(r("slideVelX"))
            vz.append(r("slideVelZ"))
    print("all next stick pairs",nexts,"X",min(vx),max(vx),"Z",min(vz),max(vz),flush=True)

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Python assertions required.")
    test(sys.argv[1])
