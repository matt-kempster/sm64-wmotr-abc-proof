"""Export the held-A floor 985 carry line and check the JP gameplay recording."""
import argparse
import csv
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from arch_edge import schedule, step, GOAL
from rory_arch import E, A, archpad, CENTER


def export(movie, directory):
    directory.mkdir(parents=True, exist_ok=True)
    g = E["STAGE"]["enter_slide"](True)
    surfaces = {g.address(f"sSurfacePool[{i}]"): 683+i+sum(i>=c for c in (968,970,972,974,1094))
                for i in range(1126)}
    start = dict(E["inputs"](E["pads"](movie)[:461], True))
    assert min(start) == 34
    with (directory/"carry.csv").open("w",newline="") as f, (directory/"carry-pads.csv").open("w",newline="") as h:
        log, pads = csv.writer(f), csv.writer(h)
        log.writerow("sample buttons stick_x stick_y name action speed x y z floor_y face_yaw floor vx vy vz timer state pushes events".split())
        pads.writerow("frames buttons stick_x stick_y".split())
        p = None
        for n in range(34,2191):
            if n < 462:
                b,x,y = start[n]
                cmd = b & ~A, x, y
            elif n < 2032:
                cmd = archpad(n)
            elif n <= 2153:
                cmd = schedule(g, "carry", p, n-2032)
            else:
                cmd = CENTER
            p = step(g, surfaces, cmd, True)
            assert GOAL.isdisjoint(p["events"])
            b,x,y = cmd
            pads.writerow([1,b|A,x,y])
            log.writerow([n,b|A,x,y,p["action"],f"{p['act']:08x}",
                          *(p[k] for k in "speed x y z floorHeight yaw floor vx vy vz timer state".split()),
                          " ".join(map(str,p["pushes"])), " ".join(p["events"])])
            if n in (535,2031,2032,2068,2069,2084,2110,2111,2112,2136,2144,2153,2190):
                print(n,p["action"],p["floor"],p["speed"],p["timer"],p["state"])
            if n==2068:
                assert p["floor"]==985 and p["action"]=="butt slide"
            if n in (2069,2136):
                assert p["action"]=="butt slide air" and p["timer"]==p["state"]==0
            if n==2084:
                assert p["floor"]==1585 and p["vy"]==30
            if n==2110:
                assert p["floor"]==1783 and p["speed"]==204.4361114501953
            if n==2144:
                assert p["floor"]==1788 and p["vy"]==16
        for _ in range(10):
            pads.writerow([1,A,0,0])


def verify(directory):
    with (directory/"carry.csv").open() as f, (directory/"tail"/"states.csv").open() as c:
        rows = list(csv.DictReader(f))
        scene = list(csv.DictReader(c))
    assert len(scene)==2199 and len(rows)==2157
    for n,r in enumerate(rows,34):
        observed = scene[n+8]
        assert int(r["sample"])==n==int(observed["tick"])-8
        for field in ("action","speed","x","y","z","floor_y","face_yaw"):
            a,b = r[field],observed[field]
            if field not in ("action","face_yaw"):
                a,b = struct.pack("f",float(a)),struct.pack("f",float(b))
            assert a==b,(n,field,r[field],observed[field])
    print(len(rows),"reference states agree with JP recording")


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("out",type=Path)
    ap.add_argument("--verify",action="store_true")
    opt = ap.parse_args()
    if opt.verify:
        verify(opt.out)
    else:
        export(opt.movie,opt.out)
