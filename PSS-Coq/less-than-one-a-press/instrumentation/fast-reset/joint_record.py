"""Export the shared JP pad stream and reference states for the two 3690 endings.

Run from the workspace root. The opening movie and all derived recordings stay local.
The T11 spot is nim's. Kieran supplied the opening. A is held before entry.
"""
import argparse
import csv
from pathlib import Path
import runpy
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import joint3603 as j
from joint_finish import LO, PICKUP
from controller_observe import observe

S = j._driver()["S"]
E, A = S["E"], S["A"]


def controls(movie):
    result = dict(E["inputs"](E["pads"](movie)[:3584],True))
    tail = runpy.run_path(str(j.HERE.parent/"bypass-1192/road-west.py"))["TAIL"]
    seq = dict(enumerate(j.approach(0,-62),3585))
    seq.update(j.pads(-113,41,22,-85))
    seq.update(enumerate(tail,3695))
    for n in range(3585,4031):
        buttons, x, y = seq.get(n,j.CENTER)
        assert not buttons & A
        result[n] = (buttons | A,x,y)
    assert list(result) == list(range(34,4031))
    assert all(b & A for b,_,_ in result.values())
    return result


def export(movie, out):
    out.mkdir(exist_ok=True, parents=True)
    inputs = controls(movie)
    with (out/"both.csv").open("w",newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["frames","buttons","stick_x","stick_y"])
        w.writerows((1,*pad) for pad in inputs.values())
    g = E["STAGE"]["enter_slide"](True)
    floors = {g.address(f"sSurfacePool[{i}]"):683+i+sum(i>=c for c in (968,970,972,974,1094))
              for i in range(1126)}
    keys = "sample buttons stick_x stick_y action speed x y z floor_y face_yaw name floor wall pushes stars".split()
    prev = None
    def row(n):
        nonlocal prev
        pad = inputs[n]
        E["advance"](g,True,pad)
        p = observe(g,floors)
        stars = g.read("gMarioState.numStars")
        action = p["action"]
        if action != prev or n in (3584,3603,3607,3690,3691,3694,3755,3764,3867):
            print(n, action, round(p["speed"],4), p["yaw"], p["floor"], p["wall"], stars)
        prev = action
        return [n,*pad,f"{p['act']:08x}",p["speed"],p["x"],p["y"],p["z"],p["floorHeight"],
                p["yaw"],action,p["floor"],p["wall"]," ".join(map(str,p["pushes"])),stars],p
    common = []
    for n in range(34,3691):
        rec,p = row(n)
        common.append(rec)
    assert j.fields(p) == (1889.3065185546875,-2253.903564453125,-5819.15185546875,
                            297.581298828125,-5792,1507)
    cp = g.save_state()
    for name, end in (("actual",3797),("prepared",3983)):
        print(name)
        g.load_state(cp)
        if name == "prepared":
            g.write("gMarioState.forwardVel",LO)
            g.write("gMarioState.faceAngle[1]",-14033)
        events = {}
        with (out/(name+".csv")).open("w",newline="") as f:
            w = csv.writer(f,lineterminator="\n")
            w.writerow(keys)
            w.writerows(common)
            for n in range(3691,end+1):
                rec,p = row(n)
                for event in j.EVENTS.intersection(p["events"]):
                    events.setdefault(event,n)
                w.writerow(rec)
                assert rec[-1] == int(name=="prepared" and n>=3867)
        assert events == (PICKUP if name=="prepared" else {})
        print(name,events)


def verify_capture(out):
    """Check all post-input states of the local level-select recordings.

    The first controlled sample, 34, is logged at tick 42. Each row describes
    the completed sample, before applying any change for the following sample.
    """
    import struct
    for name, folder, last in (("actual","end",3797), ("prepared","star",3983)):
        with (out/(name+".csv")).open() as states, (out/folder/"states.csv").open() as capture:
            reference = csv.DictReader(states)
            recorded = csv.DictReader(capture)
            for _ in range(42):
                next(recorded)
            for n in range(34,last+1):
                exp, got = next(reference), next(recorded)
                assert int(exp["sample"]) == n == int(got["tick"])-8
                for field in ("action","face_yaw","speed","x","y","z","floor_y"):
                    a, b = exp[field], got[field]
                    if field not in ("action","face_yaw"):
                        a, b = struct.pack("f",float(a)), struct.pack("f",float(b))
                    assert a == b, (name,n,field,exp[field],got[field])
        print(name, last-33, "captured states matched")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    parser.add_argument("out",type=Path)
    parser.add_argument("--verify-capture",action="store_true",
                        help="also compare the local end/ and star/ recorder logs")
    args = parser.parse_args()
    export(args.movie,args.out)
    if args.verify_capture:
        verify_capture(args.out)
