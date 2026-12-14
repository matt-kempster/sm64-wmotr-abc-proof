"""Test controller approaches to the pre-1186 strip and separate assisted finishes."""
import argparse
import csv
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
V = runpy.run_path(str(HERE.parent / "incoming-1189/verify.py"))
ENTRY, E, A = V["ENTRY"], V["EAST"], V["A"]
SPEED, YAW = -320.2113037109375, -11646
FIRST = 3585
JOINS = {r["route"]:r for r in ENTRY["read_rows"](HERE / "joins.csv")}
assert len(JOINS) == 12 and len({r["z1186"] for r in JOINS.values()}) == 5
CHECK = {"dash": 3670, "coast": 3670, "wide": 3705, "near": 3711}
FIELDS = ("route,trial,sample,action,x,y,z,vx,vy,vz,speed,yaw,floor,walls,"
          "box_action,child_seen,used_child").split(",")


def controls():
    quick = ENTRY["controls"](HERE.parent / "early-east/inputs.csv", FIRST)["quick"]
    angle = ENTRY["controls"](HERE.parent / "into-1042/inputs.csv", FIRST)["fast42"]
    dash = quick.copy()
    dash[17:19] = [(0, 75, -73), (0, -15, -104)]
    dash[22] = (8, -99, -51)
    coast = quick[:22] + [(0, -41, -111)] * 4 + [(8, -49, -67), (0, 0, -120)]
    coast[17:19] = [(0, 23, -94), (0, -85, -126)]
    wide, near = angle.copy(), angle.copy()
    wide[17:19] = [(0, -12, -112), (0, -66, -62)]
    wide[41] = (8, -21, -74)
    near[17:19] = [(0, 69, -68), (0, -36, -39)]
    near[41] = (8, -35, -75)
    routes = {"dash": dash, "coast": coast, "wide": wide, "near": near}
    for name,r in JOINS.items():
        join = angle.copy()
        join[17:19] = [(0,int(r["x"+n]),int(r["y"+n])) for n in ("3602","3603")]
        join[41] = (8,-29,-80)
        routes[name] = join
    return routes


def finish(name):
    if name in JOINS:
        name = "join"
    rows = ENTRY["read_rows"](HERE / "finish.csv")
    assert [int(r["after_pair"]) for r in rows] == list(range(1, 59))
    start = [(0, int(r[name + "_x"]), int(r[name + "_y"])) for r in rows]
    return start + V["TAILS"]["upper"][58:]


def replay(movie, held, export, limits):
    g = E["STAGE"]["enter_slide"](held)
    floors = {g.address(f"sSurfacePool[{i}]"): 683 + i + sum(i >= c for c in (968,970,972,974,1094))
              for i in range(1126)}
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior") == g.address("bhvExclamationBox")
            and g.read(p+".oPosX") == -6385 and g.read(p+".oPosZ") == 5770]
    star = g.address("bhvSpawnedStar")
    rows, trace, history = [], [], []

    def read(key):
        return g.read("gMarioState." + key)

    def step(pad=V["NEUTRAL"]):
        b,x,y = pad
        assert not b & A
        E["advance"](g, held, (b | (A if held else 0), x, y))
        return [e["surface"]+683 for e in ENTRY["pushes"](g) if e["surface"] < 968]

    def row(trial, n, walls, child=None):
        return [name, trial, n, f'{read("action"):08x}', *read("pos"), *read("vel"),
                read("forwardVel"), read("faceAngle[1]"), floors.get(read("floor"), -1),
                " ".join(map(str,walls)), g.read(box+".oAction"), int(child is not None),
                int(child is not None and read("usedObj") == child)]

    def play_tail(trial, keep):
        events = {}
        child = None
        for j,pad in enumerate(finish(name), 1):
            walls = step(pad)
            if j == 2 and trial != "controller":
                assert read("action") == V["LAND"] and floors[read("floor")] == 1033
            if g.read(box+".oAction") == 3:
                events.setdefault("break", j)
            if "break" in events and child is None:
                kids = [g.address(p) for p in pool if g.read(p+".behavior") == star
                        and g.read(p+".parentObj") == g.address(box)]
                if kids:
                    child, = kids
                    events["child"] = j
            if child is not None and read("usedObj") == child and read("action") == 0x1904:
                events.setdefault("pickup", j)
            if keep and (j in (2,61,70,173) or j in events.values()):
                rows.append(row(trial, check+duration+j, walls, child))
        assert j == 173
        return events

    def supplied(speed, yaw, trial, expect, keep=False):
        g.load_state(cp)
        if speed is not None:
            g.write("gMarioState.forwardVel",speed)
        if yaw is not None:
            g.write("gMarioState.faceAngle[1]",yaw)
        turns = []
        for j in range(1,duration+1):
            prev = read("forwardVel")
            walls = step()
            if walls and read("forwardVel") * prev < 0:
                turns.append((j,walls[-1]))
            if offset and j==2:
                target = [2050.531982421875,-2175.08544921875,float(JOINS[name]["z1186"])]
                assert -4663.54296875 <= target[2] <= -4663.10888671875
                at_target = read("pos")==target and read("forwardVel")==SPEED and read("faceAngle[1]")==YAW
                assert at_target == expect
            if keep:
                rows.append(row(trial,check+j,walls))
            paired = ENTRY["pair"](g)
            assert paired == (expect and j==duration), (name, speed, yaw, j)
        if trial == "yaw" and not offset:
            assert turns == [(1,1186),(5,1041),(8 if name=="wide" else 9,1189)]
        if not expect:
            return
        assert turns == [(1+offset,1186),(4+offset,1041),(7+offset,1189)]
        assert read("action")==V["AIR"]
        assert read("forwardVel") == -speed-duration and read("floorHeight") == -8191
        assert sum(e["type"] == "FLT_BEGIN_MOVEMENT_STEP" for e in g.frame_log()) == 1
        events = play_tail(trial,keep)
        if keep:
            print(name,trial,"held",held,events)
        return events

    for n,pad in E["inputs"](E["pads"](movie)[:3584], held):
        E["advance"](g,held,pad)
    assert n == 3584 and read("forwardVel") == E["PEAK"]
    base = g.save_state()
    success = {"break":61, "child":70, "pickup":173}
    for name,pads in controls().items():
        g.load_state(base)
        offset = 2 if name in JOINS else 0
        duration = 11 + offset
        check = 3699 if offset else CHECK[name]
        # Store every comparison in memory, with selected cases also in the CSV.
        keep = not offset or name=="join01"
        for n in range(FIRST,check+duration+1):
            prev = read("forwardVel")
            walls = step(pads[n-FIRST] if n-FIRST<len(pads) else V["NEUTRAL"])
            speed,yaw = read("forwardVel"),read("faceAngle[1]")
            p = read("pos")
            assert not (speed == SPEED and yaw == YAW and p[:2] == [2050.531982421875,-2175.08544921875]
                        and -4663.54296875 <= p[2] <= -4663.10888671875)
            assert not ENTRY["pair"](g) and g.read(box+".oAction") == 2
            if name=="wide" and n<=check:
                assert not {1008,1009}.intersection(walls)
            r = row("controller",n,walls)
            trace.append(r)
            if n == check or (keep and (n in (3608,3614,3627) or n>=check-1 or speed*prev<0
                    or {1008,1009,1186}.intersection(walls))):
                rows.append(r)
            if name=="dash" and 3608<=n<=3670:
                history.append((n,*p,speed,yaw,r[12]))
            if n == check:
                expected = {"dash":(-SPEED,8508), "coast":(SPEED,-24158),
                            "near":(-276.45068359375,-16452), "wide":(-283.599609375,-29084)}
                if offset:
                    spec = JOINS[name]
                    assert walls[-1] == 1044 and prev>0 and speed<0
                    assert p == [float(spec["x1044"]),-2145.845947265625,float(spec["z1044"])]
                    expected[name] = (float(spec["speed1044"]),-23756)
                assert (speed,yaw) == expected[name], (name,speed,yaw)
                cp = g.save_state()
        if name in ("dash","coast"):
            continue
        assert play_tail("controller",keep) == {}
        supplied(SPEED-offset,None,"speed",False,keep)
        supplied(None,YAW,"yaw",False,keep)
        assert supplied(SPEED-offset,YAW,"both",True,keep) == (success if held else {})
        if held and limits and not offset:
            for i in (10492655,10492656,10492657,10492658,10492659,10494210,10494211):
                ok = 10492656<=i<=10494210 and (name=="wide" or i!=10492658)
                events = supplied(-i/32768,YAW,"boundary",ok)
                assert events == (success if ok else None)
            for a in range(-11649,-11644):
                ok = -11648<=a<=-11646
                events = supplied(SPEED,a,"facing",ok)
                assert events == (success if ok else None)
    if export and held:
        with export.open("w") as f:
            for rec in history:
                print(*rec,file=f)
    return rows,trace


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--write",action="store_true")
    ap.add_argument("--limits",action="store_true")
    ap.add_argument("--export",type=Path)
    args = ap.parse_args()
    up,a = replay(args.movie,False,None,False)
    held,b = replay(args.movie,True,args.export,args.limits)
    assert a==b
    rows = [["held" if h else "up",*r] for h,logs in enumerate((up,held)) for r in logs]
    fields = ["A",*FIELDS]
    path = HERE / "observations.csv"
    if args.write:
        with path.open("w",newline="") as f:
            csv.writer(f,lineterminator="\n").writerows([fields]+rows)
    assert ENTRY["read_rows"](path)==[dict(zip(fields,map(str,r))) for r in rows]
    print(len(controls()),"controller returns,",len(a),"matching samples per A history,",
          len(JOINS),"assisted pickups via five exact pre-1186 points")


if __name__ == "__main__":
    main()
