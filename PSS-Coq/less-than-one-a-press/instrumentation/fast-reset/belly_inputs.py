"""Transport the east butt-slide approaches to stomach slide with raw JP inputs.

Run from the PSS project root using the project's Wafel JP Python with -B.
Only the conditional target counts, never target positions or velocities, are
read from the optional geometry table. Every tested poll starts from the PSS
window warp or from a checkpoint of that same continuous input history.
"""
import argparse
import csv
import math
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ledge_histories import A, HERE, SUFFIXES, history, read_csv, start, tick, observe, verify_stream
from climb_continuous import STAGE

LEADS = {
    ("turn784_charged_gain", 6683): (-7, -79),
    ("turn784_charged_gain", 6684): (16, -72),
    ("steer784_streak", 6738): (32, -68),
}
FIELDS = "x y z speed yaw vx vy vz cam floor floorHeight wall".split()


def prefix(belly):
    if belly:
        raw = history("belly")
        assert raw[6302] == (A, -50, 109)
        raw[6302] = (A, -49, 109)
    else:
        raw = read_csv(Path("build/climb-continuous.csv"))
        verify_stream(raw)
    return raw


def controls(name):
    with (HERE / (name + ".csv")).open(newline="") as f:
        return {int(row["sample"]): tuple(int(row[k]) for k in ("buttons", "sx", "sy"))
                for row in csv.DictReader(f)}


def ledge_targets():
    counts = Counter()
    with Path("build/t11-static/ledge-histories.csv").open() as f:
        for row in csv.DictReader(f):
            counts[row["route"], int(row["sample"])] += int(row["pairs"])
    targets = {key for key,n in counts.items() if n == 65536}
    assert len(targets) == 67
    return targets


def position(g, mesh, belly):
    p = observe(g, mesh)
    assert "child" in p["events"] and "pickup" not in p["events"]
    assert p["action"] == ("stomach slide" if belly else "butt slide")
    assert p["vy"] == 0 and p["floorHeight"] == p["y"]
    return (*[p[k] for k in FIELDS], g.read("gMarioState.slideVelX"),
            g.read("gMarioState.slideVelZ"), g.read("gMarioState.slideYaw"), tuple(p["pushes"]))


def reachable(belly):
    raw = prefix(belly)
    g, mesh = start()
    delay = 5 if belly else 0
    branches = SUFFIXES["east"]
    samples, saved = {}, {}
    for n in range(34,6705+delay):
        tick(g, raw[n])
        if n == 4245:
            assert "box" in observe(g, mesh)["events"]
        if n == 4254:
            assert "child" in observe(g, mesh)["events"]
        if belly and 4447 <= n <= 4459:
            print(n, raw[n], observe(g, mesh)["action"])
        if n >= 6300+delay:
            key = n-delay
            samples["original",key] = position(g, mesh, belly)
            if key in branches:
                saved[key] = g.save_state()
    leads = {}
    for branch,names in branches.items():
        for name in names.split():
            g.load_state(saved[branch])
            for n, (sample,pad) in enumerate(controls(name).items(), branch+1):
                assert sample == n
                tick(g,pad)
                samples[name,n] = position(g, mesh, belly)
                if belly and (name,n) in LEADS:
                    leads[name,n] = g.save_state()
    return g,mesh,samples,leads


def compare():
    _,_,base,_ = reachable(False)
    g,mesh,belly,leads = reachable(True)
    assert len(leads) == 3
    assert len(base) == len(belly) == 1548
    paired = Counter()
    for key,p in base.items():
        assert belly[key] == p, (key,p,belly[key])
        paired[key[0]] += 1
    def margin(p):
        x, z = int(p[0]), int(p[2])
        return min(x + 7484, -5087 - x, z + 4330, -1265 - z)
    inside = {k for k,p in belly.items() if margin(p) >= 0}
    inset = {k for k,p in belly.items() if margin(p) >= 84}
    print("In rail scan", len(inside), "with 84-cell margin", len(inset))
    assert len(inside) == 1370 and len(inset) == 1361
    assert set(LEADS) <= inset
    print("Matched",sum(paired.values()),paired,flush=True)
    for key in leads:
        print("Lead",key,belly[key],flush=True)
    return g,mesh,belly,leads,inset


def point(vector):
    return vector[0], vector[2]


def cell_move(a,b):
    return max(abs(int(a[0])-int(b[0])), abs(int(a[1])-int(b[1])))


def displacements(g, previous):
    # Use only actual wall contacts. A quarter without a recorded push
    # has no logged first probe, and cannot be used as a later origin.
    groups = {}
    q = 0
    for event in g.frame_log():
        if event["type"] == "FLT_BEGIN_MOVEMENT_STEP":
            assert event["stepType"] == 2
            q = event["stepNum"]
            groups[q] = []
        elif event["type"] == "FLT_WALL_PUSH" and q:
            groups[q].append(event)
    assert list(groups) == [1,2,3,4]
    origin = previous
    for step,pushes in groups.items():
        if not pushes:
            origin = None
            continue
        first, last = point(pushes[0]["from"]), point(pushes[-1]["to"])
        if origin:
            yield step, cell_move(origin,first), cell_move(origin,last), math.dist(origin,last)
        origin = last
    if origin:
        assert origin == point(g.read("gMarioState.pos"))


def next_inputs(g, mesh, readings, leads, deep):
    for key,snapshot in leads.items():
        name, ref = key
        original = readings[key]
        prior = original[0], original[2]
        g.load_state(snapshot)
        tick(g, (A, *LEADS[key]))
        p = observe(g,mesh)
        print("Next",name,ref+6,LEADS[key],p,list(displacements(g,prior)),flush=True)
        assert p["action"] == "stomach slide" and p["input"] & 8
        if not deep:
            continue
        counts = Counter()
        intended = Counter()
        corrected = Counter()
        distance = 0.
        for x in range(-128,128):
            for y in range(-128,128):
                g.load_state(snapshot)
                tick(g,(A,x,y))
                assert g.read("gMarioState.input") & 8
                counts[g.read("gMarioState.action"),mesh.get(g.read("gMarioState.floor"))] += 1
                for step,i,j,d in displacements(g,prior):
                    intended[i] += 1
                    corrected[j] += 1
                    distance = max(distance,d)
        print("Sweep",name,ref+5,counts,intended,corrected,distance,flush=True)
        assert counts == {(0x008C0453,1404):65536}
        assert sum(intended.values()) == sum(corrected.values()) == 4*65536


def bounds(g, prior, name, n, maxima):
    # Sliding records the magnitude in forwardVel before the reflections.
    # A push overwrites velocity, so using the post-reflection components to
    # reconstruct earlier quarters would be incorrect. Bound each component
    # by the pre-reflection magnitude instead. Count the initial refresh too.
    start, pushes, action = prior, [], None
    for event in g.frame_log():
        if event["type"] == "FLT_EXECUTE_ACTION":
            assert action is None
            action = event
        if event["type"] == "FLT_BEGIN_MOVEMENT_STEP":
            assert event["stepType"] == 2
            pushes.append([0.,0.])
        if event["type"] == "FLT_WALL_PUSH" and pushes:
            for i,j in enumerate((0,2)):
                pushes[-1][i] += event["to"][j] - event["from"][j]
    assert len(pushes) == 4 and action is not None
    assert action["action"] == 0x008C0453
    pos = point(action["pos"])
    speed = abs(g.read("gMarioState.forwardVel"))
    assert speed <= 100
    for q,shift in enumerate(pushes,1):
        poll = [abs(u-v) for u,v in zip(pos,start)] if q==1 else [0.,0.]
        for axis in (0,1):
            limit = speed/4 + .01 + poll[axis]
            for key,value in (("intended",limit),("corrected",limit+abs(shift[axis])),
                              ("refresh",poll[axis]),("wall",abs(shift[axis]))):
                if key not in maxima or maxima[key][0] < value:
                    maxima[key] = (value,name,n,q,axis)
    if "speed" not in maxima or maxima["speed"][0] < speed:
        maxima["speed"] = (speed,name,n)


def button_checks(g,mesh,pad):
    snap = g.save_state()
    held = 0
    # No A-release variant is required for a geometric hit. Separately
    # try letting go of the inherited button for this last input.
    choices = [(0,0),(67,31),(7,0),(8,0),pad] + [
        (i,j) for i in (-128,0,127) for j in (-128,0,127) if i or j]
    for x,y in choices:
        for mask in (0,8,0x2000,0x2008,0x4000,0x4008,0x6000,0x6008):
            for a in (A,0):
                g.load_state(snap)
                if a:
                    tick(g,(A|mask,x,y))
                    held += 1
                else:
                    STAGE["advance"](g,mask,x,y)
                    assert not g.read("gPlayer1Controller.buttonPressed") & A
                p = observe(g,mesh)
                assert p["action"] == "stomach slide" and p["input"] & 8
                assert p["y"] == p["floorHeight"] and p["vy"] == 0
                assert "child" in p["events"]
    g.load_state(snap)
    return held


def original_windows(targets):
    """Recheck the 21 pre-existing belly windows without the alignment tweak."""
    raw = history("belly")
    g,mesh = start()
    ((branch,names),) = SUFFIXES["belly"].items()
    for n in range(34,branch+1):
        tick(g,raw[n])
        if n == 4245:
            assert "box" in observe(g,mesh)["events"]
    saved = g.save_state()
    for name in names.split():
        g.load_state(saved)
        for n,pad in controls(name).items():
            prior = point(g.read("gMarioState.pos"))
            tick(g,pad)
            if (name,n) in targets:
                state = position(g,mesh,True)
                local = {}
                bounds(g,prior,name,n,local)
                yield (name,"",n,*pad,1,0,*state[:-1],
                       local["intended"][0],local["corrected"][0])


def test_family(targets, path):
    raw = prefix(True)
    g,mesh = start()
    branches = SUFFIXES["east"]
    saved, maxima, angle = {}, {}, {}
    count, held = 0, 0
    rows = []
    for n in range(34,6710):
        if n >= 6305:
            prior = point(g.read("gMarioState.pos"))
        tick(g,raw[n])
        if n == 4245:
            assert "box" in observe(g,mesh)["events"]
        if n >= 6305:
            position(g,mesh,True)
            bounds(g,prior,"original",n,maxima)
            count += 1
            if n-5 in branches:
                saved[n-5] = g.save_state()
    for branch,names in branches.items():
        for name in names.split():
            g.load_state(saved[branch])
            for n,pad in controls(name).items():
                prior = point(g.read("gMarioState.pos"))
                tick(g,pad)
                state = position(g,mesh,True)
                bounds(g,prior,name,n+5,maxima)
                count += 1
                if (name,n) in targets or (name,n) in LEADS:
                    local = {}
                    bounds(g,prior,name,n+5,local)
                    rows.append((name,n,n+5,*pad,int((name,n) in targets),
                                 int((name,n) in LEADS),*state[:-1],
                                 local["intended"][0],local["corrected"][0]))
                if (name,n) in targets:
                    bounds(g,prior,name,n+5,angle)
                    held += button_checks(g,mesh,pad[1:])
    print("Across", count, maxima)
    print("On arrival at windows", angle, "button cases with A or without",held,"each")
    assert held == 46*13*8 and count == 1548
    assert len(rows) == 49
    assert maxima["intended"][0] < 12 and maxima["corrected"][0] < 21
    assert angle["intended"][0] < 10 and angle["corrected"][0] < 17
    rows.extend(original_windows(targets))
    assert len(rows) == 70 and {(r[0], r[1] or r[2]) for r in rows if r[6]} == targets
    if path:
        with path.open("w",newline="") as f:
            out = csv.writer(f,lineterminator="\n")
            out.writerow(["suffix","butt_sample","stomach_sample","buttons","sx","sy",
                          "full_overlap","earlier_lead",*FIELDS,"slideVx","slideVz",
                          "slideYaw","arrival_intended_limit","arrival_corrected_limit"])
            out.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deep", action="store_true")
    parser.add_argument("--targets", action="store_true")
    parser.add_argument("--family", action="store_true")
    parser.add_argument("--rows", type=Path, help="also write aligned windows and earlier leads")
    args = parser.parse_args()
    g,mesh,readings,leads,inset = compare()
    if args.targets:
        targets = ledge_targets()
        print("Earlier east windows now aligned", len(targets.intersection(readings)))
        assert len(targets.intersection(readings)) == 46
        assert targets.intersection(readings) <= inset
    next_inputs(g,mesh,readings,leads,args.deep)
    if args.family or args.rows:
        test_family(ledge_targets(), args.rows)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
