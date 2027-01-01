"""Export the controller-only climbs for the static ledge calculator.

Run from the project root, with assertions. All alternative controls start
at checkpoints reached from the JP window warp in this invocation.
"""
from collections import Counter
import csv
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from brush_alt784 import history
from climb_continuous import A, read_csv, verify_stream, start, tick, observe

SUFFIXES = {
    "east": {
        6640: "steer784_charged steer784_equal13 turn784_charged_gain cross779_touch",
        6670: ("steer784_highX turn784_highX_gain cross779_lower cross779_upper "
               "cross779_early cross779_lift cross779_return cross779_gain"),
        6692: "steer784_streak",
    },
    "belly": {
        6636: ("brush784_trim brush784_pair brush784_early turn784_trim_gain "
               "turn784_least_gain cross779_belly"),
    },
}
FIELDS = "x y z speed yaw vy cam floor act".split()


def inspect(g, mesh, n):
    p = observe(g, mesh)
    assert "child" in p["events"] and "pickup" not in p["events"]
    assert g.read("gMarioState.squishTimer") == 0
    steps = []
    for event in g.frame_log():
        if event["type"] == "FLT_BEGIN_MOVEMENT_STEP":
            steps.append((event["stepNum"], event["stepType"]))
    return p, steps


def export(out, name, g, mesh, n, stats):
    p, steps = inspect(g, mesh, n)
    stats[p["action"]] += 1
    stats["quarters"] += len(steps)
    if p["z"] <= -1600:
        assert p["action"] in ("butt slide", "stomach slide"), (n,p)
        assert p["y"] == p["floorHeight"] and p["vy"] == 0
        assert steps == [(i, 2) for i in range(1,5)], (n, steps)
        stats["near"] += 1
        stats["wall"] += len(p["pushes"])
    print(name, n, *(p[k] for k in FIELDS), file=out)
    return p


def audit(g, mesh, saved):
    with (HERE/"t11-rail-unchanged.csv").open(newline="") as f:
        a, b = list(csv.DictReader(f))[:2]
    g.load_state(saved)
    for row in (a,b):
        if row is b:
            tick(g, (A,67,31))
        p, _ = inspect(g, mesh, int(row["sample"]))
        assert p["action"] == row["action"]
        for k in "x y z vx vy vz speed yaw cam floor".split():
            assert float(row[k]) == p[k], (k,row[k],p[k])
    # Exhaust the one-poll raw stick rectangle with only inherited A held.
    counts = Counter()
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(saved)
            tick(g, (A,x,y))
            counts[g.read("gMarioState.action"),mesh.get(g.read("gMarioState.floor"))] += 1
    print("6569 -> 6570", counts, flush=True)
    assert counts == {(0x008C0453,1409):65536}


def replay(out, name, stream):
    g, mesh = start()
    branches = SUFFIXES.get(name, {})
    saved = {}
    stats = Counter()
    for n in range(34,max(stream)+1):
        tick(g, stream[n])
        if n == 4245:
            assert "box" in observe(g, mesh)["events"]
        if n >= 4254:
            export(out, name, g, mesh, n, stats)
        if n in branches or (name == "belly" and n == 6569):
            saved[n] = g.save_state()
    print(name,max(stream),stats,flush=True)
    for t, names in branches.items():
        for suffix in names.split():
            g.load_state(saved[t])
            stats = Counter()
            with (HERE/(suffix+".csv")).open(newline="") as f:
                for n,row in enumerate(csv.DictReader(f), t+1):
                    assert int(row["sample"]) == n
                    pad = tuple(int(row[k]) for k in ("buttons","sx","sy"))
                    assert pad[0] == A
                    tick(g,pad)
                    p = export(out, suffix, g, mesh, n, stats)
                    for key,k in zip(("x","y","z","face","floor"),("x","y","z","yaw","floor")):
                        assert float(row[key]) == p[k], (n,key)
            print(suffix,t+1,n,stats,flush=True)
    if name == "belly":
        audit(g,mesh,saved[6569])


def check_controls(root, base, deep):
    # Each checkpoint belongs to an actual branch from the window. Restore
    # the whole snapshot for each input, changing no Mario or world fields.
    with Path("build/t11-static/ledge-histories.csv").open() as f:
        groups = {}
        counts = Counter()
        for r in csv.DictReader(f):
            key = (r["route"],int(r["sample"]))
            counts[key] += int(r["pairs"])
            groups[key] = int(r["sx"]), int(r["sy"])
        targets = {k:groups[k] for k,v in counts.items() if v==65536}
    g, mesh = start()
    branches = SUFFIXES[root]
    saved = {}
    for n in range(34,max(branches)+1):
        tick(g, base[n])
        if n == 4245:
            assert "box" in observe(g,mesh)["events"]
        if n in branches:
            saved[n] = g.save_state()
    action = 0x008C0453 if root == "belly" else 0x00840452
    counts = Counter()
    tests = 0
    chosen = ("cross779_belly",6684) if root == "belly" else ("cross779_early",6719)
    for t,names in branches.items():
        for name in names.split():
            g.load_state(saved[t])
            with (HERE/(name+".csv")).open() as f:
                for row in csv.DictReader(f):
                    n = int(row["sample"])
                    tick(g,tuple(int(row[k]) for k in ("buttons","sx","sy")))
                    if (name,n) not in targets:
                        continue
                    p, _ = inspect(g,mesh,n)
                    assert p["act"] == action and p["y"] == float(row["y"])
                    snap = g.save_state()
                    if (name,n) == chosen:
                        focus = snap
                    tests += 1
                    for sx,sy in [(0,0),(67,31),(7,0),(8,0),targets[name,n]] + [
                            (i,j) for i in (-128,0,127) for j in (-128,0,127) if i or j]:
                        for extra in (0,8,0x2000,0x2008,0x4000,0x4008,0x6000,0x6008):
                            g.load_state(snap)
                            tick(g,(A|extra,sx,sy))
                            post, _ = inspect(g,mesh,n+1)
                            assert post["input"] & 8  # INPUT_ABOVE_SLIDE
                            counts[post["act"],post["floor"]] += 1
                    g.load_state(snap)
    assert tests == (46 if root == "east" else 21)
    print(root, tests, "windows", sum(counts.values()), counts,flush=True)
    assert sum(counts.values())==tests*13*8 and all(k[0]==action for k in counts)
    if deep:
        counts.clear()
        for x in range(-128,128):
            for y in range(-128,128):
                g.load_state(focus)
                tick(g,(A,x,y))
                counts[g.read("gMarioState.action"),mesh.get(g.read("gMarioState.floor"))] += 1
        print(chosen, "A alone", counts, flush=True)
        assert sum(counts.values())==65536 and all(k[0]==action for k in counts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Python assertions required")
    east = read_csv(Path("build/climb-continuous.csv"))
    verify_stream(east)
    if "--check" in sys.argv:
        root = sys.argv[sys.argv.index("--check")+1]
        check_controls(root, east if root == "east" else history(root), "--deep" in sys.argv)
        sys.exit()
    with Path("build/t11-static/ledge-observed.txt").open("w") as out:
        replay(out,"east",east)
        for side in ("183","204","belly"):
            replay(out,side,history(side))
