"""Replay floor 982 returns without a 1008 push. Separate the assisted finishes."""
import argparse
import csv
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
BASE = runpy.run_path(str(HERE.parent / "feed-1041/verify.py"))
ENTRY, EAST, A = (BASE[k] for k in ("ENTRY", "EAST", "A"))
TARGET = 317.2113037109375
FACING = -20470
FIRST, LAST = 3585, 3710
FIELDS = ("route,trial,sample,action,x,y,z,vx,vy,vz,speed,yaw,floor,walls,"
          "box_action,child_seen,used_child").split(",")
TESTS = {"west": 3682, "near": 3702, "fast": 3701, "pass": 3701}
PICKUPS = {"near", "fast"}
NEUTRAL = (0, 0, 0)


def sequences():
    def route(folder, name):
        return ENTRY["controls"](HERE.parent / folder / "inputs.csv", FIRST)[name]

    def change(pads, left, right, up=None):
        out = pads.copy()
        out[3602 - FIRST:3604 - FIRST] = [(0, *left), (0, *right)]
        if up is not None:
            out[3626 - FIRST] = (8, *up)
        return out

    rear = route("early-east", "quick")[:19] + route("bypass-1192", "high")[19:]
    fast = route("into-1042", "fast42")
    paths = {
        "west": change(rear, (-25, -73), (-52, -101)),
        "near": change(route("into-1044", "near44"), (-123, -91), (-82, -103), (-52, -118)),
        "fast": change(fast, (-84, -55), (-111, -73), (-54, -122)),
    }
    for name, up in (("turn", (-34, -128)), ("speed", (-40, -128)), ("pass", (-55, -125))):
        paths[name] = change(fast, (19, -78), (88, -95), up)
    return paths


def finish_inputs(name):
    rows = ENTRY["read_rows"](HERE / "finish.csv")
    assert [int(r["after_pair"]) for r in rows] == list(range(1, 58))
    start = [(0, int(r[name + "_x"]), int(r[name + "_y"])) for r in rows]
    return start + BASE["FINISH"]["approach"][57:]


def replay(movie, held):
    g = EAST["STAGE"]["enter_slide"](held)
    floors = {g.address(f"sSurfacePool[{i}]"): 683 + i + sum(i >= c for c in (968, 970, 972, 974, 1094))
              for i in range(1126)}
    pool = [f"gObjectPool[{n}]" for n in range(240)]
    box, = [p for p in pool if g.read(p + ".behavior") == g.address("bhvExclamationBox")
            and g.read(p + ".oPosX") == -6385 and g.read(p + ".oPosZ") == 5770]
    star = g.address("bhvSpawnedStar")
    rows, trace = [], []

    def read(key):
        return g.read("gMarioState." + key)

    def step(pad=NEUTRAL):
        b, x, y = pad
        assert not b & A
        EAST["advance"](g, held, (b | (A if held else 0), x, y))
        contacts = BASE["walls"](g)
        assert 1008 not in contacts, (name, n, contacts)
        return contacts

    def record(trial, sample, contacts, child=None):
        return [name, trial, sample, f'{read("action"):08x}', *read("pos"), *read("vel"),
                read("forwardVel"), read("faceAngle[1]"), floors.get(read("floor"), -1),
                " ".join(map(str, contacts)), g.read(box + ".oAction"), int(child is not None),
                int(child is not None and read("usedObj") == child)]

    def finish(launch):
        assert read("action") == BASE["AIR"] and read("floorHeight") == -8191
        assert sum(e["type"] == "FLT_BEGIN_MOVEMENT_STEP" for e in g.frame_log()) == 1
        events = {}
        child = None
        for j, pad in enumerate(finish_inputs(name), 1):
            contacts = step(pad)
            if j == 2:
                assert read("action") == BASE["LAND"] and floors[read("floor")] == 1033
            if g.read(box + ".oAction") == 3:
                events.setdefault("box", j)
            if "box" in events and child is None:
                kids = [g.address(p) for p in pool if g.read(p + ".behavior") == star
                        and g.read(p + ".parentObj") == g.address(box)]
                if kids:
                    child, = kids
                    events["child"] = j
            if child is not None and read("usedObj") == child:
                events.setdefault("pickup", j)
            if j <= 2 or j in events.values():
                rows.append(record("both", launch + j, contacts, child))
        print(name, "assisted", events, hex(read("action")))
        assert events == {"box": 60, "child": 69, "pickup": 172}
        assert read("action") == 0x1904 and read("usedObj") == child

    prefix = EAST["pads"](movie)[:FIRST - 1]
    for n, q in EAST["inputs"](prefix, held):
        EAST["advance"](g, held, q)
    assert n == FIRST - 1 and read("forwardVel") == EAST["PEAK"]
    base = g.save_state()
    for name, pads in sequences().items():
        g.load_state(base)
        for n in range(FIRST, LAST + 1):
            prev = read("forwardVel")
            contacts = step(pads[n - FIRST] if n - FIRST < len(pads) else NEUTRAL)
            assert not ENTRY["pair"](g) and g.read(box + ".oAction") == 2
            row = record("controller", n, contacts)
            trace.append(row)
            speed, yaw = read("forwardVel"), read("faceAngle[1]")
            assert not (speed == TARGET and yaw == FACING and read("pos")[0] == 1622.33544921875
                        and -5041.17431640625 <= read("pos")[2] <= -5040.7373046875)
            if (speed * prev < 0 or abs(speed) == TARGET or n in (3585, 3613, 3627, LAST)
                    or {1007, 1009, 1041, 1189}.intersection(contacts)
                    or n == TESTS.get(name) or (name != "west" and 3698 <= n <= 3703)):
                rows.append(row)
            if n == TESTS.get(name):
                checkpoint = g.save_state()
            if name == "west" and n == 3683:
                assert contacts[-1] == 1041 and (speed, yaw) == (TARGET - 10, 15956)
            if name == "turn" and n == 3699:
                assert contacts[-1] == 1041 and (speed, yaw) == (28 - TARGET, -17863)
            if name == "speed" and n == 3671:
                assert (speed, yaw) == (TARGET, -1799)
        if not held or name not in TESTS:
            continue
        for trial in (("speed", "yaw", "both") if name in PICKUPS else ("both",)):
            g.load_state(checkpoint)
            if trial in ("speed", "both"):
                g.write("gMarioState.forwardVel", TARGET)
            if trial in ("yaw", "both"):
                g.write("gMarioState.faceAngle[1]", FACING)
            for j in range(1, 9):
                contacts = step()
                rows.append(record(trial, TESTS[name] + j, contacts))
                launch = trial == "both" and name in PICKUPS and j == 8
                assert ENTRY["pair"](g) == launch, (name, trial, j)
                if trial == "both":
                    if j == 8 and name not in PICKUPS:
                        assert read("forwardVel") == -(TARGET - j) and 1038 in contacts
                    else:
                        assert read("forwardVel") == (TARGET - j) * (-1 if j <= 3 else 1)
                    if j in (1, 4):
                        assert contacts[-1] == (1041 if j == 1 else 1189)
                        assert read("faceAngle[1]") == (-7554 if j == 1 else -14096)
            if trial == "both" and name in PICKUPS:
                finish(TESTS[name] + 8)
    return rows, trace


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    _, up = replay(args.movie, False)
    rows, held = replay(args.movie, True)
    assert up == held
    path = HERE / "observations.csv"
    if args.write:
        with path.open("w", newline="") as stream:
            csv.writer(stream, lineterminator="\n").writerows([FIELDS] + rows)
    assert ENTRY["read_rows"](path) == [dict(zip(FIELDS, map(str, row))) for row in rows]
    print(len(sequences()), "controller returns in both A histories,", len(up), "samples per history")


if __name__ == "__main__":
    main()
