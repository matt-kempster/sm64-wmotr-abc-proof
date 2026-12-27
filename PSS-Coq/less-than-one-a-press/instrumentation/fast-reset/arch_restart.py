"""JP replay and finite stick grids for a second airborne slide in the finish room."""
import argparse
from collections import Counter
import csv
import math
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from controller_observe import observe
from controller_starts import tick
from controller_transitions import alternatives
from rory_arch import charged, advance, check_a
from rory_arch_flight import choose
from rory_bounces import aim


def turn(g, target):
    # Only the controller stick is set. The game computes the new heading.
    delta = target - g.read("gMarioState.faceAngle[1]")
    angle = round(math.asin(max(-1, min(1, delta / 512))) * 32768 / math.pi)
    return aim(g, angle)


def pad(g, p, i):
    if i < 48:
        return choose(g, p, 2090, i)
    if i <= 69:
        return turn(g, 1504)
    return aim(g, 3072 if i <= 83 else 16384)


def step(g, surfaces, control, held):
    p = advance(g, surfaces, control, held)
    assert p
    check_a(g, held)
    p["timer"] = g.read("gMarioState.actionTimer")
    p["state"] = g.read("gMarioState.actionState")
    p["slideX"] = g.read("gMarioState.slideVelX")
    p["slideZ"] = g.read("gMarioState.slideVelZ")
    return p


FIELDS = "action timer state floor x y z speed yaw vx vy vz slideX slideZ pushes events".split()
GOAL = {"box", "child", "pickup"}


def replay(movie, controls, release, writer, grids):
    g, s = charged(movie, release > 0, 2090)
    p = None
    rows = []
    checkpoints = {}
    for i in range(101):
        if release == 0 and i == 70:
            branch = g.save_state()
        if release == 101:
            if grids and i == 26:
                survey_approach(g, s)
            if grids and i == 48:
                survey_room(g, s)
            if i in (68, 69, 70, 71, 74, 79, 82, 83, 84, 90, 91, 92):
                checkpoints[i] = g.save_state()
            controls.append(pad(g, p, i))
        p = step(g, s, controls[i], i < release)
        rows.append(p)
        assert GOAL.isdisjoint(p["events"])
        if writer:
            writer.writerow(["same sticks", release, 2090+i, *controls[i], int(i < release),
                             *(p[k] for k in FIELDS)])
    report(release, rows)
    if release == 0:
        g.load_state(branch)
        up_tail(g, s, writer, grids)
    if checkpoints:
        transitions(g, s, controls, checkpoints)


def up_tail(g, s, writer, grids):
    # Same A-up history through 2159. Give the slower approach its own sticks.
    if grids:
        survey_up(g, s)
    rows = {}
    for i in range(70, 116):
        control = aim(g, -512 if i <= 85 else 6144 if i <= 98 else 16384)
        p = step(g, s, control, False)
        assert GOAL.isdisjoint(p["events"])
        rows[i] = p
        if writer:
            writer.writerow(["retimed", 0, 2090+i, *control, 0, *(p[k] for k in FIELDS)])
    assert rows[98]["speed"] == 60.076202392578125
    assert rows[106]["speed"] == 49.28541564941406
    assert rows[106]["vy"] == 16 and rows[107]["vy"] == 12
    for i in range(98, 115):
        p = rows[i]
        assert p["action"] == "butt slide air"
        assert p["timer"] == i-98 and p["state"] == int(i >= 106)
    assert rows[115]["action"] == "butt slide"
    print("Retimed A up", [(2090+i, rows[i]["action"], rows[i]["floor"],
                             rows[i]["speed"], rows[i]["yaw"]) for i in (98, 106, 115)])


def survey_up(g, s):
    start = g.save_state()
    counts = Counter()
    best = ()
    for rel in range(-6144, 1025, 512):
        g.load_state(start)
        for _ in range(70, 86):
            tick(g, aim(g, rel), False)
        mid = g.save_state()
        for r in range(0, 16385, 1024):
            g.load_state(mid)
            for i in range(86, 117):
                tick(g, aim(g, r), False)
                if g.read("gMarioState.action") & 0x800:
                    break
            else:
                counts["no launch"] += 1
                continue
            launch = observe(g, s)
            assert launch["action"] == "butt slide air"
            for j in range(1, 18):
                tick(g, aim(g, 16384), False)
                if g.read("gMarioState.action") != launch["act"]:
                    counts[observe(g, s)["action"]] += 1
                    break
                if g.read("gMarioState.actionState"):
                    bounce = observe(g, s)
                    for _ in range(j, 17):
                        tick(g, aim(g, 16384), False)
                    if observe(g, s)["action"] == "butt slide":
                        counts["landed"] += 1
                        best = max(best, (bounce["speed"], rel, r, i+2090))
                    else:
                        counts["other after bounce"] += 1
                    break
    g.load_state(start)
    print("A up", counts, best)
    assert counts == {"landed": 132, "other after bounce": 64,
                      "no launch": 58, "backward air kb": 1}
    assert best == (49.28541564941406, -512, 6144, 2188)


def transitions(g, s, controls, checkpoints):
    kinds = Counter()
    events = Counter()
    for start, snapshot in checkpoints.items():
        for _, _, seq in alternatives(controls[start]):
            g.load_state(snapshot)
            for i in range(start, 101):
                j = i - start
                p = step(g, s, seq[j] if j < len(seq) else controls[i], True)
                events.update(GOAL.intersection(p["events"]))
            kinds[p["action"]] += 1
    print("Movement comparisons through 2190", kinds, events)
    assert sum(kinds.values()) == 360 and not events


def report(release, rows):
    print("A held throughout" if release == 101 else f"A up from {2090+release if release else 'entry'}")
    for i in (40, 41, 59, 68, 69, 70, 71, 83, 91, 92, 95, 100):
        p = rows[i]
        print(i+2090, p["action"], p["timer"], p["state"], p["floor"],
              *(round(p[k], 4) for k in ("speed", "yaw", "x", "y", "z", "vy")))
    assert rows[40]["floor"] == 1585 and rows[40]["vy"] == 37.5
    assert rows[40]["timer"] == 40 and rows[40]["state"] == 1
    if release <= 41:
        assert rows[41]["vy"] == 9.375
        assert rows[59]["action"] == "butt slide" and rows[59]["floor"] == 1585
        assert all(p["action"] != "butt slide air" for p in rows[59:])
        return
    assert rows[41]["vy"] == 33.5
    assert rows[68]["timer"] == 68 and rows[68]["state"] == 1
    assert rows[69]["action"] == "butt slide" and rows[69]["floor"] == 1783
    assert rows[69]["timer"] == rows[69]["state"] == 0
    assert math.hypot(rows[70]["vx"], rows[70]["vz"]) > 202
    assert abs(math.hypot(rows[70]["slideX"], rows[70]["slideZ"]) - 100) < .001
    assert rows[71]["speed"] < 98
    assert rows[83]["speed"] == 76.03582000732422
    for i in range(83, 100):
        p = rows[i]
        assert p["action"] == "butt slide air"
        assert p["timer"] == i-83 and p["state"] == int(i >= 91)
    assert rows[91]["floor"] == 1795 and rows[91]["vy"] == 16
    assert rows[91]["speed"] == 65.24503326416016
    assert rows[92]["vy"] == 12
    assert max(p["y"] for p in rows[91:]) == -4547
    assert rows[100]["action"] == "butt slide" and rows[100]["timer"] == 0
    assert rows[100]["yaw"] - rows[83]["yaw"] == 8689


def survey_approach(g, s):
    # Branch before 2116. Check the first action change after 2121.
    start = g.save_state()
    air = observe(g, s)["act"]
    exits, bounces, falls, after = (Counter() for _ in range(4))
    farthest = {}
    for a in range(8192, 22529, 512):
        g.load_state(start)
        for _ in range(26, 32):
            tick(g, aim(g, a), True)
            assert g.read("gMarioState.action") == air
        mid = g.save_state()
        for b in range(0, 24577, 512):
            g.load_state(mid)
            bounce = None
            for i in range(32, 76):
                tick(g, aim(g, b) if bounce is None else turn(g, 960), True)
                if g.read("gMarioState.action") != air:
                    break
                if bounce is None and g.read("gMarioState.actionState"):
                    bounce = s[g.read("gMarioState.floor")]
                    bounces[bounce] += 1
            else:
                raise AssertionError("No action change through 2165")
            p = observe(g, s)
            exits[p["action"]] += 1
            if p["action"] == "freefall":
                falls[i+2090, p["floor"]] += 1
                for _ in range(18):
                    q = step(g, s, aim(g, 16384), True)
                    if q["act"] != p["act"]:
                        after[q["action"], q["floor"]] += 1
                        break
            if p["action"] == "butt slide":
                q = step(g, s, aim(g, 3072), True)
                assert q["action"] == "butt slide"
                for name, row in (("landing", p), ("first ground update", q)):
                    farthest[name] = max(farthest.get(name, ()), (row["z"], a, b))
    g.load_state(start)
    print("Approach", exits, bounces, falls, after, farthest)
    assert sum(exits.values()) == 1421 and bounces == {1585: 50}
    assert exits["butt slide"] == 50 and exits["freefall"] == 483
    assert after == {("backward air kb", 1653): 483}
    assert farthest["first ground update"][0] == 4988.96875


def survey_room(g, s):
    # Branch before 2138. The first grid's turn towards 960 is not assumed.
    start = g.save_state()
    counts = Counter()
    best = {}
    for target in range(480, 1751, 32):
        g.load_state(start)
        for _ in range(48, 70):
            tick(g, turn(g, target), True)
        assert observe(g, s)["action"] == "butt slide"
        ground = g.save_state()
        for rel in range(-16384, 16385, 1024):
            g.load_state(ground)
            for i in range(70, 94):
                tick(g, aim(g, rel), True)
                if g.read("gMarioState.action") & 0x800:
                    break
            else:
                counts["no launch"] += 1
                continue
            launch = observe(g, s)
            assert launch["action"] == "butt slide air"
            key = (launch["speed"], target, rel, i+2090)
            best["launch"] = max(best.get("launch", ()), key)
            for _ in range(17):
                tick(g, aim(g, 16384), True)
                if g.read("gMarioState.action") != launch["act"]:
                    counts[observe(g, s)["action"]] += 1
                    break
                if g.read("gMarioState.actionState") == 1:
                    p = observe(g, s)
                    counts["bounce"] += 1
                    key = (p["speed"], target, rel, i+2090)
                    best["bounce"] = max(best.get("bounce", ()), key)
                    break
            else:
                raise AssertionError("Flight unresolved after 17 moves")
    g.load_state(start)
    print("Room", counts, best)
    assert counts == {"bounce": 531, "backward air kb": 497, "no launch": 292}
    assert best["bounce"] == (65.24503326416016, 1504, 3072, 2173)


def run(movie, writer, grids):
    if writer:
        writer.writerow(["plan", "firstAUpOffset", "poll", "buttonsWithoutA", "stickX",
                         "stickY", "held", *FIELDS])
    controls = []
    # Offset 101 means held to the end. Offset zero also disables A at entry.
    for release in (101, 92, 41, 0):
        replay(movie, controls, release, writer, grids)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--csv", type=Path)
    ap.add_argument("--grids", action="store_true")
    opt = ap.parse_args()
    if opt.csv:
        with opt.csv.open("w", newline="") as f:
            run(opt.movie, csv.writer(f), opt.grids)
    else:
        run(opt.movie, None, opt.grids)
