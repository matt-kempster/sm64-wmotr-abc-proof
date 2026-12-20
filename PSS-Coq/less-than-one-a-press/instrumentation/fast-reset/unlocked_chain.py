"""Controller-only east exit from the finish room. See unlocked_chain.md."""
import argparse
from collections import Counter
from math import hypot
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[1] / "docs"))
from controller_starts import _driver, tick, B, CENTER, UP
from controller_observe import observe
from controller_transitions import alternatives
from walk3637 import aims
from wall_geometry import read_mesh

S = _driver()["S"]
EAST = runpy.run_path(str(HERE.parent / "rear-walk/alternatives.py"))["EAST"]
STICKS = runpy.run_path(str(HERE.parent / "rear-walk/walk.py"))["sticks"]
WALK = [(0, x, y) for x, y in EAST[:18] + [(24, -107), (14, -109), (3, -110), (-8, -110)]]
EXIT = (0, -29, -128)
AIR = (0, 0, 110)
WINDOWS = [3631, 3632, 3633, 3634, 3640, 3652, 3662]
END = 3673
DEATH = (1652, 1653)


def static_bounds():
    mesh = read_mesh()
    floors = [v for i, (_, ny, _, _, v) in mesh.items() if ny > .01 and i not in DEATH]
    east = [v for v in floors if max(p[0] for p in v) > -5128]
    print("static floors excluding death plane", len(floors),
          "extend east of -5128", len(east), "minimum Y", min(p[1] for v in east for p in v))


def step(g, surfaces, held, pad, prev):
    tick(g, pad, held)
    a = observe(g, surfaces)
    a["move"] = hypot(a["x"] - prev["x"], a["z"] - prev["z"])
    a["gap"] = hypot(a["x"] - 919, a["z"] + 5600)
    return a


def brief(a):
    return (a["action"], a["floor"], a["yaw"],
            *(round(a[k], 4) for k in ("x", "y", "z", "speed", "vx", "vz", "move", "gap")))


def compare(g, surfaces, held, checkpoints, pads):
    tally, actions = Counter(), Counter()
    for n in WINDOWS:
        cp, before = checkpoints[n]
        for name, side, seq in alternatives(pads[n]):
            g.load_state(cp)
            prev = before
            seen_air = "air" in prev["events"]
            tags = set()
            for t in range(n, END + 1):
                a = step(g, surfaces, held, seq[t-n] if t-n < len(seq) else pads[t], prev)
                tags.update(a["events"])
                if seen_air and "air" not in a["events"] and a["floor"] not in DEATH:
                    if "land" not in tags:
                        print("first landing", n, name, side, t, brief(a))
                    tags.add("land")
                    if abs(a["speed"]) >= 306:
                        tags.add("fastLand")
                seen_air |= "air" in a["events"]
                prev = a
                if t == n:
                    actions[n, a["action"]] += 1
                    if n == 3633 and name in ("Sustained stick", "B steering", "Z steering"):
                        print(n, name, side, brief(a))
                if t == 3665 and abs(a["speed"]) >= 306 and a["move"] >= 300:
                    tags.add("moving3665")
            tally["tested"] += 1
            tally.update(tags)
    print("alternatives", tally, actions)


def kick(g, surfaces, checkpoint):
    """Branch before 3631. The first B on this inherited-A path gives a jump kick."""
    cp, prev = checkpoint
    g.load_state(cp)
    attack = [(B, 0, 127), (0, 0, 127)] * 2
    for n, pad in enumerate(attack + [AIR] * 7 + [CENTER] * 3, 3631):
        a = step(g, surfaces, True, pad, prev)
        assert not a["first"] and not a["request"]
        if n in (3631, 3641, 3644):
            print("kick", n, brief(a))
        prev = a
    cp = g.save_state()
    walks = []
    aims_after_kick = aims(g, STICKS(g))
    for yaw, pad in sorted(aims_after_kick.items()):
        g.load_state(cp)
        a = step(g, surfaces, True, pad, prev)
        assert a["action"] in ("walking", "freefall") and a["yaw"] == yaw
        if a["action"] == "walking":
            assert a["move"] == 0 and a["floor"] == 1787
            walks.append(yaw)
        else:
            assert a["floor"] in DEATH and a["x"] > -5128
    print("3645 predictions", len(aims_after_kick), "walking", len(walks), min(walks), max(walks))
    for pad in [CENTER, (0, -120, 0), (0, 120, 0), (0, -58, -127), (B, 0, 110)]:
        g.load_state(cp)
        a = step(g, surfaces, True, pad, prev)
        print("3645", pad, brief(a))
        if a["action"] == "walking":
            print("3646", brief(step(g, surfaces, True, (0, 120, 0), a)))


def sweep(g, surfaces, held, checkpoint):
    cp, before = checkpoint
    g.load_state(cp)
    nearest = None
    tally = Counter()
    for yaw, pad in sorted(aims(g, STICKS(g)).items()):
        if not -6656 <= yaw <= -5150:
            continue
        tally["walk"] += 1
        g.load_state(cp)
        depart = step(g, surfaces, held, pad, before)
        if depart["action"] != "freefall":
            continue
        tally["freefall"] += 1
        air = g.save_state()
        for steer in [AIR, (0, 30, 110), (0, -30, 110), (0, 60, 110),
                      (0, -60, 110), (0, 0, 40), CENTER]:
            g.load_state(air)
            prev = depart
            tags = set(depart["events"])
            for t in range(3633, 3668):
                a = step(g, surfaces, held, steer, prev)
                tags.update(a["events"])
                if "air" not in a["events"] and a["floor"] not in DEATH:
                    tags.add("land")
                if min(a["x"], depart["x"]) <= -5128 or max(a["y"], depart["y"]) > -4587:
                    tags.add("outsideBounds")
                if abs(a["speed"]) >= 306 and a["move"] >= 300:
                    entry = (a["gap"], t, yaw, pad, steer, brief(a))
                    if nearest is None or entry < nearest:
                        nearest = entry
                prev = a
            tally["paths"] += 1
            tally.update(tags)
    print("sweep", tally, nearest)


def run(movie, held, full):
    print("held A", held)
    g, surfaces = S["start"](movie, held)
    prefix = S["paths"]()["fast44"][:25] + WALK + [EXIT]
    assert len(prefix) == 3632 - 3584 and all(not p[0] & UP for p in prefix)
    pads = dict(enumerate(prefix + [AIR] * (END - 3632), 3585))
    prev = observe(g, surfaces)
    checkpoints = {}
    flight = []
    for n, pad in pads.items():
        if n in WINDOWS:
            checkpoints[n] = g.save_state(), prev
        a = step(g, surfaces, held, pad, prev)
        if n in (3631, 3632, 3633, 3663, 3664, 3665, END):
            print(n, brief(a), a["pushes"])
        if n >= 3632:
            assert a["action"] == "freefall" and not a["request"] and not a["first"]
            assert a["floor"] in DEATH and a["x"] > -5128 and a["y"] <= -4587
            assert not {"pair", "box", "pickup"}.intersection(a["events"])
            flight.append(a)
        prev = a
    print("minimum travel after takeoff", min(a["move"] for a in flight[1:]),
          "closest", brief(min(flight, key=lambda a:a["gap"])))
    compare(g, surfaces, held, checkpoints, pads)
    if held:
        kick(g, surfaces, checkpoints[3631])
    if full:
        sweep(g, surfaces, held, checkpoints[3632])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--sweep", action="store_true")
    args = parser.parse_args()
    static_bounds()
    for held in (True, False):
        run(args.movie, held, args.sweep)
