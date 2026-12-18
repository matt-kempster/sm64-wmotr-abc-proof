"""JP controller changes at the 3633 landing. See walk3637.md for scope."""
import argparse
from collections import Counter
from itertools import product
from math import hypot
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_observe import observe
from controller_search import parent_pads, search, settings
from controller_starts import STARTS, CENTER, B, Z, UP, begin, tick
from transition_routes import blocks, studies

QUERY = settings(studies()["land-side-588"]["query"])
START = QUERY["start"]
FIRST = STARTS[START]["sample"]
assert FIRST == 3581 and STARTS[START]["kind"] == "controller"
WALK = [(0, -13, -126)] * 2
STEER = (0, 120, 45)
EAST = [(0, -120, 0)] * 3 + [(UP, -120, 0), (0, 0, -120)]


def opening(base):
    return parent_pads(QUERY, 1, FIRST, base)[:3636-FIRST]


def aims(g, sticks):
    """One stick per predicted integer walking facing at this precise state."""
    face = g.read("gMarioState.faceAngle[1]")
    cam = g.read("gMarioState.area.camera.yaw")
    out = {}
    for angle, xy in sticks.items():
        delta = (angle + cam - face + 32768) % 65536 - 32768
        yaw = face + max(-2048, min(2048, delta))
        out.setdefault(yaw, (0, *xy))
    return out


def sweep(movie):
    g, surfaces, base = begin(movie, True, START)
    for p in opening(base):
        tick(g, p, True)
    sticks = runpy.run_path(str(HERE.parent / "rear-walk/walk.py"))["sticks"](g)
    root = g.save_state()
    first = aims(g, sticks)
    counts, actions = Counter(), Counter()
    air = []
    for h, p in first.items():
        g.load_state(root)
        tick(g, p, True)
        a = observe(g, surfaces)
        assert a["yaw"] == h and a["action"] == "walking"
        mid = g.save_state()
        for k, q in aims(g, sticks).items():
            g.load_state(mid)
            tick(g, q, True)
            r = observe(g, surfaces)
            assert r["yaw"] == k
            counts[r["action"], r["floor"]] += 1
            if r["action"] == "freefall":
                assert not r["first"] and not r["request"] and r["speed"] < -336
                air.append((k, r["vx"], p, q))
        # Independently check other actions on 3638 with the same walk.
        for b, x, y in product((B, Z, UP, B | UP, Z | UP), (-120, 0, 120), (-120, 0, 120)):
            g.load_state(mid)
            tick(g, (b, x, y), True)
            r = observe(g, surfaces)
            actions[b, r["action"], r["floor"]] += 1
    print("3637 facings", len(first), "walk trials", sum(counts.values()), counts)
    print("freefall", len(air), "facings", len({r[0] for r in air}),
          "lowest", min(air), "highest", max(air), "least west", max(r[1] for r in air))
    print("alternative buttons", sum(actions.values()), actions)


def compare(movie, name, controls, starts, **goal):
    job = dict(start=START, program=blocks(opening(lambda _: None) + controls),
               tail="center", history="both", ticks=3745-FIRST, keep=5,
               windows=",".join(str(i-FIRST) for i in starts), **goal)
    outcome = next(row for row in search(movie, job) if row["type"] == "result")
    assert outcome["size"] == "1" and not outcome["partial"]
    for run in outcome["runs"]:
        changes = run["transitions"]
        trace = (run["rows"][0] if run["hits"] else
                 next(r for r in changes["rows"] if r.get("reference")))["trace"]
        print(name, "held" if run["held"] else "up",
              "original matches", run["hits"], "last sample", trace[-1]["sample"],
              "alternatives", changes["tested"], "matches", changes["hits"],
              "pair", changes["events"]["pair"], "pickup", changes["events"]["pickup"])
        assert not run["events"]["pair"] and not run["events"]["pickup"]
        if not run["held"]:
            assert not run["hits"]
        for i, cur in enumerate(trace):
            n = cur["sample"]
            if n in (3623, 3633, 3636, 3637, 3638, 3639, 3640, 3641, 3643, 3651, 3652) or (
                    run["held"] and n > 3641 and
                    ("reverse" in cur["events"] or {903, 1041, 1189}.intersection(cur["pushes"]))):
                prev = trace[i-1]
                moved = hypot(cur["x"] - prev["x"], cur["z"] - prev["z"])
                print(n, cur["action"], cur["floor"], cur["yaw"], cur["speed"], "moved", round(moved, 4),
                      *[round(cur[k], 4) for k in ("x", "y", "z", "vx", "vz")],
                      int(cur["request"]), int(cur["first"]), cur["pushes"])
        if name == "west" and run["held"]:
            assert run["hits"] == 1
            takeoff = trace[3638-FIRST-1]
            assert takeoff["yaw"] == 1568 and "takeoff" in takeoff["events"]
            for n in range(3638, 3652):
                p = trace[n-FIRST-1]
                assert p["action"] == "freefall" and not p["request"] and not p["first"]
            assert trace[3652-FIRST-1]["speed"] == 0
        if name == "east" and run["held"]:
            assert 1041 in trace[3720-FIRST-1]["pushes"]
    return outcome


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--sweep", action="store_true", help="Also check representative walk headings.")
    args = parser.parse_args()
    compare(args.movie, "west", WALK + [STEER] * 14,
            (3636, 3637, 3638, 3639, 3640, 3643, 3648, 3651),
            after=3651-FIRST, through=3651-FIRST, physical=306, travel=306, action="freefall")
    compare(args.movie, "east", EAST, (3637, 3638, 3639, 3640, 3641, 3713, 3719, 3720),
            after=3641-FIRST, order="1041 1189", x=1903.3, z=-5795.4, radius=1,
            min=315.642, max=315.644, yaw=-14322, angle=0)
    if args.sweep:
        sweep(args.movie)


if __name__ == "__main__":
    main()
