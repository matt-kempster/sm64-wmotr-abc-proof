"""JP fast44. Change last air stick at 3603 and first walking stick at 3607.

The castle approach is prepared. All in-level branches use only controller
inputs after the ordinary warp. Kieran supplied the reference recordings and
nim identified T11. Pass --scan OUT.starts for joint3603.cpp and OUT.angles.
Grouping identical landing observations does not prove future equivalence.
"""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import sys
import runpy

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import CENTER, MOVE, UP, _driver, tick
from controller_observe import observe

LAND, WALK, DECEL = 0x04000471, 0x04000440, 0x0400044A


def start(movie, held):
    d = _driver()["S"]
    g, floors = d["start"](movie, held)
    for pad in d["paths"]()["fast44"][:18]:
        tick(g, pad, held)
    assert g.read("gMarioState.action") == 0x0100088C
    return g, floors


def scan(movie, out):
    g, floors = start(movie, True)
    read = lambda key: g.read("gMarioState." + key)
    root = g.save_state()
    walk = runpy.run_path(str(Path(__file__).resolve().parents[1] / "rear-walk/walk.py"))
    with out.with_suffix(".angles").open("w") as f:
        for h, (x, y) in walk["sticks"](g).items():
            print(h, x, y, file=f)
    counts = Counter()
    seen = set()
    with out.open("w") as f:
        for x, y in product(range(-128, 128), repeat=2):
            g.load_state(root)
            tick(g, (0, x, y), True)
            assert read("action") == LAND
            landing = (*read("pos"), read("forwardVel"), read("vel[0]"), read("area.camera.yaw"))
            if landing in seen:
                continue
            seen.add(landing)
            for _ in range(3):
                tick(g, CENTER, True)
            assert read("action") == LAND and read("faceAngle[1]") == -32768
            assert read("forwardVel") == landing[3]
            at_wall = read("pos")
            assert at_wall[1:] == [-4587, 6475]
            cam = read("area.camera.yaw")
            assert floors[read("floor")] == 1795
            print(x, y, *at_wall, read("forwardVel"), cam, 1795, file=f)
            tick(g, (UP, -127, 0), True)
            assert read("action") == WALK
            yaw = read("faceAngle[1]")
            counts[yaw] += 1
            tick(g, MOVE, True)
            assert read("action") == DECEL and read("faceAngle[1]") == 0

    print(len(seen), counts)

# (3603 raw X, Y, 3607 C-up X, Y) -> (poll, turning wall, speed, facing).
# The left-saturated input from the scan and the first alternative differ
# before 3614. Both converge to exactly the same 1189 departure.
CHECKS = {
    (-64, 16, -127, 0): (3689, 1189, 300.3150939941406, -5792),
    (-64, 16, -20, -120): (3689, 1189, 300.3150939941406, -5792),
    (-64, 16, -19, -120): (3661, 1201, 328.3150939941406, 18402),
    (-30, -128, 8, -80): (3669, 1184, 321.7839660644531, 8508),
    (38, 87, 8, -29): (3690, 1189, 297.8084716796875, -5792),
    (16, 53, 13, -53): (3683, 1041, 305.4384765625, 14824),
    (16, 53, 14, -53): (3690, 1189, 298.4384765625, -5792),
    (16, -49, 11, -39): (3684, 1194, -305.9346923828125, -25048),
}


def replay(movie, held, cases):
    g, floors = start(movie, held)
    root = g.save_state()
    for x, y, u, v in cases:
        g.load_state(root)
        print("A held" if held else "A up", "3603", x, y, "3607", u, v)
        control = {3603: (0, x, y), 3607: (UP, u, v), 3608: MOVE}
        expect = CHECKS.get((x, y, u, v))
        prev = None
        walls = []
        for n in range(3603, 3708):
            tick(g, control.get(n, CENTER), held)
            p = observe(g, floors)
            assert not set(p["events"]).intersection({"pair", "box", "child", "pickup"})
            if n == 3603:
                landing = p
            if n <= 3606:
                assert p["act"] == LAND and p["speed"] == landing["speed"]
            if n == 3607:
                assert p["act"] == WALK and g.read("gMarioState.actionState") == 1
            if n == 3608:
                assert p["act"] == DECEL and p["yaw"] == 0
            turn = prev is not None and p["speed"] * prev < 0
            if turn:
                walls.append(p["wall"])
            if expect and n == expect[0]:
                assert turn and (n, p["wall"], p["speed"], p["yaw"]) == expect
            if n in (3603, 3606, 3607, 3608, 3614, 3707) or turn or (n > 3608 and p["act"] != DECEL):
                print(n, p["action"], p["floor"], p["wall"], p["x"], p["z"], p["speed"], p["yaw"])
            prev = p["speed"]
            if n > 3608 and p["act"] != DECEL:
                break
        assert not expect or n >= expect[0]
        print("walls", walls)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("movie", type=Path)
    parser.add_argument("--scan", type=Path)
    parser.add_argument("--case", type=int, nargs=4, action="append")
    args = parser.parse_args()
    if args.scan:
        scan(args.movie, args.scan)
    else:
        cases = args.case or CHECKS
        for held in (True, False):
            replay(args.movie, held, cases)
