"""Fast sidestep to wall 1001. See fast1001.md.

The normal PSS warp follows the local castle setup. Kieran developed the
opening movie and nim identified T11. The two optional heading changes in
the comparisons are the only in-stage edits. Samples count completed polls.
"""
import argparse
import json
from itertools import zip_longest
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import _driver, _suffix, tick, CENTER, MOVE
from controller_observe import observe
from fast1198 import button_check

# Row IDs in fast1205/starts or bend-inputs/starts, not file line numbers.
# X, Z and speed at 3618, first supplied yaw, yaw supplied after 3673.
ROUTES = {
    13292: (-5923.0, 2339.44775390625, -371.6427001953125, -5673, -7328),
    43928: (-5915.9736328125, 2339.620361328125, -371.626708984375, -5680, -7328),
    6516: (-5923.0, 2343.81884765625, -371.2449951171875, -5704, -7376),
}
TURNS = list(zip((3619, 3624, 3629, 3634, 3641, 3653, 3663, 3671),
                 (770, 779, 770, 1130, 1139, 1001, 1198, 1191)))


def controls(key):
    pads = list(_driver()["S"]["paths"]()["fast44"][:22])
    if key == 13292:
        pads[16:19] = [(0, 5, -122), (0, -51, -121), (0, -100, -14)]
        up = -112, -124
    elif key == 43928:
        pads[16:18] = [(0, -101, -108), (0, -117, -56)]
        up = -115, -122
    elif key == 6516:
        pads[:15] = [(0, -46, -117)]*15
        pads[16:18] = [(0, -61, -102), (0, -57, -114)]
        up = -111, -116
    elif key == 14483:
        pads[17:19] = [(0, -32, -106), (0, -71, -85)]
        up = -114, -123
    elif key == 783:
        pads[16:18] = [(0, -5, -118), (0, -17, -118)]
        pads[19] = (2, -6, -5)
        up = 10, -21
    else:
        raise KeyError(key)
    return pads + [(8, *up), MOVE]


def check_actions(g, surfaces, held, pad):
    """Compare a C-up tap against earlier action changes on 3607."""
    base = g.save_state()
    for buttons in (0, 8, 0x2000, 0x2008, 0x4000, 0x4008, 0x6000, 0x6008):
        for next_pad in (MOVE, CENTER):
            g.load_state(base)
            tick(g, (buttons, *pad[1:]), held)
            first = observe(g, surfaces)["action"]
            tick(g, next_pad, held)
            for _ in range(3609, 3619):
                tick(g, CENTER, held)
            p = observe(g, surfaces)
            print("3607", held, hex(buttons), next_pad[2], first,
                  "3618", p["action"], p["x"], p["z"], p["speed"], p["yaw"])
            if buttons != 8 or next_pad == CENTER:
                assert abs(p["speed"]) < 368.75 or p["z"] > 3000
    g.load_state(base)


def run(movie, held, buttons):
    g, surfaces = _driver()["S"]["start"](movie, held)
    root = g.save_state()
    tail = _suffix("fast-5057")
    history = []
    for key in [*ROUTES, 14483, 783]:
        g.load_state(root)
        seq = controls(key)
        for t in range(3585, 3619):
            pad = seq[t-3585] if t-3585 < len(seq) else CENTER
            if key == 13292 and t == 3607:
                check_actions(g, surfaces, held, pad)
            tick(g, pad, held)
            p = observe(g, surfaces)
            if t == 3607:
                assert p["wall"] == 735 and g.read("gMarioState.actionState") == 1
                assert g.read("gMarioState.actionArg") == 0
            if t >= 3608:
                assert p["yaw"] == 0 and p["first"] and p["request"]
                assert p["action"] == "decelerating"
            if key == 13292 and t == 3609:
                assert list(p["pushes"]) == [1648, 1648, 1648, 1647]
                assert p["x"] == -5923
            if t in (3607, 3608, 3609, 3618):
                print(key, held, t, p["action"], p["x"], p["z"], p["speed"], p["yaw"])
            if t >= 3607:
                history.append(tuple(p[k] for k in ("act", "x", "y", "z", "speed", "yaw",
                                                       "floor", "wall", "pushes", "first", "request")))
        if key == 14483:
            assert abs(p["z"]-2329.071) < .001 and abs(p["x"]+5919.950) < .001
            continue
        if key == 783:
            for t in range(3619, 3694):
                tick(g, CENTER, held)
            p = observe(g, surfaces)
            assert (p["wall"], p["yaw"], p["speed"]) == (1001, 6374, -297.7839660644531)
            print("natural", t, p["wall"], p["speed"], p["yaw"])
            continue
        x, z, speed, yaw, late = ROUTES[key]
        assert (p["x"], p["z"], p["speed"]) == (x, z, speed)
        if buttons and key == 13292:
            button_check(g, surfaces, held)
        aim = g.save_state()
        for early, second in ((False, False), (True, False), (True, True)):
            g.load_state(aim)
            if early:
                g.write("gMarioState.faceAngle[1]", yaw)
            turns, events = [], {}
            prev = speed
            for t in range(3619, 3852):
                if t == 3674 and second:
                    if buttons and key == 13292:
                        button_check(g, surfaces, held)
                    g.write("gMarioState.faceAngle[1]", late)
                pad = tail[t+2-3585] if 3679 <= t <= 3737 else CENTER
                tick(g, pad, held)
                if g.read("gCurrLevelNum") != 27 or g.read("gCurrentArea").is_null():
                    break
                p = observe(g, surfaces)
                if t <= 3678 and prev*p["speed"] < 0:
                    turns.append((t, p["wall"]))
                prev = p["speed"]
                if early and t == 3673:
                    assert turns == TURNS
                    assert p["floor"] == 1508 and p["speed"] == speed+55
                if second:
                    if t in (3619, 3653, 3671, 3673, 3674, 3678, 3680):
                        print(key, t, p["x"], p["z"], p["speed"], p["yaw"], p["wall"], p["floor"])
                    if t == 3674:
                        assert p["wall"] == 1189
                    if t == 3678:
                        assert p["action"] == "freefall" and p["speed"] == -speed-60
                    if t == 3680:
                        assert p["floor"] == 1033
                for tag in ("pair", "box", "child", "pickup"):
                    if tag in p["events"]:
                        events.setdefault(tag, t)
            print("trial", key, held, early, second, turns, events)
            expected = {"pair": 3678} if second else {}
            if second and held:
                expected.update(box=3739, child=3748, pickup=3851)
            assert events == expected
    return history


def prepare(out):
    """Join the existing controller rows to their actual C-up poll."""
    seen = set()
    with out.open("w") as rows:
        for name in ("fast1205/starts", "bend-inputs/starts"):
            table = out.parent.parent / name
            with table.open() as states, table.with_suffix(".jsonl").open() as pads:
                for j, (line, path) in enumerate(zip_longest(states, pads)):
                    assert line is not None and path is not None
                    n, x, y, z, speed, yaw, floor = line.split()
                    assert int(n) == j and float(z) == 6475 and int(yaw) == 0
                    t = 3584 + len(json.loads(path))
                    key = (x, speed, t)
                    if key not in seen:
                        print(name, t, line.strip(), file=rows)
                        seen.add(key)
    print("merged rows", len(seen))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--buttons", action="store_true")
    parser.add_argument("--rows", type=Path, help="Also combine the two local search tables")
    args = parser.parse_args()
    if args.rows:
        prepare(args.rows)
    held_rows = run(args.movie, True, args.buttons)
    up_rows = run(args.movie, False, args.buttons)
    assert held_rows == up_rows
    print("Both A histories agree on the controller approach.")
