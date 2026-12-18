"""JP side1198 row 8866 on the earlier charge. See join5841.md.

Kieran made the reference movie and nim identified T11. The ordinary window
warp follows the local castle setup. Only comparison() supplies PSS state.
"""
import argparse
import csv
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from heading3618 import start, approach, tick, observe, CENTER, record, FIELDS
from controller_starts import _suffix
from fast1198 import button_check

SPEED = -314.37835693359375
YAW = -7536
TURNS = [(3619, 770), (3624, 779), (3629, 770), (3635, 785),
         (3644, 1140), (3656, 997), (3666, 1197), (3673, 1191)]


def controls():
    seq = approach(4949)
    seq[3590 - 3572] = (0, -79, -88)
    seq[3612 - 3572:] = [(0, -57, -118), (8, -58, -126), (0, 0, -120)]
    return seq


def comparison(g, surfaces, held, speed, yaw, tuned=True):
    # Only the two lines guarded below change Mario at the end of 3676.
    if speed is not None:
        g.write("gMarioState.forwardVel", speed)
    if yaw is not None:
        g.write("gMarioState.faceAngle[1]", yaw)
    tail = _suffix("fast-5057")
    events = {}
    for j in range(1, 179):
        pad = tail[3675+j-3585] if j <= 64 else CENTER
        if j == 8:
            pad = (0, 72, 80)
        if j == 13:
            pad = (0, -91, 61) if tuned else (0, 69, 83)
        tick(g, pad, held)
        if g.read("gCurrLevelNum") != 27 or g.read("gCurrentArea").is_null():
            break
        p = observe(g, surfaces)
        if speed == SPEED and yaw == YAW and tuned:
            if j in (1, 5, 7, 8, 66, 75, 178):
                print(3676+j, p["action"], p["wall"], p["floor"], p["speed"], p["yaw"])
            if j == 1:
                assert (p["wall"], p["yaw"]) == (1189, -14114)
            if j == 5:
                assert p["action"] == "freefall" and p["speed"] == -SPEED-5
            if j == 7:
                assert p["floor"] == 1033
        for event in ("pair", "box", "child", "pickup"):
            if event in p["events"]:
                events.setdefault(event, 3676+j)
    print("held", held, "speed", speed, "yaw", yaw, "tuned", tuned, events)
    expected = {}
    if speed == SPEED and yaw == YAW:
        expected = {"pair": 3681}
        if held and tuned:
            expected.update(box=3742, child=3751, pickup=3854)
    assert events == expected


def run(movie, held, out, buttons):
    rows = [] if out else None
    g, surfaces = start(movie, held, rows)
    seq = controls()
    turns, history = [], []
    for t in range(3572, 3677):
        pad = seq[t-3572] if t-3572 < len(seq) else CENTER
        last = g.read("gMarioState.forwardVel")
        tick(g, pad, held)
        p = observe(g, surfaces)
        if out:
            record(rows, t, pad, p)
        if t < 3614:
            continue
        history.append(tuple(p[k] for k in (*FIELDS, "pushes")))
        assert p["action"] == "decelerating" and "pair" not in p["events"]
        if last*p["speed"] < 0:
            turns.append((t, p["wall"]))
        if last*p["speed"] < 0 or t in (3614, 3618, 3676):
            print(t, p["wall"], p["floor"], p["x"], p["z"], p["speed"], p["yaw"])
        if t == 3618:
            assert (p["yaw"], p["speed"]) == (-5841, -357.67633056640625)
        if t == 3619:
            assert (p["x"], p["z"]) == (-5895, 2421.5419921875)
        if t == 3673:
            assert p["speed"] == -302.67633056640625
    assert turns == TURNS
    assert (p["floor"], p["x"], p["z"], p["speed"], p["yaw"]) == (
        1508, 1688.3743896484375, -5579.98193359375, -299.67633056640625, -28977)
    if out:
        out.mkdir(parents=True, exist_ok=True)
        with (out / ("held.csv" if held else "up.csv")).open("w", newline="") as f:
            writer = csv.writer(f)
            writer.writerow(("sample", "buttons_excluding_held_A", "stick_x", "stick_y", *FIELDS))
            writer.writerows(rows)
    if buttons:
        button_check(g, surfaces, held)
    arrival = g.save_state()
    for speed, yaw, tuned in [(None, None, True), (None, YAW, True), (SPEED, None, True),
                              (SPEED+1/32768, YAW, True), (SPEED, YAW, False),
                              (SPEED, YAW, True)]:
        g.load_state(arrival)
        comparison(g, surfaces, held, speed, yaw, tuned)
    return history


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--out", type=Path, help="Controller traces through 3676 only")
    parser.add_argument("--buttons", action="store_true", help="Compare 2304 pads on 3677")
    args = parser.parse_args()
    a = run(args.movie, True, args.out, args.buttons)
    b = run(args.movie, False, args.out, args.buttons)
    assert a == b
    print("Both A histories agree from 3614 to 3676.")
