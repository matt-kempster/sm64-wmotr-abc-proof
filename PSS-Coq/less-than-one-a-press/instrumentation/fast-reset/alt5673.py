"""A west walk into the 1001 route at exactly -5673. See alt5673.md.

JP controller-only through 3678.  The comparison afterward supplies only
the indicated velocity fields. Kieran made the recording used for the
opening. nim identified the overlap at T11.
"""
from pathlib import Path
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from heading3618 import start, approach, tick, observe, CENTER, FIELDS
from controller_starts import _suffix

TURNS = list(zip((3619, 3625, 3631, 3637, 3644, 3657, 3667, 3676),
                 (770, 779, 770, 1130, 1139, 1001, 1198, 1191),
                 (-27095, -5673, -27095, -6243, 12857, -2465, 16539, -28809)))
FAST = -316.6427001953125
SPEEDS = {64: FAST, 40: -316.580078125}


def controls(y):
    seq = approach(4949)
    seq[3590-3572] = (0, 87, y)
    if y != 40:
        seq[3611-3572] = (2, -44, 81)
    seq[3612-3572:3615-3572] = [(0, -50, -122), (0, -31, -127),
                                (8, -43 if y == 40 else -37, -128)]
    return seq


def compare(g, surfaces, held, speed, yaw, tail):
    # From the actual arrival at 3678, substitute only these two fields,
    # either one by itself, or neither. The level position is unchanged.
    if speed is not None:
        g.write("gMarioState.forwardVel", speed)
    if yaw is not None:
        g.write("gMarioState.faceAngle[1]", yaw)
    events = {}
    for t in range(3679, 3857):
        pad = tail[t-3-3585] if 3684 <= t <= 3742 else CENTER
        pad = {3686: (0, 72, 80), 3691: (0, 69, 83)}.get(t, pad)
        tick(g, pad, held)
        if g.read("gCurrLevelNum") != 27 or g.read("gCurrentArea").is_null():
            break
        v = observe(g, surfaces)
        if t == 3679 and speed is not None and yaw is not None:
            assert v["wall"] == 1189 and v["yaw"] == -21650 - yaw
        if t == 3685 and "pair" in events:
            assert v["floor"] == 1033
        for tag in ("pair", "box", "child", "pickup"):
            if tag in v["events"]:
                events.setdefault(tag, t)
    return events


def run(movie, held):
    g, surfaces = start(movie, held)
    root = g.save_state()
    tail = _suffix("fast-5057")
    history = []
    for y in [40, *range(63, 73)]:
        g.load_state(root)
        seq = controls(y)
        turns = []
        for t in range(3572, 3679):
            pad = seq[t-3572] if t-3572 < len(seq) else CENTER
            prev = g.read("gMarioState.forwardVel")
            tick(g, pad, held)
            p = observe(g, surfaces)
            if t in (3593, 3614, 3618, 3678) or t >= 3619 and prev * p["speed"] < 0:
                print(y, held, t, p["x"], p["y"], p["z"], p["speed"], p["yaw"], p["floor"], p["wall"])
            if t >= 3614:
                history.append(tuple(p[k] for k in (*FIELDS, "pushes")))
                assert "pair" not in p["events"]
                if t == 3614:
                    assert p["action"] == "walking" and g.read("gMarioState.actionState") == 0
                    assert p["request"] and not p["first"]
                else:
                    assert p["action"] == "decelerating" and p["first"] and p["request"]
                if t <= 3618:
                    assert p["yaw"] == -5673
                if prev * p["speed"] < 0:
                    turns.append((t, p["wall"], p["yaw"]))
        assert turns == TURNS and p["floor"] == 1508
        arrival = g.save_state()
        speed = SPEEDS.get(y, FAST)
        yaw = -7312 if y == 40 else -7328
        success = {"pair": 3683}
        if held:
            success.update(box=3744, child=3753, pickup=3856)
        for vel, face in [(None, None), (None, yaw), (speed, None), (speed, yaw)]:
            g.load_state(arrival)
            events = compare(g, surfaces, held, vel, face, tail)
            print(y, held, vel, face, events)
            match = vel is not None and face is not None and y not in (63, 72)
            assert events == (success if match else {})
        if y in SPEEDS:
            lower = -316.402740478515625 if y == 64 else -316.567779541015625
            for value in (lower, lower + 1/32768):
                g.load_state(arrival)
                events = compare(g, surfaces, held, value, yaw, tail)
                print("threshold", y, held, value, events)
                assert events == (success if value == lower else {})
    return history


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    args = parser.parse_args()
    inherited = run(args.movie, True)
    released = run(args.movie, False)
    assert inherited == released
