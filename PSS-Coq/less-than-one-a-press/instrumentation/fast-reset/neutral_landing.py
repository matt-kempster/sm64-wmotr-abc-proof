"""Compare neutral input on two distinct JP landing actions at floor 1795.

The normal window entry follows the prepared castle approach. Keep A inherited
or up for the full run. Each checkpoint below follows controller inputs only.
"""
from argparse import ArgumentParser
from collections import Counter
from math import hypot
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import B, CENTER, _driver
from controller_transitions import WIDTH, alternatives
from movement1512 import advance
from rollout20560 import schedule


def step(g, s, pad, held, prev):
    p = advance(g, s, pad, held)
    assert p is not None
    p["dx"], p["dz"] = p["x"] - prev["x"], p["z"] - prev["z"]
    p["travel"] = hypot(p["dx"], p["dz"])
    p["horizontal"] = hypot(p["vx"], p["vz"])
    return p


def show(t, p):
    print(t, p["action"], p["yaw"], p["floor"], p["neutral"],
          *[round(p[k], 6) for k in ("speed", "x", "z", "vx", "vz", "horizontal",
                                     "dx", "dz", "travel")], p["pushes"])


def compare(g, s, root, held, t, prev):
    counts = Counter()
    for family, label, seq in alternatives(CENTER):
        g.load_state(root)
        p = prev
        for i in range(5):
            p = step(g, s, seq[i] if i < len(seq) else CENTER, held, p)
            if i == 0:
                counts[p["action"]] += 1
        if p["travel"] >= 306 and abs(p["speed"]) >= 306:
            counts["travel306at5"] += 1
            print("fast at fifth", held, family, label)
            show(t+4, p)
    print("menu", held, t, WIDTH, sorted(counts.items()))


def run(movie, held):
    g, s = _driver()["S"]["start"](movie, held)
    path = schedule()
    for t in range(3585, 3620):
        p = advance(g, s, path[t], held)
    assert p["action"] == "backward rollout"
    print("held", held, "action yaw floor neutral speed x z vx vz horizontal dx dz travel pushes")
    landed = step(g, s, (0, -127, 0), held, p)
    show(3620, landed)
    assert landed["action"] == "freefall land stop" and landed["yaw"] == -32269
    root = g.save_state()
    compare(g, s, root, held, 3621, landed)
    for pad in ((0, 7, 0), (0, 8, 0), (B, 0, 0)):
        g.load_state(root)
        p = step(g, s, pad, held, landed)
        show(3621, p)
        if pad[1] == 7:
            assert p["neutral"] and p["speed"] == p["travel"] == 0
        elif pad[1] == 8:
            assert not p["neutral"] and p["action"] == "walking" and p["speed"] < -336
    if not held:
        assert p["action"] == "punching" and p["speed"] == 10
        return
    assert p["action"] == "jump kick" and p["speed"] < -335
    ends = {}
    for y in (0, 127):
        g.load_state(root)
        p = step(g, s, (B, 0, 0), held, landed)
        for _ in range(3622, 3631):
            p = step(g, s, (0, 0, y), held, p)
        before = g.save_state()
        for aim in (-127, 127):
            g.load_state(before)
            touch = step(g, s, (0, aim, 0), held, p)
            assert touch["action"] == "freefall land" and touch["yaw"] == -32269
            print("air stick y", y, "last air x", aim)
            show(3631, touch)
            floor = g.save_state()
            compare(g, s, floor, held, 3632, touch)
            for x in (7, 8):
                g.load_state(floor)
                q = touch
                for t in (3632, 3633, 3634):
                    q = step(g, s, (0, x, 0), held, q)
                    show(t, q)
                    assert q["action"] == "freefall land" and q["yaw"] == touch["yaw"]
                    assert q["neutral"] == (x == 7)
                    if x == 7:
                        assert all(q[k] == touch[k] for k in ("speed", "vx", "vz", "dx", "dz"))
                    assert q["dz"] == 0 and 735 in q["pushes"]
                ends[y, aim, x] = q
                cp = g.save_state()
                stop = step(g, s, CENTER, held, q)
                assert stop["speed"] == 0 and stop["action"] == "freefall land stop"
                g.load_state(cp)
                kick = step(g, s, (B, 0, 0), held, q)
                show(3635, kick)
                assert kick["action"] == "jump kick" and kick["yaw"] == q["yaw"]
    for y in (0, 127):
        a, b, c = ends[y, -127, 7], ends[y, -127, 8], ends[y, 127, 7]
        assert b["speed"] - a["speed"] > 18 and a["x"] - c["x"] > 70
        if y == 127:
            assert a["speed"] < -323 and b["speed"] > -305
            assert a["dx"] == 24.265625 and a["x"] - c["x"] == 70.71875
        print("air Y", y, "speed saved", b["speed"]-a["speed"],
              "change in X by stick threshold", a["x"]-b["x"],
              "change in X by last air aim", a["x"]-c["x"])


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("movie", type=Path)
    args = parser.parse_args()
    for history in (True, False):
        run(args.movie, history)
