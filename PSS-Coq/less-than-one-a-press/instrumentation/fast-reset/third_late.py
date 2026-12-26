"""Replay the eight later 1690 contacts from third_turn.cpp in Wafel JP."""
import argparse
from collections import Counter
from math import hypot
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from air_landing import air_sticks, describe
from controller_starts import B, Z, UP, CENTER, MOVE, _driver
from rory_approach import advance, alternatives
from west1193_rory import physical


# fast44 through 3622. Each line records batch, row, camera on 3604,
# stick override at 3620, sticks on 3623-26, C-up stick, expected Y and yaw.
# Batch 10 comes from bend1200/sticks (one-based). For the others use
# drop-direction/paths[batch - 13] and decode row as the two raw axes.
CASES = [
    (10, 3070, 0, None, [(-40,-125),(-83,-118),(-103,-121),(-121,-118)], (-75,-92), -1842.730713, 26683),
    (10, 5644, 1, None, [(-49,-123),(-92,-117),(-110,-116),(-128,-112)], (-108,-119), -1843.129761, 26675),
    (2759, 3328, 1, None, [(-53,-128),(-56,-110),(-120,-124),(-126,-108)], (-115,-128), -1842.830444, 26678),
    (2759, 3585, 1, None, [(-53,-128),(-56,-110),(-120,-124),(-126,-108)], (-114,-127), -1842.730713, 26683),
    (2885, 18433, 2, (-7,-78), [(-32,-107),(-79,-118),(-103,-127),(-97,-6)], (-56,-127), -1843.129761, 26675),
    (2885, 18691, 2, (-7,-78), [(-32,-107),(-79,-118),(-103,-127),(-97,-6)], (-55,-125), -1842.730713, 26684),
    (3168, 8449, 2, (-4,-31), [(-32,-107),(-79,-118),(-103,-127),(-95,-97)], (-95,-127), -1842.830444, 26678),
    (3168, 9993, 2, (-4,-31), [(-32,-107),(-79,-118),(-103,-127),(-95,-97)], (-89,-119), -1842.730713, 26684),
]


def cases():
    fast = _driver()["S"]["paths"]()["fast44"]
    for batch, row, camera, change, sticks, aim, y, yaw in CASES:
        pads = dict(enumerate(fast[:38], 3585))
        pads[3604] = (camera, *pads[3604][1:])
        if change is not None:
            pads[3620] = (0, *change)
        pads.update(enumerate([(0, *xy) for xy in sticks] + [(UP, *aim), MOVE], 3623))
        yield (batch, row), pads, y, yaw


def distance(p):
    return hypot(p["x"] - 1480, p["z"] + 2786.16)


def test(movie, held):
    g, s = _driver()["S"]["start"](movie, held)
    root = g.save_state()
    results = []
    counts = Counter()
    for key, pads, y, yaw in cases():
        g.load_state(root)
        checkpoints, baseline, turns = {}, {}, []
        for t in range(3585, 3740):
            if t in (3722, 3727, 3733, 3737, 3738, 3739):
                checkpoints[t] = g.save_state()
            p = advance(g, s, pads.get(t, CENTER), held)
            if t > 3628 and p["speed"] * prev["speed"] < 0:
                turns.append((t, p["wall"]))
            if t >= 3722:
                baseline[t] = physical(p)
            if t == 3738:
                assert p["floor"] == 1220 and p["yaw"] == yaw and p["speed"] < 0
            prev = p
        assert turns[-4:] == [(3715,1193), (3722,1188), (3727,1049), (3733,890)]
        assert p["action"] == "freefall" and p["pushes"] == [1690, 1690]
        assert (p["yaw"], p["floor"], p["z"]) == (yaw, 1653, -1769)
        assert abs(p["x"] - 1428.536255) < .00001 and abs(p["y"] - y) < .00001
        assert abs(p["speed"] + 249.783844) < .00001 and p["vz"] > 208
        pushes = []
        for event in g.frame_log():
            if event["type"] == "FLT_BEGIN_MOVEMENT_STEP":
                quarter = event["stepNum"]
            if event["type"] == "FLT_WALL_PUSH":
                pushes.append((quarter, event["from"][2], event["to"][2]))
        assert [q for q, _, _ in pushes] == [3, 3]
        print(held, key, turns[-5:], describe(p), pushes)
        results.append((baseline, turns, pushes))
        after = g.save_state()

        for start, cp in checkpoints.items():
            for _, _, path in alternatives(CENTER):
                counts["ground"] += 1
                g.load_state(cp)
                for t in range(start, 3740):
                    pad = path[t - start] if t - start < len(path) else CENTER
                    q = advance(g, s, pad, held)
                    assert physical(q) == baseline[t], (key, start, path, t, q)

        for button in (0, B, Z):
            for stick in air_sticks():
                counts["air"] += 1
                g.load_state(after)
                for step in range(1, 25):
                    pad = (button, *stick[1:]) if step == 1 else stick
                    q = advance(g, s, pad, held)
                    if step == 1:
                        counts[q["action"], tuple(q["pushes"])] += 1
                        if key == (10, 3070) and stick == CENTER:
                            print("3740", button, describe(q), q["pushes"])
                    assert "air" in q["events"] and q["yaw"] == yaw
                    assert q["z"] >= p["z"] and distance(q) >= distance(p)
                    assert not set(q["events"]).intersection(("pair", "box", "child", "pickup"))
                assert q["y"] < -2300
    print(held, counts, flush=True)
    assert counts["air"] == 1560 and counts["ground"] == 1440
    return results, counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    args = parser.parse_args()
    held = test(args.movie, True)
    up = test(args.movie, False)
    assert held == up
