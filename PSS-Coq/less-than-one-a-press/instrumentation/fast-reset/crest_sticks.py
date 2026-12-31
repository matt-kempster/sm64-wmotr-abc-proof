"""Exhaust one N64 stick poll at each recorded last reflection.

The prefix cache is constructed in this process from the ordinary PSS
window, never from supplied movement data. For each trial, restore this
identical prefix, change one raw stick, then return to the recorded pads.
The two extra west sticks beyond the recorded peak aim along the slide on
the baseline and are held fixed on every branch.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from climb_continuous import A, CREST, observe, read_csv, start, tick, verify_stream
from west_rhythm import PEAK, route, sticks


def box(east, x, z, a, b):
    if east:
        return (-5872.300 <= x <= -5872.150 and -2615.300 <= z <= -2615.000
                and -1.190 <= a <= -1.125 and -3.839 <= b <= -3.800)
    return (-6794.5 <= x <= -6794.3 and -2674.584 <= z <= -2672
            and -3.999 <= b <= -3.993 and
            ((.109 <= a <= .150 and b >= -3.9986)
             or (.150 <= a <= .190 and b >= -3.9973)
             or (.190 <= a <= .222 and b >= -3.9956)))


def examine(side):
    east = side == "east"
    seam, goal = (6701, CREST) if east else (7109, PEAK)
    prefix = read_csv(Path("build/climb-continuous.csv"))
    verify_stream(prefix)
    g, faces = start()
    r = lambda key: g.read("gMarioState." + key)
    if not east:
        aim = sticks(g)
    stream = iter(prefix.items()) if east else route(g, 183)
    tail = []
    for n in range(34, seam+5):
        if not east and n > seam+2:
            pad = aim[(r("slideYaw") - r("area.camera.yaw")) % 65536]
        else:
            i, pad = next(stream)
            assert n == i
        if n == seam:
            branch = g.save_state()
        tick(g, pad)
        if n in (4245, 4254, seam-1) or n >= seam:
            p = observe(g, faces)
            if n == 4245:
                assert "box" in p["events"]
            else:
                assert "child" in p["events"] and "pickup" not in p["events"]
        if n >= seam:
            tail.append(pad)
            x, y, z = r("pos")
            assert y <= goal
            if n == seam:
                assert box(east, x, z, r("slideVelX"), r("slideVelZ"))
            if n == seam+(3 if east else 2):
                assert y == goal
    totals = Counter()
    best = (-1e9,)
    for u, v in product(range(-128, 128), repeat=2):
        g.load_state(branch)
        tick(g, (A, u, v))
        x, y, z = r("pos")
        inside = box(east, x, z, r("slideVelX"), r("slideVelZ"))
        height = y
        for pad in tail[1:]:
            tick(g, pad)
            height = max(height, r("pos")[1])
        best = max(best, (height, u, v))
        totals[inside, "higher" if height > goal else "equal" if height == goal else "lower"] += 1
    assert sum(totals.values()) == 65536
    print(side, seam, "best Y and stick", best, "release box and height", dict(totals))
    return best


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    for wall in ("east", "west"):
        examine(wall)
