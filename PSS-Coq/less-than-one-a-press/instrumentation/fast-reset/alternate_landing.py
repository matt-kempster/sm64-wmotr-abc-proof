"""JP sample 3603. Hold the last air vector for three unblocked steps.

Ordinary window warp from the prepared castle setup, then pad inputs only.
Use the same local fast44.m64 opening as neutral_landing.py. Kieran made
the reference recording and nim found T11. Sample numbers are post-update.
"""
from argparse import ArgumentParser
from collections import Counter
from math import hypot
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import CENTER, MOVE, UP, _driver
from controller_transitions import alternatives, WIDTH
from movement1512 import advance

LAST_AIR = [(0, 126, -70), (0, -128, 71)]
REAR = (UP, 11, -47)
LAND = "freefall land"


def report(n, p):
    print(n, p["action"], p["floor"], p["yaw"],
          *[round(p[k], 6) for k in ("speed", "x", "z", "vx", "vz")], p["pushes"])


def menu(g, s, held):
    """Test the current movement menu starting on the fourth landing poll."""
    base = g.save_state()
    counts = Counter()
    for family, label, seq in alternatives(REAR):
        g.load_state(base)
        for i in range(8):
            p = advance(g, s, seq[i] if i < len(seq) else CENTER, held)
            if i == 0:
                counts[p["action"]] += 1
        if p["z"] <= 4067 and -6869 <= p["x"] <= -5845 and abs(p["speed"]) >= 306:
            counts["mouth"] += 1
            print("mouth", family, label)
            report(3614, p)
    print("menu", WIDTH, counts)
    g.load_state(base)


def run(movie, held):
    g, s = _driver()["S"]["start"](movie, held)
    lead = [(0, -15, -120)] + [(0, 0, 127)]*3 + [(0, -90, -127)]*12 + [(0, 30, -127)]*2
    for n, pad in enumerate(lead, 3585):
        p = advance(g, s, pad, held)
    assert n == 3602 and p["action"] == "freefall"
    base = g.save_state()
    tracks = {}
    split = {}
    for idx, air in enumerate(LAST_AIR):
        for threshold in (8, 7):
            print("held", held, "last air", air, "landing stick", threshold)
            g.load_state(base)
            rows = tracks[idx, threshold] = {}
            for n in range(3603, 3607):
                pad = air if n == 3603 else (0, threshold, 0)
                p = rows[n] = advance(g, s, pad, held)
                report(n, p)
                assert p["action"] == LAND and p["yaw"] == -32768
                assert not p["pushes"]
                if n == 3603 or threshold == 7:
                    assert p["speed"] == -371.03955078125
                    assert p["vx"] == (10 if idx == 0 else -10)
                    assert p["vz"] == -p["speed"]
                if n > 3603:
                    assert p["neutral"] == (threshold == 7)
                    if threshold == 7:
                        assert p["x"] - rows[n-1]["x"] == p["vx"]
                        assert abs(p["z"] - rows[n-1]["z"] - p["vz"]) < .002
            if threshold == 8:
                assert -350 < p["speed"] < -349 and p["x"] == rows[3603]["x"]
                continue
            menu(g, s, held)
            # Same raw stick, same walking angle and speed. Preserve the
            # position difference and compare the next sign-changing wall.
            start = g.save_state()
            branch = split[idx] = {}
            walls = []
            for n in range(3607, 3685):
                pad = (UP, 127, 0) if n == 3607 else MOVE if n == 3608 else CENTER
                q = branch[n] = advance(g, s, pad, held)
                assert not {"pair", "box", "child", "pickup"}.intersection(q["events"])
                if n > 3607 and q["speed"] * branch[n-1]["speed"] < 0:
                    walls.append(q["wall"])
                if n in (3607, 3614, 3638, 3653, 3654):
                    report(n, q)
                if n > 3607 and q["action"] != "decelerating":
                    break
            print("split", held, air, walls)
            assert walls == ([1135, 1007, 1204, 1019, 1200, 1018, 1199, 1188] if idx == 0
                             else [1135, 1008, 1200, 1194, 1188])
            g.load_state(start)
            turns = []
            for n in range(3607, 3681):
                pad = REAR if n == 3607 else MOVE if n == 3608 else CENTER
                p = rows[n] = advance(g, s, pad, held)
                assert not {"pair", "box", "pickup"}.intersection(p["events"])
                if n == 3607:
                    assert p["action"] == "walking" and p["wall"] == 735
                else:
                    assert p["action"] == "decelerating"
                if p["speed"] * rows[n-1]["speed"] < 0:
                    turns.append(p["wall"])
                if n in (3607, 3608, 3614, 3629, 3638, 3670, 3673):
                    report(n, p)
            assert turns == [1135, 1008, 1200, 1194, 1188]

    a, b = tracks[0, 7], tracks[1, 7]
    assert split[0][3607]["x"] - split[1][3607]["x"] == 75
    for n in range(3607, 3653):
        assert all(split[0][n][k] == split[1][n][k] for k in ("speed", "yaw"))
    assert (split[0][3614]["floor"], split[1][3614]["floor"]) == (778, 782)
    for n in range(3603, 3607):
        assert a[n]["x"] - b[n]["x"] == 15 + 20*(n-3603)
        assert a[n]["z"] == b[n]["z"]
    for n in (3608, 3614, 3629, 3638, 3670, 3673):
        assert (a[n]["speed"], a[n]["yaw"]) == (b[n]["speed"], b[n]["yaw"])
        print("distance", n, hypot(a[n]["x"]-b[n]["x"], a[n]["z"]-b[n]["z"]))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    args = parser.parse_args()
    for held in (True, False):
        run(args.movie, held)
