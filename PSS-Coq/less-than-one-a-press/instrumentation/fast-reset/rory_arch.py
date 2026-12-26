"""Charge against the upper arch from the standard PSS window entry, JP.

Use Kieran's fast44 opening through poll 461. No writes to Mario, camera or
the level. State restores branch only from checkpoints of this same prefix.
"""
import argparse
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from air_landing import air_sticks
from controller_starts import B, UP, CENTER, tick
from controller_transitions import alternatives
from movement1512 import advance
from rory_downhill import E, A
from rory_pin import compact

WALK = [(-10, 119), (-8, 98), (-8, 124)] + [(-7, 8)] * 5 + [
    (-127, 104), (-123, 105), (-127, 115), (-100, 97), (-117, 123)]
RELEASE = (B, 0, 120)


def archpad(n):
    if n < 462:
        raise ValueError("use Kieran's opening before 462")
    if n < 480:
        return 0, 27, 127
    if n < 502:
        return B if n == 480 else 0, 0, 127
    if n < 515:
        return 0, *WALK[n-502]
    return UP, 0, 0


def enter(movie, held):
    g = E["STAGE"]["enter_slide"](held)
    s = {g.address(f"sSurfacePool[{i}]"): 683+i+sum(i >= c for c in (968,970,972,974,1094))
         for i in range(1126)}
    start = E["inputs"](E["pads"](movie)[:461], held)
    for n, (b, x, y) in start:
        assert n < 462
        tick(g, (b & ~A, x, y), held)
        check_a(g, held)
    assert n == 461
    return g, s


def check_a(g, held):
    assert not g.read("gMarioState.controller.buttonPressed") & A
    assert bool(g.read("gMarioState.controller.buttonDown") & A) == held


def charged(movie, held, end=2103, report=False):
    """Return the game before the given poll. Validate every charging update."""
    assert 462 <= end <= 2104
    g, s = enter(movie, held)
    hist = Counter()
    prev = None
    for n in range(462, end):
        p = advance(g, s, archpad(n), held)
        check_a(g, held)
        if report and n in (480,501,514,515,533,534,535,600,900,1200,1800,2102,2103):
            print("arch", held, n, compact(p))
        if 502 <= n <= 514:
            assert p["action"] == "walking" and p["floor"] == 1230
        if n == 514:
            assert p["speed"] == 36 and abs(p["x"] - 2167.892578125) < .00001
        if 515 <= n <= 2102:
            assert p["action"] == "braking" and p["yaw"] == -24568
        if 535 <= n <= 2102:
            assert p["floor"] == 1220 and p["speed"] > prev["speed"]
            assert 1456 <= p["x"] <= 1480 and -1668 <= p["z"] <= -1644
            touches = p["pushes"]
            pairs = 2 if n < 1022 else 4
            assert len(touches) == pairs * 2 and all(i in (1687,1688) for i in touches[::2])
            assert touches[1::2] == [1689] * pairs
            hist[pairs] += 1
        if n == 2102:
            assert p["speed"] == 272.800262451171875
            assert (p["x"], p["z"]) == (1480, -1644)
        if n == 2103:
            assert p["action"] == "freefall" and p["floor"] == 1653
        prev = p
    if report:
        print("paired updates", hist)
    return g, s


def compare(movie, held):
    g, s = charged(movie, held, 2099, report=True)
    menu = [seq for _, _, seq in alternatives(CENTER)]
    assert len(menu) == 30
    sticks = [(B,x,y) for _,x,y in air_sticks()]
    assert len(sticks) == 65
    for n in range(2099, 2104):
        base = g.save_state()
        counts = Counter()
        modes = Counter()
        for pad in sticks:
            g.load_state(base)
            p = advance(g, s, pad, held)
            check_a(g, held)
            counts[p["action"]] += 1
        for seq in menu:
            g.load_state(base)
            for i in range(5):
                p = advance(g, s, seq[i] if i < len(seq) else CENTER, held)
                check_a(g, held)
            modes[p["action"]] += 1
        print("release", held, n, counts, "five polls", modes)
        assert counts["butt slide air"] == (23 if n == 2103 else 22)
        if n == 2103:
            for pad in (RELEASE, (B,0,0), (B,-117,-49)):
                g.load_state(base)
                p = advance(g, s, pad, held)
                check_a(g, held)
                q = advance(g, s, CENTER, held)
                print("branch", held, pad, compact(p), compact(q))
                if pad == RELEASE:
                    assert p["action"] == "butt slide air" and p["yaw"] == -24602
                    assert abs(p["speed"]-273.629425) < .00001
                if pad == (B,0,0):
                    assert p["action"] == "butt slide" and q["speed"] < 100
        g.load_state(base)
        p = advance(g, s, archpad(n), held)
        check_a(g, held)
        if n == 2102:
            assert p["action"] == "braking" and p["speed"] == 272.800262451171875
        if n == 2103:
            print("continued brake", held, compact(p))
            assert p["action"] == "freefall" and p["pushes"] == [1688,1689,1690,1699]


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    movie = ap.parse_args().movie
    for held in (True, False):
        compare(movie, held)
