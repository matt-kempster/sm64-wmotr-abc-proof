"""JP PSS controller checks. Use the normal window warp and never press A in PSS."""
import argparse
import csv
from math import hypot
from pathlib import Path
import runpy
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import _driver, tick

HERE = Path(__file__).resolve().parent
STAGE = runpy.run_path(str(HERE.parents[1] / "normal-entry/replay.py"))
AIR, BUTT, FALL, LAND = 0x0300088E, 0x00840452, 0x0100088C, 0x04000471
CENTER = (0, 0, 0)


def read(g, k):
    return g.read("gMarioState." + k)


def report(g, floors, poll):
    r = lambda k: read(g, k)
    v = r("vel")
    print(poll, hex(r("action")), floors.get(r("floor")), r("faceAngle[1]"),
          r("forwardVel"), hypot(v[0], v[2]), v[1], *r("pos"))


def upper(held):
    with (HERE.parents[1] / "normal-entry/corner-inputs.csv").open(newline="") as f:
        pads = [(b, x, y) for n, b, x, y in (map(int, row) for row in list(csv.reader(f))[1:])
                for _ in range(n)]
    g = STAGE["enter_slide"](held)
    floors = {g.address(f"sSurfacePool[{i}]"): 683 + i + sum(i >= n for n in (968, 970, 972, 974, 1094))
              for i in range(1126)}
    base = g.save_state()
    for n, x, y, j in [(504, -68, 93, 19), (498, 36, 109, 25), (494, -36, 109, 27)]:
        g.load_state(base)
        for p in pads[:n] + [(0, x, y)] * j:
            tick(g, p, held)
        report(g, floors, n+j)
        assert read(g, "action") == AIR
        if n == 504:
            cp = g.save_state()
            for stick in (-120, 120):
                g.load_state(cp)
                tick(g, (0, stick, 0), held)
                report(g, floors, 524)
            g.load_state(cp)
        if n == 494:
            cp = g.save_state()
            for i in range(1, 33):
                tick(g, (0, 109, 45) if i <= 13 else (0, 66, 98), held)
                if i in (14, 15, 25, 27, 32):
                    report(g, floors, n+j+i)
                if i == 14:
                    assert floors[read(g, "floor")] == 1220 and read(g, "vel[1]") == 28
                if i == 15:
                    assert read(g, "vel[1]") == (24 if held else 7)
                landing = 32 if held else 27
                if i < landing:
                    assert read(g, "action") == AIR
                if i == landing:
                    assert read(g, "action") == BUTT
                    assert floors[read(g, "floor")] == (888 if held else 1583)
                    if held:
                        assert read(g, "forwardVel") == 97.38394165039062
            g.load_state(cp)
        for i in range(1, 32):
            tick(g, (0, 111, 46) if n == 494 else (0, 0, 120), held)
            if i in (1, 30, 31) or (n == 494 and i == 26):
                report(g, floors, n+j+i)
            if n == 494:
                if i == (31 if held else 26):
                    assert read(g, "action") == BUTT
                    assert floors[read(g, "floor")] == (889 if held else 1583)
            elif i <= 30:
                assert read(g, "action") == AIR
                if n == 498 and i == 30:
                    assert read(g, "forwardVel") == 110.88838958740234
            else:
                assert read(g, "action") == FALL


def first_slide(g, floors, held, n, pad):
    for p in (pad, CENTER):
        tick(g, p, held)
        report(g, floors, n)
        n += 1
    if held or n < 3640:
        assert read(g, "action") == BUTT and abs(read(g, "forwardVel")) < 98


def charge(movie, held, grid):
    driver = _driver()["S"]
    g, floors = driver["start"](movie, held)
    base = g.save_state()
    paths = driver["paths"]()
    # Two air-1044 rows. Use the key pads directly for reproducibility.
    for name, x, y, u, v, leave, air_x in [
        ("tight", 123, 18, 0, -120, 3614, -127),
        ("via1136", -13, -109, 16, 33, 3619, 127),
    ]:
        g.load_state(base)
        path = paths[name][:]
        path[3603-3585] = path[3603-3585][0], x, y
        path[-2] = 8, u, v
        for i in range(3585, leave+1):
            tick(g, path[i-3585] if i-3585 < len(path) else CENTER, held)
        report(g, floors, leave)
        assert read(g, "action") == FALL
        tick(g, (0, air_x, 0), held)
        report(g, floors, leave+1)
        assert read(g, "action") == LAND
        first_slide(g, floors, held, leave+2, CENTER)
    g.load_state(base)
    with (HERE / "lip-1189.csv").open(newline="") as f:
        for n, buttons, x, y in list(csv.reader(f))[1:]:
            n = int(n)
            pad = (0, 62, 58) if n == 3634 else (int(buttons, 16) & ~0x8000, int(x), int(y))
            tick(g, pad, held)
            if n in (3637, 3638):
                report(g, floors, n)
            if n == 3638:
                break
    cp = g.save_state()
    first_slide(g, floors, held, 3639, (0, 0, -120))
    if grid and held:
        lo, hi = float("inf"), 0
        for x in range(-128, 128):
            for y in range(-128, 128):
                g.load_state(cp)
                tick(g, (0, x, y), held)
                assert read(g, "action") == BUTT and floors[read(g, "floor")] == 778
                tick(g, CENTER, held)
                assert read(g, "action") == BUTT
                v = read(g, "vel")
                speed = hypot(v[0], v[2])
                lo, hi = min(lo, speed), max(hi, speed)
        print("65536 grounded", lo, hi)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("movie", type=Path)
    parser.add_argument("--grid", action="store_true")
    args = parser.parse_args()
    for held in (True, False):
        print("inherited A" if held else "A up")
        upper(held)
        charge(args.movie, held, args.grid)
