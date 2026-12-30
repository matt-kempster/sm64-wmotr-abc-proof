"""Filter actual PSS arch departures against the eight 1220 landing boxes.

Inputs are existing JP observations. Future air movements have arbitrary
controls under the vertical and speed assumptions in into1220.md.
"""
from csv import DictReader
from pathlib import Path
from re import findall

SRC = Path(__file__).resolve().parent
BUILD = SRC.parents[1] / "build"
ARCH = SRC.parents[4] / "build/pss-tyler/rory890"
with (SRC / "latealt.csv").open() as f:
    tiles = [r for r in DictReader(f) if (r["band"], r["floor"]) == ("0", "1220")]
assert len(tiles) == 8
floor_low = min(float(r["ylo"]) for r in tiles)
assert -1855.41 < floor_low
assert all(float(r["speed_lo"]) == 288.390625 for r in tiles)

# Cross-check the two histories in rory_arch.py's saved JP output.
# Log tuples are action, floor, yaw, speed, XYZ, vertical speed, pushes.
for held in ("True","False"):
    line, = (row for row in (ARCH/"arch.log").read_text().splitlines()
             if row.startswith(f"branch {held} (16384, 0, 0) "))
    states = findall(r"\('butt slide', 1220, ([-.0-9, ]+), \[", line)
    assert len(states) == 2
    for text, expected in zip(states, (268.156799,98.692139)):
        yaw,v,x,y,z,vy = map(float, text.split(","))
        assert v == expected and yaw < -23632 and vy == 0
        assert all(float(tiles[2][k+"lo"]) <= p <= float(tiles[2][k+"hi"])
                   for k,p in zip("xyz", (x,y,z)))


def bounds(y, vy):
    # Before each movement. Every first landing may raise the feet by
    # up to 80. Allow the same on the final contact. Half the incoming
    # downward speed is at most 37.5, granted even at early bounces.
    while True:
        yield y
        y += vy
        vy = max(-75, vy - 4)


def latest(y):
    ans = 0
    for t, top in enumerate(bounds(y, 0), 1):
        if top + 80 >= -1855.41:
            ans = max(ans, t)
        # The post-bounce rise is at most 195 with +37.5 and gravity 4.
        if top + 80 + 195 + 80 < -1855.41:
            return ans
        for k, second in enumerate(bounds(top + 80, 37.5), 1):
            if second + 80 >= -1855.41:
                ans = max(ans, t + k)
            elif k > 10:
                break


def arch(path):
    rows = []
    for line in path.read_text().splitlines():
        sample, sx, sy, x, y, z, v, yaw, floor, vy = line.split()
        assert float(vy) == 0
        rows.append((float(y), float(v)))
    return rows


def relaunch():
    with (BUILD / "relaunch_jp.csv").open() as f:
        return [(float(r["offY"]), float(r["speed"])) for r in DictReader(f)]


print("source,records,top_y,max_speed,max_air_updates,speed_ceiling")
for name, rows, count in [
    ("left", arch(ARCH / "arch-launches"), 996),
    ("right", arch(BUILD / "relaunch_jp_right.txt"), 1106),
    ("relaunch", relaunch(), 906),
]:
    assert len(rows) == count and min(v for y,v in rows) > 120
    high = max(y for y,v in rows)
    fast = max(v for y,v in rows)
    # Grant the highest start and fastest release together.
    # Allow additional vertical rounding slack during the flight.
    t = latest(high + .1)
    ceiling = fast + t * .16
    assert ceiling < 288.390625
    print(name, count, high, fast, t, ceiling if t else "too low", sep=",")
# Previous JP exhaustive B-only tests (rory_arch_sticks.py) put all
# 110,651 airborne releases per A condition below Y -1820 at speed <274.
n = latest(-1820 + .1)
assert 274 + .16 * n < 288.390625
print("left_raw_B_air,110651,-1820,274", n, 274 + .16 * n, sep=",")
