"""Controller-only JP positioning on landing after the west-side jump kick.

Use the same ordinary window warp as lip-walk.py. No press of A in PSS.
The raw schedule at lip-1189.csv is the baseline, from the floor 982 charge.
"""
import argparse
import csv
import runpy
import sys
from collections import Counter
from math import sin, cos, pi, hypot
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import _driver, tick, MOVE, CENTER, UP
from controller_transitions import WIDTH, alternatives
from movement1512 import advance

HERE = Path(__file__).resolve().parent
W = runpy.run_path(str(HERE.parent / "rear-walk/walk.py"))
wrap = W["wrap"]
WALK, LAND, DECEL = W["WALK"], W["E"]["LAND"], W["E"]["DECEL"]
TARGET = (1889.306640625, -5819.15185546875)
EVENTS = {"pair", "box", "child", "pickup"}


def baseline():
    with (HERE / "lip-1189.csv").open() as f:
        rows = csv.reader(f)
        next(rows)
        return {int(t): (int(b, 16) & 0x7fff, int(x), int(y)) for t, b, x, y in rows}


def before_touch(movie, held):
    g, floors = _driver()["S"]["start"](movie, held)
    path = baseline()
    for t in range(3585, 3634):
        tick(g, path[t], held)
    return g, floors, path


def screen(movie):
    """Sample one stick in six in yaw order and follow one entry per heading."""
    g, floors, path = before_touch(movie, True)
    read = lambda k: g.read("gMarioState." + k)
    sticks = W["sticks"](g)
    root = g.save_state()
    choices = {}
    air = [(round(118*sin(j*pi/36)), round(118*cos(j*pi/36))) for j in range(-36, 36)]
    air += [path[3634][1:], (0, 0)]
    for x, y in air:
        g.load_state(root)
        tick(g, (0, x, y), True)
        start = (read("faceAngle[1]"), read("forwardVel"))
        for _ in range(3):
            tick(g, CENTER, True)
        if floors.get(read("floor")) != 1790 or read("action") != LAND:
            continue
        h, v = start
        assert h == read("faceAngle[1]") and v == read("forwardVel")
        cam = read("area.camera.yaw")
        options = {wrap(h + min(2048, max(-2048, wrap(a + cam - h)))): xy
                   for a, xy in sticks.items()}
        cp = g.save_state()
        for j, (d, xy) in enumerate(sorted(options.items())):
            if j % 6 and d not in (-1725, -1637, -626):
                continue
            g.load_state(cp)
            tick(g, (UP, *xy), True)
            if floors.get(read("floor")) != 1783 or read("actionState") or read("action") != WALK:
                continue
            tick(g, MOVE, True)
            if read("action") != DECEL or read("faceAngle[1]") != d or read("pos[2]") >= 4067:
                continue
            choice = (read("forwardVel"), (x,y), xy)
            if d not in choices or choice < choices[d]:
                choices[d] = choice
    assert (len(choices), min(choices), max(choices)) == (460, -3106, -99)
    print("angles", len(choices), min(choices), max(choices), flush=True)
    reached, best, hits = Counter(), {}, []
    for d, (v, airpad, walkpad) in sorted(choices.items()):
        g.load_state(root)
        for pad in [(0, *airpad), CENTER, CENTER, CENTER, (UP, *walkpad), MOVE]:
            tick(g, pad, True)
        assert read("faceAngle[1]") == d and read("forwardVel") == v
        turns = []
        for t in range(3640, 3730):
            prev = v
            tick(g, CENTER, True)
            v = read("forwardVel")
            x, _, z = read("pos")
            if read("action") != DECEL:
                break
            if prev*v < 0:
                wall = floors.get(read("wall"))
                turns.append(wall)
                h = read("faceAngle[1]")
                reached[wall] += 1
                row = (abs(v), d, t, h, (x,z), airpad, walkpad, tuple(turns))
                if wall not in best or row[0] > best[wall][0]:
                    best[wall] = row
                if wall == 1189 and v > 0:
                    hits.append((hypot(x-TARGET[0], z-TARGET[1]), abs(wrap(h+14033)), row))
            if abs(v) < 265:
                break
    print("turn events", reached)
    for wall in (1136, 1191, 1041, 1038, 1189):
        print("fastest", wall, best.get(wall))
    print("closest 1189", sorted(hits)[:2])
    print("best heading", sorted(hits, key=lambda a: a[1])[:2])


def examples(movie, held):
    g, floors, path = before_touch(movie, held)
    root = g.save_state()
    pairs = [((-128, -125), (62, 58)), ((-127, 101), (-89, 123))]
    for pair in pairs:
        ends = []
        for last in pair:
            g.load_state(root)
            for t in range(3634, 3710):
                pad = (0, *last) if t == 3634 else path.get(t, CENTER)
                p = advance(g, floors, pad, held)
                if t == 3634:
                    landing = p
                if held and t <= 3637:
                    assert p["act"] == LAND
                    assert all(p[k] == landing[k] for k in ("speed", "vx", "vz", "yaw"))
                    assert t == 3634 or p["neutral"]
                if t == 3637:
                    ends.append(p)
                if t in (3634, 3637, 3638, 3639, 3640, 3707):
                    print(held, last, t, p["action"], p["floor"], p["speed"],
                          p["yaw"], p["x"], p["z"], sorted(set(p["pushes"])))
                if held and last == (-127, 101) and t == 3707:
                    assert 1189 in p["pushes"] and p["yaw"] == -10559
                    assert p["speed"] == 286.7100830078125
                if t == 3640 and abs(p["speed"]) < 300:
                    break
        a, b = ends
        if held:
            assert (a["yaw"], a["speed"]) == (b["yaw"], b["speed"])
            expected = (145.2529296875, 65.6748046875) if pair == pairs[0] else (11.4375, 0)
            assert (b["x"] - a["x"], b["z"] - a["z"]) == expected
            print("XZ change", b["x"] - a["x"], b["z"] - a["z"])


def transitions(movie, held):
    g, floors = _driver()["S"]["start"](movie, held)
    path = baseline()
    path[3634] = (0, -127, 101)
    starts = (3623, 3624, 3633, 3634, 3635, 3636, 3637, 3638, 3639)
    counts = Counter()
    for t in range(3585, 3640):
        if t in starts:
            root = g.save_state()
            for _, _, seq in alternatives(path[t]):
                g.load_state(root)
                tags = set()
                for n in range(t, 3716):
                    pad = seq[n-t] if n-t < len(seq) else path.get(n, CENTER)
                    p = advance(g, floors, pad, held)
                    if p is None:
                        break
                    tags.update(EVENTS.intersection(p["events"]))
                    if n == 3639 and p["act"] == DECEL and p["speed"] <= -350 and p["floor"] == 778:
                        tags.add("fast778")
                    if 1189 in p["pushes"]:
                        tags.add("push1189")
                        if abs(p["speed"]) >= 306:
                            tags.add("fast1189")
                counts.update(tags)
                counts["cases"] += 1
            g.load_state(root)
        tick(g, path[t], held)
    assert counts["cases"] == WIDTH*len(starts)
    print("menu", held, counts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--screen", action="store_true")
    parser.add_argument("--menu", action="store_true")
    args = parser.parse_args()
    for held in (True, False):
        examples(args.movie, held)
        if args.menu:
            transitions(args.movie, held)
    if args.screen:
        screen(args.movie)
