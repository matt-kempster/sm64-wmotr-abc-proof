"""JP controller-only second jump kick from the completed sample 3637 lip landing.

Run with the project Wafel Python and -B. See second-kick.md for the
test matrix. Kieran developed the recordings and nim identified T11.
All new continuations use pads alone with the specified A history.
"""
from collections import Counter
from itertools import product
import argparse
import json
import math
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_starts import B, UP, CENTER as N, MOVE, begin, tick
from controller_observe import observe

KICK, WALK, DECEL, LAND = 0x018008AC, 0x04000440, 0x0400044A, 0x04000471
LEFT = (B, -120, 0)


def direct(movie):
    """Keep the kick input fixed. Even diagonal one-unit changes fail here."""
    for held in (True, False):
        g, surfaces, _ = begin(movie, held, "lip-landing")
        root = g.save_state()
        for x, y in [*product(range(13, 16), range(-19, -16)), (12, -18)]:
            g.load_state(root)
            tick(g, (0, x, y), held)
            walk = observe(g, surfaces)
            tick(g, LEFT, held)
            kick = observe(g, surfaces)
            distance = math.hypot(kick["x"]-walk["x"], kick["z"]-walk["z"])
            print(held, x, y, walk["yaw"], kick["action"], kick["floor"],
                  kick["speed"], distance, kick["pushes"])
            if not held:
                assert (walk["action"], kick["action"]) == ("move punching", "walking")
                continue
            assert kick["action"] == "jump kick"
            if x != 12:
                assert kick["floor"] == 1790 and 698 in kick["pushes"]
                if (x, y) == (14, -18):
                    assert walk["yaw"] == 950 and distance == 40.48828125
                continue
            assert walk["floor"] == 1785 and walk["yaw"] == -345
            assert kick["floor"] == 778 and kick["pushes"] == [779, 779]
            assert kick["speed"] == -354.2188415527344 and round(distance, 6) == 359.969104
            for n, action in enumerate(("freefall land", "butt slide", "butt slide"), 3640):
                tick(g, N, True)
                p = observe(g, surfaces)
                print(n, p["action"], p["floor"], p["speed"])
                assert (p["action"], p["floor"]) == (action, 778)
            assert p["speed"] == -97.06803131103516


def executed(g):
    return any(e["type"] == "FLT_EXECUTE_ACTION" and e["action"] == KICK for e in g.frame_log())


def sweep(movie):
    g, surfaces, _ = begin(movie, True, "lip-landing")
    cp = g.save_state()
    counts = Counter()
    examples = {}
    states = set()
    for x, y in product(range(-128, 128), repeat=2):
        g.load_state(cp)
        tick(g, (0, x, y), True)
        floor = surfaces.get(g.read("gMarioState.floor"))
        yaw = g.read("gMarioState.faceAngle[1]")
        tick(g, LEFT, True)
        p = observe(g, surfaces)
        key = (floor, executed(g), p["action"], p["floor"], 698 in p["pushes"])
        counts[key] += 1
        examples.setdefault(key, (x, y, yaw, p["x"], p["z"], p["speed"]))
        states.add((key, yaw))
    for key, n in counts.most_common():
        print(key, n, "facings", sum(k == key for k, a in states), "example", examples[key])
    print("Total", sum(counts.values()), flush=True)
    assert counts == {
        (778, False, "butt slide", 778, False): 33220,
        (1790, True, "jump kick", 1790, True): 31764,
        (1790, True, "jump kick", 1790, False): 225,
        (1783, True, "freefall land", 778, False): 195,
        (1785, True, "jump kick", 778, False): 110,
        (1790, True, "jump kick", 778, True): 22,
    }


def explore(movie, output):
    """Aim back on the second kick, then enumerate representative walking facings."""

    g, surfaces, _ = begin(movie, True, "lip-landing")
    w = runpy.run_path(str(HERE.parent/"rear-walk/walk.py"))
    sticks, wrap = w["sticks"](g), w["wrap"]
    root = g.save_state()
    read = lambda k: g.read("gMarioState."+k)
    cam = read("area.camera.yaw")
    rows = {}
    stats = Counter()

    def back(heading):
        a = math.tau*(heading+32768-read("area.camera.yaw"))/65536
        def raw(v):
            value = round(v*106)
            return value+6 if value >= 0 else value-6
        return raw(math.sin(a)), raw(-math.cos(a))

    for h in range(141):
        xy = sticks.get(wrap(h-cam))
        if not xy:
            continue
        g.load_state(root)
        pad = (0, *xy)
        tick(g, pad, True)
        assert read("faceAngle[1]") == h
        prefix = [pad]
        for j in range(10):
            pad = (0 if j else B, *back(h))
            tick(g, pad, True)
            prefix.append(pad)
        tail = g.save_state()
        for bias in (-2048, -1024, 0, 1024, 2048):
            g.load_state(tail)
            pad = (0, *back(h+bias))
            tick(g, pad, True)
            for _ in range(3):
                tick(g, N, True)
            stats["tried"] += 1
            if read("action") != LAND:
                continue
            stats["landing"] += 1
            x, y, z = read("pos")
            if x < -7030 or x > -6920 or z != 4168:
                continue
            stats["flat"] += 1
            anchor = g.save_state()
            face, camera = read("faceAngle[1]"), read("area.camera.yaw")
            angles = {}
            for a, stick in sticks.items():
                intended = wrap(a+camera-face)
                yaw = wrap(face+max(-2048, min(2048, intended)))
                if yaw < 0:
                    angles.setdefault(yaw, stick)
            for yaw, stick in angles.items():
                g.load_state(anchor)
                walk = (UP, *stick)
                tick(g, walk, True)
                stats["walks"] += 1
                if read("action") != WALK or read("faceAngle[1]") != yaw:
                    continue
                fl = surfaces.get(read("floor"))
                if fl == 778:
                    continue
                tick(g, MOVE, True)
                if (read("action") != DECEL or not read("input") & 16
                        or read("faceAngle[1]") != yaw or surfaces.get(read("floor")) != 778):
                    continue
                p = observe(g, surfaces)
                key = (p["x"], p["z"], p["speed"], yaw)
                if key not in rows:
                    rows[key] = dict(h=h, bias=bias, flat=x, floor=fl, inputs=prefix+[pad, N, N, N, walk, MOVE],
                                   start={k: p[k] for k in ("x", "y", "z", "speed", "yaw", "floor")})
        print(h, len(rows), stats, flush=True)
    assert stats == dict(tried=95, landing=95, flat=91, walks=19907)
    assert len(rows) == 2082 and len({key[-1] for key in rows}) == 774
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(list(rows.values()), separators=(",", ":")), encoding="utf8")


def east(movie, output):
    """Every C-up walking stick after each of the two east-side second kicks."""
    routes = runpy.run_path(str(HERE / "kick-prefix.py"))
    g, surfaces, _ = begin(movie, True, "rear-aim")
    root = g.save_state()
    rows = {}
    for name in ("1189", "1037"):
        g.load_state(root)
        prefix = routes["east"](name)[:-2]
        for pad in prefix:
            tick(g, pad, True)
            assert 698 not in observe(g, surfaces)["pushes"]
        anchor = g.save_state()
        counts = Counter()
        for x, y in product(range(-128, 128), repeat=2):
            g.load_state(anchor)
            walk = (UP, x, y)
            tick(g, walk, True)
            if g.read("gMarioState.action") != WALK:
                continue
            counts["walk"] += 1
            yaw = g.read("gMarioState.faceAngle[1]")
            tick(g, MOVE, True)
            if g.read("gMarioState.action") != DECEL or not g.read("gMarioState.input") & 16:
                continue
            if surfaces.get(g.read("gMarioState.floor")) != 782:
                continue
            counts["decel"] += 1
            p = observe(g, surfaces)
            if p["yaw"] != yaw:
                continue
            counts["aim"] += 1
            key = (p["x"], p["z"], p["speed"], yaw)
            if key not in rows:
                counts["distinct"] += 1
                rows[key] = dict(east=name, inputs=prefix+[walk, MOVE],
                                 start={k: p[k] for k in ("x", "y", "z", "speed", "yaw", "floor")})
        print(name, counts, flush=True)
        assert counts["walk"] == 65311
        assert counts["decel"] == counts["aim"] == (365 if name == "1189" else 154)
        assert counts["distinct"] == (47 if name == "1189" else 21)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(list(rows.values()), separators=(",", ":")), encoding="utf8")


def tails(movie, path):
    """Replay each distinct representative with a neutral tail, checking JP events."""
    lines = json.loads(path.read_text(encoding="utf8"))
    east_side = "east" in lines[0]
    first = 3656 if east_side else 3655
    g, surfaces, _ = begin(movie, True, "rear-aim" if east_side else "lip-landing")
    root = g.save_state()
    totals, best = Counter(), {}
    in_band, direct_yaws = Counter(), []
    for i, line in enumerate(lines):
        g.load_state(root)
        for pad in line["inputs"]:
            tick(g, tuple(pad), True)
        p = observe(g, surfaces)
        assert all(p[k] == v for k, v in line["start"].items())
        flags = set()
        turns = []
        for n in range(first, first+120):
            prev = p
            tick(g, N, True)
            p = observe(g, surfaces)
            flags.update(p["events"])
            if 903 in p["pushes"]:
                flags.add("903")
            if p["action"] != "decelerating":
                flags.add("left decel")
                break
            if prev["speed"] * p["speed"] >= 0:
                continue
            wall = p["wall"]
            turns.append(wall)
            if wall not in (1190, 1189):
                continue
            flags.add("1190/1189")
            if p["speed"] <= 0:
                continue
            flags.add("positive")
            scores = {
                "fast": p["speed"],
                "XZ": -math.hypot(p["x"]-1899.43042, p["z"]+5802.00293),
                "facing": -abs((p["yaw"]+14288+32768)%65536-32768),
            }
            if -14592 <= p["yaw"] <= -13984:
                flags.add("sector")
                scores["sector XZ"] = scores["XZ"]
                scores["sector fast"] = scores["fast"]
            for key, score in scores.items():
                if key not in best or score > best[key][0]:
                    best[key] = (score, i, n, wall, p["x"], p["z"], p["speed"], p["yaw"])
        yaw = line["start"]["yaw"]
        if 1096 <= yaw <= 1160:
            in_band[tuple(turns[:2])] += 1
        if len(turns) >= 2 and turns[0] in (1135, 1136) and turns[1] in (1008, 1009):
            direct_yaws.append(yaw)
        totals.update(flags)
        if i%250==0:
            print(i, totals, flush=True)
    print("JP", len(lines), totals, best, flush=True)
    assert not any(totals[k] for k in ("903", "pair", "box", "child", "pickup"))
    assert (len(lines), totals["1190/1189"], totals["positive"], totals["sector"]) == (
        (68, 13, 13, 0) if east_side else (2082, 904, 848, 215))
    assert best["fast"][0] == (268.157470703125 if east_side else 280.2682800292969)
    if east_side:
        print("Target band", in_band, "direct", len(direct_yaws), min(direct_yaws), max(direct_yaws))
        assert in_band == {(1136, 1063): 7}
        assert (len(direct_yaws), min(direct_yaws), max(direct_yaws)) == (21, 355, 527)
    else:
        assert round(-best["XZ"][0], 6) == 1.530358
        assert round(-best["sector XZ"][0], 6) == 239.382187


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--sweep", action="store_true", help = "All 3638 sticks before fixed B on 3639.")
    ap.add_argument("--approaches", type=Path, help = "Write west-side chute entries to JSON.")
    ap.add_argument("--tails", type=Path, help = "Check a complete west or east entry file in JP.")
    ap.add_argument("--east", type=Path, help = "Write east-side chute entries to JSON.")
    args = ap.parse_args()
    if not (args.approaches or args.east or args.tails):
        direct(args.movie)
    if args.east:
        east(args.movie, args.east)
    if args.approaches:
        explore(args.movie, args.approaches)
    if args.sweep:
        sweep(args.movie)
    if args.tails:
        tails(args.movie, args.tails)
