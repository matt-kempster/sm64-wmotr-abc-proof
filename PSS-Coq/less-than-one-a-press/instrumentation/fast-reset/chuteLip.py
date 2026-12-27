"""JP controller search for an airborne butt slide above the finish room.

The seven route prefixes are from turn-drop1191.py after Kieran's opening.
Use full checkpoints only, hold A throughout PSS or leave it up throughout.
"""
import argparse
from collections import Counter
from math import hypot
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from launch1184 import CENTER, UP, MOVE, B, Z, _driver, advance

BASE = runpy.run_path(str(HERE / "brake-drop1191.py"))
sticks = BASE["sticks"]
PADS = BASE["PADS"]
AIR = "butt slide air"
SLIDE = "butt slide"


def brief(p):
    return (p["action"], p["floor"], p["yaw"], *(round(p[k], 3) for k in
            ("speed", "x", "y", "z")), round(hypot(p["vx"], p["vz"]), 3), p["wall"])


def walkins(g, s, root, held, width):
    for key, src in PADS.items():
        row = key[1]
        numbers = iter(map(int, src.split()))
        pads = dict(enumerate(zip(numbers, numbers, numbers), 3585))
        cu = max(pads) - 1
        g.load_state(root)
        for t in range(3585, cu + 1):
            if t >= cu - 7:
                saved = g.save_state()
                for xy in sticks(width) + [pads[t][1:]]:
                    for mask in (B | UP, Z | UP):
                        g.load_state(saved)
                        seq = [(mask, *xy)]
                        p = advance(g, s, seq[0], held)
                        if mask == Z | UP:
                            seq.append(MOVE)
                            p = advance(g, s, seq[-1], held)
                            for _ in range(8):
                                if p["action"] != "braking" or abs(p["speed"]) < 306:
                                    break
                                brake = g.save_state()
                                for steer in sticks(4):
                                    g.load_state(brake)
                                    kick = (B, *steer)
                                    q = advance(g, s, kick, held)
                                    yield (row, t), seq + [kick], q
                                g.load_state(brake)
                                seq.append(CENTER)
                                p = advance(g, s, seq[-1], held)
                        yield (row, t), seq, p
                g.load_state(saved)
            advance(g, s, pads[t], held)


def search(movie, held, width):
    g, s = _driver()["S"]["start"](movie, held)
    root = g.save_state()
    landings, counts, actions, fast, tops = Counter(), Counter(), Counter(), Counter(), {}
    seen = set()
    def top(label, score, meta, seq, trace):
        if label not in tops or score > tops[label][0]:
            tops[label] = (score, meta, seq, list(map(brief, trace)))
    for meta, seq, p in walkins(g, s, root, held, width):
        counts["start"] += 1
        if "air" not in p["events"] or abs(p["speed"]) < 306:
            continue
        counts["launch"] += 1
        key = meta, len(seq), brief(p), p["vy"], p["cam"]
        if key in seen:
            continue
        seen.add(key)
        seq = list(seq)
        for _ in range(24):
            seq.append(CENTER)
            p = advance(g, s, CENTER, held)
            if abs(p["speed"]) < 306 or "air" not in p["events"]:
                break
        if abs(p["speed"]) < 306 or "air" in p["events"]:
            continue
        landings[p["floor"]] += 1
        top(("land", p["floor"]), abs(p["speed"]), meta, seq[:], [p])
        for i in range(4):
            if abs(p["speed"]) < 306 or "air" in p["events"]:
                break
            land = g.save_state()
            for xy in sticks(8):
                for mask in (0, UP, Z | UP):
                    g.load_state(land)
                    follow = [(mask, *xy)]
                    for j in range(6):
                        q = advance(g, s, follow[-1], held)
                        actions[q["action"]] += 1
                        if q["action"] in (SLIDE, AIR):
                            if abs(q["speed"]) >= 306:
                                fast[q["action"],q["floor"]] += 1
                                pad = (0, 120, 0)
                                r = advance(g, s, pad, held)
                                u = advance(g, s, pad, held)
                                top((q["action"], q["floor"]), hypot(q["vx"], q["vz"]),
                                    meta, seq + follow + [pad]*2, [p, q, r, u])
                                counts["air-next"] += any(v["action"] == AIR for v in (r, u))
                                counts["retain"] += abs(r["speed"]) >= 306
                                if any(v["action"] == AIR for v in (q,r,u)):
                                    print("air", held, meta, seq + follow, brief(q), brief(r), brief(u), flush=True)
                            break
                        if abs(q["speed"]) < 306 or "air" in q["events"]:
                            break
                        follow.append(MOVE if mask and j == 0 else
                                      (B, *xy) if q["action"] == "braking" else (0, *xy))
            g.load_state(land)
            seq.append(CENTER)
            p = advance(g, s, CENTER, held)
        if sum(landings.values()) % 50 == 0:
            print(held, counts, landings, fast, flush=True)
    print(held, counts, landings, fast, actions, flush=True)
    for key, val in tops.items():
        print(held, key, val, flush=True)


def direct(movie, held, width):
    """Check the launch poll too, then aim in the air before landing."""
    g, s = _driver()["S"]["start"](movie, held)
    root = g.save_state()
    starts, floors, stats, post = Counter(), Counter(), Counter(), Counter()
    top = {}
    def check(meta, seq, q, cause):
        if q["action"] not in (SLIDE, AIR) or abs(q["speed"]) < 306:
            return
        stats[cause] += 1
        r = advance(g, s, (0, -120, 0), held)
        u = advance(g, s, (0, -120, 0), held)
        post[(q["floor"], r["action"])] += 1
        stats["retain"] += abs(r["speed"]) >= 306
        if any(v["action"] == AIR for v in (q, r, u)):
            print("air", held, meta, seq, brief(q), brief(r), brief(u), flush=True)
            stats["air"] += 1
        for label, score in (("high", q["y"]), ("fast", hypot(q["vx"], q["vz"])),
                             ("retained", abs(r["speed"]))):
            if label not in top or score > top[label][0]:
                top[label] = score, meta, seq, brief(q), brief(r), brief(u)
    for meta, seq, p in walkins(g, s, root, held, width):
        starts[p["action"]] += 1
        check(meta, seq, p, "immediate")
        if "air" not in p["events"] or abs(p["speed"]) < 306:
            continue
        cp = g.save_state()
        for d in sticks(4):
            g.load_state(cp)
            pad = (0, *d)
            for n in range(1, 16):
                q = advance(g, s, pad, held)
                if "air" not in q["events"] or abs(q["speed"]) < 306:
                    break
            if abs(q["speed"]) < 306 or "air" in q["events"]:
                continue
            floors[q["floor"]] += 1
            land = g.save_state()
            for xy in [d, (-d[0], -d[1]), (0, -120)]:
                g.load_state(land)
                end = (0, *xy)
                r = advance(g, s, end, held)
                check(meta, seq+[pad]*n+[end], r, "after-air")
    print("direct", held, starts, floors, stats, post, top, flush=True)


def witness(movie, held, steer):
    """Recheck row 8963, including the stored lateral speed at the fast slide."""
    g, s = _driver()["S"]["start"](movie, held)
    src, = (src for key, src in PADS.items() if key[1] == 8963)
    data = iter(map(int, src.split()))
    pads = dict(enumerate(zip(data, data, data), 3585))
    pads.update({3627: (B | UP, 0, 120), 3628: steer, 3629: steer})
    for t in range(3585, 3630):
        p = advance(g, s, pads[t], held)
        if t >= 3626:
            print(held, t, brief(p))
    snap = g.save_state()
    count = Counter()
    best = 0
    for xy in sticks(128) + [(0, 0)]:
        g.load_state(snap)
        for t in range(3630, 3633):
            p = advance(g, s, (0, *xy) if t == 3630 else (0, -120 if steer != CENTER else 120, 0), held)
            sliding = hypot(g.read("gMarioState.slideVelX"), g.read("gMarioState.slideVelZ"))
            count[t, p["action"], p["floor"]] += 1
            if t == 3631:
                best = max(best, abs(p["speed"]))
            if xy == (0, -120):
                print(held, t, brief(p), "slide speed", sliding)
                if t == 3630 and held:
                    expected = 356.374 if steer == CENTER else 359.374
                    assert p["floor"] == 1659 and abs(p["speed"] + expected) < .001
    print("witness", held, count, best)


def late(movie, held, width):
    """Continue each Z+C-up brake beyond the first eight B timings."""
    g, s = _driver()["S"]["start"](movie, held)
    root = g.save_state()
    counts, outcomes = Counter(), Counter()
    best = {}
    for key, src in PADS.items():
        row = key[1]
        numbers = iter(map(int, src.split()))
        pads = dict(enumerate(zip(numbers, numbers, numbers), 3585))
        cu = max(pads) - 1
        g.load_state(root)
        for t in range(3585, cu + 1):
            if t >= cu - 7:
                saved = g.save_state()
                for xy in sticks(width) + [pads[t][1:]]:
                    g.load_state(saved)
                    advance(g, s, (Z | UP, *xy), held)
                    p = advance(g, s, MOVE, held)
                    for n in range(48):
                        if p["action"] != "braking" or abs(p["speed"]) < 306:
                            break
                        if n >= 8:
                            counts["brake"] += 1
                            brake = g.save_state()
                            for aim in sticks(8) + [(0, 0)]:
                                g.load_state(brake)
                                q = advance(g, s, (B, *aim), held)
                                outcomes[q["action"], q["floor"]] += 1
                                if q["action"] not in (SLIDE, AIR) or abs(q["speed"]) < 306:
                                    continue
                                counts["fast"] += 1
                                r = advance(g, s, (0, -120, 0), held)
                                u = advance(g, s, (0, -120, 0), held)
                                counts["retain"] += abs(r["speed"]) >= 306
                                sample = row, t, xy, t+2+n, aim, brief(p), brief(q), brief(r), brief(u)
                                if any(v["action"] == AIR for v in (q, r, u)):
                                    print("air", held, sample, flush=True)
                                    counts["air"] += 1
                                for label, score in (("high", q["y"]), ("next", abs(r["speed"]))):
                                    if label not in best or score > best[label][0]:
                                        best[label] = score, sample
                            g.load_state(brake)
                        p = advance(g, s, CENTER, held)
                g.load_state(saved)
            advance(g, s, pads[t], held)
    print("late", held, counts, outcomes, best, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--width", type=int, default=8)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--late", action="store_true")
    mode.add_argument("--direct", action="store_true")
    mode.add_argument("--witness", action="store_true")
    args = parser.parse_args()
    for held in (True, False):
        if args.late:
            late(args.movie, held, args.width)
        elif args.witness:
            for steer in (CENTER, (0, 0, 120)):
                witness(args.movie, held, steer)
        else:
            (direct if args.direct else search)(args.movie, held, args.width)
