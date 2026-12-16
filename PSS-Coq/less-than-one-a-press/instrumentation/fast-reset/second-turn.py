"""Alternative second turns after the floor 982 release, using JP controller inputs."""
import argparse
import bisect
from collections import Counter
from math import hypot
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
R = runpy.run_path(str(HERE.parent / "rear-walk/walk.py"))
S, WALK, wrap = (R[k] for k in ("S", "WALK", "wrap"))
E, ENTRY, N = (S[k] for k in ("E", "ENTRY", "N"))
TARGET = (993.00006103515625, -5614.00048828125)
FINISH = 306.0458984375
FAST = S["paths"]()["fast44"]


def travel_window(samples):
    """Distances to two prepared X/Z points, assuming unit losses and no extra travel."""
    # Compare only positions and the remaining speed budget. The fractional
    # speed, direction and other state fields need not match either setup.
    for n, (x, z, speed) in samples.items():
        def margin(point, minimum):
            moves = int(abs(speed) - minimum)
            assert moves >= 0
            distance = hypot(x - point[0], z - point[1])
            travel = sum(abs(speed)-k for k in range(1, moves+1))
            return moves, distance, travel, travel-distance
        one = margin(TARGET, FINISH + 1)
        two = margin((1511.658935546875, -5709.74462890625), 308.045928955078125)
        print("skip budget", n, "one update", one, "two updates", two)
        assert n+one[0] == 3681 and n+two[0] == 3680
        assert (one[-1] >= 0) == (n <= 3678)
        assert (two[-1] >= 0) == (n <= 3673)


def follow(g, held, first, last, trace=False, window=None):
    """Follow the centered continuation until deceleration ends, or through last."""
    def read(k):
        return g.read("gMarioState." + k)
    speed = read("forwardVel")
    turns = []
    nearest = {}
    pairs = []
    for n in range(first, last + 1):
        before = speed
        S["tick"](g, N, held)
        speed = read("forwardVel")
        x, y, z = read("pos")
        if window is not None and 3672 <= n <= 3680:
            window[n] = x, z, speed
        turn = before * speed < 0
        if ENTRY["pair"](g):
            pairs.append(n)
        if turn or trace:
            walls = [p["surface"] + 683 for p in ENTRY["pushes"](g)]
            yaw = read("faceAngle[1]")
            if turn:
                turns.append((n, walls[-1], speed, yaw))
            if trace and (turn or n == last or len(turns) >= 2):
                print(n, walls, x, y, z, speed, yaw, *read("vel"), hex(read("action")))
        distance = hypot(x - TARGET[0], z - TARGET[1])
        for key, limit in (("any", 0), ("speed", FINISH + 1)):
            if abs(speed) >= limit and (key not in nearest or distance < nearest[key][0]):
                nearest[key] = distance, n, x, y, z, speed, read("faceAngle[1]")
        if read("action") != E["DECEL"]:
            break
    return turns, nearest, pairs, (n, read("action"))


def sweep(movie, shallow=False):
    """Finite grid of walking directions, C-up timings and C-up directions, A up."""
    g, _ = S["start"](movie, False)
    table = R["sticks"](g)
    angles = sorted(table)

    def read(k):
        return g.read("gMarioState." + k)

    def aim(h, buttons=0):
        diff = wrap(h - read("area.camera.yaw"))
        i = bisect.bisect(angles, diff)
        a = min(angles[i-1], angles[i % len(angles)], key=lambda v: abs(wrap(v - diff)))
        return buttons, *table[a]

    for pad in FAST[:40]:
        S["tick"](g, pad, False)
    base = g.save_state()
    seen = set()
    counts = Counter()
    best = {}

    def note(key, score, data):
        if key not in best or score < best[key][0]:
            best[key] = score, data

    walks = range(-3650, -6950, -45) if shallow else range(-1820, -5600, -65)
    aims = range(-2010, -3100, -11) if shallow else range(-1200, -5701, -28)
    for j in walks:
        g.load_state(base)
        path = []
        for i in range(3624, 3629 if shallow else 3638):
            x, _, z = read("pos")
            if read("action") != WALK or z < 4067:
                break
            if (i >= 3625 if shallow else x > -7170):
                cp = g.save_state()
                for h in aims:
                    g.load_state(cp)
                    pad = aim(h, 8)
                    S["tick"](g, pad, False)
                    if read("action") != WALK:
                        continue
                    S["tick"](g, (0, 0, -120), False)
                    if read("action") != E["DECEL"]:
                        continue
                    key = (*read("pos"), read("faceAngle[1]"), read("forwardVel"))
                    if not (-6869 <= key[0] <= -5845 and key[2] <= 4067 and
                            key[1] >= -4600 and key[3] < 0) or key in seen:
                        continue
                    seen.add(key)
                    turns, near, pairs, end = follow(g, False, i+3, 3710)
                    counts["pair"] += bool(pairs)
                    data = (len(seen), path+[pad], key, turns, near, pairs, end)
                    if pairs:
                        print("pair", data, flush=True)
                    if len(turns) < 2 or turns[0][1] not in (1139, 1140):
                        continue
                    counts["east"] += 1
                    counts["second", turns[1][1]] += 1
                    if turns[1][1] not in (1000, 1002):
                        continue
                    counts["group"] += 1
                    third = turns[2][1] if len(turns) >= 3 else None
                    counts["third", third] += 1
                    note("any", near["any"][0], data)
                    if "speed" in near:
                        note("speed", near["speed"][0], data)
                    if third in (1193, 1194):
                        note("through", near["any"][0], data)
                        note("fast", -turns[2][2], data)
                        note("angle", -turns[0][3], data)
                        note("third distance", near["speed"][0], data)
                    for _, wall, v, _ in turns[2:]:
                        if wall in (1188, 1189, 1190, 1192, 1038, 1041, 1042):
                            note(wall, -abs(v), data)
                g.load_state(cp)
            pad = aim(j)
            S["tick"](g, pad, False)
            path.append(pad)
    print("shallow" if shallow else "main", len(seen), counts, flush=True)
    assert counts["pair"] == 0
    summary = (len(seen), counts["group"], *(counts["third", w] for w in (1015, 1019, 1193, 1194)))
    assert summary == ((553, 444, 0, 0, 78, 366) if shallow else (3095, 1727, 354, 525, 716, 132))
    for k, v in best.items():
        print("best", k, *v)


def single_poll(movie):
    """Vary the entire C-up stick square with the same two preceding walking pads."""
    g, _ = S["start"](movie, False)

    def read(k):
        return g.read("gMarioState." + k)

    for pad in FAST[:40] + [(0, -54, -125), (0, -40, -122)]:
        S["tick"](g, pad, False)
    base = g.save_state()
    seen = set()
    counts = Counter()
    best = {}
    for x in range(-128, 128):
        for y in range(-128, 128):
            g.load_state(base)
            S["tick"](g, (8, x, y), False)
            S["tick"](g, (0, 0, -120), False)
            if read("action") != E["DECEL"]:
                continue
            key = (*read("pos"), read("faceAngle[1]"), read("forwardVel"))
            if key[2] > 4067 or key[3] >= 0:
                continue
            counts["sticks"] += 1
            if key in seen:
                continue
            seen.add(key)
            turns, near, pairs, end = follow(g, False, 3629, 3710)
            counts["pairs"] += bool(pairs)
            if len(turns) < 3 or turns[0][1] not in (1139, 1140) or turns[1][1] not in (1000, 1002):
                continue
            wall = turns[2][1]
            counts[wall] += 1
            if wall in (1193, 1194):
                label = "through"
            elif wall in (1015, 1019):
                label = "west"
            else:
                label = "other"
            data = (x, y, key, turns, near, pairs, end)
            scores = {"nearest": near["any"][0], "speed": near["speed"][0],
                      "angle": abs(-8192 - 16*(turns[1][3]//16)), "third speed": -abs(turns[2][2])}
            for what, score in scores.items():
                k = label, what
                if k not in best or score < best[k][0]:
                    best[k] = score, data
        if x % 32 == 0:
            print(x, len(seen), counts, flush=True)
    assert counts == Counter({"sticks": 32221, "pairs": 0, 1193: 83, 1194: 29, 1015: 13, 1019: 5}) and len(seen) == 132
    assert counts["pairs"] == 0
    print("single poll", len(seen), counts)
    for k, v in best.items():
        print(k, *v)


# Retain the full fast44 prefix through the sample before the first replacement.
# Raw sticks with no A change. Only the penultimate pad holds C-up.
CASES = {
    "balanced": [(-66,-127), (-81,-122), (-65,-126), (-44,-117), (-35,-125)],
    "skip": [(-54,-125), (-40,-122), (-21,-127)],
    "near": [(-43,-127), (-30,-126), (-19,-121)],
    "speed": [(-54,-125), (-40,-122), (-18,-120)],
    "one": [(-54,-125), (-40,-122), (-22,-127)],
    "shallow": [(-57,-125), (-40,-113), (9,-59)],
}


def replay(movie, held, trace):
    g, _ = S["start"](movie, held)
    base = g.save_state()
    checks = {
        "balanced": [(3655,1140,10595), (3665,1000,-8181), (3673,1019,-29371)],
        "skip": [(3654,1140,10499), (3664,1000,-8085), (3680,1193,5491)],
        "one": [(3655,1140,10579), (3665,1002,-8165), (3672,1015,-29387)],
        "speed": [(3654,1140,10308), (3664,1000,-7894), (3680,1193,5300)],
        "near": [(3655,1140,10389), (3665,1000,-7975), (3673,1019,-29577)],
        "shallow": [(3654,1140,9346), (3665,1000,-6932), (3680,1194,4338)],
    }
    for name, route in CASES.items():
        g.load_state(base)
        pads = FAST[:43-len(route)] + [(0, *xy) for xy in route[:-1]]
        pads.extend([(8, *route[-1]), (0, 0, -120)])
        assert len(pads) == 44
        for pad in pads:
            S["tick"](g, pad, held)
        print(name, held, g.read("gMarioState.faceAngle[1]"), g.read("gMarioState.forwardVel"))
        assert g.read("gMarioState.forwardVel") == -360.7838439941406
        window = {} if name == "skip" else None
        result = follow(g, held, 3629, 3710, trace, window)
        if window is not None:
            assert len(window) == 9
            travel_window(window)
        turns, near, pairs, end = result
        assert not pairs
        assert [(n, w, h) for n, w, _, h in turns[:3]] == checks[name]
        for i, (n, _, v, _) in enumerate(turns[:3]):
            assert v == (-1)**i * (360.7838439941406 - (n-3628))
        if name == "near":
            assert 24.01 < near["any"][0] < 24.011 and near["any"][1] == 3690
        if name == "speed":
            assert 818.448 < near["speed"][0] < 818.449 and near["speed"][1] == 3681
        if name == "shallow":
            assert 58.57 < near["any"][0] < 58.571 and near["any"][1] == 3684
        if name == "one":
            assert end == (3677, E["AIR"])
        print("result", name, result, flush=True)
        # For the six named routes, keep checking after any first exit as well.
        for n in range(end[0] + 1, 3711):
            S["tick"](g, N, held)
            assert not ENTRY["pair"](g)


    # Alternative approaches to 1054. Include the earlier reflections in the log.
    for template, changes, check in (
        ("positive", {3603: (0, -32, 86), 3626: (8, -23, -50)},
         [(3659, 1212, 5894), (3666, 1054, -9722), (3684, 1192, -2548)]),
        ("fast44", {3624: (0, -46, -13), 3626: (8, -14, -27)},
         [(3659, 1211, 5888), (3666, 1054, -9716), (3676, 1019, -27836)]),
        ("fast44", {3625: (0, 10, 101), 3626: (8, -49, -105)},
         [(3665, 1209, 3478), (3669, 1054, -7306), (3686, 1194, 4712)]),
    ):
        g.load_state(base)
        for n, pad in enumerate(S["paths"]()[template], 3585):
            S["tick"](g, changes.get(n, pad), held)
        assert n == 3627
        turns, near, pairs, end = follow(g, held, 3628, 3710, trace)
        assert not pairs
        assert [(n, w, h) for n, w, _, h in turns if n >= check[0][0]][:3] == check
        print("1054", template, held, turns, near, end, flush=True)


def contact(movie):
    """Change one poll at a time on the route that brushes 1019 and 1018."""
    from itertools import product
    controls = runpy.run_path(str(HERE / "controls.py"))
    count = 0
    for held in (False, True):
        g, floors = S["start"](movie, held)

        def motion():
            # Include both camera bits but allow the camera mode to change.
            return controls["movement"](g, floors)[:-1]

        for pad in FAST[:40] + [(0, -54, -125), (0, -40, -122), (8, -21, -127), (0, 0, -120)]:
            S["tick"](g, pad, held)
        for n in range(3629, 3677):
            if n < 3672:
                S["tick"](g, N, held)
                continue
            base = g.save_state()
            S["tick"](g, N, held)
            expected = motion()
            after = g.save_state()
            if n == 3673:
                assert [p["surface"]+683 for p in ENTRY["pushes"](g)] == [1019]*4 + [1018]*3
            sticks = (-120, 0, 120)
            for keep in ([False, True] if held else [False]):
                for pad in product(controls["MASKS"], sticks, sticks):
                    g.load_state(base)
                    S["tick"](g, pad, keep)
                    assert motion() == expected, (held, n, keep, pad, motion(), expected)
                    count += 1
            g.load_state(after)
    print("unchanged on the modified update", count)
    assert count == 34560


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--trace", action="store_true")
    ap.add_argument("--contact", action="store_true")
    ap.add_argument("--sweep", action="store_true")
    args = ap.parse_args()
    for held in (False, True):
        replay(args.movie, held, args.trace)
    if args.contact:
        contact(args.movie)
    if args.sweep:
        sweep(args.movie)
        sweep(args.movie, shallow=True)
        single_poll(args.movie)
