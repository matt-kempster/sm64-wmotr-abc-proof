"""Pair the last air sticks on via1136 and recheck the final walk in Wafel JP."""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from air_landing import air_sticks, describe
from controller_starts import CENTER, UP, _driver, tick
from rory_approach import advance, rows

# Run with the movie alone for the 20 JP checks. The three stick pairs
# are for 3602, 3603 and C-up 3611. The last fields check drop time and Z.
# SLOW uses west1193_rory.py choice (3604, 1) in addition.
FAST = [
    (23, 118, 100, -67, 8, -111, 3687, -2741.8227539062),
    (0, 120, 100, -67, 8, -128, 3687, -2741.8222656250),
    (100, 67, -23, -118, -30, -121, 3687, -2741.8156738281),
    (23, 118, 100, -67, 8, -105, 3687, -2741.8139648438),
    (100, 67, -23, -118, -31, -127, 3687, -2741.8063964844),
    (23, 118, 100, -67, 8, -97, 3687, -2741.8044433594),
    (0, 120, 100, -67, 8, -123, 3687, -2741.8010253906),
    (100, 67, -23, -118, -28, -113, 3687, -2741.7985839844),
    (23, 118, 100, -67, 8, -89, 3687, -2741.7976074219),
    (85, 85, 85, -85, -26, -126, 3687, -2741.7956542969),
]
SLOW = [
    (111, 46, 46, -111, -7, 8, 3691, -2745.4982910156),
    (23, 118, 46, 111, -33, -122, 3690, -2745.4506835938),
    (23, 118, 46, 111, -33, -127, 3690, -2745.4501953125),
    (23, 118, 46, 111, -32, -124, 3690, -2745.4497070312),
    (23, 118, 46, 111, -31, -120, 3690, -2745.4492187500),
    (23, 118, 46, 111, -31, -122, 3690, -2745.4487304688),
    (23, 118, 46, 111, -32, -128, 3690, -2745.4482421875),
    (23, 118, 46, 111, -30, -120, 3690, -2745.4477539062),
    (23, 118, 46, 111, -31, -126, 3690, -2745.4472656250),
    (23, 118, 46, 111, -31, -127, 3690, -2745.4467773438),
]


def begin(movie, held, slow):
    g, s = _driver()["S"]["start"](movie, held)
    name, _, pads, _, _ = next(rows())
    assert name == "via11363686"
    if slow:
        pads.update({3604: (0, 8, 0), 3605: (0, -34, -128)})
    for n in range(3585, 3602):
        tick(g, pads.get(n, CENTER), held)
    return g, s, pads


def seeds(movie, output, slow):
    g, s, pads = begin(movie, True, slow)
    cp = g.save_state()
    with output.open("w") as f:
        for one in [*air_sticks(), pads[3602], (0, -23, -118)]:
            g.load_state(cp)
            tick(g, one, True)
            first = g.save_state()
            for two in [*air_sticks(), pads[3603]]:
                g.load_state(first)
                tick(g, two, True)
                for n in range(3604, 3610):
                    tick(g, pads.get(n, CENTER), True)
                p = advance(g, s, pads[3610], True)
                assert p["action"] == "walking" and p["floor"] == 1795
                print(*one[1:], *two[1:], *(p[k] for k in ("x", "y", "z", "speed", "yaw", "floor", "cam")), file=f)


def check(movie, infile, held, slow):
    g, s, pads = begin(movie, held, slow)
    cp = g.save_state()
    results = []
    cases = SLOW if slow else FAST
    if infile:
        cases = [tuple(map(int, line.split()[:6])) for line in infile.read_text().splitlines()]
    for x, y, u, v, a, b, *expected in cases:
        g.load_state(cp)
        pads.update({3602: (0, x, y), 3603: (0, u, v), 3611: (UP, a, b)})
        turns = []
        for n in range(3602, 3796):
            p = advance(g, s, pads.get(n, CENTER), held)
            if n > 3612 and prev["speed"] * p["speed"] < 0:
                turns.append(p["wall"])
            if 894 in p["pushes"] or (n > 3612 and "air" in p["events"]):
                if expected:
                    assert n == expected[0] and abs(p["z"] - expected[1]) < .00001
                    assert p["action"] == "freefall" and p["yaw"] == -4196
                    assert turns[-2:] == [1193, 1188] and 894 not in p["pushes"]
                print(held, x, y, u, v, a, b, n, turns, describe(prev), describe(p), p["pushes"])
                results.append((turns, describe(prev), describe(p), p["pushes"]))
                break
            prev = p
        else:
            raise AssertionError("No drop or 894 contact by 3795")
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("file", type=Path, nargs="?")
    parser.add_argument("--seeds", action="store_true")
    parser.add_argument("--slow", action="store_true")
    args = parser.parse_args()
    if args.seeds:
        if not args.file:
            parser.error("Choose a file for the seed table")
        seeds(args.movie, args.file, args.slow)
    else:
        for slow in ([args.slow] if args.file or args.slow else [False, True]):
            held = check(args.movie, args.file, True, slow)
            up = check(args.movie, args.file, False, slow)
            assert held == up
