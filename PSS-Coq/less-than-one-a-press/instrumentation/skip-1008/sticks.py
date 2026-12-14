"""Compare representative JP returns after changing one C-up stick sample."""
import argparse
from collections import Counter
from math import hypot
from pathlib import Path
import runpy

V = runpy.run_path(str(Path(__file__).with_name("verify.py")))
EAST, BASE, TARGET = (V[k] for k in ("EAST", "BASE", "TARGET"))
X, Z0, Z1 = 1622.33544921875, -5041.17431640625, -5040.7373046875


def schedules(movie, held):
    game = EAST["STAGE"]["enter_slide"](held)
    path = V["sequences"]()["west"]
    masks = runpy.run_path(str(Path(__file__).resolve().parent.parent / "into-1185/verify.py"))["MASKS"]
    for n, pad in EAST["inputs"](EAST["pads"](movie)[:3584], held):
        EAST["advance"](game, held, pad)
    for n, (b, x, y) in enumerate(path, 3585):
        EAST["advance"](game, held, (b | (V["A"] if held else 0), x, y))
        assert 1008 not in BASE["walls"](game)
    assert n == 3613
    before = game.save_state()
    baseline = {}
    assert masks[0] == 0 and len(set(masks)) == 256
    for mask in masks:
        for mode in range(3):
            game.load_state(before)
            for n in range(3614, 3684):
                b, x, y = (mask, 0, 0)
                if mode:
                    if n % 2 == 0:
                        x, y = 127, -128
                    elif mode == 1:
                        x, y = -128, 127
                    else:
                        b = 0
                EAST["advance"](game, held, (b | (V["A"] if held else 0), x, y))
                fields = ("action", "pos", "vel", "forwardVel", "faceAngle[1]", "floor")
                motion = tuple(game.read("gMarioState." + k) for k in fields) + (BASE["walls"](game),)
                assert baseline.setdefault(n, motion) == motion, (held, mask, mode, n)
    assert baseline[3683][-1][-1] == 1041
    print("768 schedules through 1041, inherited A", held, flush=True)


def run(movie):
    game = EAST["STAGE"]["enter_slide"](True)
    paths = V["sequences"]()

    def read(field):
        return game.read("gMarioState." + field)

    def step(pad=V["NEUTRAL"]):
        b, x, y = pad
        assert not b & V["A"]
        EAST["advance"](game, True, (b | V["A"], x, y))

    for n, pad in EAST["inputs"](EAST["pads"](movie)[:3584], True):
        EAST["advance"](game, True, pad)
    assert n == 3584 and read("forwardVel") == EAST["PEAK"]
    base = game.save_state()

    for label, sample, last in (("west", 3612, 3695), ("turn", 3626, 3710)):
        game.load_state(base)
        path = paths[label]
        assert sample + 1 == 3584 + len(path) and path[-2][0] == 8
        for pad in path[:-2]:
            step(pad)
            assert 1008 not in BASE["walls"](game)
        before = game.save_state()
        reps = {}
        # One representative per observed motion tuple. Other fields may differ.
        for x in range(-128, 128):
            for y in range(-128, 128):
                game.load_state(before)
                step((8, x, y))
                key = (*read("pos"), *read("vel"), read("forwardVel"), read("faceAngle[1]"),
                       read("action"), read("floor"), tuple(BASE["walls"](game)))
                reps.setdefault(key, (8, x, y))
        print(label, "sample", sample, "representatives", len(reps), flush=True)
        counts = Counter()
        best = {}
        for pad in reps.values():
            game.load_state(before)
            step(pad)
            assert 1008 not in BASE["walls"](game)
            for n in range(sample + 1, last + 1):
                prev = read("forwardVel")
                step(path[-1] if n == sample + 1 else V["NEUTRAL"])
                contacts = BASE["walls"](game)
                if 1008 in contacts:
                    counts["1008"] += 1
                    break
                if read("action") != BASE["DECEL"]:
                    counts["exit"] += 1
                    break
                x, _, z = read("pos")
                speed, yaw = read("forwardVel"), read("faceAngle[1]")
                dist = hypot(x - X, z - min(Z1, max(Z0, z)))
                if speed == TARGET:
                    counts["exact"] += 1
                    assert dist > 0
                for name, test, score in (
                    ("positive", speed > 0, dist),
                    ("exact", speed == TARGET, dist),
                    ("1041", speed * prev < 0 and contacts and contacts[-1] == 1041, -abs(speed)),
                ):
                    if test and (name not in best or score < best[name][0]):
                        best[name] = (score, pad, n, x, z, speed, yaw)
            else:
                counts["end"] += 1
        print(counts, best, flush=True)
        if label == "west":
            assert counts == {"exit": 401, "end": 20}
            assert best["1041"][5:] == (TARGET - 10, 15956)
        else:
            assert counts == {"exit": 174, "end": 190, "1008": 66, "exact": 58}
            assert best["1041"][5:] == (28 - TARGET, -17863)
            assert 4748.64 < best["exact"][0] < 4748.65
            assert 30.69 < best["positive"][0] < 30.70


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--schedules", action="store_true", help="test inputs after the turn instead")
    args = parser.parse_args()
    if args.schedules:
        for held in (False, True):
            schedules(args.movie, held)
    else:
        run(args.movie)
