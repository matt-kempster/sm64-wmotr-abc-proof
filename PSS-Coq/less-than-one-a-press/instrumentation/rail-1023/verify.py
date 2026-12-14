"""Play the four 1192 recoveries through the next part of the inside rail."""
import argparse
from collections import Counter
import csv
import math
from pathlib import Path
import random
import runpy

HERE = Path(__file__).resolve().parent
R = runpy.run_path(str(HERE.parent / "bypass-1192/verify.py"))
EAST, A, NEUTRAL = R["EAST"], R["A"], R["NEUTRAL"]
BUTT, POUND_LAND = 0x00840452, 0x0080023C
RAIL = {1023, 1033, 1032, 1029}
# Last column gives the number of distinct next states considering only FIELDS.
ROUTES = {"corner": (3722, 5, 14060), "rapid": (3724, 5, 14041),
          "gap": (3720, 6, 14091), "bank": (3728, 5, 14108)}
FIELDS = "x y z vx vy vz speed yaw action floor".split()
HEADER = ["route", "steering", "sample", "stick_x", "stick_y"] + FIELDS
FIRST = (2.096398115158081, 2.1612348556518555)


def plans(rng):
    # Stick direction relative to current slide yaw. None means centered.
    for d in (None, *range(-32768, 32768, 1024)):
        yield [d] * 72
    for sign in (1, -1):
        for n in range(17):
            for end in (-sign * 16384, 0):
                yield [sign * 16384] * n + [end] * (72 - n)
    for _ in range(160):
        seq = []
        for _ in range(15):
            seq.extend([rng.randrange(-32768, 32768)] * rng.randint(2, 11))
        yield seq


def play(movie, held, sweep, steer):
    rng = random.Random(1023)
    game = EAST["STAGE"]["enter_slide"](held)
    floors = {game.address(f"sSurfacePool[{i}]"): i + 683 + sum(i >= c for c in (968, 970, 972, 974, 1094))
              for i in range(1126)}
    for _, q in EAST["inputs"](EAST["pads"](movie)[:3584], held):
        EAST["advance"](game, held, q)
    base = game.save_state()
    results = []

    def read(f):
        return game.read("gMarioState." + f)

    def state():
        return (*read("pos"), *read("vel"), read("forwardVel"),
                read("faceAngle[1]"), read("action"), floors[read("floor")])

    def step(b, x, y):
        assert b & A == 0
        EAST["advance"](game, held, (b | (A if held else 0), x, y))

    for name, (n, ticks, count) in ROUTES.items():
        game.load_state(base)
        pads = R["PADS"][name]
        for j in range(3585, n + 1):
            step(*(pads[j - 3585] if j < 3585 + len(pads) else NEUTRAL))
        assert state()[6:] == (0, read("faceAngle[1]"), POUND_LAND, 1023)
        assert read("slideVelX") == read("slideVelZ") == 0
        cp = game.save_state()
        if sweep:
            states = set()
            for x in range(-128, 128):
                for y in range(-128, 128):
                    game.load_state(cp)
                    step(0, x, y)
                    s = state()
                    assert s[-2:] == (BUTT, 1023)
                    states.add(s)
            speeds = [s[6] for s in states]
            assert len(states) == count and (min(speeds), max(speeds)) == FIRST
            print(name, "first poll", len(states), FIRST, flush=True)
        best, counts = {}, Counter()
        for index, plan in enumerate(plans(rng)):
            if not steer and index not in (0, 17, 33, 49):
                continue
            game.load_state(cp)
            trace = [[name, index, n, 0, 0, *state()]]
            for j, dy in enumerate(plan, 1):
                x = y = 0
                if dy is not None:
                    a = math.tau * (read("slideYaw") + dy - read("area.camera.yaw")) / 65536
                    x, y = round(110 * math.sin(a)), round(-110 * math.cos(a))
                step(0, x, y)
                s = state()
                trace.append([name, index, n + j, x, y, *s])
                if j <= ticks:
                    assert s[-2:] == (BUTT, 1023 if j < ticks else 1033)
                if s[-1] not in RAIL or s[-2] != BUTT:
                    break
            else:
                raise AssertionError((name, index))
            counts[s[-1]] += 1
            for key, val in (("exit", abs(trace[ticks][11])), ("depart", abs(s[6])),
                             ("early", -j), ("late", j), ("west", -s[0])):
                if key not in best or val > best[key][0]:
                    best[key] = (val, index)
            if index in (0, 17, 33, 49):
                results.extend(trace)
        print(name, dict(counts), best, flush=True)
        if steer:
            assert sum(counts.values()) == 293
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--steer", action="store_true")
    parser.add_argument("--sweep", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = play(args.movie, True, args.sweep, args.steer)
    assert data == play(args.movie, False, False, False)
    path = HERE / "steering.csv"
    if args.write:
        with path.open("w", newline="") as f:
            csv.writer(f, lineterminator="\n").writerows([HEADER] + data)
    with path.open(newline="") as f:
        assert list(csv.reader(f)) == [HEADER] + [list(map(str, row)) for row in data]


if __name__ == "__main__":
    main()
