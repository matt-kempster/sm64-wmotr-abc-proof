"""Compare all pre-launch checkpoints on the prepared line against the 982 returns."""
import argparse
import csv
import math
from pathlib import Path
import runpy
import struct

HERE = Path(__file__).resolve().parent
ROAD = runpy.run_path(str(HERE.parents[1] / "hsg/pre-1186/budget.py"))
EARLY = runpy.run_path(str(HERE.parent / "early-turn/verify.py"))
EAST = EARLY["BASE"]


def f32(s):
    return struct.unpack(">f", struct.pack(">f", float(s)))[0]


def rear_samples(movie):
    game = EAST["STAGE"]["enter_slide"](False)
    for _, q in EAST["inputs"](EAST["pads"](movie)[:3584], False):
        EAST["advance"](game, False, q)
    samples = {}
    for n, q in enumerate(EARLY["lines"]()["rear"] + [(0, 0, 0)] * 28, 3585):
        EAST["advance"](game, False, q)
        if n >= 3614:
            x, _, z = game.read("gMarioState.pos")
            assert game.read("gMarioState.action") == EAST["DECEL"]
            samples[n] = (x, z, abs(game.read("gMarioState.forwardVel")))
    assert samples[3614][2] == 376.78179931640625
    assert samples[3636][2] == 354.78179931640625
    return samples


def check(movie):
    with (HERE.parents[1] / "hsg/pre-1186/geometry-us.csv").open(newline="") as stream:
        reference = list(csv.DictReader(stream))
    with (HERE.parent / "early-turn/observations.csv").open(newline="") as stream:
        edge = next(r for r in csv.DictReader(stream) if r["line"] == "edge" and r["sample"] == "3611")
    samples = rear_samples(movie)
    last = (0, -5640)
    common = ROAD["length_bound"]() - math.dist(last, (2050, -4647.66943359375))
    dz = (-5640 + 4225) / math.hypot(2000, -5640 + 4225)
    rows = [["tick", "wall", "speed", "road_min", "mouth_exact", "front_shortfall", "rear_shortfall",
             "last_rear_sample_passing_chord", "chord_shortfall_3636"]]
    for k, row in enumerate(reference[:28]):
        endpoint = (f32(row["x"]), f32(row["z"]))
        goal = abs(f32(row["forward"]))
        # Last gate is Z <= -5640. Check the projection coefficient for each new endpoint.
        final_segment = math.dist(last, endpoint)
        assert dz - (endpoint[1] + 5640) / final_segment < 0
        length = common + final_segment
        count = 1
        while count * goal + count * (count - 1) / 2 < length:
            count += 1
        required = goal + count - 1

        def deficit(speed):
            # Allow arrival above the specified speed, crediting the full mouth update.
            n = max(0, math.floor(speed - goal) + 1)
            return length - n * speed + n * (n - 1) / 2

        front = deficit(abs(float(edge["forward"])))
        rear = deficit(samples[3614][2])
        assert front > 0 and (rear > 0) == (k <= 24)
        last_possible = ""
        for n, (x, z, speed) in samples.items():
            # Starting from a completed update, movement begins at speed minus one.
            moves = max(0, math.floor(speed - goal))
            chord = math.dist((x, z), endpoint)
            short = chord - moves * speed + moves * (moves + 1) / 2
            if short <= 0:
                last_possible = n
        assert n == 3636 and short > 0
        if k in (25, 26, 27):
            assert last_possible == {25: 3630, 26: 3633, 27: 3635}[k]
        rows.append([k, row["quarter4_upper_surfaces"], f32(row["forward"]), round(length, 4),
                     round(required, 4), round(front, 4), round(rear, 4), last_possible, round(short, 4)])
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = check(args.movie)
    path = HERE / "budget.csv"
    if args.write:
        with path.open("w", newline="") as stream:
            csv.writer(stream, lineterminator="\n").writerows(result)
    with path.open(newline="") as stream:
        assert list(csv.reader(stream)) == [list(map(str, r)) for r in result]
    print("Checked all 27 entries plus the T11 departure against both mouth speeds and the rear path.")
