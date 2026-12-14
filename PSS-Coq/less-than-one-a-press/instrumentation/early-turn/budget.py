"""Conditional speed and distance checks for turns from floor 982."""
import csv
import math
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
ROAD = runpy.run_path(str(HERE.parents[1] / "hsg/pre-1186/budget.py"))
TARGET = 337.845001220703125
INCOMING = (1804.984375, -5673.71728515625)


def remaining(speed, target):
    # Includes the entire crossing update, even the travel before crossing.
    n = math.floor(speed - target) + 1
    return n * speed - n * (n - 1) / 2


def check():
    # Use the same relaxed road sections as for 1186, but change the endpoint.
    # Confirm that the coefficient of Z at the final gate is still negative.
    last = (0, -5640)
    incoming_z = (-5640 + 4225) / math.hypot(2000, -5640 + 4225)
    outgoing_z = (INCOMING[1] + 5640) / math.dist(last, INCOMING)
    assert incoming_z - outgoing_z < 0
    distance = (ROAD["length_bound"]() - math.dist(last, (2050, -4647.66943359375))
                + math.dist(last, INCOMING))
    assert 14698.50 < distance < 14698.51
    assert 41 * TARGET + 820 < distance < 42 * TARGET + 861
    assert 25 * TARGET + 300 < distance - 5845 < 26 * TARGET + 325
    print("Pre-1189 minimum XZ distance, exact-speed screens at mouth and bend",
          distance, TARGET + 41, TARGET + 25)

    # Each normalized lateral/thrust vector has length at most 1.0001 by
    # hypothesis. With lateral sum at least 18, bound the sum of thrusts.
    peak = 401.1207275390625
    thrust = math.sqrt((19 * 1.0001) ** 2 - 18 ** 2)
    maximum = peak - 19 * 2.35 + 1.5 * thrust - 5.099
    assert maximum < 360.51
    print("Conditional front-turn magnitude at the mouth, upper bound", maximum)

    with (HERE / "observations.csv").open(newline="") as stream:
        rows = {(row["line"], int(row["sample"])): row for row in csv.DictReader(stream)}
    for name, n in (("edge", 3611), ("rear", 3614)):
        row = rows[name, n]
        speed = abs(float(row["forward"]))
        travel = remaining(speed, TARGET)
        assert travel < distance
        print(name, "pre-1189 nominal travel and shortfall", travel, distance - travel)
        if name == "edge":
            assert 0 < maximum - speed < 2.34
            # The sample is already complete, so the next speed is one lower.
            chord = math.hypot(float(row["x"]) - 997.484497, float(row["z"]) + 5618.12109)
            travel = remaining(speed - 1, 333)
            assert travel < 8700 < 11806 < chord
            print("From edge mouth sample to T11, chord and remaining travel at >=333", chord, travel)


if __name__ == "__main__":
    check()
