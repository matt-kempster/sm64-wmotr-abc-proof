"""Relax the 982-to-1189 route to one bend and check a fixed rear flight schedule."""
import csv
import math
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
HSG = HERE.parents[1] / "hsg/pre-1186"
ROAD = runpy.run_path(str(HSG / "budget.py"))


def read(path):
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream))


def check():
    ref = read(HSG / "geometry-us.csv")
    quick = {int(r["sample"]): r for r in read(HERE / "observations.csv")
             if r["route"] == "quick" and r["trial"] == "controller"}
    speed = abs(float(quick[3614]["speed"]))
    assert speed == 376.7839660644531
    # Conditional on the same air control bounds, 15-update westward demand
    # and 19-update flight. Walking plus seven decelerations costs >= 8.099.
    cap = (401.1207275390625 - 19 * 2.35 +
           1.5 * (math.sqrt((15 * 1.0001)**2 - 1.2**2) + 4 * 1.0001) - 8.099)
    assert speed <= cap < 376.803
    print("Rear mouth magnitude, conditional upper bound", speed, cap)
    _, right = ROAD["cross_section"](2, -1778, -4300, -3700)
    assert right <= -5740
    print("Easternmost road/rail at Z = -1778", float(right))
    # A favorable crossing X, free choice of mouth X, no later gates.
    # For ticks after the bounce, reserve up to three terminal movements
    # each going >= 300 west and nonnegative Z. Verify on the reference.
    def target(k):
        assert int(ref[k]["tick"]) == k
        x, z, f = (ROAD["f32"](float(ref[k][key])) for key in ("x", "z", "forward"))
        return x, z, abs(f)

    for k in range(23, 28):
        x, z, goal = target(k)
        west = max(k - 24, 0)
        if west:
            px, pz, _ = target(k - 1)
            assert px - x >= 300 and z >= pz
        # Allow arrival at or above goal, count all of the crossing update.
        n = math.floor(speed - goal) + 1 - west
        travel = n * speed - n * (n - 1) / 2
        dx, dz = x + 300 * west + 5740, z + 1778
        required = 5845 + math.hypot(dx, dz)
        assert travel < required and n == (39 if k == 23 else 40)
        print("Tick, reserved, minimum, available, deficit", k, west, required, travel, required - travel)
        if k == 24:
            earliest_x = x - math.sqrt((travel - 5845)**2 - dz**2)
            assert -5529 < earliest_x < -5528
            assert 40 * goal + 780 < required <= 41 * goal + 820
            assert cap < goal + 40
            print("Required X at bend or farther east, exact mouth minimum", earliest_x, goal + 40)
            bend = quick[3630]
            s = abs(float(bend["speed"]))
            left = math.floor(s - goal)
            distance = math.hypot(float(bend["x"]) - x, float(bend["z"]) - z)
            print("Shortfall from completed quick bend", distance - left*s + left*(left+1)/2)


if __name__ == "__main__":
    check()
