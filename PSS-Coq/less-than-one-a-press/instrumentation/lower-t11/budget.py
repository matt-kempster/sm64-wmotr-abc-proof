"""Distance and speed checks for the alternative landing on T11, outside Coq."""
import csv
import math
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROAD = runpy.run_path(str(HERE.parents[1] / "hsg/pre-1186/budget.py"))


def check():
    with (HERE / "observations.csv").open(newline="") as stream:
        data = {(r["route"], r["trial"], int(r["step"])): r for r in csv.DictReader(stream)}

    def point(r):
        return float(r["x"]), float(r["z"])

    target = point(data["matched", "controller", 3690])
    goal = float(data["upstream", "incoming", 3690]["speed"])
    last = (0, -5640)
    # Same four relaxed road cross-sections as the earlier distance table.
    # Recheck the coefficient at the last cross-section for the new endpoint.
    dz = (-5640 + 4225) / math.hypot(2000, -5640 + 4225)
    assert dz - (target[1] + 5640) / math.dist(last, target) < 0
    minimum = ROAD["length_bound"]() - math.dist(last, (2050, -4647.66943359375)) + math.dist(last, target)
    n = 1
    while n * goal + n * (n - 1) / 2 < minimum:
        n += 1
    print("Four-section minimum, exact-speed updates and mouth magnitude", minimum, n, goal + n - 1)
    for name, end in (("rearfast", 3680), ("positivefast", 3689), ("matched", 3690)):
        entry = abs(float(data[name, "controller", 3614]["speed"]))
        final = float(data[name, "controller", end]["speed"])
        assert entry - abs(final) == end - 3614
        # Count all of the mouth update. Arrival at or above the new magnitude.
        count = math.floor(entry - goal) + 1
        remaining = count * entry - count * (count - 1) / 2
        assert remaining > minimum
        print(name, "mouth, arrival, latest sample by magnitude, optimistic distance margin",
              entry, final, 3613 + count, remaining - minimum)
    # One quarter from the corner quadrant, with no helpful lower wall push.
    # At x <= 919 the southward displacement to the near edge of the outer
    # wall band decreases at 158/299 per unit west. The required horizontal
    # distance increases since 74 > (158/299)*14.
    z_edge = -5544 - 50 * math.hypot(299, 158) / 299
    distance = math.hypot(74, z_edge + 5614)
    assert 74 > (158 / 299) * (z_edge + 5614) > 0
    print("Ideal corner distance, speed at normal.y = 0.9835167", distance, 4 * distance / .9835167)


if __name__ == "__main__":
    check()
