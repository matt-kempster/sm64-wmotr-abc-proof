"""Conditional distance checks from the return via 1008, including the bend in the road."""
import csv
import math
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
HSG = HERE.parents[1] / "hsg"
section = runpy.run_path(str(HSG / "pre-1186/budget.py"))["cross_section"]
_, walls = runpy.run_path(str(HSG / "upper-alternatives/mesh-survey.py"))["mesh"]()
GATES = [(-465, -5061), (-285, -5388), (-31, -5634),
         (308, -5717), (620, -5702), (919, -5544)]


def rows(folder):
    with (folder / "observations.csv").open(newline="") as stream:
        return {(r["route"], r["trial"], int(r["sample"] if "sample" in r else r["step"])): r
                for r in csv.DictReader(stream)}


def pos(r):
    return float(r["x"]), float(r["z"])


def speed(r):
    return abs(float(r["speed"]))


def shortest(start, end):
    # A path crossing each X at Z no larger than the indicated maximum has
    # length at least its projection onto the corresponding unit directions.
    # At each gate the coefficient of the unknown Z is negative.
    points = [start]
    for q in [*GATES, end]:
        while len(points) >= 2:
            a, b = points[-2:]
            if (b[1] - a[1]) * (q[0] - b[0]) < (q[1] - b[1]) * (b[0] - a[0]):
                break
            # Drop an inactive constraint above the new segment.
            points.pop()
        points.append(q)
    lengths = [math.dist(p, q) for p, q in zip(points, points[1:])]
    dz = [(q[1] - p[1]) / d for p, q, d in zip(points, points[1:], lengths)]
    assert all(u < v for u, v in zip(dz, dz[1:]))
    return sum(lengths)


def budget(v, n):
    # Completed initial update, then lose one speed unit before each move.
    return n * (v - (n + 1) / 2)


def check():
    for x, z in GATES:
        assert section(0, x, -3200, -2000)[1] == z
    prev = rows(HERE.parent / "incoming-1189")
    current = rows(HERE)
    upper = {n: prev["upper", "prepared", n] for n in (18, 20, 21)}
    before = upper[20]
    assert int(before["yaw"]) == -20470 and speed(before) > 317.21
    assert -float(before["vx"]) / speed(before) > .9238
    assert -float(before["vz"]) / speed(before) > .3826
    # If the final seven quarters into this approach have no pushes, same
    # heading and floor normal Y at least .98, the tail begins at least this
    # far east and south. Three quarters use one more unit of speed.
    radius = .98 * (7 * 317.21 + 3) / 4
    x, z = pos(before)
    assert x + .9238 * radius > 2121 and z + .3826 * radius > -4832
    tail = (2121, -4832)
    # As an independent check, project the target heading backward to the
    # upper collision line (50 units from 1186) and compare the prepared exit.
    (nx, ny, nz), triangle = walls[1186]
    assert ny == 0
    a, _, b = triangle[0]
    vx, vz = float(before["vx"]), float(before["vz"])
    u = (50 - nx * (x - a) - nz * (z - b)) / (nx * vx + nz * vz)
    back = x + u * vx, z + u * vz
    assert u < 0 and math.dist(back, pos(upper[18])) < .002
    print("Projected 1186 point", back)

    # Favorable starting corner for an isolated, final radius-50 push on
    # triangle 1008. The engine tests the YZ projection for this normal.
    (nx, ny, nz), triangle = walls[1008]
    assert nx < -.707 and ny == 0 and nz < 0
    a, _, b = min(triangle, key=lambda q: q[2])
    min_z = b + 100 * nz
    max_x = a + (50 - nz * (min_z - b)) / nx
    assert max_x < -949 and min_z > -3957
    # Any such starting point is farther from the first gate than this
    # relaxed point. All final-tail points are farther from the last gate
    # than (2121, -4832). No claim for simultaneous pushes.
    corner = (-949, -3957)
    for name, row in [("earlier", prev["turn", "controller", 3652]),
                      ("direct", current["direct", "controller", 3652]),
                      ("seam", current["seam", "controller", 3656]),
                      ("relaxed", None)]:
        start, v = (pos(row), speed(row)) if row else (corner, 333.21)
        print(name, start, v)
        for j in (18, 20, 21):
            n = math.floor(v - speed(upper[j]))
            travel = budget(v, n)
            distance = shortest(start, pos(upper[j]))
            print(" update", j, "steps", n, "travel", round(travel, 3),
                  "distance", round(distance, 3), "margin", round(travel - distance, 3))
            if j == 18:
                assert travel < distance
        n = math.floor(v - speed(before))
        # Remove the seven clear quarters, leaving a single quarter of
        # movement on the penultimate update.
        travel = budget(v, n - 2) + (v - (n - 1)) / 4
        distance = shortest(start, tail)
        print(" clear tail", round(travel, 3), round(distance, 3), round(travel - distance, 3))
        assert travel < distance

    # A separate target uses the exact magnitude remaining after 16 updates
    # from direct. Its hypothetical 1186 predecessor is a projection only.
    start = current["direct", "controller", 3652]
    reached = current["retimed", "controller", 3694]
    after = current["retimed", "both", 3695]
    assert speed(start) - 17 == speed(after)
    x, z = pos(reached)
    (nx, _, nz), triangle = walls[1186]
    a, _, b = triangle[0]
    u = (50 - nx * (x - a) - nz * (z - b)) / (nx * vx + nz * vz)
    back = x + u * vx, z + u * vz
    assert u < 0 and -4813 < back[1] < -4043
    travel = budget(speed(start), 14)
    distance = shortest(pos(start), back)
    print("Retimed, projected 1186 contact", back, "travel", travel,
          "distance", distance, "margin", travel - distance)


if __name__ == "__main__":
    check()
