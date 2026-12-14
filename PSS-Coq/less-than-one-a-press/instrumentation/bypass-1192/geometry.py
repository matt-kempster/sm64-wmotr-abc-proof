"""Conditional real-coordinate tests for the last quarter-step into T11."""
import csv
import math
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
mesh = runpy.run_path(str(HERE.parents[1] / "hsg/upper-alternatives/mesh-survey.py"))["mesh"]
floors, walls = mesh()
with (HERE / "observations.csv").open(newline="") as stream:
    rows = {(r["route"], r["trial"], int(r["sample"])): r for r in csv.DictReader(stream)}


def distance(i, x, z):
    (nx, ny, nz), tri = walls[i]
    assert ny == 0
    x0, _, z0 = tri[0]
    return nx * (x - x0) + nz * (z - z0)


def z_limit(x, radius=50):
    """Minimum Z for the plane of 903 within the given radius."""
    return (-radius - distance(903, x, 0)) / walls[903][0][2]


def cap(x):
    return distance(1034, x, z_limit(x, 50.01))


def corner():
    # 903 and 1034 use the same X,Y projection. The closest point in the
    # relaxed target X <= 919, Z >= z_limit(X) is its corner at X = 919.
    p = rows["corner", "controller", 3705]
    x, z = float(p["x"]), float(p["z"])
    scale = floors[int(p["floor"])][0][1] / 4
    dx, dz = x - 919, z_limit(919) - z
    slope = z_limit(919) - z_limit(918)
    assert dx > slope * dz > 0
    length = math.hypot(dx, dz)
    speed = 1 + length / scale  # one unit lost before movement
    print("1510 scale, min west, min length, available length, required start speed",
          scale, dx, length, scale * (abs(float(p["speed"])) - 1), speed)
    assert 317 < speed < 317.469
    q = rows["corner", "both", 3706]
    u, v = x + scale * float(q["vx"]), z + scale * float(q["vz"])
    print("Unpushed first quarter in the assisted run", u, v, "min Z", z_limit(u))
    assert u <= 919 and all(abs(distance(i, u, v)) <= 50 for i in (903, 1034))
    b = rows["bypass", "controller", 3716]
    ref = (1891.896484375, -5814.76513671875)
    print("1189 separation", math.dist((float(b["x"]), float(b["z"])), ref))


def rail():
    # Necessary conditions for an upper query to meet both planes.
    # The extra .01 per plane is a margin, not a binary32 error proof.
    assert all(abs(walls[i][0][0]) < .707 for i in (903, 1034))
    lo = max(min(x for x, y, z in walls[i][1]) for i in (903, 1034))
    hi = min(max(x for x, y, z in walls[i][1]) for i in (903, 1034))
    assert (lo, hi) == (656, 919)
    assert all(abs(distance(1034, x, z)) < 1e-6 for x, y, z in walls[1038][1])
    # cap is affine increasing. A point below -50.01 misses the inner plane.
    assert cap(738) < -50.01 and cap(738) < cap(hi) < -47.25
    print("Max signed distance to 1034 at target", cap(hi))
    # A previous push to +50 on the same rail puts the target out of
    # reach of an 80-unit quarter-step. Assume no help from other pushes.
    assert 49.99 - cap(hi) > 97.24
    # The other possibility considered here is starting the final quarter
    # east of the end of the rail. This requires at least 296 west speed.
    end = max(x for x, y, z in walls[1038][1])
    assert end == 993 and 4 * (end - hi) == 296
    # Bound an isolated upper push on 1192 followed by straight motion.
    (nx, _, nz), vertices = walls[1192]
    assert -.707 < nx < 0 < nz
    left = min(v[0] for v in vertices) + 100 * nx
    right = max(v[0] for v in vertices)
    highest = max(v[2] for v in vertices) + 50 / nz
    assert left > 943 and right <= 1683 and highest < -6206 and z_limit(738, 50.01) > -5697
    west, north = 1683 - 738, 6206 - 5697
    bound = 320 * west / math.hypot(west, north)
    print("Straight west component cap", bound)
    assert bound < 282
    # Inner rail pushes cannot increase X + 2Z. Nor can motion of magnitude
    # <= 320 with west component >= 292. A fixed heading that ends with
    # that component and never speeds up also meets this test earlier.
    assert all(walls[i][0][0] > 0 and walls[i][0][0] + 2 * walls[i][0][2] < 0
               for i in (1034, 1038, 1037, 1042))
    assert -292 + 2 * math.sqrt(320**2 - 292**2) < 0
    assert 2 * north - west == 73
    print("Minimum required increase of X + 2Z", 2 * north - west)


if __name__ == "__main__":
    corner()
    rail()
