"""Finite PSS geometry screen for ordinary, flat first landings near T11.

Run with python -B docs/flat-supports.py inside the PSS project. The coordinates
below are from the post-wall air query, before truncation to TerrainData. Assume
normal in-range casts, a descending flight from the listed release Y, no later
height gain before the first landing, and a static support other than death.

An ordinary air landing that adopts the new floor needs next Y <= floor height
and ceiling height - floor height > 160 (mario_step.c 388-449). We allow every
ceiling and ignore occlusion by other floors. Those extra tests can only remove
candidate supports. Low-ceiling returns that retain a previous floor, ledge
grabs, object support and later corrections require separate treatment.

This estimates proximity to one XZ point. It does not assert that a floor is
reachable, that a walk occurs, or that a steep landing precludes all steering.
"""

from fractions import Fraction
from math import isqrt, sqrt

from wall_geometry import _f32, read_mesh

T11 = (919, -5600)
FLAT = _f32(0.9998477)  # mario.c, mario_floor_is_slippery on TERRAIN_SLIDE
DEATH = {1652, 1653}


def projected_distance_sq(vertices):
    """Exact squared distance to the whole closed triangle in XZ."""
    points = [(x - T11[0], z - T11[1]) for x, _, z in vertices]
    inside = True
    distances = []
    for (x, z), (u, v) in zip(points, points[1:] + points[:1]):
        dx, dz = u - x, v - z
        # The same edge signs as find_floor_from_list for an upward normal.
        if z * dx - x * dz < 0:
            inside = False
        t = max(0, min(1, Fraction(-x * dx - z * dz, dx * dx + dz * dz)))
        distances.append((x + t * dx) ** 2 + (z + t * dz) ** 2)
    return 0 if inside else min(distances)


def min_height(face):
    # surface_collision.c 456-461. On these faces ny is positive. The
    # binary32 expression is monotone in each coordinate, so its minimum
    # over the enclosing XZ rectangle occurs at the appropriate corner.
    nx, ny, nz, offset, vertices = face
    x = max(_f32(p[0] * nx) for p in vertices)
    z = max(_f32(p[2] * nz) for p in vertices)
    return _f32(-_f32(_f32(x + z) + offset) / ny)


def report(faces, release_y, expected):
    # find_floor casts Y toward zero and accepts equality at height - 78.
    # For a descending flight every queried integer Y is <= int(release_y).
    allowed = {k: v for k, v in faces.items()
               if release_y is None or int(release_y) >= _f32(min_height(v) - 78.0)}
    distances = {k: projected_distance_sq(v[4]) for k, v in allowed.items()}
    d2 = min(distances.values())
    nearest = sorted(k for k in distances if distances[k] == d2)
    assert nearest == expected
    # The tested integer X and Z are on the triangle. The distance between
    # the unrounded query and those coordinates is strictly below sqrt(2).
    # Round the reported lower bound down and the correction up.
    lower = isqrt(int(d2 * 1_000_000)) - 1415
    print(f"release Y {str(release_y):>6}   candidates {len(allowed):2}   "
          f"closest {nearest}   projected {sqrt(d2):.6f}   "
          f"post-push XZ distance > {lower/1000:.3f}")


def main():
    mesh = read_mesh()
    assert {k for k, v in mesh.items() if max(p[1] for p in v[4]) == -8191} == DEATH
    faces = {k: v for k, v in mesh.items() if v[1] >= FLAT and k not in DEATH}
    assert len(faces) == 61
    report(faces, None, [1359])
    report(faces, -1465.99, [1359])  # truncation makes -1465 reachable
    report(faces, -1466, [1375, 1381])
    report(faces, -1944, [1375, 1381])
    report(faces, -2701, [1375, 1381])
    report(faces, -3022, [1391, 1395])


if __name__ == "__main__":
    main()
