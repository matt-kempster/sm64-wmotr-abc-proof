"""Full horizontal travel comparison for the six waiting-star cases.

Use exact clipping and squared distances to the *outer* XZ pickup rectangle
proved in BoxStar.outer_ok. The time, vertical and motion assumptions match
return_bands.py except that total horizontal displacement replaces Z gain.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from return_bands import CASES, _normal, _triangles, heights

TX, TZ = (-6502, -6268), (5653, 5887)


def cut(v, axis, level, keep):
    """Intersect a convex polygon with a closed coordinate half-space."""
    out = []
    for p, q in zip(v, v[1:] + v[:1]):
        a = (p[axis]-level)*keep
        b = (q[axis]-level)*keep
        if a >= 0:
            out.append(p)
        if a*b < 0:
            out.append(tuple(x + Q(a, a-b)*(y-x) for x, y in zip(p, q)))
    return out


def distance2(point, line):
    """Minimum squared distance to a closed XZ segment."""
    x, z = point
    (a, _, b), (c, _, d) = line
    u, v = c-a, d-b
    k = u*u + v*v
    t = max(0, min(1, Q(u*(x-a)+v*(z-b), k))) if k else 0
    return (x-a-u*t)**2 + (z-b-v*t)**2


def axis_dist(lo, hi, box):
    return max(0, box[0]-hi, lo-box[1])


def near(v, limit):
    """Rectangle vs clipped projected face, with strict distance cutoff."""
    if not v:
        return False
    def dist(a, box):
        return axis_dist(min(p[a] for p in v), max(p[a] for p in v), box)
    if dist(0, TX)**2 + dist(2, TZ)**2 >= limit**2:
        return False
    # If disjoint, a closest point lies at a vertex on at least one side.
    if any(axis_dist(x, x, TX)**2 + axis_dist(z, z, TZ)**2 < limit**2
           for x, _, z in v):
        return True
    # A rectangle corner may be inside the face, or edges may cross.
    clipped = v
    for a, box in ((0, TX), (2, TZ)):
        clipped = cut(cut(clipped, a, box[0], 1), a, box[1], -1)
    return bool(clipped) or any(
        distance2(point, line) < limit**2
        for point in product(TX, TZ) for line in zip(v, v[1:] + v[:1]))


def solve(road, action, pound):
    (rates, bounds) = CASES[action]
    lower, best = None, None
    for n in range(256):
        data = heights(action, n, pound)
        if data is None:
            continue
        lift, param = data
        base = max(bounds[pound], (-4437 if pound else -4327)-lift)
        limit = 150 + rates[pound]*n
        if best and base > best[0]:
            continue
        for i, face, lo, hi in road:
            y = max(lo, base)
            if y > hi or (best and y > best[0]):
                continue
            v = cut(face, 1, y, 1)
            if not near(v, limit):
                continue
            upper = y
            if not near(cut(v, 1, y, -1), limit):
                # Search by the upper edge of the sublevel set. The open
                # rectangle can have an infimum without a minimum.
                upper = hi
                while (upper-y)*65536 > 1:
                    mid = Q(y+upper, 2)
                    if near(cut(v, 1, mid, -1), limit):
                        upper = mid
                    else:
                        y = mid
                assert not near(cut(v, 1, y, -1), limit)
                assert near(cut(v, 1, upper, -1), limit)
            lower = y if lower is None else min(y, lower)
            entry = (upper, n, i, param)
            if not best or entry < best:
                best = entry
    upper, n, i, param = best
    assert 0 <= (upper-lower)*65536 <= 1
    print(action, "pound" if pound else "direct", "rise interval",
          float(lower+4587), float(upper+4587), "face", i, "time", n, "parameter", param)
    return lower+4587, upper+4587


def main():
    mesh = _triangles()
    road = [(i, f, min(v[1] for v in f), max(v[1] for v in f))
            for i, f in mesh.items() if _normal(f)[1] > 0 and max(v[1] for v in f) >= -3439]
    assert len(mesh) == 1126
    assert max(hi for _, _, _, hi in road)+2+Q(5067, 2)-75*256 < -4435
    # The kick ends at an open distance boundary. Verify an enclosure
    # rather than rounding it to an attainable value.
    expected = {"ordinary": (1530, 2560), "slide kick": (None, 1530),
                "one bounce": (1327, 2560)}
    for action in CASES:
        for end in (False, True):
            lo, hi = solve(road, action, end)
            value = expected[action][end]
            if value is None:
                assert Q("1270.71714") < lo < hi < Q("1270.71716")
            else:
                assert lo == hi == value


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
