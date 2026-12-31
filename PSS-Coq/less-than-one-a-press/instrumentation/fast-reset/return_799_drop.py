"""JP geometry for the +799 returns, in integer floor-query coordinates.

From the PSS proof directory, run with Python 3 after generating
build/t11-static/surfaces. Only the static mesh is used. The linear tests use
exact fractions. They do not execute wall corrections or establish an action
or controller history. All displacements are net, after those corrections.

For the live drop test allow one unit at each end for the difference between
a triangle's ideal height and Mario's old Y or the selected floor height.
For floor admission allow an additional unit for truncation of the incoming
Y toward zero. These are explicit assumptions, not rounding proofs.
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path


RAILS = (981, 982, 983, 984, 1125, 1131, 1132, 1133)
ROAD = (778, 782, 1389, 1404, 1405, 1406, 1407, 1408, 1409, 1410, 1411,
        1412, 1413, 1414, 1415, 1416, 1417, 1419, 1420, 1421, 1427, 1585,
        1658, 1659)


def mesh():
    faces = {}
    lines = Path("build/t11-static/surfaces").read_text().splitlines()
    assert len(lines) == 1126
    for line in lines:
        words = line.split()
        if F(words[2]) <= F(1, 100):
            continue
        i = int(words[0])
        vertices = [tuple(map(int, words[k:k+3])) for k in (5, 8, 11)]
        if max(y for x, y, z in vertices) <= -8191:
            continue
        assert min(y for x, y, z in vertices) > -8191
        if i in ROAD:
            # PSS slope and slipperiness threshold, from mario.c.
            assert F(words[2]) < F("0.9998477")
            assert vertices[0][1] > -8191  # ahead of the death planes
        faces[i] = vertices
    assert len(faces) == 465
    return faces


def clip(triangle, low, high):
    """Vertices of the triangle between two inclusive horizontal planes."""
    for p in triangle:
        if low <= p[1] <= high:
            yield p
    for p, q in combinations(triangle, 2):
        for height in (low, high):
            if min(p[1], q[1]) < height < max(p[1], q[1]):
                f = F(height - p[1], q[1] - p[1])
                yield tuple(a + f*(b-a) for a, b in zip(p, q))


def live_drop(faces, high, span):
    # At each endpoint bound 100 Y + 14 Z. Larger destination Y than
    # high cannot cause a 100-unit drop. Lower origins have a separate
    # test in ReturnDrop.v, with a deck-edge exception.
    starts = [(100*y + 14*z, i) for i, t in faces.items() if i not in RAILS
              for x, y, z in clip(t, -3938, high)]
    ends = [(100*y + 14*z, i) for i, t in faces.items()
            for x, y, z in clip(t, -8191, high)]
    upper, origin = max(starts)
    lower, destination = min(ends)
    drop = F(upper - lower + 14*span, 100)
    print("Y -3938 through", high, "faces", len(set(i for _, i in starts)),
          "Z gain <=", span, "drop <=", drop, "plus two <=", float(drop+2),
          "extrema on", origin, destination)
    assert drop + 2 < 100


def separated(a, b, span):
    return any(max(p[k] for p in t) + span < min(p[k] for p in u)
               for k in (0, 2) for t, u in ((a, b), (b, a)))


def slopes(t, u):
    # Seek a separating plane Y + a X + b Z. Include horizontal axes,
    # triangle gradients, and slopes constant along an edge of each face.
    # Only the inequality for each chosen plane matters for the bound.
    lines = [(1, 0, 0), (0, 1, 0)]
    for face in (t, u):
        for p, q in combinations(face, 2):
            lines.append((q[0]-p[0], q[2]-p[2], p[1]-q[1]))
    for (x, z, h), (X, Z, H) in combinations(lines, 2):
        det = x*Z-X*z
        if det:
            yield F(h*Z-H*z, det), F(x*H-X*h, det)


def min_rise(t, u, span):
    # If both corrected horizontal coordinates change by at most span,
    # each plane gives a lower bound on the required rise from t to u.
    def bound(a, b):
        lo = min(y+a*x+b*z for x, y, z in u)
        hi = max(y+a*x+b*z for x, y, z in t)
        return lo-hi-span*(abs(a)+abs(b))
    return max(bound(a, b) for a, b in slopes(t, u))


def pairs(faces, src, dst, span):
    for s in src:
        t = faces[s]
        for d in dst:
            u = faces[d]
            if not separated(t, u, span):
                yield min_rise(t, u, span), s, d


def support(faces):
    # Condition on an origin on the marked road, up to the finish flat.
    # Each movement joins two integer queries, after BOTH wall passes.
    span = 82
    across = list(pairs(faces, ROAD, ROAD, span))
    down, start, end = min(across)
    # Ordered pairs include both directions so this also bounds upward steps.
    assert -down + 3 < 78
    print("Each axis <=", span, "road variation <=", -down,
          "on", start, end, "with allowance <=", float(-down+3))

    # Check every other live face for a possible step UP. The geometry is
    # conservative. The X and Z box test can retain disjoint projections.
    other = sorted(set(faces) - set(ROAD))
    tests = list(pairs(faces, ROAD, other, span))
    rails = RAILS + (977, 985, 987, 988, 1137)
    rise, old, new = min(t for t in tests if t[2] in rails)
    assert rise - 3 > 78
    print("Rail rise >=", rise, "on", old, new,
          "with allowance >=", float(rise-3))
    possible = sorted({d for r, s, d in tests if r-3 <= 78})
    assert not set(possible).intersection(rails)
    print("Outside road, not excluded by the admission screen:", possible)


def inside(triangle, x, z):
    return all((x-p[0])*(q[2]-p[2]) >= (z-p[2])*(q[0]-p[0])
               for p, q in zip(triangle, triangle[1:]+triangle[:1]))


def first_square(faces, source, x, z, radius):
    """Cover every integer query within this square by a road floor.

    The normal static list must contain these road triangles ahead of the
    death planes, with no special floor replacement. The height comparison
    in support() then admits the road. Within this square the ordinary
    death-plane route has no opening. The boundary is geometric,
    not a claim that a stick can reach the first uncovered cell.
    """
    t = faces[source]
    assert inside(t, x, z)
    # Check the old-Y allowance for the single relocated position.
    (a, b, c), (d, e, f), (g, h, i) = t
    det = (d-a)*(i-c) - (g-a)*(f-c)
    u = F((x-a)*(i-c) - (g-a)*(z-c), det)
    v = F((d-a)*(z-c) - (x-a)*(f-c), det)
    assert abs(b + u*(e-b) + v*(h-b) - (-3788)) < 1
    assert radius + 1 <= 82
    nearby = [i for i in ROAD if not separated([(x, -3788, z)], faces[i], radius+1)]
    holes = []
    for a in range(-radius-1, radius+2):
        for b in range(-radius-1, radius+2):
            if not any(inside(faces[i], x+a, z+b) for i in nearby):
                holes.append((max(abs(a), abs(b)), x+a, z+b))
    assert holes and min(holes)[0] == radius+1
    print("From", source, "covered", (2*radius+1)**2, "cells within", radius,
          "first outside road", min(holes)[1:])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    faces = mesh()
    live_drop(faces, -3785, 350)
    live_drop(faces, -3750, 240)
    support(faces)
    # The prepared starts truncated toward zero, not rounded to nearest.
    first_square(faces, 1416, -6596, -3462, 41)
    first_square(faces, 1427, -5519, -3435, 36)
