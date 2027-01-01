"""Tighten six lower bounds by clipping static triangle projections to
the necessary Y/Z box for each flight time. No Mario states are loaded.

The calculation ignores lateral reach and intervening surfaces. Its optima
are for the relaxed inequalities in ReturnBands, not controller solutions.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "docs"))
from wall_geometry import _triangles, _normal

# (direct rate, pound-start rate), predicted minimum projected Y for each.
CASES = {
    "ordinary": ((234, 173), (-3057, -2027)),
    "slide kick": ((242, 199), (-3439, -3147)),
    "one bounce": ((192, 158), (Q(-6805, 2), Q(-4341, 2))),
}


def rise(w, n):
    m = min(n, (w + 78) // 4)
    return w*m - 2*m*(m-1) - 75*(n-m)


def kick(n):
    return n*(13-n) if n <= 44 else -1364-75*(n-44)


def bounce(i, j):
    # NearFinish.height is twice the vertical allowance.
    t = i - 1
    drop = 2*t*(t-1) if t <= 19 else 75*t-741
    b = min(75, 4*i)
    m = min(j, (b+157)//8)
    return 79 - drop + Q(b*m - 4*m*(m-1) - 150*(j-m), 2)


def heights(action, n, pound):
    if action == "ordinary":
        return rise(30, n), 30
    if action == "slide kick":
        return kick(n), None
    if not n or (pound and n < 30):
        return None
    return max((bounce(i, n-i), i) for i in range(1, n+1))


def crossings(v, axis, value):
    # Exact rational intersections with a vertical or horizontal cut.
    for p in v:
        for q in v:
            if p[axis] < value < q[axis]:
                f = Q(value-p[axis], q[axis]-p[axis])
                yield tuple(a+f*(b-a) for a, b in zip(p, q))


def lower(v, y, z):
    """Infimum in the closed relaxation. Discard impossible open Z faces."""
    if max(p[2] for p in v) <= z or max(p[1] for p in v) < y:
        return None
    points = [p for p in v if p[2] >= z] + list(crossings(v, 2, z))
    if max(p[1] for p in points) < y:
        return None
    return max(y, min(p[1] for p in points))


def available(v, y):
    pts = [p for p in v if p[1] == y] + list(crossings(v, 1, y))
    return max(p[2] for p in pts)


def check(road, action, pound):
    rates, expected = CASES[action]
    target = -4435 if pound else -4325
    best = []
    for n in range(256):
        data = heights(action, n, pound)
        if data is None:
            continue
        lift, param = data
        floor_y, floor_z = target-2-lift, 5653-150-rates[pound]*n
        for ident, face in road:
            lo = lower(face, floor_y, floor_z)
            if lo is not None:
                best.append((lo, ident, n, param, available(face, lo)-floor_z))
        # Even at maximum static Y, later flights cannot improve at all.
        # For ordinary gravity, rise + 75n <= 1431. For a slide kick
        # it is <= 1936. For a bounce it is <= 5067/2 (ReturnBands).
    assert max(p[1] for _, v in road for p in v)+2+Q(5067, 2)-75*256 < -4435
    y = min(best)[0]
    assert y == expected[pound], (action, pound, y)
    # Open Z boundary: a strictly positive margin at the lower endpoint
    # is necessary before calling this a minimum of the relaxed box.
    attaining = [r for r in best if r[0] == y and r[-1] > 0]
    assert attaining
    _, ident, n, param, margin = max(attaining, key=lambda q: q[-1])
    print(action, "pound" if pound else "direct", "gain", y+4587,
          "face", ident, "updates", n, "vertical parameter", param,
          "Z slack", margin, "faces", sorted({r[1] for r in attaining}))


def main():
    mesh = _triangles()
    assert len(mesh) == 1126
    # The existing low_exclude theorem treats the deck and the lower road
    # including the w<=17 requirement for a pound from the deck.
    road = [(i, v) for i, v in mesh.items()
            if _normal(v)[1] > 0 and max(p[1] for p in v) >= -3788]
    print("JP and US static faces", len(mesh), "in the upper scan", len(road))
    for name in CASES:
        for end in (False, True):
            check(road, name, end)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
