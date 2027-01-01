"""First low-road to high-rail transfer, using only the two generated PSS maps.

The plane pass uses integer separating directions on entire triangles. The cell
pass computes the minimum lift over every pair of passing integer floor cells in
a square of a specified radius. Neither pass assumes a reachable Mario pose.
Run with Python, NumPy and SciPy from any directory within the workspace.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys

import numpy as np
from scipy.ndimage import maximum_filter

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "docs"))
from wall_geometry import read_mesh, _normal

# Height and geometry bounds are the exposed ceiling in HillRoute.v and
# the individual error allowances in RoadPoll.heights and Headroom.rise_ok.
CAP = -Q(7755829, 2000)  # -3877.9145
PLANE_ERROR = Q(1, 8)
RISE = Q(7902, 100)
RAILS = (981, 982, 983, 984, 1125, 1131, 1132, 1133)
RADIUS = 256
DIRECTIONS = (
    # X, Z weights for 10000 Y, extending RiseToRail.directions.
    (-1500, 260), (-360, 1400), (540, 940), (0, 1760),
    (260, 1120), (180, 1570), (-270, 1480), (0, 1758),
    (10000, 0), (-10000, 0), (0, 10000), (0, -10000),
)


def upward(face):
    a, b, c = _normal(face[4])
    return b > 0 and 10000*b*b > a*a+b*b+c*c


def low(face):
    return min(y for x, y, z in face[4])


def plane_bound(source, target, r):
    """Lower bound on target minus source Y on the two ideal planes."""
    values = [low(target) - CAP - PLANE_ERROR]
    for p, q in DIRECTIONS:
        def f(v):
            x, y, z = v
            return p*x + 10000*y + q*z
        gap = min(map(f, target[4])) - max(map(f, source[4]))
        values.append(Q(gap - (abs(p)+abs(q))*r, 10000))
    return max(values)


def patch(face, xmin, xmax, zmin, zmax):
    """Integer slices and binary32 heights passing the three floor edges."""
    nx, ny, nz, bias, v = face
    x0 = max(xmin, min(a[0] for a in v))
    x1 = min(xmax, max(a[0] for a in v))
    z0 = max(zmin, min(a[2] for a in v))
    z1 = min(zmax, max(a[2] for a in v))
    if x0 > x1 or z0 > z1:
        return
    x = np.arange(x0, x1+1, dtype=np.int64)[:, None]
    z = np.arange(z0, z1+1, dtype=np.int64)[None, :]
    inside = np.ones((x.size, z.size), dtype=bool)
    for (a, _, b), (c, _, d) in zip(v, v[1:]+v[:1]):
        inside &= (b-z)*(c-a) - (a-x)*(d-b) >= 0
    u, w = x.astype(np.float32), z.astype(np.float32)
    # Separate NumPy operations maintain the single-precision rounding
    # after each multiply, both additions and the division in find_floor.
    height = -((u*np.float32(nx) + w*np.float32(nz)) + np.float32(bias)) / np.float32(ny)
    assert height.dtype == np.float32
    yield np.s_[x0-xmin:x1-xmin+1, z0-zmin:z1-zmin+1], inside, height


def analyze(mesh, sources, rail):
    target = mesh[rail]
    x, _, z = zip(*target[4])
    box = (min(x)-RADIUS, max(x)+RADIUS, min(z)-RADIUS, max(z)+RADIUS)
    assert min(box) >= -8192 and max(box) <= 8192
    shape = (box[1]-box[0]+1, box[3]-box[2]+1)
    old = np.full(shape, -np.inf, dtype=np.float32)
    for face in sources.values():
        for s, valid, h in patch(face, *box):
            valid &= (h >= -8192) & (h.astype(np.float64) <= float(CAP))
            np.maximum(old[s], h, where=valid, out=old[s])
    (s, valid, h), = patch(target, *box)
    assert valid.any() and np.all(h[valid] < 0)
    # For negative query Y, truncation accepts iff Y > ceil(F-78)-1.
    # Choose the very first representable value above that open edge.
    threshold = np.ceil(h[valid]-np.float32(78))
    required = np.nextafter(threshold-np.float32(1), np.float32(np.inf))
    assert np.all(np.trunc(required) >= threshold)
    assert np.all(np.trunc(np.nextafter(required, np.float32(-np.inf))) < threshold)
    assert np.all(required < 0)
    lower = float(required.min()) - float(CAP)

    cache = {}
    def lift(r):
        if r not in cache:
            # Every closed square uses a full two-axis radius in the
            # integer queries, including all displacements from wall pushes.
            high = maximum_filter(old, size=2*r+1, mode="constant", cval=-np.inf)
            diff = required.astype(np.float64) - high[s][valid].astype(np.float64)
            cache[r] = float(diff.min())
        return cache[r]

    if lower > 0:
        boundary = ("never", "-", "-")
    else:
        lo, hi = 129, RADIUS
        assert lift(lo) > 0 and lift(hi) <= 0
        while hi-lo > 1:
            mid = (lo+hi)//2
            if lift(mid) > 0:
                lo = mid
            else:
                hi = mid
        assert lift(hi-1) > 0 and lift(hi) <= 0
        boundary = (hi, lift(hi-1), lift(hi))
    bounds = tuple(lift(r) for r in (26, 50, 100, 129))
    assert all(v > 0 for v in bounds)
    for r, val in zip((26, 50, 100, 129), bounds):
        # Independent cross-check against the rational whole-plane pass.
        floor = min(plane_bound(a, target, r) for a in sources.values())
        assert Q(val) >= floor - 2*PLANE_ERROR - RISE
    return int(valid.sum()), bounds, boundary


def main():
    mesh = {i: f for i, f in read_mesh().items() if upward(f)}
    sources = {i: f for i, f in mesh.items() if i not in RAILS and low(f) <= CAP+PLANE_ERROR}
    assert len(sources) == 52 and all(i in mesh for i in RAILS)
    print("JP and US, source triangles", len(sources), "target rails", len(RAILS))
    for r in (26, 50, 100, 129):
        gap, a, b = min((plane_bound(f, mesh[j], r), i, j)
                        for i, f in sources.items() for j in RAILS)
        necessary = gap - 2*PLANE_ERROR - RISE
        assert necessary > 0
        print("r <=", r, "plane lift lower bound", necessary, "limiting pair", a, b)
    print("rail,integer_cells,r26,r50,r100,r129,first_zero_lift_width,lift_before,lift_at")
    widths = {}
    for rail in RAILS:
        count, bounds, boundary = analyze(mesh, sources, rail)
        print(rail, count, *bounds, *boundary, sep=",")
        widths[rail] = boundary[0]
    assert widths == {981:132, 982:153, 983:132, 984:132,
                      1125:"never", 1131:139, 1132:"never", 1133:154}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
