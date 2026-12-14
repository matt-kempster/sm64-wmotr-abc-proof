"""Check a same-height air landing in one final simultaneous wall query.

All clipping uses rational arithmetic on affine inequalities. The small uncertainty
in normalization is covered by explicit horizontal and vertical tolerances.
This is a geometric screen, independent of the Rocq and emulator results.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
mesh = runpy.run_path(str(HERE.parents[1] / 'hsg/upper-alternatives/mesh-survey.py'))
floors, walls = mesh['mesh']()
INNER = (1016, 1020, 1021, 1024, 1025, 1028, 1029, 1032, 1033, 1023, 1036, 1039, 1040)
OUTER = (1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178)
LIMIT = 6
SCALE = 10**6
TOL = F(1, 20)
MARGIN = F(11, 10)
HEIGHT = 4


def raw(vertices):
    a, b, c = vertices
    return mesh['cross'](mesh['sub'](b, a), mesh['sub'](c, a))


def span(vs, i):
    return min(v[i] for v in vs), max(v[i] for v in vs)


def clip(poly, f):
    """Retain f >= 0. Preserve boundary segments and singleton points."""
    if not poly:
        return []
    out = []
    a = poly[-1]
    p = f(*a)
    for b in poly:
        q = f(*b)
        if (p < 0) != (q < 0):
            r = F(p, p - q)
            out.append(tuple(u + r * (v - u) for u, v in zip(a, b)))
        if q >= 0:
            out.append(b)
        a, p = b, q
    return out


@lru_cache(None)
def plane(w):
    vs = walls[w][1]
    a, b, c = raw(vs)
    assert b == 0
    n = a*a + c*c
    L = isqrt(n * SCALE**2)
    # The horizontal projection uses Z when abs(normal.x) > .707.
    ax = 2 if 1000000 * a*a > 499849 * n else 0
    assert abs(1000000 * a*a - 499849 * n) > n  # margin off the switch
    return a, c, n, L, ax


def offset(w, x, z):
    a, c = plane(w)[:2]
    u, _, v = walls[w][1][0]
    return a * (x - u) + c * (z - v)


def query(poly, w):
    _, _, _, L, ax = plane(w)
    lo, hi = span(walls[w][1], ax)
    cap = (50 + TOL) * (L + 1) / SCALE
    poly = clip(poly, lambda x, z: (x, z)[ax//2] - lo + TOL)
    poly = clip(poly, lambda x, z: hi - (x, z)[ax//2] + TOL)
    poly = clip(poly, lambda x, z: cap - offset(w, x, z))
    return clip(poly, lambda x, z: cap + offset(w, x, z))


def depart(ws, x, z):
    """Each push is computed at the same uncorrected point, then summed."""
    X, Z = x, z
    for w in ws:
        a, c, n, L, _ = plane(w)
        t = F(50*SCALE, L) - F(offset(w, x, z), n)
        X += a*t
        Z += c*t
    return X, Z


def on_floor(poly, ws, num):
    verts = floors[num][1]
    for p, q in zip(verts, verts[1:] + verts[:1]):
        dx, dz = q[0]-p[0], q[2]-p[2]

        def check(x, z):
            X, Z = depart(ws, x, z)
            return (X-p[0])*dz - (Z-p[2])*dx + MARGIN*(abs(dx)+abs(dz))

        poly = clip(poly, check)
    return poly


def visible(poly, ws, num, height):
    verts = floors[num][1]
    i, j, k = raw(verts)
    u, y0, v = verts[0]
    assert j > 0 and 2*(abs(i)+abs(k)) < j
    for w in ws:
        ax = plane(w)[4]
        tri = walls[w][1]
        a, b, c = tri
        sign = (b[ax]-a[ax])*(c[1]-a[1]) - (b[1]-a[1])*(c[ax]-a[ax])
        assert sign
        turn = 1 if sign > 0 else -1
        for p, q in zip(tri, tri[1:] + tri[:1]):
            dx, dy = q[ax]-p[ax], q[1]-p[1]

            def check(x, z):
                X, Z = depart(ws, x, z)
                y = y0 - ((X-u)*i + (Z-v)*k)/j + height
                edge = dx*(y-p[1]) - dy*((x, z)[ax//2]-p[ax])
                return turn*edge + HEIGHT*abs(dx) + TOL*abs(dy)

            poly = clip(poly, check)
    return poly


def depth(box, candidates, limit=0):
    """Find the maximum overlap, skipping branches unable to improve the parent."""
    best = 0
    possible = [(w, query(box, w)) for w in candidates]
    possible = [(w, poly) for w, poly in possible if poly]
    candidates = [w for w, _ in possible]
    for n, (w, poly) in enumerate(possible):
        if len(candidates) - n <= max(limit, best):
            break
        best = max(best, 1 + depth(poly, candidates[n+1:], max(limit, best)-1))
    return best


def check_limit():
    verts = [v for num in INNER + OUTER for v in floors[num][1]]
    bottom, top = span(verts, 1)
    vertical = []
    slope = []
    for w, (_, tri) in walls.items():
        W, T = span(tri, 1)
        if T < bottom+30-HEIGHT or W > top+150+HEIGHT:
            continue
        (slope if raw(tri)[1] else vertical).append(w)

    def rect(left, right, low, high):
        return [(F(left), F(low)), (F(left), F(high)),
                (F(right), F(high)), (F(right), F(low))]

    assert slope == [883]
    largest = depth(rect(-8192, 8192, -8192, 8192), vertical) + len(slope)
    # Every ideal radius-50 push shifts X and Z by at most 100.05.
    pad = 101*largest + 2
    left, right = span(verts, 0)
    low, high = span(verts, 2)
    box = rect(left-pad, right+pad, low-pad, high+pad)
    # For the only sloping wall the plane offset excludes the whole box.
    for w in slope:
        tri = walls[w][1]
        a, b, c = raw(tri)
        X, Y, Z = tri[0]
        off = [a*(x-X) + b*(y-Y) + c*(z-Z) for x, z in box
               for y in (bottom+30-HEIGHT, top+150+HEIGHT)]
        cap = 51*(1+isqrt(a*a+b*b+c*c))
        assert min(off) > cap or max(off) < -cap
    local = depth(box, vertical)
    print('Simultaneous wall count bounds, global and near rail', largest, local)
    assert local <= LIMIT


def scan(num):
    vs = floors[num][1]
    # At most LIMIT shifts of length <= 100.05 and 1.1 for floor testing.
    pad = 101*LIMIT + 2
    left, right = span(vs, 0)
    low, high = span(vs, 2)
    bottom, top = span(vs, 1)
    box = [(F(left-pad), F(low-pad)), (F(left-pad), F(high+pad)),
           (F(right+pad), F(high+pad)), (F(right+pad), F(low-pad))]
    candidates = []
    for w, (_, tri) in walls.items():
        W, T = span(tri, 1)
        if T < bottom+30-HEIGHT or W > top+150+HEIGHT:
            continue
        if raw(tri)[1]:
            # Exclude distant nonvertical walls by the extrema of their
            # plane offsets on the local X/Y/Z box.
            a, b, c = raw(tri)
            X, Y, Z = tri[0]
            off = [a*(x-X) + b*(y-Y) + c*(z-Z) for x, z in box
                   for y in (bottom+30-HEIGHT, top+150+HEIGHT)]
            cap = 51*(1+isqrt(a*a+b*b+c*c))
            assert min(off) > cap or max(off) < -cap, (num, w)
            continue
        if query(box, w):
            candidates.append(w)
    counts = Counter()
    hits = []

    def walk(poly, ws, remaining):
        if len(ws) == LIMIT:
            return
        for n, w in enumerate(remaining):
            q = query(poly, w)
            if not q:
                continue
            group = ws + (w,)
            r = len(group)
            counts[r, 'shared'] += 1
            test = on_floor(q, group, num)
            if test:
                counts[r, 'post'] += 1
                for height in (30, 150):
                    if visible(test, group, num, height):
                        hits.append((group, height))
            walk(q, group, remaining[n+1:])

    walk(box, (), candidates)
    return counts, hits


def run():
    check_limit()
    total = Counter()
    for num in INNER + OUTER:
        counts, hits = scan(num)
        print(num, sum(counts[r, 'shared'] for r in range(1, LIMIT+1)),
              sum(counts[r, 'post'] for r in range(1, LIMIT+1)), hits)
        assert not hits
        total.update(counts)
    print('Shared query / after horizontal floor test by wall count')
    for r in range(1, LIMIT+1):
        print(r, total[r, 'shared'], total[r, 'post'])
    for num, wall in [(982, 768), (1131, 767)]:
        _, hits = scan(num)
        assert hits == [((wall,), 30), ((wall,), 150)]
        print('Control', num, hits)


if __name__ == '__main__':
    run()
