"""Backward cuboids for the two-visit finish. No state assignments or replay.
Run in the PSS project. Triangles are clipped before projecting to XZ.
Each pass deliberately overestimates the freedom of the sticks.
"""
import csv
import math
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
SURFACES = Path("../../../build/pss-tyler/corner-study/surfaces")
# Envelope of the +188 edge and +197..201 interior in pickup_return.cpp
X, Y, Z = (-6425, -6345), (-4486, -4477), (2920, 3005)
S, YAW = (188, 201), 64


def clip(poly, value):
    """Keep value(point) >= 0 on the filled 3D polygon."""
    result = []
    for a, b in zip(poly, poly[1:] + poly[:1]):
        fa, fb = value(a), value(b)
        if fa >= 0:
            result.append(a)
        if (fa >= 0) != (fb >= 0):
            result.append(tuple(x + fa / (fa - fb) * (y - x) for x, y in zip(a, b)))
    return result


def floors():
    polys = {}
    for line in SURFACES.read_text().splitlines():
        data = list(map(float, line.split()))
        tri = [tuple(data[j:j+3]) for j in (5, 8, 11)]
        if data[2] > 0 and max(p[1] for p in tri) > -8191:
            polys[int(data[0])] = tri
    assert len(polys) == 465
    return polys


@lru_cache(None)
def step(k, theta):
    # The mean lateral and forward stick components over k updates
    # are in the same disk. Round up its radius and yaw truncation.
    # Cover the absolute mean lateral component by 64 closed bins.
    best = -math.inf
    for j in range(64):
        lateral = 1.001*(j+1)/64
        fore = 1.001*math.sqrt(1-(j/64)**2)
        angle = max(0., theta - (YAW+16+(512*lateral+1)*k)*math.tau/65536)
        dot = math.cos(angle)+.001
        upper = S[1]+k*min(2.86, 1.351+1.5*fore)
        lower = S[0]-.16*k if k else 0
        best = max(best, dot*(upper if dot >= 0 else lower))
    return best


def support(n, theta):
    """Upper projection of travel toward the bounce, excluding corrections.
    Give each movement its best joint yaw and speed independently. For a backward
    projection grant zero travel on the last, possibly incomplete movement.
    """
    return sum(step(k, abs(theta)) for k in range(n))


def planes(n, extra):
    for j in range(-90, 90):
        theta = math.radians(2*j)
        a, b = math.sin(theta), math.cos(theta)
        end = min(a*x+b*z for x in X for z in Z)
        # Expand by 2 per axis for projecting feet onto integer floor coordinates.
        yield a, b, end-support(n, theta)-extra-2*(abs(a)+abs(b))-.01


def envelope(poly):
    return [q for axis in zip(*poly) for q in
            (math.floor(min(axis)*1000)/1000, math.ceil(max(axis)*1000)/1000)]


def launches(extra=150):
    # The separate late timer lemma excludes n >= 43 given at most 150
    # extra net Z over the last 13 movements. Terminal bounce requires n>=19.
    ground = floors()
    for n in range(19, 43):
        low = max(-3500, Y[0]-81+max(612, 75*(n-1)-741))
        high = Y[1]+2+75*n-741
        limits = list(planes(n, extra))
        for f, tri in ground.items():
            poly = clip(clip(tri, lambda p: p[1]-low), lambda p: high-p[1])
            if not poly:
                continue
            for a, b, lower in limits:
                poly = clip(poly, lambda p: a*p[0]+b*p[2]-lower)
                if not poly:
                    break
            if poly:
                yield (n, f, *envelope(poly), round(S[0]-.16*n, 3), round(S[1]+2.86*n, 3))


def check_visits():
    with (HERE / 'first_visit_window.csv').open() as src:
        hits = [r for r in csv.DictReader(src) if r['child']]
    assert [int(r['press']) for r in hits] == list(range(4231, 4251))
    for r in hits:
        x, y, z, v = (float(r[k]) for k in ('x', 'y', 'z', 'vy'))
        assert -6418 <= x <= -6352 and 5658 <= z <= 5882
        assert (y, v) in [(-4364, 6), (-4358, 2)]
        assert int(r['overlap']) - int(r['press']) + 1 in (6, 7)
    with (HERE / 'first_visit_trace.csv').open() as src:
        r = next(r for r in csv.DictReader(src) if r['sample'] == '4470')
    x, y, z = (float(r[k]) for k in ('x', 'y', 'z'))
    assert -6425 <= x <= -6345 and -4484 <= y <= -4477 and 2920 <= z <= 2980
    assert r['action'] == 'dive slide' and float(r['speed']) < 24
    assert r['floor'] == '1585' and float(r['starIntangibleTimer']) == 0


def ordinary(row):
    """Two extra conditions, independent of the first 18-box screen.
    Allow 150 additional units of total path length, including
    corrections and rounding. Cross the road mouth X<=-5845 before
    advancing from Z=-1778. Give each coordinate two units of slack.
    Require the last complete position to be above the impact surface
    (up to two units), instead of granting a large upward floor snap.
    """
    n, _, x0, _, _, y1, *_ = row
    length = 201*n+1.43*n*(n-1)+150
    needed = max(0., x0+5845-2)+(Z[0]+1778-2)
    if needed > length:
        return "entrance"
    if y1-(75*(n-1)-741) < Y[0]-2:
        return "prior height"
    return "open"


if __name__ == '__main__':
    check_visits()
    out = Path('build/two_visits.csv')
    rows = list(launches())
    with out.open('w', newline='') as dst:
        w = csv.writer(dst, lineterminator='\n')
        w.writerow('air,floor,xmin,xmax,ymin,ymax,zmin,zmax,smin,smax,ordinary'.split(','))
        w.writerows([*r,ordinary(r)] for r in rows)
    print(len(rows), "launch boxes", len({r[1] for r in rows}), "floors")
    print("moves", sorted({r[0] for r in rows}))
    for reason in ('entrance', 'prior height', 'open'):
        print(reason, [(r[0],r[1]) for r in rows if ordinary(r)==reason])
