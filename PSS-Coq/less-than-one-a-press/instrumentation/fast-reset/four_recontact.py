"""Local last-quarter test for the reset-four, update-one rebounds.

Run python -B instrumentation/fast-reset/four_recontact.py [cuboids.csv]
from the PSS project. The optional table uses the four_arch.csv columns
landing_q, bounce_update, subsequent_moves, floor, reset, phase, y_lo,
y_hi, z_lo, z_hi, yaw_lo and yaw_hi. The first four columns identify
the required final flight in finish_chain.csv. Takeoff coordinates are
AFTER the last grounded quarter, before the first air input poll.

The earlier approach may be arbitrary. Require a last support query on a
static floor at the same XZ as the feet, with Y retained on takeoff.
Grant any raw last quarter in [-100,+64] Z (FourBridge for the upper
bound), then ordinary zero-vy airborne slide with the first speed and
yaw of that finish. All queries are in bounds. No object displacement,
warps, action changes, or missing-floor fallback. A canceled air quarter
may keep the old position, but cannot itself land on the target floor.
An unsupported departure retaining a different Y is outside this test.

With FourLanding's tighter +39 limit the height test uses 31 units.
The air quarter erases at least 70 units of Z. Even after granting 64
units on the ground, the rebound would be at least six integer Z units
below the last support. Over this strip, going that way lowers the road.
With zero vertical velocity Mario is still at support height for every
quarter of his first air update, so the required landing test fails.
"""
import csv
from itertools import product
from math import floor
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "docs"))
from wall_geometry import read_mesh, read_sines, _f32 as f32

MESH = read_mesh()
SINE = read_sines()
Y_MIN, Y_MAX = -1269, -1225
Z_MIN, Z_MAX = 250, 1580
ROAD = {1240, 1241, 1242, 1244, 1246, 1247}
TARGET = {1241, 1242, 1247}


def bounds(tri, axis):
    values = [p[axis] for p in tri]
    return min(values), max(values)


def possible_wall(wall, x):
    """Grant every list membership and both seam hits, even simultaneously.

    The distance and each projected edge test are monotone in each input
    separately, including intermediate binary32 rounding. Test each on
    all corners, allowing different corners to satisfy different tests.
    """
    a, b, c, d, tri = wall
    low, high = bounds(tri, 1)
    y = max(low-5, Y_MIN+30), min(high+5, Y_MAX+150)
    if y[0] > y[1]:
        return False
    points = list(product(x, y, (Z_MIN, Z_MAX)))
    dist = [f32(f32(f32(f32(a*i)+f32(b*j))+f32(c*k))+d) for i,j,k in points]
    if min(dist) > 50 or max(dist) < -50:
        return False
    project = abs(a) > .707
    sign = 1 if (a if project else c) > 0 else -1
    def u(p):
        return -p[2] if project else p[0]
    for p,q in zip(tri, tri[1:]+tri[:1]):
        du, dy = u(q)-u(p), q[1]-p[1]
        if all(sign*f32(f32(f32(p[1]-v[1])*du)-f32(f32(u(p)-u(v))*dy)) > 0
               for v in points):
            return False
    return True


def check_geometry():
    # Plane32 bounds computed height error at accepted integer X,Z by 1/8.
    supports = {i for i,(_,b,_,_,tri) in MESH.items() if b > .01 and
                bounds(tri,1)[0] <= Y_MAX+.125 and bounds(tri,1)[1] >= Y_MIN-.125}
    assert supports == ROAD
    heights = {}
    for i in ROAD:
        a,b,c,d,tri = MESH[i]
        assert a == 0
        lo,hi = bounds(tri,2)
        for z in range(lo,hi+1):
            # Ignore triangle X limits. Keep every face at a boundary.
            h = f32(-f32(f32(c*z)+d)/b)
            heights.setdefault(z, []).append(h)
    eligible = [z for z,hs in heights.items() if any(Y_MIN <= h <= Y_MAX for h in hs)]
    # Real Z before truncation lies in [z,z+1) on this positive strip.
    assert min(eligible)-100 >= Z_MIN and max(eligible)+1+64 <= Z_MAX
    def min_rise(step):
        return min(min(heights[z+step])-max(heights[z]) for z in range(779,1847-step))

    rise, gap = min_rise(1), min_rise(6)
    assert rise >= .005 and gap >= .030 and min_rise(31) >= .155
    assert all(bounds(MESH[i][-1],2)[0] >= 779 for i in TARGET)
    moving = {i for i,w in MESH.items() if abs(w[1]) <= .01 and w[2] != 0 and
              any(possible_wall(w, (x,x+128)) for x in range(-8192,8192,128))}
    assert not moving, moving
    print("Static support integer Z", min(eligible), "through", max(eligible),
          "minimum rise per unit from Z 779", rise)
    print("Smallest height gaps over 6 and 31 units", gap, min_rise(31))
    print("No Z-changing wall in query slab Z", Z_MIN, "through", Z_MAX)
    return heights


def rows(path):
    with path.open(newline="") as f:
        return list(csv.DictReader(f))


def key(row):
    return tuple(int(row[c]) for c in ("landing_q","bounce_update","subsequent_moves","floor"))


def gaps(c, heights):
    """Necessary Y loss after each completed quarter, using FourLanding.

    Z is positive throughout. In a fixed launch bin the previous support
    must be at or uphill of z-39. The required contact is at or below
    z-70*k. Use the lowest and highest road heights respectively, with
    the takeoff Y limits applied to the same bin. Ignore X and triangle
    order. Empty means even the horizontal or support test already fails.
    """
    lo, hi = bounds(MESH[key(c)[3]][-1], 2)
    result = []
    for k in range(1, 5):
        loss = []
        for z in range(floor(float(c["z_lo"])), floor(float(c["z_hi"]))+1):
            target = min(hi, z-70*k)
            if target < lo:
                continue
            support = max(float(c["y_lo"]), min(heights[z-39]))
            if support <= float(c["y_hi"]):
                loss.append(support-max(heights[target]))
        result.append(min(loss) if loss else None)
    return tuple(result)


def check(path):
    heights = check_geometry()
    finishes = {key(r):r for r in rows(HERE/"finish_chain.csv")}
    cubes = [c for c in rows(path) if c["reset"] == "4" and c["phase"] == "takeoff"]
    covered = []
    for c in cubes:
        k = key(c)
        if k[1] != 1 or k[2] != 20 or k[3] not in TARGET:
            continue
        r = finishes[k]
        if not (Y_MIN <= float(c["y_lo"]) <= float(c["y_hi"]) <= Y_MAX and
                Z_MIN+400 <= float(c["z_lo"]) <= float(c["z_hi"]) <= Z_MAX and
                -35014 <= int(c["yaw_lo"]) <= int(c["yaw_hi"]) <= -30917):
            continue
        assert r["flight_yaw_intervals"] == "-34501..-31430"
        assert float(r["speed_lo"]) >= 286.64 and float(r["speed_hi"]) <= 354
        covered.append(k)
    # Widen both velocity endpoints. All later quarters use this same
    # velocity. Even if all preceding air quarters are canceled, a real
    # contact requires at least one displacement. Integer Z loses >=6.
    dz = [f32(f32(v*SINE[(yaw//16+1024)%4096])/4)
          for yaw in range(-34501,-31430+1) for v in (286.639,354)]
    assert min(dz)-.001 >= -100 and max(dz)+.001 <= -70
    print("Largest raw air quarter Z",max(dz),"rounded displacement at most -70")
    print("Excluded",len(covered),"of",len(cubes),"takeoff rows. Other rows unclassified.")
    if path.resolve() in (HERE/"four_arch.csv", HERE/"four_extra_cuboids.csv"):
        for f in sorted(TARGET):
            group = [gaps(c, heights) for c in cubes if key(c) in covered and key(c)[3]==f]
            assert len(group)==3 and len(set(group))==1
            print("Necessary drop by completed quarter", f, group[0])
            assert all(v is None or v>=.155 for v in group[0])
            if f==1241:
                # Earliest possible support is already too high.
                for c in cubes:
                    if key(c) in covered and key(c)[3]==f:
                        assert floor(float(c["z_lo"]))-39 >= 896
                        assert float(c["y_hi"]) < min(heights[896])
                assert group[0]==(None,)*4
            elif f==1242:
                assert group[0]==(4.853759765625, None, None, None)
            else:
                third = None if path.resolve()==HERE/"four_arch.csv" else .8831787109375
                assert group[0]==(.1600341796875, .5216064453125, third, None)
    if path.resolve() == HERE/"four_arch.csv":
        assert len(cubes) == 9 and set(covered) == set(product((1,2,3),(1,),(20,),TARGET))
    return covered


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check(Path(sys.argv[1]) if len(sys.argv)>1 else HERE/"four_arch.csv")
