"""Static reverse test for the exact 3695 motion after the 982 charge.

Use the project's JP Wafel Python. This is a conditional calculation outside
Rocq. Assume ordinary first-person ground deceleration on the static road,
unit losses, four completed quarters per update and no extra displacement
or steering. Test the LAST wall query with any hits, either in a quarter
or before movement. This permits simultaneous hits, canceled displacements
and both radii. Restrict the local segment to static floors with normal Y
in [.97,1] and vertex Y interval intersecting [-2700,-1900]. Require
binary32 quarter motion and floor heights, query Y in [-2500,-1800], and
X,Z in [-8192,8192]. Each triangle is tested at most once against the
same input center per query. Assume distance error <=0.1, projection
errors <=0.1 and total wall-output error <=0.05 per axis compared to
the exact affine expression, including rounding of plane distances.
This does not cover air, stopped quarters, action changes or other targets.
"""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import runpy
from functools import lru_cache

HERE = Path(__file__).resolve().parent
R = runpy.run_path(str(HERE.parent / "bend-1802/reverse.py"))
WALLS, clip_box = R["WALLS"], R["contact_box"]
G = runpy.run_path(str(HERE.parent / "into-1185/budget.py"))["read"](R["PRIOR"]["dump"])
f32, contains, undo = R["f32"], R["contains"], R["undo"]
SPEED, YAW = 314.6961669921875, -7505
FAST = 314.835052490234375
DX, DZ = R["PRIOR"]["dyaw"](YAW, -1)
TARGET = (1781.3131103515625, -5630.57958984375)
HEIGHTS = (-2500, -1800)
INITIAL = {i: b for i in WALLS if (b := clip_box((-8192, 8192, -8192, 8192), i, HEIGHTS))}
GROUND = {i: (tuple(map(float, eq)), vs) for i, (eq, vs) in G.items()
          if F("0.97") <= eq[1] <= 1 and min(y for _, y, _ in vs) <= -1900
          and max(y for _, y, _ in vs) >= -2700}


def floor(p):
    x, z = map(int, p)
    idx, = [i for i, (_, vs) in GROUND.items() if contains(vs, *p)]
    (a, b, c, d), _ = GROUND[idx]
    return idx, f32(-f32(f32(f32(a*x) + f32(c*z)) + d)/b)


def reverse(p, speed):
    vx, vz = f32(DX*speed), f32(DZ*speed)
    return {old for (_, b, _, _), vs in GROUND.values()
            for old in product(undo(p[0], f32(vx*b/4)), undo(p[1], f32(vz*b/4)))
            if contains(vs, *old)}


@lru_cache(None)
def overlap(box):
    return [j for j in INITIAL if clip_box(box, j, HEIGHTS)]


def candidates(p, slack=(0, 0)):
    # Each possible hit starts with the full projection of that triangle.
    # Tighten it against the output box using the componentwise maximum
    # displacements of every possible simultaneous hit, iteratively.
    for i, box in sorted(INITIAL.items()):
        for _ in range(5):
            hits = overlap(box)
            def back(value, axis, low, high):
                ns = [WALLS[j][0][axis] for j in hits]
                return (max(low, value - 1 - slack[axis//2] - 100*sum(max(0, n) for n in ns)),
                        min(high, value + 1 + slack[axis//2] - 100*sum(min(0, n) for n in ns)))
            a, b, h, k = box
            box = clip_box((*back(p[0], 0, a, b), *back(p[1], 2, h, k)), i, HEIGHTS)
            if box is None:
                break
        else:
            yield i, box


def clip(poly, a, b, c):
    # Clip convex polygon to a*x + b*z + c >= 0 using rational arithmetic.
    out = []
    for u, v in zip(poly, poly[1:] + poly[:1]):
        d = a*u[0] + b*u[1] + c
        e = a*v[0] + b*v[1] + c
        if d >= 0:
            out.append(u)
        if d*e < 0:
            out.append(tuple(s + (t-s)*F(d, d-e) for s, t in zip(u, v)))
    return out


def possible(p, hits, boxes, radius, slack=(0,0)):
    xlo = max(boxes[i][0] for i in hits)
    xhi = min(boxes[i][1] for i in hits)
    zlo = max(boxes[i][2] for i in hits)
    zhi = min(boxes[i][3] for i in hits)
    if xlo > xhi or zlo > zhi:
        return
    poly = [(xlo,zlo), (xlo,zhi), (xhi,zhi), (xhi,zlo)]
    lower, upper = [(F(0), F(HEIGHTS[0]))], [(F(0), F(HEIGHTS[1]))]
    offsets = []
    for i in hits:
        (a, b, c, d), vs = WALLS[i]
        assert b == 0 and abs(a) > F(707,1000)
        for s in (-1, 1):
            poly = clip(poly, s*a, s*c, s*d + radius + F(1,10))
        if not poly:
            return
        offsets.append((a, c, radius-d))
        # X-projected walls. Use +/-0.1 projection tolerance in both Y and Z.
        for (u, y, z), (t, w, h), (_, r, k) in (
                (vs[j],vs[(j+1)%3],vs[(j+2)%3]) for j in range(3)):
            if z == h:
                continue
            m = F(w-y, h-z)
            intercept = y - m*z
            eps = (1 + abs(m))/10
            if r > m*k + intercept:
                lower.append((m, intercept-eps))
            else:
                upper.append((m, intercept+eps))
    for (m, n), (u, v) in product(lower, upper):
        poly = clip(poly, 0, u-m, v-n)
    for axis in (0,1):
        # Common input center; output = input + sum(n*(radius - distance)).
        # Allow 0.05 per axis for accumulated rounding.
        a = (axis == 0) - sum(t[axis]*t[0] for t in offsets)
        b = (axis == 1) - sum(t[axis]*t[1] for t in offsets)
        c = sum(t[axis]*t[2] for t in offsets) - p[axis]
        for s in (-1,1):
            poly = clip(poly, s*a, s*b, s*c+F(1,20)+slack[axis])
    if poly:
        xs, zs = zip(*poly)
        return min(xs), max(xs), min(zs), max(zs), max(min(m*z+n for z in zs) for m,n in lower), min(max(m*z+n for z in zs) for m,n in upper)


def last_queries(box, radii=(24, 50)):
    x, X, z, Z = box
    p = ((x+X)/2, (z+Z)/2)
    slack = ((X-x)/2, (Z-z)/2)
    boxes = dict(candidates(p, slack))
    for n in range(1, len(boxes)+1):
        for hits in combinations(boxes, n):
            for r in radii:
                b = possible(p, hits, boxes, r, slack)
                if b:
                    yield r, hits, b


def floor_lower_bound(box):
    # Enclose the integer X,Z probes. Allow 0.1 additional floor-height error.
    x, X, z, Z = map(int, box)
    values = []
    for i in GROUND:
        (a,b,c,d), vs = G[i]
        if max(v[0] for v in vs) < x or min(v[0] for v in vs) > X:
            continue
        if max(v[2] for v in vs) < z or min(v[2] for v in vs) > Z:
            continue
        values.extend(-(a*u + c*w + d)/b for u,w in product((x,X),(z,Z)))
    return min(values) - F(1,10)


def reject_double(q, radius, b):
    # q=7 is quarter one of 3694. q=8 is quarter four of 3693 or
    # a correction before movement on 3694. The tested point is the
    # output of the LAST query with ANY contact, not just a reflection.
    x, X, z, Z, y, Y = b
    offset = 30 if radius == 24 else 60
    base_hi = Y - offset + F(1,10)
    if q == 8:
        # Pre-movement possibility. The position before both queries
        # has the previous quarter's floor height. If the last one was
        # lower, check whether an upper push could first reach its input.
        if radius == 24:
            assert not list(last_queries(b[:4], (50,)))
        assert floor_lower_bound(b[:4]) > base_hi

    # Quarter possibility. A lower push preceding the upper must use Y
    # exactly 30 below the upper (allow 0.1 error). No such pair survives.
    if radius == 50:
        for _, _, prev in last_queries(b[:4], (24,)):
            assert prev[4] > Y - 30 + F(1,10)

    if q == 8 and radius == 50:
        # An upper hit ending the update can be a reflection. Allow ANY
        # incoming yaw and either speed sign for that quarter.
        assert (FAST + 2)/4 < 79.5
        old = (x-80, X+80, z-80, Z+80)
    else:
        # Quarter one cannot turn Mario; a lower-only hit cannot either.
        for speed, ((_,h,_,_), _) in product((SPEED,FAST), GROUND.values()):
            vx, vz = f32(DX*(speed+q//4)), f32(DZ*(speed+q//4))
            assert 50.1 < f32(vx*h/4) < 52.9
            assert -59.9 < f32(vz*h/4) < -57.1
        old = (x-53, X-50, z+57, Z+60)
        if q == 7:
            # Quarter one can have pre-movement pushes before its travel.
            assert not list(last_queries(old))
    low = floor_lower_bound(old)
    print("  double push", radius, "needs base Y <=", float(base_hi),
          "previous quarter floor Y >=", float(low))
    assert low > base_hi


def reverse_window(box, q):
    # Bound ALL the assisted pickup speeds in air-1190/window.py. The
    # velocity products are monotone in speed on each fixed floor.
    # The final rounded sum contributes <= 1/2048 per coordinate.
    x, X, z, Z = box
    err = F(1,2048)
    old = []
    for idx, ((_,h,_,_), vs) in GROUND.items():
        def movement(speed, component):
            return F(f32(f32(component*(speed+q//4))*h/4))
        a = x - movement(FAST, DX) - err
        b = X - movement(SPEED, DX) + err
        c = z - movement(SPEED, DZ) - err
        d = Z - movement(FAST, DZ) + err
        assert 1024 < a <= b < 2048 and -8192 < c <= d < -4096
        for u,w in product(range(int(a),int(b)+1),range(int(c),int(d)+1)):
            if contains(vs,u,w):
                old.append(((a,b,c,d), idx, floor((u,w))[1]))
    prev, = {b for b,_,_ in old}
    ids = {idx for _,idx,_ in old}
    heights = [height for _,_,height in old]
    return prev, ids, min(heights), max(heights)


def reject_contacts(q, box):
    hits = list(last_queries(box))
    assert [(r, ids) for r, ids, _ in hits] == {
        7: [(50, (1041, 1045))],
        8: [(24, (1041, 1045)), (50, (1041, 1045))],
    }.get(q, [])
    for r, _, b in hits:
        reject_double(q, r, b)


def check_window():
    print("magnitude interval", SPEED, FAST)
    x, z = map(F, TARGET)
    box = (x,x,z,z)
    for q in range(9):
        reject_contacts(q, box)
        box, ids, low, high = reverse_window(box, q)
        if q == 7:
            assert ids == {1516}
            dest_high = high
        if q == 8:
            assert ids == {1040}
            print("window drop >=", low - dest_high)
            assert low > f32(dest_high + 100)


def check():
    p = TARGET
    for q in range(9):
        print(q, p, floor(p))
        x, z = map(F, p)
        reject_contacts(q, (x,x,z,z))
        previous, = reverse(p, SPEED + q//4)
        if q == 8:
            i, height = floor(p)
            j, old_height = floor(previous)
            print(9, previous, (j, old_height))
            print("drop", old_height - height, "exceeds 100")
            assert i == 1516 and j == 1040 and old_height > f32(height + 100)
        p = previous


if __name__ == "__main__":
    check()
    check_window()
