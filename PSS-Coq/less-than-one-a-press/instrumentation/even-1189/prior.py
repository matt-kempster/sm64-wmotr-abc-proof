"""Travel screen into the recorded upper-route 1041 exit at −316.211304.

Run with the project's Wafel Python from the workspace root. Requires the
local late-1042/search surface dump. This is a conditional floating-point
calculation, outside the Rocq boundary. It studies the noninteger working
line, not every approach through the 255 prepared points.

Assume consecutive wall departures in the corridor X [1280,2275],
Z [−5800,−2000], wall test Y [−2500,−1650]. The previous turn leaves
outward at plane distance 49–51 and within projected triangle span plus
an outward push of up to 101 and 9 units of slack. Between turns, keep a
fixed yaw and speed sign, unit deceleration, floor normal Y in [.97,1],
no push before the final update and clearance ≥49 from the target plane
just before that update. In the final update allow up to 400 total push
along the target normal. Allow one unit of coordinate error.

For the tighter three-update screen, assume the earlier wall exit has
plane distance 50±.01 and the only correction is in the last quarter
into 1041. Use projected floor membership at truncated coordinates, Y
in [−2500,−1650], with .01 coordinate allowance for every partial sum
of quarter travel from the initial point. The 1187/1188 exclusion also
requires an isolated last-quarter push from plane clearance ≥49 just
before that quarter. Different contacts and action changes remain open.
"""
import csv
from itertools import product
from pathlib import Path
import runpy

P = Path(__file__).resolve().parents[2]
with (P / 'instrumentation/incoming-1189/observations.csv').open() as stream:
    R = {int(r['step']): r for r in csv.DictReader(stream)
         if r['route'] == 'upper' and r['trial'] == 'prepared'}
v0 = -float(R[21]['speed'])
x0, z0 = (float(R[21][j]) for j in ('x', 'z'))
dump = Path('build/pss-tyler/corner-study/surfaces')
W = runpy.run_path(str(P / 'instrumentation/into-1044/reverse.py'))['normals'](dump)
W = {i: (tuple(map(float, n)), v) for i, (n, v) in W.items()}
F, _ = runpy.run_path(str(P / 'hsg/upper-alternatives/mesh-survey.py'))['mesh']()

entry = runpy.run_path(str(P/'instrumentation/alternate-1042/verify.py'))
game = entry['E']['STAGE']['enter_slide'](True)


def angle(i):
    (u, _, w, _), _ = W[i]
    x,z = abs(u),abs(w)
    k = int(min(x,z)/max(x,z)*1024+.5)
    a = game.read(f'gArctanTable[{k}]')
    if x > z:
        a = 16384 - a
    if w < 0:
        a = 32768 - a
    return a if u >= 0 else -a


def dyaw(y, s):
    t = (y & 65535) >> 4
    return tuple(s*game.read(f'gSineTable[{i}]') for i in (t, (t+1024)%4096))


def incoming(i, yaw):
    return (2*angle(i)-yaw+32768)%65536 - 32768


def clip(pts, u, w, o):
    # Keep u*x + w*z + o >= 0.
    out = []
    for a, b in zip(pts, pts[1:] + pts[:1]):
        ax, az = a
        bx, bz = b
        q = u*ax + w*az + o
        r = u*bx + w*bz + o
        if q >= 0:
            out.append(a)
        if (q >= 0) != (r >= 0):
            t = q/(q-r)
            out.append((ax + t*(bx-ax), az + t*(bz-az)))
    return out


def bounds(pts):
    x, z = zip(*pts)
    return (min(x), max(x)), (min(z), max(z))


def candidates(pts, dx, dz):
    for i, ((u, v, w, o), vs) in W.items():
        if u*dx + w*dz <= 0 or min(p[1] for p in vs) > -1645 or max(p[1] for p in vs) < -2505:
            continue
        poly = clip(pts, u, w, o + max(v*(-2500), v*(-1650)) - 49)
        poly = clip(poly, -u, -w, 51 - o - min(v*(-2500), v*(-1650)))
        if not poly:
            continue
        axis = 2 if abs(u) > .707 else 0
        comp = w if axis else u
        lo = min(p[axis] for p in vs) - 9 + min(comp*101, 0)
        hi = max(p[axis] for p in vs) + 9 + max(comp*101, 0)
        a, b = (0, 1) if axis else (1, 0)
        poly = clip(clip(poly, a, b, -lo), -a, -b, hi)
        if poly:
            yield i, poly


def reverse(tgt, speed, wall, dx, dz):
    # q = p + d*r + lambda*n + e. Bound projections of p by projecting
    # q, the travel interval and the allowed pushes separately.
    (a, b, c, _), _ = W[wall]
    o = W[wall][0][3]
    assert b == 0 and a*dx+c*dz < 0
    (xl, xh), (zl, zh) = bounds(tgt)
    # Four complete unpushed movements already exceed corridor width.
    assert 4*.97*speed*abs(dx)-1 > 2275-1280
    result = {}
    for k in range(1, 5):
        total = k*(speed+(k-1)/2)
        pre = total-speed
        pts = [(1280,-5800), (2275,-5800), (2275,-2000), (1280,-2000)]
        pts = clip(pts, a, c, o-49+abs(a)+abs(c)+(a*dx+c*dz)*pre*.97)
        for u, w in [(1,0), (0,1), (-1,0), (0,-1), (c,-a), (-c,a), (dz,-dx), (-dz,dx)]:
            d = u*dx + w*dz
            lower = (min(u*xl, u*xh) + min(w*zl, w*zh) - abs(u) - abs(w)
                     - max(u*a+w*c, 0)*400 - max(d*.97, d)*total)
            pts = clip(pts, u, w, -lower)
        if pts:
            for i, poly in candidates(pts, dx, dz):
                result[k, i] = poly
                print('Before', wall, k, 'updates earlier', i, bounds(poly))
    return result


def floor_choices(box):
    # If the maximum determinant over the integer box is negative on
    # any edge, no point in it can be supported by the triangle.
    (lx, hx), (lz, hz) = box
    for i, ((_, v, _), vs) in F.items():
        if v < .9699 or min(q[1] for q in vs) > -1650 or max(q[1] for q in vs) < -2500:
            continue
        edges = zip(vs, (*vs[1:], vs[0]))
        if all(max((xx-x)*(b-z)-(zz-z)*(a-x) for xx in (int(lx),int(hx))
                   for zz in (int(lz),int(hz))) >= 0
               for (x,_,z), (a,_,b) in edges):
            yield i


def tighten(prec, eps=.01):
    # Solve for the push along 1041 by imposing the earlier plane.
    # Range over all corners of the travel and coordinate error box.
    (a, _, c, _), _ = W[1041]
    (u, _, w, g), _ = W[prec]
    dx, dz = dyaw(-20470, 1)
    dr = (.97*3*(v0+1), 3*(v0+1))
    for _ in range(6):
        q = []
        for dist, offset, xe, ze in product(dr, (-eps,eps), (-eps,eps), (-eps,eps)):
            lam = (u*(x0+xe-dist*dx)+w*(z0+ze-dist*dz)+g-50+offset)/(a*u+w*c)
            q.append((x0+xe-dist*dx-lam*a, z0+ze-dist*dz-lam*c))
        lo, hi = 0., 0.
        sequence = []
        for j in range(12):
            pts = [(x+dx*r+t,z+dz*r+y) for x,z in q
                   for r,t,y in product((lo,hi), (-eps,eps), (-eps,eps))]
            ff = list(floor_choices(bounds(pts)))
            assert ff
            sequence.append(ff)
            s = (v0+2-j//4)*.25
            lo += min(F[i][0][1] for i in ff)*s
            hi += max(F[i][0][1] for i in ff)*s
        if dr == (lo,hi):
            assert sequence == [[1621]] + [[1499]]*5 + [[1512]]*3 + [[1514]]*3
            print(prec, 'three-update projection', bounds(q), 'floors', sequence)
            return bounds(q)
        dr = lo, hi
    raise AssertionError('Floor bounds did not stabilize')


def check():
    assert incoming(1041, -7554) == -20470
    prev = reverse([(x0,z0)], v0, 1041, *dyaw(-20470, 1))
    assert set(prev) == {(3,i) for i in (1185,1186,1187,1188)}
    for i in (1185,1187):
        assert W[i][0] == W[i+1][0]
    assert incoming(1187, -20470) == -7884
    (_, _), (zlo, _) = tighten(1187)
    (u, _, w, _), _ = W[1187]
    dx, dz = dyaw(-7884, -1)
    # The intended Z cannot exceed the top of this projected span.
    assert max(p[2] for i in (1187,1188) for p in W[i][1]) == -4813
    inward = -(u*dx + w*dz)*(v0+3)/4
    # Allow .02 error in the inward displacement and .02 more on Z.
    max_z = -4813 + (1+inward+.02)*w + .02
    print('Isolated 1187/1188 departure Z at most', max_z, 'short by', zlo-max_z)
    assert max_z < -4798.96 and zlo-max_z > .55
    assert incoming(1186, -20470) == -11646
    (xl,xh), (zl,zh) = tighten(1186)
    assert xl <= float(R[18]['x']) <= xh and zl <= float(R[18]['z']) <= zh
    before = reverse(prev[3,1186], v0+3, 1186, *dyaw(-11646, -1))
    assert set(before) == {(3,1044), (3,1049)}


if __name__ == '__main__':
    check()
