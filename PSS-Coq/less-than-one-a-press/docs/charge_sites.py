"""Offline candidate generator for a lower-wall braking hold in PSS.

All mesh data and trigonometric constants come from both project Clight
initializers. Intentionally separate static candidates from input access.
The simple stationary model solves a pair of simultaneous lower contacts.
It does not implement area loading, controller actions or an emulator.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations
from math import hypot

from wall_geometry import read_mesh, read_sines, _f32, _shared_words, MATH

MESH = read_mesh()
SIN = read_sines()
ATAN = _shared_words(MATH, 'math_util', 'gArctanTable', 1025,
                     r"Init_int16 \(Int\.repr \(?(-?\d+)\)?\)")
FLOORS = [i for i, (nx, ny, nz, off, vs) in MESH.items() if ny > .01 and i not in (1652, 1653)]
WALLS = [i for i, (nx, ny, nz, off, vs) in MESH.items() if abs(ny) <= .01]
EXTENTS = {i: tuple((min(v[k] for v in tri), max(v[k] for v in tri)) for k in range(3))
           for i, (*_, tri) in MESH.items()}


def wrap(a):
    return (a + 32768) % 65536 - 32768


def yaw(x, z):
    """Angle of a surface normal, in signed game angle units."""
    if x == z == 0:
        return 0
    small, big = sorted((abs(x), abs(z)))
    first = ATAN[int(_f32(_f32(small / big) * 1024 + .5))]
    if abs(x) > abs(z):
        first = 16384 - first
    if z < 0:
        first = 32768 - first
    return wrap(-first if x < 0 else first)


def contains(u, v, triangle, a, b):
    signs = [(p[a]-u)*(q[b]-v) - (p[b]-v)*(q[a]-u)
             for p, q in zip(triangle, (triangle[1], triangle[2], triangle[0]))]
    return min(signs) >= -1e-7 or max(signs) <= 1e-7


def floor_y(i, x, z):
    a, b, c, d, t = MESH[i]
    if contains(int(x), int(z), t, 0, 2):
        return -(_f32(_f32(a*int(x)) + _f32(c*int(z))) + d) / b


def hit(i, x, y, z, radius):
    a, b, c, d, t = MESH[i]
    dist = a*x + b*y + c*z + d
    if abs(dist) > radius+1e-5:
        return False
    if abs(a) > .707:
        return contains(z, y, t, 2, 1)
    return contains(x, y, t, 0, 1)


def nearby(i, j, margin, above=0):
    return all(p0 <= q1+r and q0 <= p1+r
               for (p0,p1), (q0,q1), r in
               zip(EXTENTS[i], EXTENTS[j], (margin, above, margin)))

def gain(i):
    a,b,c,d,t = MESH[i]
    if b >= _f32(.9998477):
        return 0.
    if i >= 1782:
        return 2.7*hypot(a,c) - 1.4
    return 5.3*hypot(a,c) - .4


def intersection(s, t, i, radius, c1, c2, dx, dz):
    # Seek a point (x,z) which is invariant under movement (dx,dz)
    # and a pair of lower pushes, evaluated at the same query.
    a,b,c,d,_ = MESH[s]
    l,m,n,o,_ = MESH[t]
    f,g,h,k,_ = MESH[i]
    p = radius-c1-d-30*b+b*k/g-a*dx-c*dz
    q = radius-c2-o-30*m+m*k/g-l*dx-n*dz
    a -= b*f/g
    c -= b*h/g
    l -= m*f/g
    n -= m*h/g
    det = a*n-l*c
    if abs(det) > 1e-6:
        return (p*n-c*q)/det, (a*q-p*l)/det


def combos():
    neighbors = {i:{j for j in WALLS if nearby(i,j,135,65)} for i in FLOORS}
    supports = {j:{i for i in FLOORS if j in neighbors[i] and gain(i)>0} for j in WALLS}
    for s,t in combinations(WALLS,2):
        a,_,c,_,_ = MESH[s]
        l,_,n,_,_ = MESH[t]
        det = a*n-l*c
        if abs(det)<1e-6 or not nearby(s,t,52):
            continue
        for i in sorted(supports[s] & supports[t]):
            # Necessary bounds at the lower query. Simultaneous pushes
            # of at most 48 each put the grounded point at most 96 away.
            r = ((EXTENTS[s][0], EXTENTS[t][0]), (EXTENTS[s][2], EXTENTS[t][2]))
            point = intersection(s,t,i,24,24,24,0,0)
            if point is None:
                continue
            # For purely vertical faces, a box over all admissible contacts.
            if MESH[s][1]==MESH[t][1]==0:
                widest = (24*(abs(n)+abs(c))/abs(det),
                          24*(abs(a)+abs(l))/abs(det))
                if any(w+w0+96 < lo or w-w0-96 > hi
                       for w,w0,(lo,hi) in zip(point,widest,EXTENTS[i][::2])):
                    continue
                if any(w+w0+25 < max(p[0],q[0]) or w-w0-25 > min(p[1],q[1])
                       for w,w0,(p,q) in zip(point,widest,r)):
                    continue
            yield i,s,t,neighbors[i]

@dataclass(frozen=True)
class Hold:
    floor: int
    walls: tuple
    heading: int
    speed: float
    x: float
    y: float
    z: float
    qx: float
    qz: float


def attempts(triple, speeds, stride=1):
    i,s,t,near = triple
    a,b,c,d,_ = MESH[s]
    l,m,n,o,_ = MESH[t]
    fx,fy,fz,_,_ = MESH[i]
    slope = yaw(fx,fz)
    det = a*n-l*c
    # Start at the first bin that could contain a downhill yaw.
    for k in range((slope-16383)//16, (slope+16383)//16 + 1, stride):
        raw = wrap(max(slope-16383,16*k))
        u, w = SIN[k%4096] * fy/4, SIN[(k+1024)%4096] * fy/4
        # Movement plus the sum of two wall pushes must be zero.
        p, q = (l*w-n*u)/det, (c*u-a*w)/det
        if p<=1e-7 or q<=1e-7:
            continue
        limit = 48 / max(p,q)
        for v in speeds:
            if v > limit+1e-5:
                break
            dx,dz = v*u,v*w
            point = intersection(s,t,i,24,p*v,q*v,dx,dz)
            if point is None:
                continue
            x,z = point
            y = floor_y(i,x,z)
            if y is None:
                continue
            x0,z0 = x+dx,z+dz
            if not hit(s,x0,y+30,z0,24) or not hit(t,x0,y+30,z0,24):
                continue
            if any(hit(j,x0,y+30,z0,24) for j in near if j!=s and j!=t):
                continue
            if any(hit(j,x,y+60,z,50) for j in near):
                continue
            yield Hold(i,(s,t),raw,v,x,y,z,x0,z0)


def run(speeds, stride=1):
    combos_n=0
    found=Counter()
    best={}
    ranges=defaultdict(list)
    for triple in combos():
        combos_n+=1
        for hold in attempts(triple, speeds, stride):
            found[hold.speed]+=1
            key=(hold.floor,hold.walls)
            ranges[key].append(hold.heading)
            if key not in best or hold.speed>best[key].speed:
                best[key]=hold
    print(f"floors and wall pairs checked {combos_n} stride {stride}")
    print("speed to model holds", sorted(found.items()))
    print("floor   pair     best     yaw         X        Y        Z        gain    yaw min and max")
    for key in sorted(best,key=lambda k:-best[k].speed):
        h=best[key]
        print(f"{h.floor:4d} {h.walls[0]:4d} {h.walls[1]:4d} {h.speed:7.2f}"
              f" {h.heading:6d} {h.x:9.2f} {h.y:9.2f} {h.z:9.2f} {gain(h.floor):7.3f}"
              f" {min(ranges[key]):6d} {max(ranges[key]):6d}")


if __name__ == '__main__':
    import argparse
    ap=argparse.ArgumentParser()
    ap.add_argument('--stride', type=int,default=1)
    ap.add_argument('speeds', type=float, nargs='*',
                    default=[140,183,210,240,260,272.8,274,296,315,360,450,600])
    args=ap.parse_args()
    if args.stride<=0 or min(args.speeds)<=0:
        ap.error("Use positive speeds and stride")
    run(sorted(set(args.speeds)),args.stride)
