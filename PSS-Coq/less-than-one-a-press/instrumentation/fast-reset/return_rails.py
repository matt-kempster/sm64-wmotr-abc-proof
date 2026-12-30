"""Could a short grounded step get onto a charging rail from this climb?

Use integer vertices from the existing corner-study/surfaces export.
Both ends are points on triangles with at most 80 coordinate units of
difference on each horizontal axis. Compare heights before any extra lift.
"""
from fractions import Fraction as F
from pathlib import Path
import sys


def clip(poly, axis, threshold, side):
    out = []
    for a,b in zip(poly,poly[1:]+poly[:1]):
        low = side*(a[axis]-threshold)
        high = side*(b[axis]-threshold)
        if low>=0:
            out.append(a)
        if low*high<0:
            t = F(low,low-high)
            out.append(tuple(x+t*(y-x) for x,y in zip(a,b)))
    return out


def check(mesh, ids, coefficient):
    h = 80
    vertices = [p for i in ids for p in mesh[i]]
    def level(p):
        return p[1]+coefficient*p[2]
    bottom = min(map(level,vertices))
    results = []
    for i,t in mesh.items():
        if i in ids:
            continue
        a,b,c = t
        if (b[2]-a[2])*(c[0]-a[0]) <= (b[0]-a[0])*(c[2]-a[2]):
            continue
        # Keep all upward triangles, with no restriction on the route
        # except for the ceiling on the height of the departure.
        poly = clip(t,1,-3938,-1)
        for axis in (0,2):
            poly = clip(poly,axis,min(p[axis] for p in vertices)-h,1)
            poly = clip(poly,axis,max(p[axis] for p in vertices)+h,-1)
        if poly:
            # For any possible pair, subtract the most helpful Z change.
            gap = bottom-max(map(level,poly))-h*coefficient
            results.append((gap,i))
    least,source = min(results)
    print(ids,'minimum lower bound',float(least),'from',source)
    assert least>80


if __name__=='__main__':
    mesh={}
    for line in Path(sys.argv[1]).read_text().splitlines():
        a=line.split()
        pts=list(zip(*[iter(map(int,a[5:]))]*3))
        assert len(pts)==3
        mesh[int(a[0])]=pts
    assert len(mesh)==1126
    check(mesh,(981,982),F(11,100))
    check(mesh,(1131,1133),F(141,1000))
