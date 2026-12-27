"""Find the smallest positive vertical gap at common X,Z on static PSS faces.

Coordinates come from the JP and US collision data. All separating-plane
comparisons are integer operations. This does not assume that a move can
reach either triangle or return it from the spatial partition.
"""
from collections import Counter
from fractions import Fraction
from math import gcd
from itertools import product
import sys

from charge_sites import MESH, EXTENTS
from wall_geometry import _normal

UP = [i for i in MESH if MESH[i][1] > .01]
DOWN = [i for i in MESH if MESH[i][1] < -.01]


def plane_y(i, x, z):
    tri = MESH[i][-1]
    a, b, c = _normal(tri)
    u, v, w = tri[0]
    return v - Fraction(a*(x-u) + c*(z-w), b)


GAP = plane_y(1664, 2275, -1668) - plane_y(1541, 2275, -1668)


def edges(i):
    corners = MESH[i][-1]
    for p, q in zip(corners, corners[1:] + corners[:1]):
        yield tuple(x-y for x, y in zip(p, q))


def reduced(a, b, c):
    g = gcd(a,b,c) or 1
    g = -g if b < 0 else g
    return a//g, c//g, b//g


def planes(i, j):
    for k in (i, j):
        yield reduced(*_normal(MESH[k][-1]))
        for x, _, z in edges(k):
            yield reduced(z, 0, -x)
    for (a, b, c), (d, e, f) in product(edges(i), edges(j)):
        yield reduced(b*f-c*e, c*d-a*f, a*e-b*d)


def bounds(i, plane):
    a, b, c = plane
    t = [a*x+b*z+c*y for x, y, z in MESH[i][-1]]
    return min(t), max(t)


def separate(i, j, plane):
    """At equal X and Z all horizontal terms cancel."""
    k = plane[2]
    lo, hi = bounds(i, plane)
    u, v = bounds(j, plane)
    if not k:
        return u > hi or lo > v
    return v <= lo or (u-hi)*GAP.denominator >= k*GAP.numerator


def simple(i,j):
    a,b,c = EXTENTS[i]
    d,e,f = EXTENTS[j]
    return (a[1]<d[0] or d[1]<a[0] or c[1]<f[0] or f[1]<c[0] or e[1]<=b[0]
            or (e[0]-b[1])*GAP.denominator >= GAP.numerator)


def catalogue():
    todo = [(i,j) for i in UP for j in DOWN if not simple(i,j)]
    left = set(todo)
    pool = set()
    for i,j in todo:
        pool.update(planes(i,j))
    chosen = []
    while left:
        groups = {d:{(i,j) for i,j in left if separate(i,j,d)} for d in pool}
        best = min(groups, key=lambda d:(-len(groups[d]), sum(map(abs,d)), d))
        if not groups[best]:
            raise ValueError(sorted(left))
        chosen.append(best)
        left -= groups[best]
    uses = Counter(next(k for k in chosen if separate(i,j,k)) for i,j in todo)
    return len(todo), [(item, uses[item]) for item in chosen]


def main():
    total, axes = catalogue()
    print(f"{len(UP)} x {len(DOWN)} = {len(UP)*len(DOWN)} floor and ceiling pairs")
    print(f"{total} need a separating direction. {len(axes)} directions suffice.")
    print(f"Minimum positive gap {GAP} = {float(GAP):.9f} at (2275, -1668), 1541 and 1664")
    for axis, count in axes:
        print(axis, count)
    if "--coq" in sys.argv:
        print("["+";".join("(%d,%d,%d)"%d for d,_ in axes)+"].")


if __name__ == "__main__":
    main()
