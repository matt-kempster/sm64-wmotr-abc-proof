"""Necessary launch boxes for a direct freefall into the 1541 landing.

A finite integer geometry screen, separate from the Rocq theorem. Units in
the inequalities below are quarter units. See rory-origin.md for assumptions.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]/"docs"))
from wall_geometry import read_mesh

# Coordinate axes plus separating planes. A plane need not coincide with
# the face. Every point of a triangle lies in its three vertices' span.
NORMALS = ((1,0,0), (0,1,0), (0,0,1), (0,1333,-133), (1,0,-1), (1,-2,0))
LAND = (1456, -1945, -2811), (1520, -1938, -2750)


def dot(v, w):
    return sum(x*y for x,y in zip(v,w))


def make_screen():
    floors = {}
    for i,(_,ny,_,_,tri) in read_mesh().items():
        if ny <= .01:
            continue
        spans = []
        for n in NORMALS:
            dots = [4*dot(n,v) for v in tri]
            spans.append((min(dots),max(dots)))
        floors[i] = spans
    return floors


def project(lo, hi):
    for d in NORMALS:
        yield (sum(min(k*a,k*b) for a,b,k in zip(lo,hi,d)),
               sum(max(k*a,k*b) for a,b,k in zip(lo,hi,d)))


def possible(floors, drift, west=180, south=180, ground=40):
    # t includes the landing quarter. vy starts at zero. On landing the
    # game can move Mario UP to the floor. Allow the query 80 units.
    starts = {}
    fall4 = 0
    t = 0
    while True:
        t += 1
        fall4 += min(75,4*((t-1)//4))
        (x,y,z),(u,h,w) = LAND
        # Last support is on the preceding static triangle at integer XZ.
        # Include 2 extra XZ units for truncation and 1 for floor Y error.
        # drift covers cumulative pushes, exceptional travel and rounding.
        lo = (4*(x+ground-drift-2)+west*t, 4*(y-81)+fall4, 4*(z+ground-drift-2)+south*t)
        hi = (4*(u+120+drift+2)+310*t, 4*(h+1)+fall4, 4*(w+120+drift+2)+310*t)
        if lo[0] > 4*8192:
            return starts, t
        bounds = list(project(lo, hi))
        for i,span in floors.items():
            if all(a<=v and u<=b for (a,b),(u,v) in zip(span,bounds)):
                starts.setdefault(i,[]).append(t)


if __name__=="__main__":
    floors=make_screen()
    print("floors",len(floors))
    assert len(floors)==467
    for budget,limit,road,side in [(1,149,0,0),(100,152,3,1),(200,154,5,3)]:
        starts,cut=possible(floors,budget)
        print("drift",budget,"first beyond",cut,"candidates",starts)
        expected = {i:list(range(1,road+1)) for i in (1220,1541)} if road else {}
        if side:
            expected[1584]=list(range(1,side+1))
        assert cut==limit and starts==expected
