"""Interval screen for the next ordinary slide after all 6700 stick choices.

Run after bend_sticks.py using the existing corner-study/surfaces table.
The enclosure is conditional on floor 1409, a normal sliding update, no
other pushes and the listed loss and acceleration ranges. It does not
model a different action or prove reachability in the game.
"""
from itertools import product
from math import sqrt
from pathlib import Path
import sys

# All these operations produce numbers smaller than 32 in absolute value.
# Pad each output beyond binary32 roundoff (at most 2**-20 below 32).
def box(op, *args):
    r = [op(*v) for v in product(*args)]
    assert max(map(abs, r)) < 32
    return min(r) - 1e-5, max(r) + 1e-5


def mul(a, b):
    return box(lambda x, y: x*y, a, b)


def add(a, b):
    return box(lambda x, y: x+y, a, b)


def length(a, b):
    # A negative lower bound for a squared component is conservative.
    return box(sqrt, add(mul(a, a), mul(b, b)))


def velocity():
    x, z = (-.527, .019), (-4, -3.96)
    mag, lateral, turn = (0, 1), (-1, 1), (.049999, .050001)
    old = length(x, z)
    a = add(x, mul(mul(mul(z, mag), lateral), turn))
    b = box(lambda z, d: z-d, z, mul(mul(mul(a, mag), lateral), turn))
    new = length(a, b)
    assert new[0] > 0
    def component(v, gravity):
        u = box(lambda x, y: x/y, mul(v, old), new)
        return mul(add(u, gravity), (.95, 1.01))
    return component(a, (-.210, -.207)), component(b, (1.10, 1.11))


def screen(path):
    mesh = {}
    for line in path.read_text().splitlines():
        i, *values = line.split()
        mesh[int(i)] = list(map(float, values))
    nx, ny, nz, offset = mesh[1067][:4]
    assert [nx, ny, nz, offset] == [-.9716461896896362, 0, -.23643966019153595, -6274.03173828125]
    assert mesh[1066][:4] == mesh[1067][:4]
    # The scalar coordinate window includes the readjustment at the start
    # of the update. The initial signed distance is checked per JP outcome.
    vx, vz = velocity()
    def quarter(v):
        return mul((.98, 1.0), mul(v, (.25,)))
    dx, dz = quarter(vx), quarter(vz)
    print('Velocity X', vx, 'Z', vz)
    assert -.4 < dx[0] <= dx[1] < .03 and -1 < dz[0] <= dz[1] < -.5
    # A 0.001 allowance per coordinate covers rounding at these positions.
    # Project displacements first to keep X and Z correlated. Initial
    # separation is >49.99. Allow another .01 for initial re-alignment.
    advance = nx*(dx[1]+.001) + nz*(dz[1]+.001)
    # Offset uses two products and two sums with magnitude < 8192.
    # Allow .005 for their combined error on each query.
    clearance = [49.98 + q*advance - .005 for q in range(1, 5)]
    print('Lower distance estimates at each quarter', clearance)
    assert min(clearance) > 50
    # Check which other static walls could intervene, using the projected
    # axis for each triangle and a conservative vertical window.
    candidates = []
    for i, (u, v, w, d, *points) in mesh.items():
        if abs(v) > .010001:
            continue
        xs, ys, zs = [points[k::3] for k in range(3)]
        x, y, z = (-5877, -5871), (-3950, -3850), (-2620, -2611)
        if max(ys) < y[0]-5 or min(ys) > y[1]+5:
            continue
        coords, query = (zs, z) if abs(u) > .707 else (xs, x)
        if max(coords) < query[0] or min(coords) > query[1]:
            continue
        offsets = [u*a+v*b+w*c+d for a,b,c in product(x,y,z)]
        if min(offsets) <= 50.01 and max(offsets) >= -50.01:
            candidates.append(i)
    print('Static wall candidates', candidates)
    assert 1067 in candidates and set(candidates) <= {1066, 1067}


if __name__ == '__main__':
    screen(Path(sys.argv[1]))
