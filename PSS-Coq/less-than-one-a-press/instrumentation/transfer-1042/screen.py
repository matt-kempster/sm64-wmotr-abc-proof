"""Static wall screen for a directed sector east and north of the near 1042 exit.

Use the surface dump produced by late-1042/search/dump.py. No gameplay changes.
"""
import argparse
import csv
import math
from pathlib import Path


def screen(surface_dump, observed):
    with observed.open(newline='') as f:
        points = {int(r['sample']): (float(r['x']), float(r['z']))
                  for r in csv.DictReader(f)
                  if r['route'] == 'near' and r['trial'] == 'controller'}
    x, z = points[3693]
    count, near = 0, {}
    for line in surface_dump.read_text().splitlines():
        fields = line.split()
        wall = int(fields[0])
        nx, ny, nz, c = map(float, fields[1:5])
        if abs(ny) > .01:
            continue
        count += 1
        vs = [list(map(int, fields[j:j+3])) for j in (5, 8, 11)]
        # Screen wall sample Y, with 5 units of SM64 padding.
        if min(v[1] for v in vs) > -1495 or max(v[1] for v in vs) < -3005:
            continue
        # Projected triangle test uses Z when the wall projects along X.
        axis = 2 if abs(nx) > .707 else 0
        lo, hi = (z-768, z) if axis == 2 else (x, x+768)
        if min(v[axis] for v in vs) > hi+1 or max(v[axis] for v in vs) < lo-1:
            continue
        d = nx*x + nz*z + c
        # Test query X >= x, Z <= z, with XZ distance in [1, 768].
        # Maximal motion toward or away from the plane is bounded
        # by projecting its normal onto the corresponding quadrant.
        lower = d - 768*math.hypot(min(0, nx), max(0, nz))
        upper = d + 768*math.hypot(max(0, nx), min(0, nz))
        if nx > 0 and nz < 0:
            lower = d + min(nx, -nz)
        if nx < 0 and nz > 0:
            upper = d - min(-nx, nz)
        lower += min(-3000*ny, -1500*ny)
        upper += max(-3000*ny, -1500*ny)
        clearance = max(lower, -upper)
        assert clearance > 50.1, (wall, clearance)
        if clearance <= 100:
            assert ny == 0
            near[wall] = (d, clearance)
    assert count == 606 and set(near) == {1037, 1042, 1187, 1188, 1189, 1190}
    print('Static walls', count)
    for wall, (distance, bound) in near.items():
        print(f'{wall} start={distance:.6f} minimum projected distance >= {bound:.6f}')
    dx, dz = points[3695][0]-x, points[3695][1]-z
    # Supplied heading and negative sign in the near replay, yaw -7586.
    ux, uz = .6658562421798706, -.7460801005363464
    # A two-update path with this heading fixed on the second update,
    # without pushes or lateral drift. Allow travel L * (ux, uz) on
    # the second move and norm <= L on the first.
    a, b, c = 1 - (ux*ux+uz*uz), 2*(ux*dx+uz*dz), dx*dx+dz*dz
    cap = 2*c / (b + math.sqrt(b*b + 4*a*c))
    print(f'Straight distance {math.sqrt(c):.6f}, equal travel cap >= {cap:.6f}')
    assert cap > 309.64 and b > 2*cap*(ux*ux+uz*uz)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('surfaces', type=Path)
    parser.add_argument('observations', type=Path)
    args = parser.parse_args()
    screen(args.surfaces, args.observations)
