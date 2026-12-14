"""Conditional transport arithmetic for the two prepared entries into 1044."""
import csv
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
# Gate extrema and first nine support vectors of Transport1042.length_bound.
# Apply to a route crossing all gates in order at the specified heights.
GATES = [(-5740, 4067), (-5740, -1778), (-5716, -2610), (-5548, -3173),
         (-5267, -3493), (-4716, -3712), (-2003, -4217), (-31, -5634),
         (308, -5717), (620, -5702)]
AXES = [(0, -100000), (2883, -99958), (28594, -95824),
        (65983, -75141), (92928, -36935), (98311, -18299),
        (81208, -58353), (97131, -23781), (99884, 4802)]
TARGETS = [(1044, 3687, (54976, 83531)), (1185, 3684, (70156, 71260))]


def read(folder, name, **wanted):
    with (HERE / folder / name).open(newline='') as fp:
        r, = [r for r in csv.DictReader(fp)
              if all(r[k] == str(v) for k, v in wanted.items())]
    return F(r['x']), F(r['z']), abs(F(r['speed']))


def support(target, axis):
    axes = AXES + [axis]
    pts = GATES + [target]
    # The signed coefficients at the gates ensure that moving into
    # the allowed side can only increase the sum of projections.
    for i in range(1, 10):
        j = 0 if i <= 3 else 1
        desired = 1 if i == 6 else -1
        assert desired*(axes[i-1][j]-axes[i][j]) >= 0
    assert all(u*u + v*v <= 100000**2 for u, v in axes)
    return sum(F(u*(x1-x0)+v*(z1-z0), 100000)
               for (x0, z0), (x1, z1), (u, v) in zip(pts, pts[1:], axes))


def lower_distance(dx, dz):
    # Round toward zero at one micro-unit.
    return F(isqrt(int((dx*dx+dz*dz)*10**12)), 10**6)


def main():
    for wall, n, axis in TARGETS:
        tx, tz, goal = read('transfer-1042', 'assisted.csv', start=wall,
                            trial='prepared', sample=n)
        distance = support((tx, tz), axis)
        # If the mouth speed were below goal+k, there could be at most
        # k movements through the target, counting the full crossing.
        k = max(k for k in range(80) if k*(goal+k)-F(k*(k-1), 2) < distance)
        print(wall, 'distance >= %.6f, mouth >= %.9f' % (distance, goal+k))
        for folder, route, before in [('early-east', 'quick', 3649),
                                      ('early-east', 'quick', 3652),
                                      ('feed-1041', 'direct', 3652)]:
            x, z, speed = read(folder, 'observations.csv', route=route,
                               trial='controller', sample=before)
            # Endpoints already reached. Count future movements only.
            # Relax to the X=-31 and X=620 cuts. Drop the middle Z difference.
            assert x < -31 and z > -5634 and tx > 620 and tz > -5702
            need = (lower_distance(-31-x, z+5634) + 651 +
                    lower_distance(tx-620, tz+5702))
            m = int(speed-goal)
            cap = m*speed-F(m*(m+1), 2)
            print(' ', route, before, m, 'moves. Need >= %.6f, have <= %.6f, difference %.6f'
                  % (need, cap, need-cap))


if __name__ == '__main__':
    main()
