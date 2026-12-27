"""Screen whole families of first landings after the upper guardrail bypass.

Use the airborne launch exported by launch1028.py, before the next poll.
An accepted row meets SkipPin.eligible or, with --wide, SkipCorrection.eligible. Application to gameplay also needs
the air, first_probe and support assumptions of proofs/SkipPin.v.
"""
import csv
import sys
from collections import Counter
from fractions import Fraction as Q


def bounds(x, y, z, yaw, speed):
    """Exact rationals. The caller supplies the signed, unwrapped yaw."""
    h = max(0, (yaw + 20596) / Q(1026))
    gain16 = (speed + Q(16, 5)) * (16*h + 68)
    gain17 = (speed + Q(16, 5)) * (17*h + Q(153, 2))
    far = -53825 - (11*z - 4*x + 450)
    border = x + z + 7133 - 60
    rate = Q(1415, 1000) * (speed + 2)
    slack = dict(west=far - gain16, west_late=far - gain17 - 20*(y + 2456), outer=border - 11*rate)
    if y >= -2439:
        slack['outer_late'] = border - 12*rate
    applies = (-22507 <= yaw <= -17970 and 40 <= speed <= 95 and h <= 3
               and 110 <= x <= 406 and y <= -2422 and -5831 <= z <= -5777)
    return applies, slack


def correction_bounds(x, y, z, yaw, speed):
    """SkipCorrection.eligible, keeping the same launch convention as bounds.

    An accepted launch excludes ordinary first bounces for projected
    residuals (ex,ez) satisfying the wide correction budget. This includes
    any resultant of length at most 105. All arguments must be exact.
    """
    h = max(0, (yaw + 20596) / Q(1026))
    gain15 = (speed + Q(16, 5)) * (15*h + 60)
    gain16 = (speed + Q(16, 5)) * (16*h + 68)
    far = -53825 - (11*z - 4*x + 1230)
    border = x + z - 150
    rate = Q(1415, 1000) * (speed + 2)
    slack = dict(west=far - gain15, west_late=far - gain16 - 25*(y+2480),
                 outer=border + 7133 - 10*rate,
                 outer11=border + 4687 - 11*rate - (y-110))
    if y >= -2439:
        slack['outer12'] = border + 4687 - 12*rate - (y-151)
    applies, _ = bounds(x, y, z, yaw, speed)
    return applies, slack


def screen(path, test=bounds):
    totals = Counter()
    tight = {}
    distinct = set()
    with open(path, newline='') as stream:
        for row in csv.DictReader(stream):
            # CSV uses Python's exact round-trip decimal rendering of floats.
            xyz = tuple(Q.from_float(float(row[k])) for k in ('x','y','z'))
            speed = Q.from_float(float(row['speed']))
            yaw = int(row['yaw'])
            rest = float(row['vy']) == 0.0
            distinct.add((*xyz, yaw, speed, row['vy'], row['vx'], row['vz']))
            applicable, gaps = test(*xyz, yaw, speed)
            if not rest or not applicable:
                totals['outside launch range'] += 1
            elif min(gaps.values()) <= 0:
                totals['open inequality'] += 1
            else:
                totals['excluded under first-flight assumptions'] += 1
                for name, gap in gaps.items():
                    if name not in tight or gap < tight[name][0]:
                        tight[name] = gap, row['trial']
    print(sum(totals.values()), 'launches,', len(distinct), 'different motion tuples')
    print(dict(totals))
    for name, (gap, trial) in tight.items():
        print(name, 'smallest positive margin', round(float(gap), 6), 'trial', trial)


if __name__ == '__main__':
    screen(sys.argv[1], correction_bounds if '--wide' in sys.argv else bounds)
