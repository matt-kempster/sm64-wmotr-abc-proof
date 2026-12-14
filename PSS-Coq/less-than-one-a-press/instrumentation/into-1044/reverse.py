"""Reverse the ordinary alternating rail sequence into a specified 1044 exit.

This is a conditional calculation with exact fractions over the JP lookup
values and the dumped surface coefficients. It assumes road reflection
intervals described below, not an exhaustive search of game movement.
"""
import argparse
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import runpy


def normals(path):
    surfaces = {}
    for row in path.read_text().splitlines():
        fields = row.split()
        n = tuple(Q(float(v)) for v in fields[1:5])
        if abs(n[1]) > Q(1, 100):
            continue
        vs = tuple(tuple(map(int, fields[k:k+3])) for k in (5, 8, 11))
        surfaces[int(fields[0])] = n, vs
    assert len(surfaces) == 606
    return surfaces


def candidates(surfaces, xs, zs):
    # Require the signed departure plane distance to lie in [49,51],
    # the wall test height in [-2500,-1700], and the projected vertex
    # span to include the departure coordinate within nine units.
    for i, ((u, v, w, d), vs) in surfaces.items():
        if min(p[1] for p in vs) > -1695 or max(p[1] for p in vs) < -2505:
            continue
        k, (lo, hi) = (2, zs) if abs(u) > Q(707, 1000) else (0, xs)
        if min(p[k] for p in vs) > hi+9 or max(p[k] for p in vs) < lo-9:
            continue
        offsets = [u*x + v*y + w*z + d for x, y, z in product(xs, (-2500, -1700), zs)]
        if min(offsets) <= 51 and max(offsets) >= 49:
            yield i


def test(surfaces, project):
    # Load the game's tables without using the input movie.
    entry = runpy.run_path(str(project / 'instrumentation/alternate-1042/verify.py'))
    game = entry['E']['STAGE']['enter_slide'](True)

    def wall_yaw(i):
        (u, _, w, _), _ = surfaces[i]
        x, z = abs(float(u)), abs(float(w))
        k = int(min(x, z) / max(x, z)*1024 + .5)
        a = game.read(f'gArctanTable[{k}]')
        if x > z:
            a = 16384 - a
        if w < 0:
            a = 32768 - a
        return a if u >= 0 else -a

    def direction(a):
        i = (a & 65535) >> 4
        return [Q(game.read(f'gSineTable[{j}]')) for j in (i, (i+1024) % 4096)]

    left, right = (1440, 1511), (2180, 2226)
    width = right[0]-left[1]
    walls = [1044, 1185, 1048, 890, 1050]
    possible = [(1185, 1186), (1048, 1050), (890, 1183), (1048, 1050), ()]
    speed, yaw = Q('321.97589111328125'), -11687
    lo, hi = Q('-4398.47'), Q('-4398.45')
    for step, target in enumerate(walls):
        # Reverse the heading and signed speed. During each crossing,
        # signed speed magnitude loses one per update. Vertical floor
        # normal lies in [.97,1] and there is up to one unit of X and
        # Z error on each whole or partial crossing. Assume unpushed
        # motion before the last update and X within [1400,2275].
        yaw = (2*wall_yaw(target)-yaw+32768) % 65536 - 32768
        u, w = direction(yaw)
        sign = (-1)**step
        xs = right if sign == 1 else left
        assert u < 0 and sign*w < 0
        x, z = abs(u), abs(w)
        two = x*(2*speed+1)
        total = 3*(speed+1)
        three = x*total*Q(97, 100)
        assert two+1 < width
        assert three-1 > max(right[1]-1400, 2275-left[0])
        # Three updates are necessary. Final wall displacement opposes
        # X motion with absolute Z correction <= .058 of X correction.
        max_push = x*total - width + 1
        slack = Q(58, 1000)*max_push+1
        lo += Q(97, 100)*z*total-slack
        hi += z*total+slack
        speed += 3
        choices = tuple(candidates(surfaces, xs, (lo, hi)))
        assert choices == possible[step]
        if choices:
            assert len({wall_yaw(i) for i in choices}) == 1
        print(target, 'previous', choices, 'required speed', float(sign*speed), 'yaw', yaw,
              'Z range', float(lo), float(hi), 'X bounds for 2,3 moves', float(two), float(three))
        if target == 890:
            # Original Transport1042 projection at 1050 or 1048.
            assert lo >= -3059
            lower = 14132 + Q(97609, 100000)*(xs[0]-620) + Q(21735, 100000)*(-3059+5702)
            mouth = Q('376.808')
            steps = int(mouth-speed)+1
            upper = steps*(mouth-Q(steps-1, 2))
            print('Existing nine cuts', float(lower), 'vs', float(upper), 'extra needed', float(lower-upper))
            assert steps == 43 and lower-upper > 200


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('surfaces', type=Path)
    parser.add_argument('project', type=Path)
    args = parser.parse_args()
    test(normals(args.surfaces), args.project)
