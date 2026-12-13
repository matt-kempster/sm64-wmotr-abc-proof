"""Check the horizontal travel required along the ordinary uphill PSS corridor."""
from fractions import Fraction
import math
from pathlib import Path
import re
import struct


HERE = Path(__file__).resolve().parent
MESH = HERE.parents[4] / 'reference-sm64-decomp/levels/pss/areas/1/collision.inc.c'
TARGET = 343.845001220703125


def cross_section(axis, value, low_y, high_y):
    """Intersect upward-facing road and railing triangles with a vertical plane."""
    lines = MESH.read_text().splitlines()
    vertices = []
    points = []
    for line in lines:
        if 'COL_VERTEX(' in line:
            vertices.append(tuple(map(int, re.findall(r'-?\d+', line))))
        if 'COL_TRI(' not in line:
            continue
        a, b, c = [vertices[int(v)] for v in re.findall(r'\d+', line)]
        ny = (b[2]-a[2])*(c[0]-a[0]) - (b[0]-a[0])*(c[2]-a[2])
        if ny <= 0:
            continue
        for p, q in ((a, b), (b, c), (c, a)):
            if not min(p[axis], q[axis]) <= value <= max(p[axis], q[axis]):
                continue
            t = Fraction(value - p[axis], q[axis] - p[axis]) if p[axis] != q[axis] else 0
            y = p[1] + t*(q[1] - p[1])
            if low_y <= y <= high_y:
                i = 2-axis
                points.append(p[i] + t*(q[i] - p[i]))
    return min(points), max(points)


def length_bound():
    # Use conservative half-lines for each specified road/rail cross-section.
    gates = [
        (2, -1778, -4300, -3700, -5740, 'max'),
        (0, -4000, -4000, -3200, -3560, 'max'),
        (0, -2000, -3500, -2800, -4225, 'min'),
        (0, 0, -3000, -2100, -5640, 'max'),
    ]
    points = [(-5740, 4067)]
    for axis, value, low, high, bound, side in gates:
        left, right = cross_section(axis, value, low, high)
        assert right <= bound if side == 'max' else left >= bound
        print('XZ'[axis//2], value, 'other horizontal coordinate', float(left), float(right))
        points.append((value, bound) if axis == 0 else (bound, value))
    points.append((2050, -4647.66943359375))
    # Each segment length is at least its projection on the unit vector of
    # the proposed shortest path. At each gate, the net projection coefficient
    # points inward, so moving anywhere else allowed cannot lower the sum.
    lengths = [math.dist(p, q) for p, q in zip(points, points[1:])]
    directions = [[(q[j] - p[j])/length for j in (0, 1)]
                  for p, q, length in zip(points, points[1:], lengths)]
    assert directions[0] == [0.0, -1.0]
    for i, (axis, _, _, _, _, side) in enumerate(gates):
        variable = 1-axis//2
        coefficient = directions[i][variable] - directions[i+1][variable]
        assert coefficient < 0 if side == 'max' else coefficient > 0
    return sum(lengths)


def f32(x):
    return struct.unpack('>f', struct.pack('>f', x))[0]


def check():
    distance = length_bound()
    assert 15170.75 < distance < 15170.76
    print('Lower bound on XZ length', distance)
    for count in (41, 42):
        print('Updates, speed on first update, nominal travel',
              count, TARGET + count - 1, count*TARGET + count*(count-1)/2)
    assert 41*TARGET + 41*40/2 < distance < 42*TARGET + 42*41/2
    remaining = distance - (4067 + 1778)
    assert 26*TARGET + 26*25/2 < remaining < 27*TARGET + 27*26/2
    print('Lower bound at first bend, first speed for 27 updates', remaining, TARGET+26)
    # A maximum-magnitude stick aimed straight backward in freefall gives
    # the smallest loss. Round at each of the three game arithmetic steps.
    speed = -401.37518310546875
    for _ in range(19):
        speed = f32(f32(f32(speed + f32(.35)) - 1.5) + 2)
    print('Best backward freefall landing', speed)
    mouth = abs(f32(speed + f32(1.1))) - 1
    print('After one flat walking update and one deceleration', mouth)
    for value in (mouth, 377.082489013671875):
        count = math.floor(value-TARGET) + 1
        travel = count*value - count*(count-1)/2
        print('First speed, full updates, nominal travel, shortfall',
              value, count, travel, distance-travel)
        assert travel < distance


if __name__ == '__main__':
    check()
