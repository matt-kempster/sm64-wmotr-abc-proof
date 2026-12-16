"""Conservative interval screen for the final leg of the uninterrupted 1042 turn.

Run with the local JP Wafel Python and the corner-study surfaces file.
See refined.md for the model assumptions. All interval arithmetic below
uses fixed-point integers with scale U. A branch is removed only on a
strict separation, so subdivision also covers points between the ticks.
"""
import argparse
from pathlib import Path
import runpy
from collections import Counter

U = 1 << 48
EX, EZ = U // 4096, U // 2048
ERR = U // 1000 + 1
HERE = Path(__file__).resolve().parent
ENTRY = runpy.run_path(str(HERE.parents[1] / 'normal-entry/replay.py'))


def exact(num):
    n, d = num.as_integer_ratio()
    assert U % d == 0
    return n * (U // d)


def mesh(path):
    data = {}
    for line in path.read_text().splitlines():
        parts = line.split()
        index = int(parts[0])
        if index not in (903, 1034, 1189, *range(1506, 1512)):
            continue
        coeffs = tuple(exact(float(t)) for t in parts[1:5])
        verts = [tuple(map(int, parts[j:j+3])) for j in (5, 8, 11)]
        if index >= 1506:
            edges = []
            for (x, _, z), (u, _, v) in zip(verts, verts[1:]+verts[:1]):
                # (v-z)*(xp-x) - (u-x)*(zp-z) >= 0
                edges.append((v-z, x-u, z*u-x*v))
            data[index] = (*coeffs, edges)
        else:
            assert coeffs[1] == 0
            data[index] = coeffs
    return data


def overlaps(edges, xl, xh, zl, zh):
    # Truncation toward zero on the positive X, negative Z road.
    xl, xh, zl, zh = xl // U, xh // U, -(-zl // U), -(-zh // U)
    for a, b, c in edges:
        if a*(xh if a > 0 else xl) + b*(zh if b > 0 else zl) + c < 0:
            return False
    return True


def check(path):
    game = ENTRY['enter_slide'](True)
    table = [exact(game.read(f'gSineTable[{i}]')) for i in range(4096)]
    data = mesh(path)
    roads = [data[i] for i in range(1506, 1512)]
    last = roads[-2:]
    low, high = min(g for _, g, *_ in roads), max(g for _, g, *_ in roads)
    assert low >= 97*U//100 and high <= U
    m, _, n, c = data[1189]
    assert m < 0 < n
    walls = [data[903], data[1034]]
    # Corrected X at the query, before rounding. Scale U^2.
    ax = U*U - sum(a*a for a, _, _, _ in walls)
    az = -sum(a*b for a, _, b, _ in walls)
    off = sum(a*(50*U-d) for a, _, _, d in walls)
    assert ax > 0 and az > 0
    histogram = Counter()

    def test(box, dx, dz, count):
        xl, xh, zl, zh, sl, sh = box
        if ax*xh + az*zh + off*U < (919*U-ERR)*U*U:
            return 'correction'
        for a, _, b, d in walls:
            if a*(xh if a > 0 else xl) + b*(zh if b > 0 else zl) + d*U < -(50*U+ERR)*U:
                return 'band'
        # dx is the positive westward component. dz is the +Z component.
        normal = -m*dx + n*dz
        side = -n*dx - m*dz
        assert normal > 0
        gap_lo = m*xh + n*zl + c*U
        gap_hi = m*xl + n*zh + c*U
        lo = hi = 0
        for i in range(1, count+1):
            extra = ((count-1)//4 - (count-i)//4)*U
            lower = lo + low*(sl+extra)//(4*U)
            upper = hi + high*(sh+extra)//(4*U) + 1
            px = xl + dx*lower//U - i*EX
            rx = xh + dx*upper//U + 1 + i*EX
            pz = zl - dz*upper//U - 1 - i*EZ
            rz = zh - dz*lower//U + 1 + i*EZ
            possible = []
            for a, g, b, d, edges in (last if i == 1 else roads):
                if i == 1:
                    # Last quarter uses the grade of this particular triangle.
                    p = max(993*U, xl + dx*g*sl//(4*U*U) - EX)
                    r = xh + dx*g*sh//(4*U*U) + 1 + EX
                    q = zl - dz*g*sh//(4*U*U) - 1 - EZ
                    t = min(-5614*U, zh - dz*g*sl//(4*U*U) + 1 + EZ)
                    if p > r or q > t or not overlaps(edges, p, r, q, t):
                        continue
                    # Height grows with both coordinates on 1510 and 1511.
                    assert a < 0 and b < 0
                    h = -(a*(r//U) + b*(-(-t//U)) + d)*U//g + 1 + ERR
                    # Lower edge from (656,-2459) to (993,-2267), tested at Y+60.
                    if 192*(xl - 656*U - ERR) > 337*(h + 2519*U):
                        continue
                elif not overlaps(edges, px, rx, pz, rz):
                    continue
                possible.append(g)
            if not possible:
                return 'last floor' if i == 1 else 'earlier floor'
            lo += min(possible)*(sl+extra)//(4*U)
            hi += max(possible)*(sh+extra)//(4*U) + 1

        # Initial gap at 1189 and integrated projection error. Scale U^3.
        eps = (2*ERR*U + count*(-m*EX+n*EZ))*U
        if (gap_lo-50*U*U)*U > normal*hi + eps:
            return 'short'
        if (gap_hi-50*U*U)*U < normal*lo - eps:
            return 'long'
        # Direct1042.route permits 502 units plus 10 of sideways motion.
        if side*1000 < -3*U*U:
            if (side*1000 + 3*U*U)*291*sl + side*100000*lo < -512*100000*U**3:
                return 'side'
        return None

    # Sanity check against the independent JP replay, just above the screen.
    point = tuple(exact(x) for x in (916.768310546875, -5598.94189453125,
                                     329.102447509765625) for _ in range(2))
    assert test(point, -table[-13232//16], table[1024-13232//16], 12) is None
    limit = (916*U, 919*U, -560044*U//100, -5597*U, 306*U, 329098*U//1000 + 1)
    assert point[4] > limit[5]
    xl, xh, zl, zh, sl, sh = limit
    # Work in 1189 normal distance. At most 11 quarters gives a speed
    # ceiling s+2. At least 14 gives a lower bound of s on every quarter.
    required_lo = m*xh + n*zl + (c-50*U-2*ERR)*U
    required_hi = m*xl + n*zh + (c-50*U+2*ERR)*U
    per_step = -m*EX + n*EZ
    headings = []
    for j, s in enumerate(table):
        dx, dz = -s, table[(j+1024) % 4096]
        if dx <= 0 or dz <= 0:
            continue
        if dx*high*sh < (993*U - xh - EX)*4*U*U:
            continue
        if dz*high*sh < (zl + 5614*U - EZ)*4*U*U:
            continue
        normal = -m*dx + n*dz
        assert 11*normal*high*(sh+2*U) < (required_lo-11*per_step)*4*U*U
        assert 14*normal*low*sl > (required_hi+14*per_step)*4*U*U
        headings.append((j, dx, dz))
    print('directions after corner test', len(headings), 'of', len(table))
    for count in (12, 13):
        histogram.clear()
        for j, dx, dz in headings:
            stack = [limit]
            while stack:
                box = stack.pop()
                reason = test(box, dx, dz, count)
                if reason:
                    histogram[reason] += 1
                    continue
                ranges = [box[i+1]-box[i] for i in (0, 2, 4)]
                k = 2*ranges.index(max(ranges))
                mid = (box[k]+box[k+1])//2
                if max(ranges) <= U//65536:
                    raise ValueError((count, j*16-65536, [v/U for v in box]))
                stack.append(box[:k+1]+(mid,)+box[k+2:])
                stack.append(box[:k]+(mid,)+box[k+1:])
        print(count, 'quarters:', dict(histogram))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('surfaces', type=Path)
    check(parser.parse_args().surfaces)
