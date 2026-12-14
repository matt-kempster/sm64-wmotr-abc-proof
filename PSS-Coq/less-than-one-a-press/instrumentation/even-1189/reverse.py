"""Conditional reverse check on the exact 255 approaches to 1189.

A departure is a point after an outward wall turn and before the next
unobstructed ground movement. The last straight portion uses first-person
deceleration at yaw -7554, with unit losses. See coarse() for restrictions
on the departure and exact() for the narrower movement and plane tests.
"""
import argparse
import csv
from fractions import Fraction as Q
from pathlib import Path
import runpy
import struct

HERE = Path(__file__).resolve().parent
WALLS = runpy.run_path(str(HERE.parent / "into-1044/reverse.py"))


def f32(x):
    return struct.unpack("f", struct.pack("f", x))[0]


# Negative forward speed negates the JP sine and cosine at yaw -7554.
# Check these components against the upper trajectory's velocities below.
DX, DZ = 0.663564145565033, -0.7481193542480469
SPEED = 314.2113037109375
assert all(f32(v) == v for v in (DX, DZ, SPEED))


def coarse(walls, targets):
    # Use the 1044 survey's vertical wall filter (606 triangles), test
    # height [-2500,-1700], plane distance [49,51], projected span with
    # 9 units of slack, and additionally require outward horizontal motion.
    outward = {i: wall for i, wall in walls.items()
               if wall[0][0]*Q(DX) + wall[0][2]*Q(DZ) > 0}
    # The departure must have X >= 620. With normal Y in [.97,1] and
    # <=1 unit of total error per axis over the crossing, seven or more
    # updates already overshoot every point.
    slope = Q(97, 100)
    assert 620 + slope*7*Q(DX)*Q(SPEED) - 1 > max(targets)
    for k in range(7):
        distance = k*Q(SPEED) + k*(k-1)//2
        x, z = distance*Q(DX), distance*Q(DZ)

        def box(points):
            lo_x, hi_x = min(points), max(points)
            lo_z, hi_z = min(points.values()), max(points.values())
            return ((Q(lo_x)-x-1, Q(hi_x)-slope*x+1),
                    (Q(lo_z)-slope*z-1, Q(hi_z)-z+1))

        # The exact-speed controller position also works if granted the
        # facing and a small positive Z correction. Enclose all 1247
        # successful Z substitutions at this X in a single rectangle.
        rx, rz = Q(1811.275390625), Q(-5658.0029296875)
        extra = {rx: rz+Q(1859,2048), rx+Q(1,2048): rz+Q(3105,2048)}
        assert not list(WALLS["candidates"](outward, *box(extra)))
        possible = {i: outward[i] for i in WALLS["candidates"](outward, *box(targets))}
        good = {}
        for tx, tz in targets.items():
            ids = sorted(WALLS["candidates"](possible, *box({tx: tz})))
            if ids:
                good[tx] = ids
        if k == 2:
            assert list(good) == list(range(1759, 1777))
            assert all(ids == [1041, 1045] for ids in good.values())
            shortlist = good
        else:
            assert not good, (k, good)
    print("Coarse screen: only 1041 or 1045 two updates earlier, X 1759 through 1776")
    print("No departure for the 1247 assisted Z offsets under the coarse assumptions")
    return shortlist


def floors(path):
    # Include static floors of the assumed grade whose vertex height
    # interval intersects [-3000,-1400]. This separates the road from
    # the course high above it and the death floor below. Do not require
    # the game to choose the first available floor or match its height.
    for line in path.read_text().splitlines():
        fields = line.split()
        normal_y = float(fields[2])
        if .97 <= normal_y <= 1:
            assert f32(normal_y) == normal_y
            vertices = [tuple(map(int, fields[k:k+3])) for k in (5, 8, 11)]
            if min(p[1] for p in vertices) <= -1400 and max(p[1] for p in vertices) >= -3000:
                yield normal_y, vertices


def contains(vertices, x, z):
    x, z = int(x), int(z)
    return all((x-a)*(r-c) - (z-c)*(p-a) >= 0
               for (a, _, c), (p, _, r) in zip(vertices, vertices[1:] + vertices[:1]))


def undo_add(end, delta, ulp):
    # Throughout each axis interval all binary32 values have the same
    # spacing. A predecessor must be within half a step of end - delta.
    # Test both neighbors to include ties that round to even.
    center = f32(end-delta)
    for start in (center-ulp, center, center+ulp):
        if f32(start+delta) == end:
            yield start


def reverse(point, ground):
    # For the shortlisted points and upper controls, the maximum 8
    # displacements stay strictly inside the X and Z binades used below.
    x, z = point
    assert 1024 < x-2*(SPEED+1)*DX-1 < x < 2048
    assert -8192 < z < z-2*(SPEED+1)*DZ+1 < -4096
    assert f32(x) == x and f32(z) == z
    states = {point}
    for quarter in range(8):
        speed = SPEED + quarter//4
        vx, vz = f32(speed*DX), f32(speed*DZ)
        previous = set()
        for x, z in states:
            for ny, vertices in ground:
                # Restrict only by projected floor membership at the
                # unpushed start of this quarter. Reverse both rounded
                # component additions with the same floor normal.
                xs = undo_add(x, f32(ny*(vx/4)), 2**-13)
                for px in xs:
                    for pz in undo_add(z, f32(ny*(vz/4)), 2**-11):
                        if contains(vertices, px, pz):
                            previous.add((px, pz))
        states = previous
    return states


def residual(wall, position):
    (nx, ny, nz, offset), _ = wall
    assert ny == 0
    x, z = position
    return abs(nx*Q(x) + nz*Q(z) + offset - 50)


def exact(walls, ground, targets, shortlist):
    # Extra premise for the narrower check: at departure the real plane
    # distance evaluated on the stored coefficients is 50 +/- .01.
    misses = []
    no_path = []
    for x, ids in shortlist.items():
        previous = reverse((x, targets[x]), ground)
        if not previous:
            no_path.append(x)
        for p in previous:
            for i in ids:
                misses.append((residual(walls[i], p), x, i, p))
    gap, x, i, p = min(misses)
    assert gap > Q(79, 1000) > Q(1, 100)
    assert x == 1769 and no_path == [1765]
    print("No predecessor even without the plane check:", no_path)
    print("Closest integer target", (x, targets[x]), "departure", p,
          "wall", i, "absolute plane error", float(gap))


def control(directory, route, trial, time, tick, walls, ground):
    with (HERE.parent / directory / "observations.csv").open(newline="") as source:
        rows = {int(r[time]): r for r in csv.DictReader(source)
                if r["route"] == route and r["trial"] == trial}
    first, last = rows[tick], rows[tick+2]
    for row, speed in ((first, SPEED+2), (last, SPEED)):
        assert float(row["speed"]) == -speed and int(row["yaw"]) == -7554
        assert float(row["vx"]) == f32(speed*DX)
        assert float(row["vz"]) == f32(speed*DZ)
    assert first["walls"].split()[-1] == "1041"
    target = float(last["x"]), float(last["z"])
    departure = float(first["x"]), float(first["z"])
    assert departure in reverse(target, ground)
    gap = residual(walls[1041], departure)
    assert gap < Q(1, 1000)
    print(directory, target, "reconstructs", departure, "absolute plane error", float(gap))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("surfaces", type=Path, help="local JP surface dump from late-1042/search")
    path = parser.parse_args().surfaces
    with (HERE / "finishes.csv").open(newline="") as source:
        targets = {int(r["start_x"]): float(r["start_z"])
                   for r in csv.DictReader(source) if r["A"] == "1"}
    assert list(targets) == list(range(1686, 1941))
    walls = WALLS["normals"](path)
    ground = list(floors(path))
    shortlist = coarse(walls, targets)
    exact(walls, ground, targets, shortlist)
    control("incoming-1189", "upper", "prepared", "step", 21, walls, ground)
    control("feed-1041", "approach", "both", "sample", 3695, walls, ground)


if __name__ == "__main__":
    main()
