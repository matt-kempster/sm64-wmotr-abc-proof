"""Conditional reverse check for the supplied state in alternative.py.

Use the movement, floor, query and rounding assumptions in reverse.py.
Check the 30480 speed interval shifted by four units at the earlier point.
This does not assume that every speed in the shifted interval gives a pickup.
The computation is outside Rocq and only tests the last six ground quarters.
"""
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
R = runpy.run_path(str(HERE / "reverse.py"))
F, f32, undo = R["F"], R["f32"], R["undo"]
DX, DZ = R["R"]["PRIOR"]["dyaw"](-20519, 1)
TARGET = (1825.4600830078125, -4886.7060546875)
SLOW, FAST = 318.6961669921875, 318.835052490234375


def local_floors(x, X, z, Z):
    for i, (eq, vs) in R["GROUND"].items():
        if max(v[0] for v in vs) < x or min(v[0] for v in vs) > X:
            continue
        if max(v[2] for v in vs) < z or min(v[2] for v in vs) > Z:
            continue
        yield i, eq, vs


# The previous coordinate increases in both axes by at most 80. Use
# closed integer ranges including every possible truncated floor probe.
FLOORS = list(local_floors(1800, 2350, -4900, -4630))


def previous(p, speed):
    x, z = p
    assert 1800 <= x <= 2270 and -4900 <= z <= -4710
    vx, vz = f32(DX*speed), f32(DZ*speed)
    assert -319 < vx < 0 and -319 < vz < 0
    return {old for _, (_, h, _, _), vs in FLOORS
            for old in product(undo(x, f32(vx*h/4)), undo(z, f32(vz*h/4)))
            if R["contains"](vs, *old)}


def exclude_contact(q, radius, box):
    # At four quarters back a last hit could be a pre-movement
    # correction or the final quarter of the previous update. At five
    # quarters back it could only be the third quarter of that update.
    assert q in (4, 5) and (q == 5 or radius == 50)
    x, X, z, Z, y, Y = box
    if radius == 50:
        # A quarter's lower query immediately before this upper one
        # would have to hit 30 units lower. No compatible hits survive.
        for _, _, earlier in R["last_queries"](box[:4], (24,)):
            assert earlier[4] > Y - 30 + F(1,10)
    # The base Y is from the floor of the preceding quarter. For a
    # pre-movement upper hit this is the floor at the input center.
    # Otherwise widen by 80 on each axis to allow any incoming yaw.
    assert (FAST + 1)/4 < 79.99
    assert 2134 < x-80 and X+80 < 2369 and -4851 < z-80 and Z+80 < -4650
    offset = 30 if radius == 24 else 60
    assert -2160 < y-offset-1 and Y-offset+1 < -2100
    for _, (a, b, c, d), _ in local_floors(2134, 2369, -4851, -4650):
        heights = [-(a*u+c*v+d)/b for u,v in product((2134,2369), (-4851,-4650))]
        # Allow an extra unit for rounding compared with the plane.
        assert max(heights)+1 < -2160 or min(heights)-1 > -2100


def check():
    # Binary32 spacing in [256,512) is 1/32768. Keep speed coupled
    # to each position through every inverse update.
    states = {(TARGET, n) for n in range(int(SLOW*32768), int(FAST*32768)+1)}
    drops = []
    for q in range(6):
        points = {p for p, _ in states}
        xs, zs = zip(*points)
        box = tuple(map(F, (min(xs), max(xs), min(zs), max(zs))))
        hits = list(R["last_queries"](box))
        print(q, "positions", len(points), "position/speed pairs", len(states),
              "possible last hits", [(r, ids) for r, ids, _ in hits])
        for radius, ids, bounds in hits:
            assert ids == (1185, 1186)
            exclude_contact(q, radius, bounds)
        if q == 3:
            # The exact lower endpoint cannot reverse across X=2048.
            p, = [p for p, n in states if n == SLOW*32768]
            assert p == (2044.82373046875, -4794.658203125)
            assert not previous(p, SLOW)
            inc = f32(f32(DX*SLOW)*R["GROUND"][1621][0][1]/4)
            hi = f32(p[0]-inc)
            lo = hi - 2**-12
            assert 2048 < lo < hi < 4096 and f32(lo+inc) < p[0] < f32(hi+inc)
            print("lower endpoint X between", f32(lo+inc), "and", f32(hi+inc))
        if q == 4:
            assert len(states) == 686
        old = set()
        for p, n in states:
            for a in previous(p, n/32768 + q//4):
                if q == 5:
                    i, before = R["floor"](a)
                    j, after = R["floor"](p)
                    assert (i, j) == (1180, 1621) and before > f32(after + 100)
                    drops.append(before-after)
                old.add((a, n))
        states = old
    assert len(states) == 685
    print(len(states), "position/speed pairs over", len({n for _, n in states}), "speeds")
    print("1180 to 1621 requires a drop between", min(drops), "and", max(drops))


if __name__ == "__main__":
    check()
