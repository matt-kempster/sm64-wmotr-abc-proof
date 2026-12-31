"""The first uphill approach to 1067 after leaving 783, in JP PSS.

Use only the window warp and controller history for the witness. Independently
enclose velocities through four ordinary slide updates, up to the first new
reflection. Check the number of possible uphill reflections afterwards.
This is a conditional calculator check, not an execution proof.
"""
import csv
from fractions import Fraction as F
from math import ceil, floor, sqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from climb_continuous import HERE, read_csv, start, tick, verify_stream
from first_ascent import single
from glance_interval import MAX, advance, after_reflection, no_return


def span(lo, hi):
    return F(lo), F(hi)


# The same stored velocity box as glance_interval.from_783.
START = span(".07", ".111"), span("-4", "-3.998")
# Enclose both JP impulses from geometry() before the error allowance.
# The X impulse on 1412 is about -.276311, so use -.277 below.
GX, GZ = span("-.277", "-.207"), span("1.10", "1.47")
# ClimbLimit.update allows these coefficients, varying independently.
T, R, LOSS = span("-.05001", ".05001"), span(".998", "1.002"), span(".95", "1.001")
ERR = span("-.001", ".001")
INDEX_ERR = F(".51")  # Same allowance as climb_lock for the rounded index.
UNIT = 1_000_000


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def mul(a, b):
    values = [x*y for x in a for y in b]
    return F(floor(min(values)*UNIT), UNIT), F(ceil(max(values)*UNIT), UNIT)


def step(x, z):
    u = add(x, mul(z, T))
    # Negative T has the same interval as T. The updated X enters Z.
    v = add(z, mul(u, T))
    def adjust(a, g):
        return mul(LOSS, add(mul(R, a), add(g, ERR)))
    return adjust(u, GX), adjust(v, GZ)


def inside(interval, value):
    return interval[0] <= F(value) <= interval[1]


def entries(g, surfaces):
    pads = read_csv(Path("build/climb-continuous.csv"))
    verify_stream(pads)
    for n, pad in pads.items():
        tick(g, pad)
        if n == 6698:
            assert surfaces[g.read("gMarioState.wall")] == 783
            assert surfaces[g.read("gMarioState.floor")] == 1409
            assert inside(START[0], g.read("gMarioState.slideVelX"))
            assert inside(START[1], g.read("gMarioState.slideVelZ"))
        if n == 6699:
            assert surfaces[g.read("gMarioState.wall")] == 1067
            break
    # The earlier independent stick scan at 6698 also falls in this box
    # for every recorded case that ends the update on wall 783.
    with (HERE / "first1067.csv").open(newline="") as f:
        rows = [r for r in csv.DictReader(f)
                if r["sample"] == "6698" and r["final"] == "783"]
    assert sum(int(r["pairs"]) for r in rows) == 6395
    for row in rows:
        for axis, bounds in zip("xz", START):
            assert all(inside(bounds, row[side + "_" + axis]) for side in ("min", "max"))


def geometry(g):
    table = [g.read(f"gArctanTable[{i}]") for i in range(1025)]
    assert table[0] == 0 and table[-1] == 8192 and table == sorted(table)
    # Static triangles below the first omitted command. For all three
    # normals X is negative. Use the JP direction table and binary32
    # steps of the slope calculation (see ClimbBarrier.push).
    for face in (1409, 1412, 1067):
        normal = g.read(f"sSurfacePool[{face - 683}].normal")
        x, z = normal["x"], normal["z"]
        assert x < 0
        if face == 1067:
            assert x < z < 0
            a, b, c = [g.read(f"sSurfacePool[{face - 683}].vertex{i}")
                       for i in (1, 2, 3)]
            assert (a[0], a[2]) == (b[0], b[2])
            assert (c[0]-a[0], c[2]-a[2]) == (137, -563)
            wall = -16384 - table[int(single(single(z/x)*1024 + .5))]
            assert wall == -18872
            return table, (wall - 16384) % 65536
        assert 0 < -x < z
        angle = -table[int(single(single(-x/z)*1024 + .5))]
        length = single(sqrt(single(single(x*x) + single(z*z))))
        gain = single(10*length)
        for offset, bounds in ((0, GX), (16384, GZ)):
            k = ((angle + offset) % 65536) // 16
            impulse = single(gain * g.read(f"gSineTable[{k}]"))
            assert inside(bounds, impulse), (face, offset, impulse)
            if offset == 0:
                ax = F(impulse)
            else:
                az = F(impulse)
        # Check the combined slope along 1067 and across it. The older
        # diagnostic corner samples do not enclose the X term on 1412.
        norm2 = 137**2 + 563**2
        u, w = 137*ax - 563*az, 563*ax + 137*az
        assert u < 0 and u*u > F("1.117")**2 * norm2
        assert w > 0 and F(".055")**2 * norm2 < w*w < F(".085")**2 * norm2


def count_reflections():
    """Extend glance_interval to one or more missed beats before 1067.

    U points uphill along 1067, W into it. Only uninterrupted positive
    U is considered. Preserve the projection, clearance and error
    assumptions of glance_interval throughout the two reflections.
    """
    p, r = F(".236439"), F(".971647")
    norm2 = 137**2 + 563**2
    assert p*p*norm2 < 137**2 and r*r*norm2 > 563**2

    # With U>0 and X<=0, W/length is at most -137/sqrt(norm2).
    # For X>0 use the ratio cap proved in check(). The four-speed
    # reflection reverses W and has up to .03 projected error.
    cap = F(".057")
    assert p > r*cap
    assert 16*(p-r*cap)**2 > F(".72")**2 * (1+cap**2)
    assert F(".72") - F(".03") == F(".69")
    # Split at W=1.45, retaining the joint speed bound. In each branch
    # test every possible delay to the next reflection while U>0.
    for init in (("3.95", ".69", "1.45"), ("3.74", "1.45", "4.001")):
        state = tuple(map(F, init))
        assert state[0]**2 + state[1]**2 >= MAX**2
        minimum = None
        for delay in range(1, 6):
            state = advance(*state)
            if state[0] <= 0:
                break
            stop, margin = no_return(after_reflection(*state[:2]))
            assert stop <= 5 and margin > F(".005")
            remaining = margin - F(".005")
            minimum = remaining if minimum is None else min(minimum, remaining)
        assert state[0] <= 0
        print("First W", init[1:], "last possible second reflection +", delay-1,
              "third excluded, clearance at least", minimum)


def check():
    g, surfaces = start()
    table, tangent = geometry(g)
    entries(g, surfaces)
    assert tangent == 30280 and table.index(32768 - tangent) == 249
    x, z = START
    for i in range(1, 5):
        x, z = step(x, z)
        print(i, "X,Z bounds in millionths", tuple(int(v*UNIT) for v in (*x, *z)))
        if i <= 2:
            # In the eastward half of the uphill cone yaw = 32768 - atan.
            # Nonpositive X already excludes the target in that quadrant.
            assert 0 < x[1] < -z[1]
            ratio = x[1] / -z[1]
            index = floor(1024*ratio + INDEX_ERR)
            yaw = 32768 - table[index]
            print("Max index", index, "minimum eastward yaw", yaw, "gap", yaw - tangent)
            assert ratio < F(".057") and yaw >= 32178 > tangent
        elif i == 3:
            assert x[1] < 0
        else:
            assert z[0] > 0 and x[1] < 0
    count_reflections()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check()
