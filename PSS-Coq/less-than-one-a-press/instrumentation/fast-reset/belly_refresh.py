"""Compose a complete grounded update near the eight rails, including the poll.

Keep the original snapped height through the first two pairs of wall calls.
Forget velocity and facing between quarters. At every new snap grant any
eligible nonrail floor in the height band, ignoring search priority.
Limit the INITIAL support to CORE. Check for escapes from the larger storage
box and height band at each step, including direct rail entries and drops.
"""
import argparse
import csv
from pathlib import Path

import numpy as np

import ledge_cells as lc
import belly_speed
from belly_outside import BOX, CORE, F, supports, apply_pass, expand, drop


ROADS = (1389, *range(1404, 1431), 1585)


def floor_checks(mesh, shape):
    # If the lookup is at least LOW, a missing static floor cannot cause a
    # display-position fallback. Both bottom triangles must be in the map.
    covered = np.zeros(shape, dtype=bool)
    for i in lc.DEATH:
        for s, inside, h in lc.patch(mesh[i], *BOX):
            covered[s] |= inside & (h < lc.LOW)
    assert covered.all()
    # Any ordinary, in-band road that can supply a poll or grounded
    # snap in this box satisfies the dry slide threshold. Inspect other
    # triangles and out-of-band portions directly on each query.
    special = []
    for i, face in mesh.items():
        if face[1] <= .01 or i in lc.DEATH:
            continue
        for s, inside, h in lc.patch(face, *BOX):
            if i in ROADS:
                assert face[1] < F(.9998477)
                inside &= (h < lc.LOW) | (h > lc.HIGH)
            if inside.any():
                special.append((i, s, inside, h))
    return special


def check(special, levels, bottom, top):
    # A necessary +78 query, allowing a small error at equality. The
    # truncation of the upper endpoint maximizes the query height.
    pairs = {}
    for i, s, inside, h in special:
        ok = inside & (bottom[s] <= top[s]) & (np.trunc(top[s]) >= h-F(78.001))
        n = np.count_nonzero(ok & (h >= bottom[s]-F(101)))
        if n:
            pairs[i] = n
    print("Rail or other exceptional support pairs", pairs, flush=True)
    return sum(pairs.values()), len(drop(BOX, levels, bottom, top))


def window_chain(mesh, levels, special, lo, hi, count, growth, kick=False):
    """Propagate all controller windows with independent bounded moves.

    Stop at the first update which may leave CORE. No controller checkpoint
    is loaded or edited. Only the controller-observed coordinate cells seed
    the initial hull, and every later support is recalculated from the mesh.
    """
    belly_speed.next_slide()
    belly_speed.growth()
    belly_speed.check_starts()
    data = Path(__file__).with_name("belly_inputs_windows.csv")
    a, b = np.full_like(lo, np.inf), np.full_like(hi, -np.inf)
    with data.open(newline="") as file:
        rows = list(csv.DictReader(file))
    assert len(rows) == 70
    for row in rows:
        x, y, z = (float(row[k]) for k in ("x","y","z"))
        i, j = int(x)-BOX[0], int(z)-BOX[2]
        assert lo[i,j] <= y <= hi[i,j] and y == F(y)
        a[i,j], b[i,j] = min(a[i,j],y), max(b[i,j],y)
    groups = list(lc.regions(mesh, BOX))
    print("Initial window cells", np.count_nonzero(a<=b), flush=True)
    for n in range(1, count+1):
        r = belly_speed.radius(n, kick) if growth else 26
        for k in range(5):
            if k == 0:
                a,b = apply_pass(mesh, BOX, a,b, 50,60, groups)
                a,b = apply_pass(mesh, BOX, a,b, 24,30, groups)
            else:
                a,b = expand(a,b,r)
                a,b = apply_pass(mesh, BOX, a,b, 24,30, groups)
                a,b = apply_pass(mesh, BOX, a,b, 50,60, groups)
            assert check(special, levels, a,b) == (0,0), (n,k)
            if k:
                a,b = snap(lo,hi,a,b)
        x,z = np.nonzero(a <= b)
        x, z = x+BOX[0], z+BOX[2]
        outside = (x<CORE[0]) | (x>CORE[1]) | (z<CORE[2]) | (z>CORE[3])
        print("Update", n, "radius", r, "X", x.min(), x.max(), "Z", z.min(), z.max(),
              "highest gain", float(b.max())+4587, "outside", outside.sum(), flush=True)
        if outside.any():
            break


def snap(lo, hi, a, b):
    # +78 on truncated Y, and no drop >100. Both are widened.
    a, b = np.maximum(lo, a-F(101)), np.minimum(hi, b+F(80))
    absent = a > b
    a[absent], b[absent] = np.inf, -np.inf
    return a,b


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--move", type=int, nargs="+", default=[26, 44, 45])
    parser.add_argument("--quarters", type=int, choices=range(1, 5), default=4)
    parser.add_argument("--start-gain", type=float, default=709.0855,
                        help="limit only the initial support, relative to Y -4587")
    parser.add_argument("--require-empty", action="store_true")
    parser.add_argument("--windows", type=int, metavar="N",
                        help="instead follow the 70 controller arrivals for up to N updates at 26")
    parser.add_argument("--growth", action="store_true", help="use controller speed bounds in --windows")
    parser.add_argument("--kick", action="store_true",
                        help="also bound the -48 kick-wall speed replacement before any slide update")
    args = parser.parse_args()
    if args.kick and not args.growth:
        parser.error("Use --kick with --growth and --windows N")
    if args.growth and not args.windows:
        parser.error("Use --growth with --windows N")
    if min(args.move) < 0 or max(args.move) > 60:
        parser.error("Use move in 0..60")
    mesh = lc.read_mesh()
    if not 415 <= args.start_gain <= 850:
        parser.error("Start must be within the support band")
    print("Options", vars(args), "initial region", CORE, flush=True)
    levels, hi, lo = lc.floors(mesh, BOX, lc.HIGH)
    levels[1].clear()
    special = floor_checks(mesh, lo.shape)
    if args.windows is not None:
        if args.windows < 1:
            parser.error("Window count must be positive")
        return window_chain(mesh, levels, special, lo, hi, args.windows, args.growth, args.kick)
    lower, upper = supports(mesh, BOX, lo.copy(), hi.copy(), order="none", bound=lc.HIGH)
    np.minimum(upper, F(args.start_gain-4587), out=upper)
    absent = lower > upper
    lower[absent], upper[absent] = np.inf, -np.inf
    print("Initial supports", np.count_nonzero(~absent), "highest Y", float(upper.max()))
    print("Poll at unchanged Y", flush=True)
    start, end = apply_pass(mesh, BOX, lower, upper, 50, 60)
    del lower, upper
    start, end = apply_pass(mesh, BOX, start, end, 24, 30)
    tests = [check(special, levels, start, end)]
    for move in args.move:
        a, b = start, end
        for k in range(1, args.quarters+1):
            print("Intended radius", move, "quarter", k, flush=True)
            a, b = expand(a, b, move)
            a, b = apply_pass(mesh, BOX, a, b, 24, 30)
            a, b = apply_pass(mesh, BOX, a, b, 50, 60)
            tests.append(check(special, levels, a, b))
            a,b = snap(lo,hi,a,b)
            print("Highest next support in band", float(b.max())+4587, flush=True)
    if args.require_empty:
        assert not any(n or drops for n, drops in tests), tests


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
