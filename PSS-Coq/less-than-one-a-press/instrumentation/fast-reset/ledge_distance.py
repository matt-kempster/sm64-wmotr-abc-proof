"""How much horizontal motion does a two-support drop actually need?

Run at the PSS project root after ledge_cells.py. No input states are used.
The named sides refer to the last support, not the later destination rail.
"""
import argparse
import csv
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
import ledge_cells as lc


def table(path, r):
    data = np.loadtxt(path, delimiter=",", skiprows=1, ndmin=2)
    radius, x, z, u, v, lo, hi = data.T
    assert np.all(radius == r) and np.all(lo <= hi)
    assert np.all(np.maximum(abs(u-x), abs(v-z)) <= r)
    assert np.all((x < 0) & (z < 0) & (u < 0) & (v < 0))
    # A negative integer index i covers (i-1,i]. Two distinct cells
    # separated by d have actual distance strictly greater than d-1.
    dx, dz = np.maximum(abs(u-x)-1, 0), np.maximum(abs(v-z)-1, 0)
    d2 = dx*dx + dz*dz
    if r == 39:
        expected = Path(__file__).with_name("ledge_support39.csv")
        assert path.read_text() == expected.read_text()
        assert np.all(u-x == 39) and np.all((v-z >= 37) & (v-z <= 39))
    print("radius,side,pairs,minimum_y,lower_bound_squared")
    for side, mask in (("west", x <= -6450), ("east", x > -6450),
                       ("up to west record", lo <= -3906.934),
                       ("up to east record", lo <= -3940.9958)):
        if mask.any():
            print(r, side, int(mask.sum()), lo[mask].min(), int(d2[mask].min()), sep=",")
        else:
            print(r, side, 0, "", "", sep=",")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--high", action="store_true", help="relax both earlier supports to -3737")
    parser.add_argument("--poll", action="store_true", help="also allow a reversed wall order on the drop")
    parser.add_argument("--radius", type=int, choices=range(1,51), nargs="+")
    args = parser.parse_args()
    mesh = lc.read_mesh()
    x0,x1,z0,z1 = lc.bounds(mesh)
    scan = x0-450,x1+450,z0-450,z1+450
    bound = lc.HIGH if args.high else lc.BOUND
    print("Both support heights at most", bound, "in", scan)
    levels, near, low = lc.floors(mesh,scan,bound)
    Path("build").mkdir(exist_ok=True)
    with TemporaryDirectory(dir="build") as root:
        for r in args.radius or ([26,38] if args.high else [38,39,40,45,46,50]):
            # A poll requires the actual two ordered contacts from B.
            # ledge_poll.py checks those directly, without a large relaxed CSV.
            path = None if args.high or args.poll else Path(root)/"pairs.csv"
            print("Radius",r)
            lc.predecessors(mesh,scan,levels,near,low,r,path,bound,args.poll)
            if path:
                with path.open() as file:
                    rows = csv.reader(file)
                    next(rows)
                    if next(rows,None) is not None:
                        table(path,r)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
