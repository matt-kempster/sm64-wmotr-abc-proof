"""Can an ordinary step reach the drop cells with a short intended move?

Retain the two prior supports of ledge_cells, then enclose every intended
point near the last one. Join both wall calls in normal ground-step order.
"""
import argparse
from functools import partial

import numpy as np
from scipy.ndimage import maximum_filter, minimum_filter

import ledge_cells as lc
from ledge_poll import passes, wall_edges


def check(mesh,box,radius,sl,sh,first,last,*,radii):
    x0,x1,z0,z1 = box
    # Give each intended point the entire range of heights from its
    # neighboring supports. The movement is measured from the last snap.
    move = max(radii)
    lo = minimum_filter(sl,size=2*move+1,mode="constant",cval=np.inf)
    hi = maximum_filter(sh,size=2*move+1,mode="constant",cval=-np.inf)
    i,j = np.nonzero(lo<=hi)
    assert min(i.min(),j.min(),x1-x0-i.max(),z1-z0-j.max())>0
    inputs = [(int(x+x0),int(z+z0)) for x,z in zip(i,j)]
    print("Intended cells",len(inputs))
    lower = wall_edges(mesh,box,inputs,24,30)
    mid_cells = set()
    for p,left,right in zip(inputs,lo[i,j],hi[i,j]):
        for mid,_,_ in passes(p,left,right,lower):
            mid_cells.add(mid)
    print("Intermediate cells",len(mid_cells))
    upper = wall_edges(mesh,box,mid_cells,50,60)
    for r in radii:
        finish(x0,x1,z0,z1,sl,sh,first,last,r,lower,upper)


def finish(x0,x1,z0,z1,sl,sh,first,last,move,lower,upper):
    lo = minimum_filter(sl,size=2*move+1,mode="constant",cval=np.inf)
    hi = maximum_filter(sh,size=2*move+1,mode="constant",cval=-np.inf)
    i,j = np.nonzero(lo<=hi)
    inputs = [(int(x+x0),int(z+z0)) for x,z in zip(i,j)]
    results = set()
    for p,left,right in zip(inputs,lo[i,j],hi[i,j]):
        for mid,a,b in passes(p,left,right,lower):
            for (x,z),c,d in passes(mid,a,b,upper):
                if not (x0<=x<=x1 and z0<=z<=z1):
                    continue
                low = max(c,first[x-x0,z-z0])
                high = min(d,last[x-x0,z-z0])
                if low<=high:
                    results.add((int(x),int(z)))
    west = sum(x<=-6200 for x,z in results)
    print("Radius, inputs, west drops, east drops",move,len(inputs),west,len(results)-west,flush=True)
    if results:
        print("Extremes",[(min(v),max(v)) for v in zip(*results)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--move",nargs="+",type=int,choices=range(1,51),default=[26])
    args = parser.parse_args()
    mesh = lc.read_mesh()
    x0,x1,z0,z1 = lc.bounds(mesh)
    box = x0-450,x1+450,z0-450,z1+450
    levels,near,low = lc.floors(mesh,box)
    print("Corrected radius 50, intended radius",args.move)
    lc.predecessors(mesh,box,levels,near,low,50,join=partial(check,radii=args.move))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
