"""Drops near the charging rails, with no bound on either wall push.

Use generated JP and US PSS geometry. All quantities are intervals over
integer lookup cells, not inserted controller states. Compare ledge_cells.py
for the vertical and multiple-contact envelopes shared between the scans.
"""
import argparse
import csv

import numpy as np
from scipy.ndimage import maximum_filter, minimum_filter

import ledge_cells as lc

# Support within at least 462 cells of any of the possible grab feet.
# The larger box is storage. Assert, rather than assume, all outputs fit.
CORE = (-7484, -5087, -4330, -1265)
BOX = (-7720, -4860, -4570, -990)
F = np.float32


def apply_pass(mesh, box, low, high, radius, offset, groups=None):
    """Propagate Y intervals at all cells through one ordered wall call.

    Repeated destinations use the outer hull of every arriving interval.
    Coordinates within a cell are free again after each collision call.
    Rounding interval endpoints to binary32 preserves every binary32 Y.
    """
    xmin,xmax,zmin,zmax = box
    assert low.shape == high.shape == (xmax-xmin+1,zmax-zmin+1)
    assert low.dtype == high.dtype == F
    assert low.min() >= lc.LOW and high.max() <= lc.HIGH
    possible = low <= high
    bottom,top = np.full_like(low,np.inf),np.full_like(high,-np.inf)
    displacement = [0,0]
    cells = int(possible.sum())
    contacts = 0
    if groups is None:
        groups = lc.regions(mesh,box)
    for group,x,z in groups:
        local = (x>=xmin)&(x<=xmax)&(z>=zmin)&(z<=zmax)
        x,z = x[local],z[local]
        used = possible[x-xmin,z-zmin]
        x,z = x[used], z[used]
        if not len(x):
            continue
        i,j = x-xmin,z-zmin
        for wall in group:
            _,_,lower,upper = lc.vertical(mesh[wall],x,z,radius)
            force = (lower-offset<=low[i,j]) & (high[i,j]<=upper-offset)
            possible[i[force],j[force]] = False
        for hits,px,pz,a,b,xa,xb,za,zb in lc.correction(mesh,group,x,z,radius,offset,False):
            a = np.maximum(a,low[px-xmin,pz-zmin])
            b = np.minimum(b,high[px-xmin,pz-zmin])
            keep = a<=b
            for wall in group:
                if wall in hits:
                    nx,_,nz,k,_ = mesh[wall]
                    dot = (px-.5)*nx + (pz-.5)*nz + k
                    keep &= np.abs(dot) <= radius+.5*(abs(nx)+abs(nz))+.004
                else:
                    _,_,lower,upper = lc.vertical(mesh[wall],px,pz,radius)
                    keep &= ~((lower-offset<=a)&(b<=upper-offset))
            if not keep.any():
                continue
            contacts = max(contacts,len(hits))
            for u,m in lc.indices(xa,xb):
                for v,n in lc.indices(za,zb):
                    ok = keep & m & n
                    if ok.any():
                        q,r = u[ok],v[ok]
                        assert xmin<=q.min() and q.max()<=xmax
                        assert zmin<=r.min() and r.max()<=zmax
                        displacement[0] = max(displacement[0],int(np.max(abs(q-px[ok]))))
                        displacement[1] = max(displacement[1],int(np.max(abs(r-pz[ok]))))
                        dst = (q-xmin,r-zmin)
                        np.minimum.at(bottom,dst,a[ok])
                        np.maximum.at(top,dst,b[ok])
    np.minimum(bottom,low,out=bottom,where=possible)
    np.maximum(top,high,out=top,where=possible)
    print("Pass",radius,"cells",cells,"->",np.count_nonzero(bottom<=top),
          "max simultaneous",contacts,"max axis correction",displacement,flush=True)
    return bottom,top


def expand(low, high, r):
    """Allow arbitrary integer cell movement of r on each axis."""
    i,j = np.nonzero(low<=high)
    assert min(i.min(),j.min(),low.shape[0]-1-i.max(),low.shape[1]-1-j.max())>=r
    return (minimum_filter(low,size=2*r+1,mode="constant",cval=np.inf),
            maximum_filter(high,size=2*r+1,mode="constant",cval=-np.inf))


def supports(mesh,box,low,high,*,order="either",prior=0,bound=lc.BOUND):
    """Possible last snapped support B. No travel bound from A unless prior>0."""
    if order!="none":
        # A floor must pass the truncated Y / +78 test. If old Y were
        # more than 100 above the floor the quarter would not snap to it.
        a,b = low-F(80),np.minimum(high+F(101),F(bound))
        if prior:
            l = minimum_filter(low,size=2*prior+1,mode="constant",cval=np.inf)
            h = maximum_filter(high,size=2*prior+1,mode="constant",cval=-np.inf)
            a,b = np.maximum(a,l),np.minimum(b,h)
    core = np.zeros_like(low,dtype=bool)
    x0,_,z0,_ = box
    core[CORE[0]-x0:CORE[1]-x0+1,CORE[2]-z0:CORE[3]-z0+1] = True
    low[~core],high[~core] = np.inf,-np.inf
    assert low.min() >= lc.LOW and high.max() <= bound
    if order!="none":
        a[~core],b[~core] = np.inf,-np.inf
        assert a.min() >= lc.LOW and b.max() <= lc.HIGH
        ok = lc.wall_support(mesh,box,a,b,reverse=(order=="either"))
        low[~ok],high[~ok] = np.inf,-np.inf
    print("Possible last supports",np.count_nonzero(low<=high),flush=True)
    return low,high


def snapped(mesh,box,low,high,prior,order):
    """Forward image of the earlier support after a bounded intended step.

    Allow full X and Z freedom within each cell, all wall corrections, and
    any eligible nonrail static support at the new cell even if a different
    one would win. The first and second supports are in CORE.
    """
    old_a,old_b = (low,high) if order=="poll" else expand(low,high,prior)
    if order=="poll":
        a,b = apply_pass(mesh,box,old_a,old_b,50,60)
        a,b = apply_pass(mesh,box,a,b,24,30)
        # A poll alone never moves Y. Here require alignment at B.
        a,b = np.maximum(a,low),np.minimum(b,high)
    else:
        a,b = apply_pass(mesh,box,old_a,old_b,24,30)
        a,b = apply_pass(mesh,box,a,b,50,60)
        # The snap to B is not allowed if old Y is >100 above its new
        # floor or too far below it for the +78 query. Add rounding room.
        a,b = np.maximum(a-F(101),low),np.minimum(b+F(80),high)
    print("Possible second supports",np.count_nonzero(a<=b),flush=True)
    absent = a>b
    a[absent] = np.inf
    b[absent] = -np.inf
    return a,b


def drop(box,levels,low,high):
    rows = []
    count = 0
    candidates = [[],[]]
    for record in levels[0]:
        # Keep every first winning floor that can give a >100 drop.
        a = np.maximum(low,record['y']+F(99.999))
        b = np.minimum(high,record['hi'])
        p,q = np.nonzero((record['id']!=0)&(a<=b))
        if p.size:
            x,z = p+box[0],q+box[2]
            print("Drop cells",p.size,"X",x.min(),x.max(),"Z",z.min(),z.max(),
                  "Y",a[p,q].min(),b[p,q].max(),"floors",np.unique(record['id'][p,q]),
                  "west",np.sum(x<=-6200),flush=True)
            count += len(x)
            rows.extend(zip(map(int,x),map(int,z),map(int,record["id"][p,q]),
                            map(float,a[p,q]),map(float,b[p,q])))
            for side,m in enumerate((x<=-6200,x>-6200)):
                if m.any():
                    candidates[side].append((x[m],z[m],a[p[m],q[m]],b[p[m],q[m]]))
    print("Total drop cell / floor pairs",count,flush=True)
    for side,groups in zip(("west","east"),candidates):
        if not groups:
            continue
        data = [np.concatenate(fields) for fields in zip(*groups)]
        x,z,a,b = data
        print(side,"count",len(x),"min/max X Z and Y bounds",int(x.min()),int(x.max()),
              int(z.min()),int(z.max()),float(a.min()),float(b.max()),flush=True)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv",help="write all passing drop cells and their possible preceding Y intervals")
    parser.add_argument("--move",type=int,nargs="+",default=[26])
    parser.add_argument("--order",choices=["ground","either","none"],default="either")
    parser.add_argument("--prior",type=int,default=0)
    parser.add_argument("--first",choices=["ground","poll"])
    parser.add_argument("--high",action="store_true")
    args = parser.parse_args()
    if args.prior<0 or min(args.move)<0:
        parser.error("intended radii must be nonnegative")
    print("Options",vars(args),flush=True)
    mesh = lc.read_mesh()
    bound = lc.HIGH if args.high else lc.BOUND
    levels,high,low = lc.floors(mesh,BOX,bound)
    levels[1].clear()
    low,high = supports(mesh,BOX,low,high,order="none" if args.first else args.order,
                        prior=args.prior,bound=bound)
    if args.first:
        low,high = snapped(mesh,BOX,low,high,args.prior,args.first)
    rows = []
    for r in args.move:
        print("Intended",r,flush=True)
        a,b = expand(low,high,r)
        a,b = apply_pass(mesh,BOX,a,b,24,30)
        a,b = apply_pass(mesh,BOX,a,b,50,60)
        found = drop(BOX,levels,a,b)
        if args.csv:
            rows.extend((r,*entry) for entry in sorted(found))
    if args.csv:
        with open(args.csv,"w",newline="",encoding="utf-8") as file:
            writer = csv.writer(file,lineterminator="\n")
            writer.writerow(("intended_radius","drop_x","drop_z","floor","prior_y_lo","prior_y_hi"))
            writer.writerows(rows)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
