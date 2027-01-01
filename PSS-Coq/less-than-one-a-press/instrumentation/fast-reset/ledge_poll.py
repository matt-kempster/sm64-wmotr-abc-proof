"""Can update_mario_geometry_inputs lift the slide off the road by itself?

Start at a previously supported cell B, with its returned height. The poll
passes that very position to the radius-50 check. It passes the result,
without a movement update, to the radius-24 check. Work with entire cells.
"""
import argparse
import csv
from functools import partial
from collections import defaultdict

import numpy as np

import ledge_cells as lc


def wall_edges(mesh, box, inputs, radius, offset):
    """Possible destinations and Y ranges, relaxing fractions after each call."""
    edges = defaultdict(list)
    mandatory = defaultdict(list)
    x0,x1,z0,z1 = box
    used = np.zeros((x1-x0+1,z1-z0+1), dtype=bool)
    exterior = set()
    for x,z in inputs:
        if x0<=x<=x1 and z0<=z<=z1:
            used[x-x0,z-z0] = True
        else:
            exterior.add((x,z))
    for group,x,z in lc.regions(mesh,box):
        take = np.zeros(len(x), dtype=bool)
        local = (x>=x0)&(x<=x1)&(z>=z0)&(z<=z1)
        take[local] = used[x[local]-x0,z[local]-z0]
        if exterior:
            far = np.flatnonzero(~local)
            take[far] = [(u,v) in exterior for u,v in zip(x[far],z[far])]
        x,z = x[take],z[take]
        if not len(x):
            continue
        for i in group:
            _,_,a,b = lc.vertical(mesh[i],x,z,radius)
            for u,v,p,q in zip(x,z,a-offset,b-offset):
                if p<=q:
                    mandatory[u,v].append((p,q))
        for hits,px,pz,lo,hi,xa,xb,za,zb in lc.correction(
                mesh,group,x,z,radius,offset,False):
            # The broad phase covers radius 50 for both passes. A second
            # pass cannot hit a wall just because the first one could.
            ok = np.ones(len(px),dtype=bool)
            for wall in hits:
                a,_,c,d,_ = mesh[wall]
                dist = (px-.5)*a+(pz-.5)*c+d
                ok &= np.abs(dist) <= radius+.5*(abs(a)+abs(c))+.004
            for u,m in lc.indices(xa,xb):
                for v,n in lc.indices(za,zb):
                    for i in np.flatnonzero(ok & m & n):
                        edges[px[i],pz[i]].append(((u[i],v[i]),lo[i],hi[i]))
    return edges,mandatory


def passes(cell,lo,hi,graph):
    edges,mandatory = graph
    if not any(a<=lo and hi<=b for a,b in mandatory.get(cell,())):
        yield cell,lo,hi
    for out,a,b in edges.get(cell,()):
        if max(a,lo)<=min(b,hi):
            yield out,max(a,lo),min(b,hi)


def check(mesh, box, radius, sl, sh, first, last, *, output=None):
    x0,x1,z0,z1 = box
    possible = {(int(i+x0),int(j+z0)):(float(sl[i,j]),float(sh[i,j]))
                for i,j in zip(*np.nonzero(sl<=sh))}
    print("Earlier supports",len(possible))
    head = wall_edges(mesh,box,possible,50,60)
    paths = [(src,mid,a,b) for src,(lo,hi) in possible.items()
             for mid,a,b in passes(src,lo,hi,head)]
    print("After radius 50",len(paths))
    low = wall_edges(mesh,box,{p[1] for p in paths},24,30)
    found = {}
    for src,mid,a,b in paths:
        for (u,v),p,q in passes(mid,a,b,low):
            if not (x0<=u<=x1 and z0<=v<=z1):
                continue
            if max(abs(src[0]-u),abs(src[1]-v))>radius:
                continue
            lo,hi = max(p,first[u-x0,v-z0]),min(q,last[u-x0,v-z0])
            if lo<=hi:
                key = src,(int(u),int(v))
                if key not in found or lo<found[key][0]:
                    found[key] = float(lo),mid,float(hi)
    print("Joined support/drop pairs before checking the old floor",len(found))
    # Same static list and same integer XZ. The old support still passes
    # at its own height. A floor more than 100 lower would already have
    # passed if it preceded that support, so it cannot win now.
    found = {pair:row for pair,row in found.items() if pair[0]!=pair[1]}
    print("Remaining pairs",len(found))
    if output:
        with open(output,"w",newline="",encoding="utf-8") as file:
            writer=csv.writer(file,lineterminator="\n")
            writer.writerow(("bx","bz","dx","dz","min_y","via_x","via_z","y_hi_at_via"))
            for (src,dst),(y,mid,ceiling) in sorted(found.items()):
                writer.writerow((*src,*dst,y,*mid,ceiling))
    for tag in ("west","east"):
        rows = [(a,s,m,t,b) for (s,t),(a,m,b) in found.items()
                if (s[0]<=-6450)==(tag=="west")]
        if rows:
            print(tag,len(rows),"minimum Y",min(rows))
            print("X Z ranges",[(min(c),max(c)) for c in zip(*(s+t for a,s,m,t,b in rows))])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--high",action="store_true")
    parser.add_argument("--csv",help="write each surviving pair and one intermediate cell at its lowest Y")
    parser.add_argument("--ground",action="store_true",help="B follows a grounded quarter directly")
    parser.add_argument("--radius",type=int,choices=range(1,51),default=50)
    args = parser.parse_args()
    mesh = lc.read_mesh()
    x0,x1,z0,z1 = lc.bounds(mesh)
    box = x0-450,x1+450,z0-450,z1+450
    bound = lc.HIGH if args.high else lc.BOUND
    print("Height limit and radius",bound,args.radius)
    levels,near,low = lc.floors(mesh,box,bound)
    lc.predecessors(mesh,box,levels,near,low,args.radius,bound=bound,poll=True,
                    join=partial(check,output=args.csv),previous_ground=args.ground)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
