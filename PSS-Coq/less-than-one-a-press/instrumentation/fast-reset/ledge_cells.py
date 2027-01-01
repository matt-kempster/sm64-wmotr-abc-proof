"""Necessary ledge-grab cells, working backward from all eight rail triangles.

Only level data are read. No reachable pose, velocity or wall is presumed.
Run python -B instrumentation/fast-reset/ledge_cells.py [--radius N] [--csv path].
"""
import argparse
import csv
from collections import Counter, defaultdict
from itertools import combinations
import sys
from pathlib import Path

import numpy as np
from scipy.ndimage import maximum_filter, minimum_filter

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rail_tube import read_mesh, patch, CAP, RAILS

# A rail probe accepts at most ~239 above Mario, and must rise by >100.
# These whole-unit guards safely enclose all eight target height ranges.
LOW, HIGH = -4172., -3737.
BOUND = float(CAP)
DEATH = (1652, 1653)
AIR = 18.751   # max decline in one quarter for vertical velocity >= -75
F = np.float32


def cells(v):
    a, b = min(v)+8192, max(v)+8192
    start = max(0,a//1024 - (a%1024 < 50))
    last = min(15,b//1024 + (b%1024 > 974))
    return range(start,last+1)


def bounds(mesh):
    x, _, z = zip(*(v for i in RAILS for v in mesh[i][4]))
    # A 60-unit shift, rounding and integer truncation separate the
    # corrected foot cell and the probe. The prior support uses a wider box.
    return min(x)-62, max(x)+62, min(z)-62, max(z)+62


def flights(mesh, box):
    """Wall candidates by grid partition, in insertion order."""
    active = defaultdict(list)
    for i, (a,b,c,d,v) in mesh.items():
        assert max(abs(a),abs(c)) <= 1.000001
        if abs(b) > .01:
            continue
        x, y, z = zip(*v)
        if min(y)-5 > HIGH+150 or max(y)+5 < LOW+30:
            continue
        for cx in cells(x):
            for cz in cells(z):
                active[cx,cz].append(i)
    for (cx,cz), ids in sorted(active.items()):
        x, z = cx*1024-8192, cz*1024-8192
        # At most 100 times a normal component plus roundoff per push.
        room = 102*len(ids)
        if (x-room > box[1] or x+1024+room < box[0] or
                z-room > box[3] or z+1024+room < box[2]):
            continue
        assert x+1023 < 0 and z+1023 < 0 and len(ids) <= 30
        assert all(mesh[i][1] == 0 and 683 <= i <= 1650 for i in ids)
        yield x, z, ids


def regions(mesh, box):
    """Yield intended integer-cell groups with a common set of possible walls."""
    for x0,z0,ids in flights(mesh, box):
        grid = np.zeros((1024,1024), dtype=np.int32)
        for k,i in enumerate(ids):
            a,_,c,d,v = mesh[i]
            x, y, z = zip(*v)
            axis = z if abs(a) > .707 else x
            # A vertical triangle has two distinct projected abscissas.
            # Keep a one-cell margin on both sides of its projected segment.
            assert len(set(axis)) == 2
            assert max(axis)-min(axis) < 9000 and max(y)-min(y) < 8000
            assert max(abs(j-k) for p,j in zip(axis,y)
                       for q,k in zip(axis,y) if p==q) >= 102
            u = np.arange(x0,x0+1024)
            w = np.arange(z0,z0+1024)
            if abs(a) > .707:
                w = w[(w >= min(z)-1) & (w <= max(z)+1)]
            else:
                u = u[(u >= min(x)-1) & (u <= max(x)+1)]
            if not len(u) or not len(w):
                continue
            dist = (u[:,None]-.5)*a + (w[None,:]-.5)*c + d
            ok = np.abs(dist) <= 50.004+.5*(abs(a)+abs(c))
            grid[u[:,None]-x0,w[None,:]-z0] |= ok.astype(np.int32) << k
        u,w = np.nonzero(grid)
        mask = grid[u,w]
        for code in np.unique(mask):
            ix = mask == code
            group = [i for k,i in enumerate(ids) if code & (1 << k)]
            # Exclude partitions too far from every target even after
            # summing all possible corrections in the same wall call.
            x,z = u[ix]+x0, w[ix]+z0
            dx = 1+sum(100*abs(mesh[i][0])+.002 for i in group)
            dz = 1+sum(100*abs(mesh[i][2])+.002 for i in group)
            near = ((x-dx <= box[1]) & (x+dx >= box[0]) &
                    (z-dz <= box[3]) & (z+dz >= box[2]))
            if near.any():
                yield group, x[near], z[near]


def vertical(face, x, z, radius):
    """Outer and inner Y intervals for one wall, prior to offset subtraction.

    Argument X and Z are integer cells. The fractional points in question
    belong to [integer-1,integer] on both axes. Vertical walls here are
    projected onto either (-Z,Y) or (X,Y). For each edge, the necessary
    comparison is (Y1-Y)*A <= (W1-W)*B with a signed orientation.
    """
    a,_,c,d,v = face
    front = abs(a) > .707
    sign = 1 if (a if front else c) > 0 else -1
    u = [(-k if front else i,j) for i,j,k in v]
    q = -z if front else x-1
    lo = np.full(len(x), min(p[1] for p in v)-5.)
    hi = np.full(len(x), max(p[1] for p in v)+5.)
    left, right = lo.copy(), hi.copy()
    for (p,y),(r,t) in zip(u,u[1:]+u[:1]):
        A, B = sign*(r-p), sign*(t-y)
        rhs = ((p-q).astype(F)*F(B), (p-q-1).astype(F)*F(B))
        lower = np.minimum(*rhs)
        upper = np.maximum(*rhs)
        if A == 0:
            lo[upper < 0] = np.inf
            left[lower < 0] = np.inf
            continue
        # Include one binary32 neighbor for the multiply and .001 for
        # rounding Y1-Y. These Y differences have magnitude <16384.
        outer = y - np.nextafter(upper,F(np.inf)).astype(float)/A
        inner = y - np.nextafter(lower,F(-np.inf)).astype(float)/A
        if A > 0:
            lo = np.maximum(lo, outer-.001)
            left = np.maximum(left, inner+.001)
        else:
            hi = np.minimum(hi, outer+.001)
            right = np.minimum(right, inner-.001)
    # Only guaranteed plane hits can exclude a missed contact.
    center = (x-.5)*a + (z-.5)*c + d
    left[np.abs(center)+.5*(abs(a)+abs(c))+.004 > radius] = np.inf
    return lo,hi,left,right


def correction(mesh, group, x, z, radius=50, offset=30, air=True):
    """Map intended cells through each possible set of simultaneous hits."""
    ranges = {i:vertical(mesh[i],x,z,radius) for i in group}
    for k in range(1,len(group)+1):
        for hits in combinations(group,k):
            lo,hi = np.full(len(x),LOW), np.full(len(x),HIGH)
            for i in hits:
                l,h,_,_ = ranges[i]
                lo = np.maximum(lo, l-offset)
                hi = np.minimum(hi, h-offset)
            # Trim any definitely blocked endpoint. Keep interior gaps
            # covered by one box. Air also requires missing the upper pass.
            for i in group:
                _,_,l,h = ranges[i]
                skipped = (offset,) if i not in hits else ()
                for shift in ((150,) if air else ()) + skipped:
                    a,b = l-shift,h-shift
                    both = (a <= lo) & (hi <= b)
                    lo = np.where((a <= lo) & (lo <= b), b, lo)
                    hi = np.where((a <= hi) & (hi <= b), a, hi)
                    lo[both] = np.inf
            keep = lo <= hi
            if not keep.any():
                continue
            px, pz = x[keep]-.5, z[keep]-.5
            # Every wall in one list tests the ORIGINAL point. Sum the
            # translations before bounding the width of the affine image.
            out_x,out_z = px.copy(),pz.copy()
            xx,xz,zz = 1.,0.,1.
            for i in hits:
                a,_,c,d,_ = mesh[i]
                delta = radius-(a*px+c*pz+d)
                out_x += a*delta
                out_z += c*delta
                xx -= a*a
                xz -= a*c
                zz -= c*c
            ex = .5*(abs(xx)+abs(xz)) + .005*k
            ez = .5*(abs(zz)+abs(xz)) + .005*k
            yield hits, x[keep],z[keep],lo[keep],hi[keep],out_x-ex,out_x+ex,out_z-ez,out_z+ez


def floors(mesh, box, bound=BOUND):
    """Return all floor winner intervals for a static, noncamera probe.

    Height order in a cell is decreasing vertex1 Y, then insertion order.
    If a point is in a triangle, that triangle's AABB includes its partition.
    """
    xmin,xmax,zmin,zmax = box
    shape = (xmax-xmin+1,zmax-zmin+1)
    rail_cells = 0
    upper = np.full(shape, F(np.inf), dtype=F)
    levels = [[],[]]
    layers = [np.zeros(shape,dtype=np.uint8) for _ in levels]
    # Old nonrail support. Keep all triangle cells regardless of query order.
    nearest = np.full(shape,F(-np.inf),dtype=F)
    lowest = np.full(shape,F(np.inf),dtype=F)
    for i,f in sorted(mesh.items(),key=lambda kv:(-kv[1][4][0][1],kv[0])):
        a,b,c,d,v = f
        if b <= .01:
            if b < -.01:
                x,y,z = zip(*v)
                assert (max(x)<xmin or min(x)>xmax or max(z)<zmin or min(z)>zmax or
                        min(y)>HIGH+161)
            continue
        if min(t[1] for t in v) > HIGH+241:
            continue
        for s, inside, h in patch(f,*box):
            if i in RAILS:
                rail_cells += int(inside.sum())
                assert h[inside].min() >= -3931.125 and h[inside].max() <= -3637.875
            limit = np.ceil(h-F(78))-F(1)
            if i not in RAILS+DEATH:
                prior = inside & (h.astype(float) <= bound)
                np.maximum(nearest[s],h,where=prior,out=nearest[s])
                np.minimum(lowest[s],h,where=prior,out=lowest[s])
            for role in ((0,1) if i in RAILS else (0,)):
                # lo is strict. Leaving the strictly upper grab comparison
                # closed enlarges the output by at most one binary32 endpoint.
                if role == 0:
                    lo,hi = h,upper[s]
                else:
                    lo,hi = limit-F(160), np.minimum(h-F(100),upper[s]-F(160))
                ok = inside & (lo < hi) & (lo < HIGH) & (hi > LOW)
                if not ok.any():
                    continue
                place = layers[role][s]
                for j in np.unique(place[ok]):
                    if j >= len(levels[role]):
                        levels[role].append(np.zeros(shape,dtype=[
                            ("id","i2"),("lo","f4"),("hi","f4"),("y","f4")]))
                    rows = levels[role][j][s]
                    use = ok & (place == j)
                    rows["id"][use] = i
                    rows["lo"][use] = lo[use]
                    rows["hi"][use] = hi[use]
                    rows["y"][use] = h[use]
                place[ok] += 1
            np.minimum(upper[s], limit, where=inside, out=upper[s])
    assert rail_cells == 346181
    print("Initial triangle-cell pairs",rail_cells)
    return levels,nearest,lowest


def indices(lo,hi):
    a,b = np.trunc(lo).astype(np.int32),np.trunc(hi).astype(np.int32)
    for col in range(int(np.max(b-a))+1):
        yield a+col, a+col <= b


def targets(mesh, box, levels, hits,x,z,lo,hi,xa,xb,za,zb):
    xmin,xmax,zmin,zmax = box
    chosen = hits[min(4,len(hits))-1]
    a,_,c,_,_ = mesh[chosen]
    dx,dz = float(F(60)*F(a)),float(F(60)*F(c))
    for u,m in indices(xa,xb):
        ok = m & (u>=xmin) & (u<=xmax)
        if not ok.any():
            continue
        for w,n in indices(za,zb):
            valid = ok & n & (w>=zmin) & (w<=zmax)
            if not valid.any():
                continue
            rows = np.nonzero(valid)[0]
            # Retain the post-contact fractions compatible with this
            # integer foot cell before moving the probe by 60.
            p,q = u[rows], w[rows]
            ta = np.maximum(xa[rows],p-1)-dx-.001
            tb = np.minimum(xb[rows],p)-dx+.001
            tc = np.maximum(za[rows],q-1)-dz-.001
            td = np.minimum(zb[rows],q)-dz+.001
            for v,cm in indices(ta,tb):
                for t,cn in indices(tc,td):
                    hit = cm & cn & (v >= xmin) & (v <= xmax) & (t >= zmin) & (t <= zmax)
                    if not hit.any():
                        continue
                    tmp = np.nonzero(hit)[0]
                    for ledge in levels[1]:
                        rail = ledge[v[tmp]-xmin,t[tmp]-zmin]
                        mask = rail["id"] > 0
                        if not mask.any():
                            continue
                        pick = tmp[mask]
                        out = rail[mask]
                        rr = rows[pick]
                        for feet in levels[0]:
                            road = feet[p[pick]-xmin,q[pick]-zmin]
                            aa = np.maximum.reduce([lo[rr],road["lo"],out["lo"]])
                            bb = np.minimum.reduce([hi[rr],road["hi"],out["hi"]])
                            good = ((road["id"] != 0) & (aa <= bb) &
                                    (bb > road["lo"]) & (bb > out["lo"]))
                            if good.any():
                                f = rr[good]
                                parts = (out["id"][good], road["id"][good],
                                         x[f],z[f], u[f],w[f], v[pick[good]],t[pick[good]],
                                         aa[good],bb[good],road["y"][good],out["y"][good])
                                yield chosen,hits,parts


def wall_support(mesh, box, source_min, source_max, reverse=False):
    """Can a pair of grounded wall tests return the desired cell and Y?

    If the final radius-50 pass misses all walls, the cell must itself be
    a possible output of the earlier radius-24 pass. Allow either test
    order with reverse=True, including the poll at the start of an update.
    """
    xmin,xmax,zmin,zmax = box
    need = (source_min <= source_max)
    no_upper = need.copy()
    no_lower = need.copy()
    hit_upper = np.zeros_like(need)
    hit_lower = np.zeros_like(need)
    for group,x,z in regions(mesh, box):
        pos = ((x>=xmin)&(x<=xmax)&(z>=zmin)&(z<=zmax))
        i,j = x[pos]-xmin,z[pos]-zmin
        useful = need[i,j]
        i,j = i[useful],j[useful]
        for rad,off,miss,hit in ((50,60,no_upper,hit_upper),(24,30,no_lower,hit_lower)):
            if i.size:
                a,b = source_min[i,j].astype(float),source_max[i,j].astype(float)
                for wall in group:
                    _,_,l,h = vertical(mesh[wall], i+xmin,j+zmin,rad)
                    a[(l-off<=a) & (b<=h-off)] = np.inf
                miss[i,j] = a<=b
            for hits,px,pz,lo,hi,xa,xb,za,zb in correction(mesh,group,x,z,rad,off,False):
                for u,m in indices(xa,xb):
                    for w,n in indices(za,zb):
                        ok = m & n & (u>=xmin) & (u<=xmax) & (w>=zmin) & (w<=zmax)
                        if not ok.any():
                            continue
                        p,q = u[ok]-xmin,w[ok]-zmin
                        overlap = ((lo[ok] <= source_max[p,q]) &
                                   (hi[ok] >= source_min[p,q]) & need[p,q])
                        if not overlap.any():
                            continue
                        # The candidate output narrows the previous query Y.
                        # An omitted hit can be forced on this whole subrange
                        # even if it only excludes an interior gap on the
                        # original Y interval (especially beside 767 and 768).
                        posx,posz = px[ok][overlap],pz[ok][overlap]
                        p,q = p[overlap],q[overlap]
                        a = np.maximum(lo[ok][overlap],source_min[p,q])
                        b = np.minimum(hi[ok][overlap],source_max[p,q])
                        for wall in group:
                            if wall not in hits:
                                _,_,l,h = vertical(mesh[wall],posx,posz,rad)
                                a[(l-off<=a) & (b<=h-off)] = np.inf
                        hit[p[a<=b],q[a<=b]] = True
    possible = hit_upper | (no_upper & (no_lower | hit_lower))
    if reverse:
        possible |= hit_lower
    print("Candidates / upper hits / lower hits / both may miss / retained",
          [int(np.count_nonzero(s)) for s in
           (need, hit_upper, hit_lower, no_lower & no_upper, possible)])
    return possible


def support_rows(path,box,radius,sl,sh,first,last):
    """Join each surviving B to actual D cells in its square, keeping Y correlated.

    A is still relaxed to an interval. This table covers delayed grabs too.
    Values use the exact float32 endpoints promoted to Python floats for CSV.
    """
    with path.open("w",newline="",encoding="utf-8") as output:
        writer = csv.writer(output,lineterminator="\n")
        writer.writerow(("radius","bx","bz","dx","dz","y_lo","y_hi"))
        x,z = np.nonzero(first<=last)
        for i,j in zip(*np.nonzero(sl<=sh)):
            keep = ((abs(x-i)<=radius) & (abs(z-j)<=radius) &
                    (first[x,z]<=sh[i,j]) & (last[x,z]>=sl[i,j]))
            for a,b in zip(x[keep],z[keep]):
                writer.writerow((radius,i+box[0],j+box[2],a+box[0],b+box[2],
                                 float(max(sl[i,j],first[a,b])),
                                 float(min(sh[i,j],last[a,b]))))


def predecessors(mesh,box,levels,nearest,lowest,radius,supports=None,bound=BOUND,
                 poll=False,join=None,previous_ground=False):
    """Additional assumptions for 'near', 'drop', 'ground' and 'chain'.

    Near allows aligned nonrail support. The other three screen an earlier
    >100 drop, add the dropping quarter's wall tests, then require possible
    wall outputs on the preceding support at the earlier height.
    """
    def widen(lo,hi):
        return (minimum_filter(lo,size=2*radius+1,mode="constant",cval=np.inf),
                maximum_filter(hi,size=2*radius+1,mode="constant",cval=-np.inf))
    lo,hi = widen(lowest,nearest)
    source_min,source_max = np.full_like(lo,np.inf), np.full_like(hi,-np.inf)
    may_drop = set()
    for record in levels[0]:
        # Ordered selection of a floor at previous height, then strict
        # y > floor+100. A .001 outward allowance covers the float sum.
        a = np.maximum(F(LOW),np.maximum(lo,record['y']+F(99.999)))
        b = np.minimum(hi,record['hi'])
        eligible = ((record['id'] != 0) & (a <= b) & (b >= LOW) & (a <= bound))
        may_drop.update(np.unique(record['id'][eligible]))
        np.minimum(source_min,a,out=source_min,where=eligible)
        np.maximum(source_max,b,out=source_max,where=eligible)
    print("Earlier >100 drop may reach floors", sorted(int(i) for i in may_drop))
    # A geometry refresh tests the upper wall first. Grant either order
    # at the dropping query as well when checking this alternative.
    keep = wall_support(mesh,box,source_min,source_max,reverse=poll)
    release = widen(source_min,source_max)
    source_min[~keep] = np.inf
    source_max[~keep] = -np.inf
    # Work backward again. Adjacent support height must fall inside a
    # surviving drop's earlier height band. The wall test positioning Mario
    # on this support occurs BEFORE snapping, so use a second full square
    # of still earlier heights rather than the support's own height.
    target = widen(source_min,source_max)
    near_min,near_max = target
    sl = np.maximum(lowest,near_min)
    sh = np.minimum(nearest,near_max)
    assert np.min(lowest)>=LOW
    prev = wall_support(mesh,box,np.where(sl<=sh,lo,np.inf),hi,not previous_ground)
    if prev.any():
        i,j = np.nonzero(prev)
        print("Surviving support X and Z enclosure",
              (int(i.min()+box[0]),int(i.max()+box[0]),int(j.min()+box[2]),int(j.max()+box[2])))

    sl[~prev],sh[~prev] = np.inf,-np.inf
    al,ah = widen(sl,sh)
    first,last = np.maximum(source_min,al),np.minimum(source_max,ah)
    if join is not None:
        join(mesh,box,radius,sl,sh,first,last)
    if supports is not None:
        support_rows(supports,box,radius,sl,sh,first,last)
    print("Candidate drop cells with support history",int(np.sum(first<=last)))
    if np.any(first<=last):
        print("Minimum previous support Y before joining individual pairs",
              float(first[first<=last].min()))
        # Separate the two sides at the drop. Use the actual X ranges to
        # check whether crossing to the other rail fits the flight allowance.
        xmin = box[0]
        i,j = np.nonzero(first<=last)
        for name,take in (("west",i+xmin<=-6200),("east",i+xmin>-6200)):
            if take.any():
                print(name,"drop X bounds and minimum previous Y",
                      int(i[take].min()+xmin),int(i[take].max()+xmin),
                      float(first[i[take],j[take]].min()))
    check = widen(first,last)
    return (lo,hi), release, target, check


class Enclosure:
    def __init__(self):
        self.low = self.high = None
        self.walls = set()

    def add(self, values, walls):
        minimum = np.array([v.min() for v in values])
        maximum = np.array([v.max() for v in values])
        self.low = minimum if self.low is None else np.minimum(self.low, minimum)
        self.high = maximum if self.high is None else np.maximum(self.high, maximum)
        self.walls.update(walls)


FIELDS = ("intended_x","intended_z","foot_x","foot_z","probe_x","probe_z",
          "air_y","previous_y","support_y","grab_y","clearance")


def collect(mesh,radius,supports=None):
    box = bounds(mesh)
    margin = 450    # allow two earlier ground steps and a separate post-drop flight
    xmin,xmax,zmin,zmax = extended = (box[0]-margin,box[1]+margin,box[2]-margin,box[3]+margin)
    print("Scan X and Z",extended)
    levels,nearest,lowest = floors(mesh,extended)
    aligned,drop,ground,chain = predecessors(mesh,extended,levels,nearest,lowest,radius,supports)
    del nearest,lowest
    visits = defaultdict(Enclosure)
    cells = defaultdict(set)
    dimensions = Counter()
    examples = set()
    incoming = Enclosure()
    push = 0
    for group,x,z in regions(mesh,box):
        dimensions[len(group)] += len(x)
        for data in correction(mesh,group,x,z):
            for chosen,hits,parts in targets(mesh,extended,levels,*data):
                rail,road,ix,iz,u,w,v,t,aa,bb,h,k = parts
                incoming.add([ix,iz,u,w],hits)
                push = max(push,int(np.max(abs(u-ix))),int(np.max(abs(w-iz))))
                assert (xmin+3*radius <= ix.min() and ix.max() <= xmax-3*radius and
                        zmin+3*radius <= iz.min() and iz.max() <= zmax-3*radius)
                # Cross-check the two distinct floor-pair projections from
                # ClimbLedge. This does not inject either state into the search.
                for wall,face,fx,fz,r,tx,tz in ((783,1409,-5872,-2607,981,-5812,-2606),
                                               (785,1408,-6817,-1833,1133,-6877,-1834)):
                    if chosen == wall and np.any((road==face)&(u==fx)&(w==fz)&
                                                 (rail==r)&(v==tx)&(t==tz)):
                        examples.add(wall)
                p = ix-xmin,iz-zmin
                dead = np.isin(road,DEATH)
                for phase, band in (("air",None),("cap",None),("near",aligned),("drop",drop),("ground",ground),("chain",chain)):
                    floor = LOW if band is None else band[0][p].astype(float)
                    ceiling = (HIGH+AIR if phase=="air" else
                               BOUND if phase=="cap" else band[1][p].astype(float))
                    a = np.maximum(aa,floor-AIR)
                    b = np.minimum(bb,ceiling)
                    prior_a = np.maximum(a,floor)
                    prior_b = np.minimum(b+AIR,ceiling)
                    eligible = (a<=b) & (prior_a<=prior_b)
                    if not eligible.any():
                        continue
                    for fid in np.unique(rail[eligible]):
                        for outside in (False,True):
                            mask = eligible & (rail==fid) & (dead==outside)
                            if not mask.any():
                                continue
                            side = "death" if outside else "road"
                            key = (phase,int(fid),side)
                            ids = (v[mask]-xmin)*10000+(t[mask]-zmin)
                            cells[key].update(np.unique(ids).tolist())
                            # One box for each rail, supplying floor and chosen
                            # last wall. Preserve simultaneous walls in a list.
                            for face in np.unique(road[mask]):
                                ok = mask & (road==face)
                                detail = (*key,int(face),chosen,len(hits))
                                fixed = [q[ok] for q in (ix,iz,u,w,v,t)]
                                fixed2 = [h[ok],k[ok]]
                                for row in (visits[key], visits[detail]):
                                    row.add([*fixed,a[ok],prior_a[ok],*fixed2,a[ok]-h[ok]],hits)
                                    row.add([*fixed,b[ok],prior_b[ok],*fixed2,b[ok]-h[ok]],hits)
    print("Broad wall counts per intended cell",sorted(dimensions.items()))
    print("ClimbLedge projections retained",sorted(examples))
    assert examples == {783,785}
    for index,label in ((0,"intended"),(2,"corrected")):
        left,back = map(int,incoming.low[index:index+2])
        right,front = map(int,incoming.high[index:index+2])
        edge = min(left-xmin,xmax-right,back-zmin,zmax-front)
        print(label,"X and Z enclosure",(left,right,back,front))
        print("Covered width from drop / last support",edge-2*radius,edge-radius)
        assert edge-2*radius >= 362
    print("Largest surviving per-axis air correction in cells",push)
    return visits,cells


def write_csv(path, visits, unique, radius):
    columns = ["radius","pass","rail","side","foot_floor","chosen_wall",
               "contact_count","possible_contacts","distinct_probe_cells"]
    columns += [field+"_"+end for field in FIELDS for end in ("lo","hi")]
    with open(path,"w",newline="",encoding="utf-8") as output:
        writer = csv.writer(output,lineterminator="\n")
        writer.writerow(columns)
        for key, row in sorted(visits.items()):
            head = [*key] if len(key)>3 else [*key,"","",""]
            head += [" ".join(map(str,sorted(row.walls))),len(unique[key]) if len(key)==3 else ""]
            vals = []
            for index,(lo,hi) in enumerate(zip(row.low,row.high)):
                if index<6:
                    vals.extend((int(lo),int(hi)))
                else:
                    vals.extend((f"{np.floor(lo*1e6)/1e6:.6f}",f"{np.ceil(hi*1e6)/1e6:.6f}"))
            writer.writerow([radius]+head+vals)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv",type=Path,help="write summary and detail cuboids")
    parser.add_argument("--supports",type=Path,help="write compatible last support and drop cells")
    parser.add_argument("--radius",type=int,default=26,help="earlier integer query radius (1 to 50)")
    args = parser.parse_args()
    if not 1 <= args.radius <= 50:
        parser.error("radius must be in [1,50]")
    print('Earlier query radius',args.radius)
    mesh = read_mesh()
    visits, unique = collect(mesh,args.radius,args.supports)
    phases = ("air","cap","near","drop","ground","chain")
    print("Distinct integer probe cells, road/death for each pass")
    print("rail",*phases)
    for rail in RAILS:
        counts = []
        for phase in phases:
            road = unique[phase,rail,"road"]
            death = unique[phase,rail,"death"]
            counts.append(f"{len(road)}/{len(death)}")
        print(rail,*counts)
        for side in ("road","death"):
            for narrow,wide in zip(("cap","near","drop","ground","chain"),
                                   ("air","cap","cap","drop","ground")):
                assert unique[narrow,rail,side] <= unique[wide,rail,side]
    if args.csv:
        write_csv(args.csv,visits,unique,args.radius)
        print("Cuboids written",len(visits))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
