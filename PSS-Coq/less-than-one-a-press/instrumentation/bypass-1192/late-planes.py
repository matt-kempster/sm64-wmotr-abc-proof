"""Conditional ordinary turns after the 1190/1191 exits. See late-planes.md.

Use the local JP Wafel interpreter and surface table. This finite calculation
is outside Rocq. It does not prepare or edit any in-level trajectories.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, floor
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
D = runpy.run_path(str(HERE.parent / "fast-reset/east-legs.py"))
BOX, turn, candidates, S, W, wrap = (D[k] for k in ("BOX", "turn", "candidates", "S", "WALLS", "wrap"))
A = D["B"]["C"]["A"]
STARTS = [(1190, 20476), (1191, 26760), (1191, 29856)]
LOW = [w for w in W if min(y for _, y, _ in W[w][1]) <= 0]
TARGET = ((993, 999), (-5640, -5614))
PAD = 150


def ray(h, sign):
    j = (h & 65535) >> 4
    return sign*S[j], sign*S[(j+1024) % 4096]


def short_checks():
    assert len(W) == 606
    # Effective direction includes the speed sign. Enumerate the whole
    # relative angle domain, even normals that do not occur in PSS.
    change = [abs(wrap(2*d + 32768)) for d in range(32769) if not 0x2aaa <= d <= 0x5555]
    assert min(change) == 10924
    possible = [wrap(h + 32768) for h in candidates(323, 1)]
    assert (min(possible), max(possible)) == (17840, 20271)
    for heading in (20476, 26760):
        maximum = max(abs(wrap(h-heading)) for h in possible)
        print("one turn from", heading, "max desired change", maximum, "minimum", min(change))
        assert maximum < min(change)
    # Use the fast 1191 speed even before charging the first unit of loss.
    for upper in (308.557, 323):
        goal = set(candidates(upper, 1))
        hits = {w: k for w in W if (k := turn(29856, [w])) in goal}
        print("one turn from 29856", upper, hits)
        assert all(BOX[w][0][1] <= -78 for w in hits)
    # For the actual magnitude 308.556366 only the two remote pairs
    # survive once a single movement update has been paid for.
    goal = set(candidates(307.557, 1))
    hits = {w for w in W if turn(29856, [w]) in goal}
    assert hits == {935, 943, 1135, 1136}
    assert max(BOX[w][0][1] for w in hits) == -5790
    assert not list(candidates(305.557, -1))
    # 1190 at magnitude <308.986 can have two turns only if the
    # very next update turns and the third update launches.
    goal = set(candidates(305.986, -1))
    assert goal == set(range(18272, 18288))
    pairs = [(i,j) for i in W for j in W if turn(20476, [i,j]) in goal]
    print("two turns from 20476", pairs)
    assert len(pairs) == 8 and max(BOX[i][0][1] for i,j in pairs) == -1819


def one_more():
    # Free the original facing. Work back from every remaining launch
    # angle through every possible extra mirror, even high walls.
    for start in (1190,1191):
        nx,_,nz,_ = W[start][0]
        for sign in (1,-1):
            goal = list(candidates(323,sign))
            kept = 0
            for w, ((_,xhi),(zlo,_)) in BOX.items():
                # The final leg moves west with nonnegative Z. The
                # launching floor must start at X >= 993 and Z <= -5614.
                if xhi+300 < 993 or zlo-300 > -5614:
                    continue
                kept += 1
                for k in goal:
                    h = turn(k,[w])
                    if h is None:
                        continue
                    if D["leg"](start,w,h,-sign,300):
                        x,z = ray(h,-sign)
                        assert F(x)*nx + F(z)*nz < 0
            print("one free turn after",start,"final sign",sign,"candidate walls",kept,"no survivor")


def floor_pool():
    faces = []
    for line in Path("build/pss-tyler/corner-study/surfaces").read_text().splitlines():
        w, *rest = line.split()
        if float(rest[1]) < .95 or int(w) >= 1651:
            continue
        vs = [tuple(map(int, rest[i:i+3])) for i in (4, 7, 10)]
        bounds = tuple((min(c)-1, max(c)+1) for c in zip(*vs))
        edges = [(v-z, x-u, x*v-z*u) for (x,_,z),(u,_,v) in zip(vs, vs[1:]+vs[:1])]
        faces.append((bounds, edges))
    return faces


def overlap(left, right):
    return all(a <= d and b >= c for (a,b),(c,d) in zip(left, right))


def support(bounds, floors):
    # A possible floor must pass every integer edge test. Maximize
    # each edge independently after allowing one unit for truncation.
    (a,b), (c,d) = bounds
    for ((x,X),_,(z,Z)), edges in floors:
        if b < x or X < a or Z < c or z > d:
            continue
        if all((b+1 if u>0 else a-1)*u + (d+1 if v>0 else c-1)*v >= k for u,v,k in edges):
            return True
    return False


def contact(w, pool):
    # Isolated upper wall contact. Use the projection coordinate tested
    # by that wall. Allow up to 100 units of normal shift in that axis,
    # then require a signed distance in [49,51] to recover the other.
    (nx,ny,nz,d), vs = W[w]
    yrange = min(v[1] for v in vs)-170, max(v[1] for v in vs)+30
    if ny != 0:
        assert w == 883
        b = tuple((l-100,r+100) for l,r in BOX[w])
        floors = [p for p in pool if overlap((b[0],yrange,b[1]),p[0])]
        return b if support(b, floors) else None
    i = int(abs(nx) > .707)
    n, m = (nz,nx) if i else (nx,nz)
    lo, hi = BOX[w][i]
    lo = floor(lo + min(0,100*n))-1
    hi = ceil(hi + max(0,100*n))+1

    def piece(a, b):
        zs = [(dist-d-n*v)/m for v in (a,b) for dist in (49,51)]
        p, q = (a,b), (floor(min(zs)),ceil(max(zs)))
        return (q,p) if i else (p,q)

    box = piece(lo,hi)
    floors = [p for p in pool if overlap((box[0],yrange,box[1]),p[0])]
    if not floors:
        return None
    # Subdivide to reject unsupported subintervals. Merge survivors
    # back into one enclosing rectangle, keeping even disjoint gaps.
    pieces = [piece(a,min(hi,a+24)) for a in range(lo,hi+1,24)]
    keep = [p for p in pieces if support(p,floors)]
    if not keep:
        return None
    return tuple((min(a for a,b in pairs),max(b for a,b in pairs)) for pairs in zip(*keep))


def advance(box, dest, direction, lo, hi):
    # lo/hi are integers of at most 13 bits. Products with JP binary32
    # components are exact in binary64. Enclose both ends outwards.
    res = []
    for (l,r),(p,q),f in zip(box,dest,direction):
        a = l + floor((lo if f >= 0 else hi)*f) - PAD
        b = r + ceil((hi if f >= 0 else lo)*f) + PAD
        if a > q or b < p:
            return None
        res.append((max(p,a),min(q,b)))
    return tuple(res)


@lru_cache(None)
def targets(n, sign):
    return set(candidates(323-n, sign))


def screen():
    assert len(LOW) == 475
    assert D["step"](999,-323)>919 and D["step"](993,-323)>913
    assert D["plane"](913,D["step"](-5640,120)) < -50
    for sign in (-1,1):
        assert all(0 < 323*ray(k,sign)[1] < 120 for k in targets(0,sign))
        assert not targets(18,sign)
    pool = floor_pool()
    bounds = {w:b for w in LOW if (b := contact(w,pool))}
    walls = list({(b,A[w],W[w][0]):w for w,b in bounds.items()}.values())
    print("low walls", len(LOW), "eligible", len(bounds), "distinct", len(walls), flush=True)

    @lru_cache(None)
    def choices(a, sign):
        options = []
        for w in walls:
            b = turn(a,[w])
            if b is None:
                continue
            x,z = ray(b,-sign)
            nx,_,nz,_ = W[w][0]
            if F(x)*nx + F(z)*nz >= 0:
                options.append((w,b))
        return options

    def walk(box, a, sign, spent, path):
        # A generous remaining coordinate budget, even allowing a turn
        # on every remaining update except the one containing the probe.
        reach = (17-spent)*(324+PAD)-81
        if any(l>v+reach or r<u-reach for (l,r),(u,v) in zip(box,TARGET)):
            return
        counts[len(path)] += 1
        direction = ray(a,sign)
        if path and a in targets(spent+1,sign):
            for n in range(1,18-spent):
                if a in targets(spent+n,sign):
                    end = advance(box,TARGET,direction,290*(n-1),324*n-81)
                    assert end is None, (path,a,spent+n,end)
        if spent >= 16:
            return
        for w,b in choices(a,sign):
            if not advance(box,bounds[w],direction,290,324*(16-spent)):
                continue
            for n in range(1,17-spent):
                end = advance(box,bounds[w],direction,290*n,324*n)
                if end:
                    walk(end,b,-sign,spent+n,path+(w,))

    for w,h in STARTS:
        counts = Counter()
        walk(bounds[w],h,-1,0,())
        print(w,h,"prefixes by turn count",sorted(counts.items()),"no survivor",flush=True)


if __name__ == "__main__":
    short_checks()
    one_more()
    screen()
