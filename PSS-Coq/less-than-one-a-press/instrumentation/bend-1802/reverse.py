"""Reverse the five shifted starts before 1044. Run with the JP Wafel Python.

This is a conditional finite test outside Rocq. During the last seven quarters
assume first-person ground deceleration with unit losses, all ground quarters
completed, no extra motion or heading change without a wall, and binary32
arithmetic as in late-1042/search/motion.h. Use static road floors with
normal Y in [.97,1] and vertex height range intersecting [-3000,-1400].
Test whether the final wall query with contact could end at each reversed
point, including a pre-movement correction at the boundary of the updates.
This covers regular lower (24) and upper (50) pushes in either order,
including multiple simultaneous triangle hits in a static query. The
query assumptions are listed in exclude_last_contact(). Air, action changes,
footing on another layer, a different velocity or query height, dynamic
walls, canceled steps, extra displacements and altered collision rules
are outside this check. It does not exclude other approaches to 1044.
Positions printed for the upper history are preparations, not controller
access from the slide entrance.
"""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
R = runpy.run_path(str(HERE.parent / "pre-1186-890/reverse.py"))
PRIOR,REV,V,EAST,ENTRY,FINISH,BASE = (R[k] for k in
    ("PRIOR","REV","V","EAST","ENTRY","FINISH","BASE"))
f32, contains = R["f32"], R["contains"]
SPEED, YAW = R["SPEED"]+4, -19922
DX,DZ = PRIOR["dyaw"](YAW,1)
WALLS = REV["WALLS"]["normals"](PRIOR["dump"])
SHIFTED = R["SHIFTED"]
TARGET = SHIFTED[0]
PREVIOUS = {(2104.84619140625, z) for z in (-4047.162109375,-4047.162353515625)}


def surfaces():
    for line in PRIOR["dump"].read_text().splitlines():
        fields = line.split()
        a,b,c,k = map(float,fields[1:5])
        vs = [tuple(map(int,fields[i:i+3])) for i in (5,8,11)]
        if not .97 <= b <= 1 or min(p[1] for p in vs) > -1400 or max(p[1] for p in vs) < -3000:
            continue
        # Includes the whole reverse cone for seven quarters from the five points.
        if max(p[0] for p in vs) < 1780 or min(p[0] for p in vs) > 2500:
            continue
        if max(p[2] for p in vs) < -4200 or min(p[2] for p in vs) > -3900:
            continue
        yield int(fields[0]),a,b,c,k,vs


GROUND = list(surfaces())


def floor_y(x,z,expected=1518):
    (idx,a,b,c,k,vs), = [s for s in GROUND if contains(s[-1],x,z)]
    assert idx == expected
    return f32(-f32(f32(f32(a*int(x))+f32(c*int(z)))+k)/b)


def undo(end,inc):
    # Coordinates may cross X=2048 or Z=-4096. Both adjacent binades
    # are multiples of this smaller spacing, with ratio at most two.
    center = f32(end-inc)
    step = 2**-13 if end > 0 else 2**-12
    assert 1024 < center < 4096 or -8192 < center < -2048
    candidates = (center+k*step for k in range(-4,5))
    return tuple(x for x in candidates if f32(x)==x and f32(x+inc)==end)


def quarter(points,speed):
    vx,vz = f32(DX*speed), f32(DZ*speed)
    old = set()
    for x,z in points:
        for _,_,b,_,_,vs in GROUND:
            ax,az = f32(vx*b/4), f32(vz*b/4)
            for p in product(undo(x,ax),undo(z,az)):
                assert 1780 < p[0] < 2500 and -4200 < p[1] < -3900
                if contains(vs,*p):
                    old.add(p)
    return old


def contact_box(box,i,yscope):
    # Necessary projection and plane constraints on the query INPUT.
    # Permit one unit of error on each projection coordinate, and
    # 0.1 on distance to the plane. All clipping uses rational bounds.
    (u,v,w,c),vs = WALLS[i]
    lo_y,hi_y = yscope
    if min(p[1] for p in vs)>hi_y+1 or max(p[1] for p in vs)<lo_y-1:
        return None
    a,b,h,k = box
    axis = 2 if abs(u)>F(707,1000) else 0
    lo = min(p[axis] for p in vs)-1
    hi = max(p[axis] for p in vs)+1
    if axis==0:
        a,b = max(a,lo),min(b,hi)
    else:
        h,k = max(h,lo),min(k,hi)
    if not (a<=b and h<=k):
        return None
    # Clip the projected triangle to the remaining X or Z interval.
    # Its Y extrema are attained at vertices or intersections with an edge.
    low,high = (h,k) if axis==2 else (a,b)
    ys = [q[1] for q in vs if low-1<=q[axis]<=high+1]
    for aa,bb in zip(vs,vs[1:]+vs[:1]):
        if aa[axis]==bb[axis]:
            continue
        for d in (low-1,high+1):
            t = F(d-aa[axis],bb[axis]-aa[axis])
            if 0<=t<=1:
                ys.append(aa[1]+t*(bb[1]-aa[1]))
    if not ys or max(ys)<lo_y-1 or min(ys)>hi_y+1:
        return None
    limits = (yscope,(-F(501,10),F(501,10)))
    if axis==2:
        vals = [(d-c-v*y-w*z)/u for y,d,z in product(*limits,(h,k))]
        a,b = max(a,min(vals)),min(b,max(vals))
    else:
        vals = [(d-c-v*y-u*x)/w for y,d,x in product(*limits,(a,b))]
        h,k = max(h,min(vals)),min(k,max(vals))
    return (a,b,h,k) if a<=b and h<=k else None


HEIGHTS = ((-2090,-2010),(-1970,-1900))
INITIAL = {ys:{i:box for i in WALLS if (box:=contact_box((-8192,8192,-8192,8192),i,ys))}
           for ys in HEIGHTS}


@lru_cache(None)
def overlaps(box,ys):
    return {i for i in INITIAL[ys] if contact_box(box,i,ys)}


def exclude_last_contact(p,ys,z_slack=0):
    # Static wall query, center inside the level, test Y in either HEIGHTS
    # interval. These cover base Y in [-2120,-2070] or [-2000,-1960]
    # at offsets 30 and 60. Further assume the projected triangle and
    # wall plane tolerances in contact_box(). Each triangle
    # occurs at most once, each push adds 0..100 times its normal, with
    # <=1 total rounding error per axis. All triangles test the same input
    # center. If either radius is used, consider the last query that pushed,
    # including a correction before the first quarter. Do not limit this
    # to sign-changing reflections or to a single wall.
    x,z = map(F,p)
    isolated = set()
    for i,box in INITIAL[ys].items():
        # Require an i hit. Bound the possible total contributions of
        # every simultaneous hit, narrow the input box, repeat.
        for _ in range(8):
            hits = overlaps(box,ys)
            if i not in hits:
                break
            def back(value,axis):
                ns = [WALLS[j][0][axis] for j in hits]
                slack = 1 + (z_slack if axis==2 else 0)
                return (value-slack-100*sum(max(n,0) for n in ns),
                        value+slack-100*sum(min(n,0) for n in ns))
            xl,xh = back(x,0)
            zl,zh = back(z,2)
            a,b,h,k = box
            if max(a,xl)>min(b,xh) or max(h,zl)>min(k,zh):
                break
            smaller = contact_box((max(a,xl),min(b,xh),max(h,zl),min(k,zh)),i,ys)
            if not smaller:
                break
            box = smaller
        else:
            # The only survivor is an isolated exact X-normal wall.
            # Its resolved center must attain 24 or 50, within one unit.
            assert overlaps(box,ys)=={i} and i==1183
            assert WALLS[i][0]==(-1,0,0,2275)
            assert min(abs(2275-x-r) for r in (24,50))>1
            isolated.add(i)
    # Report planes rejected only by the final 24/50 separation check.
    return isolated


def reverse():
    for dest in SHIFTED:
        points = {dest}
        for q in range(7):
            for p in points:
                assert exclude_last_contact(p,HEIGHTS[0])==({1183} if q in (5,6) else set())
                assert not exclude_last_contact(p,HEIGHTS[1])
            points = quarter(points,SPEED+q//4)
            if dest==TARGET:
                print("1802",q+1,"quarters earlier",sorted(points))
                if q==0:
                    assert points=={(1877.7115478515625,-4127.64697265625)}
                if q==3:
                    assert points==PREVIOUS
                if q==5:
                    assert {x for x,z in points}=={2256.947265625}
                    assert {floor_y(*p,1583) for p in points}=={-2091.83544921875}
            else:
                assert bool(points)==(q<2)
        if dest==TARGET:
            # The seventh predecessors are on the raised rail. The next
            # uncorrected quarter would drop over 100 and leave the ground
            # (mario_step.c, perform_ground_quarter_step).
            assert points=={(2332.990234375,z) for z in (-3966.319580078125,-3966.3193359375)}
            assert {floor_y(*p,888) for p in points}=={-1986.3138427734375}
            drop = -1986.3138427734375 - (-2091.83544921875)
            assert drop>100
            print("888 to 1583 drop",drop)
        else:
            # The other four points fail on the third reversed quarter.
            assert not points

def other_arrivals():
    # Three reached positions at which the assisted motion fails to have
    # even one complete incoming ground update. This checks only the
    # exact coordinates and supplied motion from verify.py.
    for line in (HERE/"arrivals.txt").read_text().splitlines():
        name,x,y,z,*_ = line.split()
        if name not in ("inner","tight","short"):
            continue
        points = {(float(x),float(z))}
        for q in range(2 if name=="inner" else 4):
            assert points
            for p in points:
                for ys in HEIGHTS:
                    exclude_last_contact(p,ys)
            points = quarter(points,SPEED)
        assert not points
        print(name,"no predecessor after",q+1,"reverse quarters")


def deck_strip():
    # angles.cpp gives this entire consecutive strip. Group the possible
    # endpoints by X and allow every Z between their extremes in the last
    # contact test. Keep the reverse additions themselves discrete.
    points = {(1802,-4154-k/2048) for k in range(800,1691)}
    for q in range(7):
        for x in {x for x,z in points}:
            zs = [F(z) for a,z in points if x==a]
            center = (min(zs)+max(zs))/2
            spread = (max(zs)-min(zs))/2
            for ys in HEIGHTS:
                exclude_last_contact((x,center),ys,spread)
        points = quarter(points,SPEED+q//4)
        print("Strip",q+1,"quarters earlier",len(points),"predecessors")
        if q==5:
            highest_deck = max(floor_y(*p,1583) for p in points)
    assert {x for x,z in points}=={2332.990234375}
    rail = min(floor_y(*p,888) for p in points)
    assert rail-highest_deck>100
    print("Minimum drop from 888 to 1583",rail-highest_deck)
    assert len(points)==1782 and not quarter(points,SPEED+1)
    return points


def replay(movie,rail):
    g = PRIOR["game"]
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior") == g.address("bhvExclamationBox")
            and g.read(p+".oPosX") == -6385 and g.read(p+".oPosZ") == 5770]
    star, parent = g.address("bhvSpawnedStar"), g.address(box)

    def read(field):
        return g.read("gMarioState."+field)

    def put(field,value):
        g.write("gMarioState."+field,value)

    def xz():
        return read("pos[0]"), read("pos[2]")

    def step(pad=V["NEUTRAL"]):
        b,x,y = pad
        assert not b & V["A"]
        EAST["advance"](g, True, (b|V["A"],x,y))

    def last_wall():
        pushes = ENTRY["pushes"](g)
        return pushes[-1]["surface"]+683 if pushes else None

    # Reproduce the prepared upper example. Later diagnostic changes
    # below do not count toward a controller-only solution.
    for _,pad in EAST["inputs"](EAST["pads"](movie)[:3584], True):
        EAST["advance"](g, True, pad)
    assert read("forwardVel") == EAST["PEAK"]
    for pad in FINISH["REAR"]+[V["NEUTRAL"]]*(30-len(FINISH["REAR"])):
        step(pad)
    for i,v in enumerate((2225.,-1919.6986083984375,-2556.415283203125)):
        put(f"pos[{i}]",v)
    put("floor",g.address("sSurfacePool[858]"))
    put("floorHeight",read("pos[1]"))
    put("faceAngle[1]",-20330)
    put("forwardVel",337.2113)
    def finish():
        step()
        if last_wall() != 1186:
            return
        assert read("faceAngle[1]") == -20470
        for _ in range(3):
            step()
        assert last_wall() == 1041
        step()
        step()
        assert read("faceAngle[1]") == -7554 and read("forwardVel") == -(SPEED-10)
        step()
        assert last_wall() == 1189
        for _ in range(4):
            step()
        if not ENTRY["pair"](g) or read("action") != V["AIR"]:
            return
        assert read("forwardVel") == SPEED-15
        for j,pad in enumerate(V["TAILS"]["upper"],1):
            step(pad)
            if j == 2:
                assert read("action") == V["LAND"] and read("floor") == g.address("sSurfacePool[350]")
            if j == 61:
                assert g.read(box+".oAction") == 3
            if j == 70:
                child, = [g.address(t) for t in pool if g.read(t+".behavior") == star
                          and g.read(t+".parentObj") == parent]
        assert j == 173 and read("usedObj") == child and read("action") == 0x1904
        return True
    for n in range(1,14):
        step()
        if n==11:
            initial = g.save_state()
            x11,z11 = xz()
            assert read("pos")==[2098.158447265625,-2084.350341796875,-3930.559814453125]
            assert read("forwardVel")==-(SPEED+2) and read("faceAngle[1]")==-12194
        if n==12:
            before = g.save_state()
            assert last_wall()==1185
            assert read("forwardVel")==SPEED+1 and read("faceAngle[1]")==YAW
        if n==13:
            assert read("pos")==[1921.78564453125,-2114.735595703125,-4161.33447265625]
            assert read("forwardVel")==SPEED and read("faceAngle[1]")==YAW
            at = g.save_state()

    # Set the stage floor at the tested starting point rather than copying
    # the height reached at a different X/Z. Also reach 1802 by one ordinary
    # unpushed ground update from each of its two binary32 predecessors.
    for dest in SHIFTED:
        for pos in ([dest]+sorted(PREVIOUS) if dest==TARGET else [dest]):
            g.load_state(at if pos==dest else before)
            x,z = pos
            y = floor_y(x,z)
            for k,d in enumerate((x,y,z)):
                put(f"pos[{k}]",d)
            put("floorHeight",y)
            put("floor",g.address("sSurfacePool[835]"))
            if pos!=dest:
                step()
                assert not ENTRY["pushes"](g)
            assert xz()==dest and read("pos[1]")==read("floorHeight")==floor_y(*dest)
            assert read("floor")==g.address("sSurfacePool[835]")
            assert read("forwardVel")==SPEED and read("faceAngle[1]")==YAW
            step()
            step()
            assert last_wall()==1044 and xz()==BASE["position"](15)
            step()
            step()
            assert xz()==(R["X"],-4663.193359375) and finish()
            print("Pickup at corrected height, from",pos,y,"via",dest)

    # All static hits at X = 1802, plus a one-float miss at each end.
    # Recompute the height on 1518 before each prepared trial.
    exact,won = [],[]
    for k in range(799,1692):
        g.load_state(at)
        z = -4154-k/2048
        y = floor_y(1802,z)
        for j,v in enumerate((1802.,y,z)):
            put(f"pos[{j}]",v)
        put("floorHeight",y)
        assert read("floor")==g.address("sSurfacePool[835]")
        step()
        step()
        assert last_wall() in (1044,1049)
        step()
        step()
        if xz() in R["TARGETS"]:
            assert read("pos[1]")==R["Y"] and read("faceAngle[1]")==R["YAW"]
            assert read("forwardVel")==-R["SPEED"]
            exact.append(k)
        if finish():
            won.append(k)
    print("JP pickups at X 1802",len(won),"exact",exact)
    assert won==list(range(800,1691)) and exact==list(range(970,979))

    # Standalone first-quarter experiment. The reversed rail point is
    # normally mid-update. Start an update there with one extra unit of
    # speed to reproduce the next quarter after deceleration.
    for x,z in sorted(rail):
        g.load_state(before)
        y = floor_y(x,z,888)
        for j,v in enumerate((x,y,z)):
            put(f"pos[{j}]",v)
        put("floor",g.address("sSurfacePool[205]"))
        put("floorHeight",y)
        put("forwardVel",SPEED+2)
        step()
        assert not ENTRY["pushes"](g) and read("forwardVel")==SPEED+1
        assert read("pos[0]")==2256.947265625 and read("pos[1]")==y
        assert read("floor")==g.address("sSurfacePool[900]")
        assert read("floorHeight")==floor_y(*xz(),1583)
        assert read("action")==V["AIR"] and y-read("floorHeight")>100
    print("Isolated rail quarters leaving ground",len(rail))

    # Vary only Z before 1185. Count the trajectories that reflect on
    # 1185/1186, turn on 1044, enter the original 890 exactly and collect.
    hits=[]
    for k in range(-4096,4096):
        g.load_state(initial)
        put("pos[2]",z11+k/4096)
        step()
        w=last_wall()
        if w not in (1185,1186) or read("faceAngle[1]")!=YAW:
            continue
        a=xz()
        step()
        if ENTRY["pushes"](g):
            continue
        b=xz()
        step()
        step()
        if last_wall()!=1044:
            continue
        step()
        step()
        if xz() not in R["TARGETS"]:
            continue
        assert read("pos[1]")==R["Y"] and read("faceAngle[1]")==R["YAW"]
        assert read("forwardVel")==-R["SPEED"]
        d=xz()
        if finish():
            hits.append((k,w,a,b,d))
    assert [p[0] for p in hits]==list(range(-11,7))
    assert {p[1] for p in hits}=={1185}
    assert {p[3][0] for p in hits}=={1921.78564453125}
    print("1185 sweep",len(hits),"of 8192, distinct shifts",len({p[3] for p in hits}),
          "exact members",len({p[4] for p in hits}))
    print("Endpoint cases",hits[0],hits[-1])


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    args = ap.parse_args()
    reverse()
    other_arrivals()
    replay(args.movie,deck_strip())
