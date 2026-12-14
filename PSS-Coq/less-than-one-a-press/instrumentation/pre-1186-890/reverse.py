"""Conditional reverse check for all 890 pre-1186 points, and a JP replay.

Use the workspace's Wafel Python and local movie as for skip-1008/reverse.py.
This is a finite calculation outside Rocq. Assume an outward rail departure
with X >= 620, height, projection and plane-distance conditions from the
even-1189/prior.py candidates() filter. Until reaching the target, require
unchanged heading, unit deceleration, ground normal Y in [.97,1], no pushes
and <=1 total coordinate error per axis. For the precise eight-quarter
inverse use rounded binary32 additions on static projected floors whose
vertex Y ranges overlap [-3000,-1400].

For each additional earlier turn require the alternating corridor and
travel assumptions in even-1189/prior.py, including no corrections before
the final update. At the 1185/1186 turn allow corrections on either that
plane or 890/1183 during that update, with total coefficient <=400. A last
turn on 890/1183 must retain its hit Z within 1. These assumptions need
not hold for other angles, extra contacts, or different actions.
"""
import argparse
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
BASE = runpy.run_path(str(HERE.parent / "skip-1008/reverse.py"))
PRIOR, REV, FINISH = BASE["PRIOR"], BASE["REV"], BASE["F"]
V, EAST, ENTRY = BASE["V"], BASE["EAST"], BASE["ENTRY"]
f32, undo, contains = BASE["f32"], BASE["undo"], BASE["contains"]
X, Y = 2050.531982421875, -2175.08544921875
SPEED, YAW = 320.2113037109375, -11646
SHIFTED = ((1802,-4154.47509765625),(1822,-4155.6201171875),
                (1842,-4156.765625),(1852,-4157.337890625),(1872,-4158.4833984375))
DX, DZ = PRIOR["dyaw"](YAW, -1)
TARGETS = {(X, -4662-k/2048) for k in range(2271,3161)}


def straight():
    # Six westward reverse updates already exceed the allowed X range.
    zl, zh = PRIOR["bounds"](TARGETS)[1]
    assert X-.97*6*SPEED*DX+1 < 620
    for k in range(6):
        d = k*SPEED + k*(k-1)//2
        a,b = X-DX*d-1, X-DX*.97*d+1
        c,e = zl-DZ*.97*d-1, zh-DZ*d+1
        poly = [(a,c), (b,c), (b,e), (a,e)]
        ids = {i for i,_ in PRIOR["candidates"](poly, DX,DZ)}
        assert ids == ({1044,1049} if k == 2 else set())
    print("Last wall: 1044 or 1049 two updates before the targets")

    # Keep every floor whose projected bounding box could meet the
    # reverse cone, without assuming an order among overlapping floors.
    assert X-DX*(2*SPEED+1)-2 > 1460 and X+2 < 2060
    assert zl-2 > -4670 and zh-DZ*(2*SPEED+1)+2 < -4350
    floors = [(ny,vs) for ny,vs in REV["floors"](PRIOR["dump"])
              if min(t[0] for t in vs) <= 2060 and max(t[0] for t in vs) >= 1460
              and min(t[2] for t in vs) <= -4350 and max(t[2] for t in vs) >= -4670]
    pairs = {(t,t) for t in TARGETS}
    for q in range(8):
        s = SPEED+q//4
        vx,vz = f32(s*DX), f32(s*DZ)
        previous = set()
        for ny,vs in floors:
            u,w = f32(ny*vx/4), f32(ny*vz/4)
            for (x,z),target in pairs:
                for a,b in product(undo(x,u), undo(z,w)):
                    if contains(vs,a,b):
                        previous.add(((a,b),target))
        pairs = previous
    expected = {((x,z+279.07275390625), (X,z)) for _,z in TARGETS
                for x in (1478.7445068359375,1478.74462890625)}
    assert pairs == expected and len(pairs) == 1780
    assert (BASE["position"](15),(X,-4663.193359375)) in pairs
    # The .01 band is a separate assumption, not a verified tolerance
    # for every possible wall resolution.
    walls = PRIOR["W"]
    (u,v,w,c), _ = walls[1044]
    assert v == 0 and walls[1044][0] == walls[1049][0]
    narrow = [(p,t) for p,t in pairs if abs(u*p[0]+w*p[1]+c-50) <= .01]
    count = len({t for _,t in narrow})
    assert len(narrow) == 1062 and count == 533
    print("1044 exit bounds", PRIOR["bounds"]([p for p,_ in pairs]))
    print("Within 0.01 of distance 50:", len(narrow), "candidate exits for", count, "targets")
    return pairs


def earlier(pairs):
    # A superset of compatible points suffices for each earlier crossing.
    # In each pair of coplanar walls the heading calculation is identical.
    walls = PRIOR["W"]
    for a,b in ((1044,1049),(1185,1186),(1048,1050),(890,1183)):
        assert walls[a][0] == walls[b][0]
    targets = [p for p,_ in pairs]
    yaw, sign = YAW, -1
    regions = {15: PRIOR["bounds"](targets)}
    for j,(current,prior,other,angle) in enumerate((
            (1044,1185,1186,-19922), (1185,1048,1050,-12194),
            (1048,890,1183,-20452), (890,1048,1050,-12316))):
        yaw = PRIOR["incoming"](current,yaw)
        sign = -sign
        assert yaw == angle
        if current == 1185:
            # Replacing lambda*n890 by lambda*n1185 in the projection
            # changes the endpoint by lambda*(n1185 - n890).
            u,_,w,_ = walls[1185][0]
            assert walls[890][0] == (-1.,0.,0.,2275.)
            targets = targets + [(x+400*(u+1),z+400*w) for x,z in targets]
        allowed = PRIOR["reverse"](targets,SPEED+2+3*j,current,*PRIOR["dyaw"](yaw,sign))
        if current == 1044:
            for alt in (890,1183):
                # The apparent alternative misses the projected Z span.
                minimum = min(p[2] for p in walls[alt][1])
                maximum = max(z for x,z in allowed.pop((3,alt)))
                assert maximum < -4049 and minimum == -4043 and walls[alt][0][2] == 0
        assert set(allowed) == {(3,prior),(3,other)}
        targets = allowed[3,prior] + allowed[3,other]
        sample = BASE["UPPER"][12-3*j]
        assert int(sample["yaw"]) == yaw
        assert float(sample["speed"]) == sign*(SPEED+5+3*j)
        (xl,xh),(zl,zh) = PRIOR["bounds"](targets)
        regions[12-3*j] = ((xl,xh),(zl,zh))
        assert xl <= float(sample["x"]) <= xh and zl <= float(sample["z"]) <= zh
        print("Surviving planes", prior, other, "speed", sample["speed"], "yaw", yaw)
    return regions


def replay(movie,pairs):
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

    # Reproduce the assisted upper start. The first sweep changes only Z
    # just before 1044. A separate test changes X and Z one update earlier.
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
    for n in range(1,15):
        step()
        if n == 13:
            earlier_state = g.save_state()
        if n % 3 == 0:
            assert last_wall() == (1050,890,1048,1185)[n//3-1]
            assert xz() == BASE["position"](n)
    assert read("pos") == [1619.87353515625,-2129.86767578125,-4268.31689453125]
    assert read("forwardVel") == SPEED+3 and read("faceAngle[1]") == -19922
    before = g.save_state()

    def trial(k):
        g.load_state(before)
        z = -4267-k/2048
        put("pos[2]",z)
        return continuation(k,z)

    def continuation(k,z):
        step()
        if last_wall() not in (1044,1049):
            return
        assert read("forwardVel") == -(SPEED+2) and read("faceAngle[1]") == YAW
        start = xz()
        for speed in (SPEED+1,SPEED):
            step()
            assert read("forwardVel") == -speed and read("faceAngle[1]") == YAW
            assert not ENTRY["pushes"](g)
        entry = xz()
        if entry in TARGETS:
            assert read("pos[1]") == Y and (start,entry) in pairs
        step()
        if last_wall() != 1186:
            return
        assert read("faceAngle[1]") == -20470
        for _ in range(3):
            step()
        assert last_wall() == 1041
        step()
        step()
        assert read("faceAngle[1]") == -7554 and read("forwardVel") == -(SPEED-6)
        step()
        assert last_wall() == 1189
        for _ in range(4):
            step()
        if not ENTRY["pair"](g) or read("action") != V["AIR"]:
            return
        assert read("forwardVel") == SPEED-11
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
        return k,z,start,entry

    rows = []
    for k in range(4096):
        r = trial(k)
        if r:
            rows.append(r)
    assert [r[0] for r in rows] == list(range(2524,3415))
    assert len({r[2] for r in rows}) == len({r[3] for r in rows}) == 888
    exact = [r for r in rows if r[3] in TARGETS]
    assert [r[0] for r in exact] == list(range(2693,2703))
    assert len({r[3] for r in exact}) == 9
    print("Pre-1044 Z trials with pickup",len(rows),"of 4096")
    print("Endpoints (step, Z, 1044 exit, pre-1186 position)", rows[-1],rows[0])
    print("Exact targets among the original 890")
    for r in exact:
        print(r)

    # Start two whole updates before 1044. Supplied X/Z, retained Y,
    # camera, floor and action. These start farther west, allowing more
    # of the final movement to be spent pushing against the rail.
    for x,z in SHIFTED:
        g.load_state(earlier_state)
        assert read("forwardVel") == SPEED+4 and read("faceAngle[1]") == -19922
        assert read("pos[1]") == -2114.735595703125
        put("pos[0]",x)
        put("pos[2]",z)
        step()
        assert not ENTRY["pushes"](g)
        p = xz()
        assert read("forwardVel") == SPEED+3 and read("faceAngle[1]") == -19922
        r = continuation(None,p[1])
        assert r[2:] == (BASE["position"](15),(X,-4663.193359375))
        print("Earlier X/Z, before 1044, exact entry with pickup", (x,z),p,r[3])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    pairs = straight()
    earlier(pairs)
    replay(parser.parse_args().movie, pairs)
