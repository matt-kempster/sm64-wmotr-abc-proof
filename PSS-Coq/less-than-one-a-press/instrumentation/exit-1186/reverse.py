"""Backwards checks for the 1630 departure and two exact assisted JP joins.

Run with the project's JP Wafel Python, optionally passing the local HSG
movie. These are conditional calculations outside Rocq.

For the last ground quarter use before-1190/reverse.py's local movement,
floor and wall-query assumptions. The corridor screen then uses those in
even-1189/prior.py's reverse(), with tighter plane and travel allowances.
The prior turn must leave at 50 +/- .01 from its plane. Bound each partial
travel sum's error by .01 per axis including rounded pushes, and use the
projected static floors in prior.py's floor_choices(). No correction before
the crossing's final update. Within that update allow several pushes, all
along the destination plane with total coefficient at most 400. The result
does not cover other types of contact, entering partway through a crossing,
airborne movement or action changes. Both JP joins still supply motion and
position at 3674, then use controller inputs alone, with A already held.
"""
import argparse
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent.parent
R = runpy.run_path(str(HERE / "before-1190/reverse.py"))
P = R["R"]["PRIOR"]
W = R["WALLS"]
f32 = R["f32"]
S = F(319.6961669921875)
Z = F(-4783.01171875), F(-4782.69580078125)
X = F("2201.90"), F("2201.93")


def previous_floors(box):
    # No change in speed sign or heading in this quarter. Enclose the
    # previous X,Z grid probes with 0.001 slack for the rounded addition.
    dx, dz = P["dyaw"](-20519, 1)
    x, X1, z, Z1 = box
    e = F(1,1000)
    for i, ((_,h,_,_), vs) in R["GROUND"].items():
        vx, vz = [F(f32(h*f32(component*float(S))/4)) for component in (dx,dz)]
        for u, v in product(range(int(x-vx-e), int(X1-vx+e)+1),
                            range(int(z-vz-e), int(Z1-vz+e)+1)):
            if R["contains"](vs,u,v):
                yield R["floor"]((u,v))


def last_quarter():
    (a,_,c,d), _ = W[1186]
    zs = range(int(Z[0]*2048), int(Z[1]*2048)+1)
    assert len(zs) == 648
    for k in zs:
        x = f32(float((50-d-c*F(k,2048))/a))
        assert X[0] <= x <= X[1]
    # The box also includes the JP point, even with small errors from
    # computing the X at plane distance 50.
    assert X[0] <= 2201.919189453125 <= X[1] and Z[0] <= -4782.7236328125 <= Z[1]
    top = max(R["floor"]((int(x),int(z)))[1] for x,z in product(X,Z))
    old = set(previous_floors((*X,*Z)))
    assert {i for i,_ in old} == {1180}
    drop = min(y for _,y in old) - top
    assert drop > 100
    print("Unpushed final quarter from 1180, drop >=",drop)
    hits = list(R["last_queries"]((*X,*Z)))
    assert {(r,h) for r,h,_ in hits} == {
        (50,(1185,)), (50,(1186,)), (50,(1185,1186)), (24,(1185,1186))}
    for radius, walls, box in hits:
        if radius == 24:
            # Lower-only double contact would require the wrong height.
            old = set(previous_floors(box[:4]))
            assert old and all(y+30 > box[5]+1 for _,y in old)
        else:
            # Any upper hit of this pair at the target yaw must turn.
            for i in walls:
                assert abs(P["angle"](i) - (-20519)) < 0x2aaa
                assert P["incoming"](i,-20519) == -11597
    print("Upper hit on 1185/1186 required, incoming yaw -11597")


def endpoints(pts):
    x,z = zip(*pts)
    return ((min(x),max(x)), (min(z),max(z)))


def tighten(target, end, source, speed, yaw, sign):
    # Solve q = p + travel * direction + lambda * destination_normal
    # with the earlier departure p constrained to the source plane strip.
    # Iterate using the possible floor normals at every quarter. The
    # running total of the pushes is between zero and the final lambda.
    a,_,c,_ = W[end][0]
    u,_,w,g = W[source][0]
    dx,dz = map(F,P["dyaw"](yaw,sign))
    err = (-F(1,100),F(1,100))
    travel = (3*(speed+1)*F(97,100),3*(speed+1))
    for _ in range(7):
        q = []
        for x,z,dist,off,xe,ze in product(*target,travel,err,err,err):
            px,pz = x+xe-dist*dx, z+ze-dist*dz
            lam = (u*px+w*pz+g-50+off)/(a*u+w*c)
            q.append((px-lam*a,pz-lam*c,lam))
        start = endpoints([(x,z) for x,z,r in q])
        lam = max(r for x,z,r in q)
        assert 0 < lam < 400
        lo = hi = F(0)
        for j in range(12):
            pts = [(x+dx*d+a*l+t,z+dz*d+c*l+v)
                   for x,z,d,t,v,l in product(*start,(lo,hi),err,err,(0,lam) if j>=8 else (0,))]
            ff = list(P["floor_choices"](endpoints(pts)))
            assert ff
            s = (speed+2-j//4)/4
            lo += min(R["G"][i][0][1] for i in ff)*s
            hi += max(R["G"][i][0][1] for i in ff)*s
        if travel == (lo,hi):
            print(source,"speed",float(sign*(speed+3)),"yaw",yaw,
                  "X,Z",tuple(tuple(map(float,b)) for b in start))
            return start
        travel = lo,hi
    raise AssertionError("Floor ranges did not stabilize")


def check():
    last_quarter()
    target = X,Z
    yaw, sign = -20519, 1
    chain = ((1186,1185), (1044,1049), (1183,890), (1048,1050), (890,1183), (1050,1048))
    for j,(end,other) in enumerate(chain):
        assert W[end][0] == W[other][0]
        yaw, sign = P["incoming"](end,yaw), -sign
        speed = S + 3*j
        points = [(float(x),float(z)) for x,z in product(*target)]
        broad = P["reverse"](points,float(speed),end,*P["dyaw"](yaw,sign))
        if j == 5:
            assert yaw == -19727 and not broad
            print("No earlier turn in this corridor model")
            return
        if end == 1044:
            alt = tighten(target,1044,1185,speed,yaw,sign)
            # Even the projected Z limit with a 101-unit push and nine
            # units of slack cannot produce the alternative departure.
            for i in (1185,1186):
                (_,_,c,_), vs = W[i]
                assert alt[1][0] > max(v[2] for v in vs) + 101*c + 9
                del broad[3,i]
            print("Rejected 1185/1186 on Z before 1044")
        source, second = chain[j+1]
        assert set(broad) == {(3,source),(3,second)}
        target = tighten(target,end,source,speed,yaw,sign)
        if end == 1186:
            assert target[0][0] <= 1479.8834228515625 <= target[0][1]
            assert target[1][0] <= -4364.23486328125 <= target[1][1]


def prepared(movie):
    e = runpy.run_path(str(HERE / "before-1190/eight.py"))
    st, neutral, entry = e["S"], e["N"], e["ENTRY"]
    game, floors = st["start"](movie, True)
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if game.read(p+".behavior") == game.address("bhvExclamationBox")
            and game.read(p+".oPosX") == -6385 and game.read(p+".oPosZ") == 5770]
    star = game.address("bhvSpawnedStar")

    def read(k):
        return game.read("gMarioState."+k)

    def put(k,v):
        game.write("gMarioState."+k,v)

    def tick(pad=neutral):
        st["tick"](game,pad,True)

    pads = e["A"]["pads_for"](30480)
    for j in range(3585,3675):
        tick(pads[j-3585] if j-3585 < len(pads) else neutral)
    base = game.save_state()
    for k in (72,73):
        game.load_state(base)
        for i,v in enumerate((1770,-1962.8228759765625,-2952.7255859375-k/4096)):
            put(f"pos[{i}]",v)
        put("floor",game.address("sSurfacePool[901]"))
        put("floorHeight",read("pos[1]"))
        put("forwardVel",335.6961669921875)
        put("faceAngle[1]",-19727)
        print("Prepared 3674",read("pos"))
        assert floors[read("floor")] == 1584
        for j in range(3675,3701):
            tick()
            walls = [h["surface"]+683 for h in entry["pushes"](game)]
            if j in e["TURNS"]:
                assert walls[-1] == e["TURNS"][j]
            if j in e["TURNS"] or j in (3686,3695,3700):
                print(j,read("pos"),read("forwardVel"),read("faceAngle[1]"),walls)
            if j == 3684:
                assert read("pos[2]") == -4029.383056640625-k/4096
            if j == 3686:
                assert read("pos") == [1620.224853515625,-2126.89599609375,-4246.84033203125]
            if j == 3687:
                assert read("pos") == [1479.8834228515625,-2143.14453125,-4364.23486328125]
                assert read("forwardVel") == -S-3 and read("faceAngle[1]") == -11597
            if j == 3690:
                assert read("pos") == [2201.919189453125,-2187.04150390625,-4782.7236328125]
                assert read("forwardVel") == S and read("faceAngle[1]") == -20519
        assert entry["pair"](game)
        for j in range(1,174):
            tick((0,*e["STICKS"][j-1]) if j<=58 else (0x2000,0,0) if j==59 else neutral)
            if j == 2:
                assert read("action") == e["E"]["LAND"] and floors[read("floor")] == 1033
            if j == 61:
                assert game.read(box+".oAction") == 3
            if j == 70:
                child, = [game.address(p) for p in pool if game.read(p+".behavior") == star
                          and game.read(p+".parentObj") == game.address(box)]
        assert read("usedObj") == child and read("action") == 0x1904
        print("Box child pickup at 3873")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",nargs="?",type=Path)
    args = ap.parse_args()
    check()
    if args.movie is not None:
        prepared(args.movie)
