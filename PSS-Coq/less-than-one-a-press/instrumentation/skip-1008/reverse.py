"""Reverse the 896 pre-1041 targets and check a nearby 1186 approach in JP.

Use the Wafel pilot Python from the workspace root with the local movie
and the same surface dump as even-1189/prior.py. This is a conditional
static-geometry screen and a prepared replay test outside the Rocq result.

Assume the last departure from a rail has X <= 2275 and satisfies the
outward wall, query height, projection and 49-51 plane-distance bounds
of even-1189/prior.py. Subsequent motion is straight yaw -20470 with unit
losses, floor normal Y in [.97,1], no pushes and at most 1 unit of error
on each coordinate. In the tighter eight-quarter check use the recorded
binary32 velocity components and ordinary rounded position updates on
static floors whose vertex Y ranges overlap [-3000,-1400]. No allowance
for altered heading, additional pushes or action changes.
"""
import argparse
from functools import lru_cache
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
PREV = HERE.parent / "even-1189"
PRIOR = runpy.run_path(str(PREV / "prior.py"))
REV = runpy.run_path(str(PREV / "reverse.py"))
F = runpy.run_path(str(PREV / "finishes.py"))
V, EAST, ENTRY = F["V"], F["EAST"], F["ENTRY"]
f32, contains = REV["f32"], REV["contains"]
SPEED, YAW = 317.2113037109375, -20470
X = 1622.33544921875
TARGETS = {(X, -5040-k/2048) for k in range(1510, 2406)}
UPPER = PRIOR["R"]


def position(n):
    return tuple(float(UPPER[n][field]) for field in ("x", "z"))


def broad(points):
    # Even at the smallest projected X speed, three movements would
    # have to begin beyond the eastern limit. Include k = 0.
    dx, dz = PRIOR["dyaw"](YAW, 1)
    (xl, xh), (zl, zh) = PRIOR["bounds"](points)
    assert xl - dx*.97*3*SPEED - 1 > 2275
    for k in range(3):
        d = k*SPEED + k*(k-1)//2
        a, b = xl-dx*.97*d-1, xh-dx*d+1
        c, e = zl-dz*.97*d-1, zh-dz*d+1
        corners = [(a,c), (b,c), (b,e), (a,e)]
        ids = {i for i, _ in PRIOR["candidates"](corners, dx, dz)}
        assert ids == ({1185,1186,1187,1188} if k == 2 else set())
    print("Possible last turns under broad conditions", sorted(ids), "two updates earlier")


@lru_cache(None)
def undo(end, amount):
    # A reversed addition must lie within half a spacing of end-amount.
    # X can cross 2048, where the spacing doubles. On X use the finer
    # lattice, testing adjacent representable values on either side.
    center = f32(end-amount)
    assert 1024 < center < 4096 or -8192 < center < -4096
    step = 2**-13 if center > 0 else 2**-11
    start = (center+i*step for i in range(-3,4))
    return tuple(v for v in start if f32(v) == v and f32(v+amount) == end)


def reverse(points):
    # These bounds include the whole reverse cone, allowing a unit of
    # coordinate slack. Filter out only floors with disjoint projections.
    (xl,xh), (zl,zh) = PRIOR["bounds"](points)
    dx, dz = PRIOR["dyaw"](YAW, 1)
    assert 1610 < xl-2 and xh-dx*(2*SPEED+1)+2 < 2300
    assert -5050 < zl-2 and zh-dz*(2*SPEED+1)+2 < -4700
    floors = [(ny,vs) for ny,vs in REV["floors"](PRIOR["dump"])
              if min(t[0] for t in vs) <= 2300 and max(t[0] for t in vs) >= 1610
              and min(t[2] for t in vs) <= -4700 and max(t[2] for t in vs) >= -5050]
    for q in range(8):
        sample = UPPER[20-q//4]
        speed = SPEED + q//4
        vx, vz = f32(dx*speed), f32(dz*speed)
        assert (int(sample["yaw"]), float(sample["speed"])) == (YAW, speed)
        assert (vx,vz) == (float(sample["vx"]), float(sample["vz"]))
        prev = set()
        for ny, vs in floors:
            u, w = f32(vx*ny/4), f32(vz*ny/4)
            for x,z in points:
                for a,b in product(undo(x,u),undo(z,w)):
                    if contains(vs,a,b):
                        prev.add((a,b))
        points = prev
        if q == 3:
            assert all(1024 < x < 2048 for x,_ in points)
    return points


def geometry():
    assert len(TARGETS) == 896
    broad(TARGETS)
    starts = reverse(TARGETS)
    # Include everything in the inverse images, even if the initial wall
    # check would immediately correct the position before movement.
    assert starts == {(2205.955322265625, -4798.99365234375-k/2048) for k in range(896)}
    assert reverse({position(20)}) == {position(18)}
    walls = PRIOR["W"]
    for wall in (1186,1188):
        (u,v,w,c), _ = walls[wall]
        assert v == 0 and walls[wall-1][0] == walls[wall][0]
        ds = [u*x+w*z+c for x,z in starts]
        print("Stored coefficients, departure plane", wall, min(ds), max(ds))
        assert max(ds) < 47
        if wall == 1186:
            x,z = position(18)
            assert abs(u*x+w*z+c-50) < .001
    assert PRIOR["incoming"](1186,YAW) == -11646
    assert PRIOR["incoming"](1188,YAW) == -7884
    # The genuine upper control has an earlier 1044/1049 turn in the
    # prior study's alternating-corridor model.
    before = PRIOR["reverse"]([position(18)], SPEED+2, 1186, *PRIOR["dyaw"](-11646,-1))
    assert set(before) == {(3,1044),(3,1049)}
    return starts


def replay(movie, starts):
    g = PRIOR["game"]
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior") == g.address("bhvExclamationBox")
            and g.read(p+".oPosX") == -6385 and g.read(p+".oPosZ") == 5770]
    star, parent = g.address("bhvSpawnedStar"), g.address(box)

    def read(field):
        return g.read("gMarioState."+field)

    def put(field,value):
        g.write("gMarioState."+field, value)

    def xz():
        return read("pos[0]"), read("pos[2]")

    def step(pad=V["NEUTRAL"]):
        b,x,y = pad
        assert not b & V["A"]
        EAST["advance"](g,True,(b | V["A"],x,y))

    def last_wall():
        return ENTRY["pushes"](g)[-1]["surface"] + 683

    # Use the upper replay's preparation and measure what the engine
    # actually does at the last two wall turns before 1041.
    for _,pad in EAST["inputs"](EAST["pads"](movie)[:3584],True):
        EAST["advance"](g,True,pad)
    assert read("forwardVel") == EAST["PEAK"]
    for pad in F["REAR"] + [V["NEUTRAL"]]*(30-len(F["REAR"])):
        step(pad)
    for i,v in enumerate((2225., -1919.6986083984375, -2556.415283203125)):
        put(f"pos[{i}]",v)
    put("floor",g.address("sSurfacePool[858]"))
    put("floorHeight",read("pos[1]"))
    put("faceAngle[1]",-20330)
    put("forwardVel",337.2113)
    for n in range(1,21):
        step()
        if n == 15:
            assert last_wall() == 1044 and xz() == position(15)
            assert read("faceAngle[1]") == -11646 and read("forwardVel") == -(SPEED+5)
        if n == 17:
            assert read("pos") == [2050.531982421875,-2175.08544921875,-4663.193359375]
            assert read("forwardVel") == -(SPEED+3) and read("faceAngle[1]") == -11646
            before = g.save_state()
        if n == 18:
            assert last_wall() == 1186 and xz() == position(18)
            assert read("floor") == g.address("sSurfacePool[938]")
            assert read("faceAngle[1]") == YAW and read("forwardVel") == SPEED+2
            after = g.save_state()
        if n in (19,20):
            assert not ENTRY["pushes"](g) and xz() == position(n)

    # Test each reconstructed point on floor 1621 with the upper history.
    # The pre-action correction is visible at FLT_EXECUTE_ACTION, before
    # the quarter-step wall events. No Y tolerance is inferred from this.
    (u,v,w,c), vs = next((tuple(map(float,t[1:5])),
                           [tuple(map(int,t[k:k+3])) for k in (5,8,11)])
                          for t in map(str.split,PRIOR["dump"].read_text().splitlines())
                          if t[0]=="1621")
    shifts = []
    for x,z in sorted(starts):
        assert contains(vs,x,z)
        y = f32(-f32(f32(f32(u*int(x))+f32(w*int(z)))+c)/v)
        g.load_state(after)
        for i,value in enumerate((x,y,z)):
            put(f"pos[{i}]",value)
        put("floorHeight",y)
        step()
        event = next(e for e in g.frame_log() if e["type"] == "FLT_EXECUTE_ACTION")
        shifts.append(x-event["pos"][0])
        step()
        assert xz() not in TARGETS
    assert min(shifts) > 4.53
    print("Post-1186 starts", len(shifts), "pre-movement west shifts", min(shifts), max(shifts))

    def trial(k):
        g.load_state(before)
        z = -4662-k/2048
        put("pos[2]",z)
        step()
        assert last_wall() == 1186 and read("faceAngle[1]") == YAW
        p = xz()
        step()
        step()
        assert read("forwardVel") == SPEED and read("faceAngle[1]") == YAW
        q = xz()
        assert q not in TARGETS
        step()
        assert last_wall() == 1041
        step()
        step()
        assert read("faceAngle[1]") == -7554 and read("forwardVel") == -(SPEED-3)
        step()
        assert last_wall() == 1189
        for _ in range(4):
            step()
        if not ENTRY["pair"](g) or read("action") != V["AIR"]:
            return
        assert read("forwardVel") == SPEED-8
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
        return k,z,p,q

    rows = []
    for k in range(4096):
        result = trial(k)
        if result:
            rows.append(result)
    assert [r[0] for r in rows] == list(range(2271,3161))
    assert len({r[2] for r in rows}) == len({r[3] for r in rows}) == 889
    assert any(p == position(18) and q == position(20) for _,_,p,q in rows)
    print("Successful pre-1186 Z values", len(rows), "of 4096. Endpoints (index,Z,1186 XZ,pre-1041 XZ)")
    print(rows[-1])
    print(rows[0])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    replay(parser.parse_args().movie, geometry())
