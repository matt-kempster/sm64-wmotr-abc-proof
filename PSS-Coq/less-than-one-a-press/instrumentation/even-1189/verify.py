"""Controller test for the exact speed before 1189, then a separate facing diagnostic."""
import argparse
from collections import Counter
import csv
import math
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
V = runpy.run_path(str(HERE.parent / "incoming-1189/verify.py"))
E, ENTRY, A = V["EAST"], V["ENTRY"], V["A"]
T = 314.2113037109375
PADS = V["PADS"]["turn"].copy()
PADS[3602-3585:3604-3585] = [(0, -75, -74), (0, 11, -98)]
assert len(PADS) == 24
FIELDS = "trial,sample,action,x,y,z,vx,vy,vz,speed,yaw,floor,walls".split(",")


def offset_test(g, cp, step, read, box, floor):
    # Give the even heading, then vary Z by k binary32 steps. Keep all
    # remaining fields, including X, speed and camera, at the controller values.
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    star, parent = g.address("bhvSpawnedStar"), g.address(box)
    passed = []
    for k in range(6145):
        g.load_state(cp)
        z = read("pos[2]") + k/2048
        g.write("gMarioState.pos[2]", z)
        g.write("gMarioState.faceAngle[1]", -7554)
        step()
        assert ENTRY["pushes"](g)[-1]["surface"]+683 == 1189
        assert read("forwardVel") == T-1 and read("faceAngle[1]") == -14096
        for _ in range(4):
            step()
        if not ENTRY["pair"](g) or read("action") != V["AIR"]:
            continue
        assert read("forwardVel") == T-5 and read("floorHeight") == -8191
        passed.append(k)
        if k in (passed[0], 2048):
            print("offset", k, z, "launch", read("pos"), flush=True)
        child = None
        for j, pad in enumerate(V["TAILS"]["turn"], 1):
            step(pad)
            if j == 2:
                assert read("action") == V["LAND"] and floor[read("floor")] == 1033
            if j == 61:
                assert g.read(box+".oAction") == 3
            if j == 70:
                child, = [g.address(p) for p in pool if g.read(p+".behavior") == star
                           and g.read(p+".parentObj") == parent]
        assert j == 173 and read("usedObj") == child and read("action") == 0x1904, k
    assert passed == list(range(1859,3106))
    print("Offset pickups", len(passed), "out of 6145", passed[0], passed[-1],
          "gap count", sum(b != a+1 for a,b in zip(passed,passed[1:])),flush=True)


def verify(args, held):
    g = E["STAGE"]["enter_slide"](held)
    floor = {g.address(f"sSurfacePool[{i}]"): 683+i+sum(i >= c for c in (968,970,972,974,1094))
             for i in range(1126)}
    box, = [p for p in (f"gObjectPool[{i}]" for i in range(240))
            if g.read(p+".behavior") == g.address("bhvExclamationBox")
            and g.read(p+".oPosX") == -6385 and g.read(p+".oPosZ") == 5770]

    def read(key):
        return g.read("gMarioState." + key)

    def step(pad=V["NEUTRAL"]):
        b, x, y = pad
        assert not b & A
        E["advance"](g, held, (b | (A if held else 0), x, y))

    def state():
        return (f"{read('action'):08x}", *read("pos"), *read("vel"), read("forwardVel"),
                read("faceAngle[1]"), floor.get(read("floor"), -1))

    def walls():
        return " ".join(str(e["surface"]+683) for e in ENTRY["pushes"](g))

    def sweep(cp):
        # Group for a sampled continuation, without assuming equal futures
        # for unobserved state such as the camera, slide fields and timers.
        reps = {}
        exact = 0
        for x in range(-128, 128):
            for y in range(-128, 128):
                g.load_state(cp)
                step((8, x, y))
                step(PADS[-1])
                if read("action") == V["DECEL"]:
                    assert read("forwardVel") == -(T+62) and read("faceAngle[1]") == 0
                    exact += 1
                    reps.setdefault(state(), (x,y))
        assert (exact, len(reps)) == (65311, 233)
        results = Counter()
        for x, y in reps.values():
            g.load_state(cp)
            step((8, x, y))
            step(PADS[-1])
            for n in range(3609, 3676):
                step()
                assert not ENTRY["pair"](g)
                if n == 3670:
                    results[(read("forwardVel"),read("faceAngle[1]"))] += 1
        assert results == {(0.,0):111, (-T,-24158):74, (-T,8602):48}
        print("C-up sticks at 3607", exact, "give the target speed schedule")
        print("Distinct groups at 3608", len(reps), "representatives at 3670", results, flush=True)

    for _, pad in E["inputs"](E["pads"](args.movie)[:3584], held):
        E["advance"](g, held, pad)
    assert read("forwardVel") == E["PEAK"]
    base = g.save_state()
    rows, history = [], {}
    for n in range(3585, 3721):
        step(PADS[n-3585] if n <= 3608 else V["NEUTRAL"])
        assert not ENTRY["pair"](g) and g.read(box+".oAction") == 2
        if n == 3606:
            before = g.save_state()
        if 3608 <= n <= 3670:
            assert read("action") == V["DECEL"] and abs(read("forwardVel")) == T+3670-n
            assert g.read("gCameraMovementFlags") & 0x2000
            history[n] = (*read("pos"), read("forwardVel"), read("faceAngle[1]"), floor[read("floor")])
        if n == 3670:
            assert history[n] == (1811.275390625,-2262.014404296875,-5658.0029296875,-T,-24158,1508)
            point = g.save_state()
        if n == 3672:
            assert walls().split()[-1] == "1187"
        if 3602 <= n <= 3608 or n in (3614,3637,3652,3658,3720) or 3665 <= n <= 3675:
            rows.append(["controller",n,*state(),walls()])
    if held and args.export:
        with args.export.open("w") as f:
            for n, data in history.items():
                print(n,*data,file=f)
    # A faster exact-speed schedule from the earlier direct route. Preserve
    # its other inputs and let the game decide the last push on the seam.
    g.load_state(base)
    fast = ENTRY["controls"](HERE.parent/"feed-1041/inputs.csv", 3585)["direct"]
    fast[3602-3585:3604-3585] = [(0,-41,-88), (0,-74,-105)]
    for n in range(3585, 3677):
        step(fast[n-3585] if n-3585 < len(fast) else V["NEUTRAL"])
        assert not ENTRY["pair"](g) and g.read(box+".oAction") == 2
        if n == 3652:
            assert read("forwardVel") == -(T+19) and read("faceAngle[1]") == 9468
            assert walls().split() == ["1008"]*3+["1007"]
        if n == 3671:
            assert read("forwardVel") == T and read("faceAngle[1]") == 14494
        if n in (3602,3603,3608,3614,3637,3652,3671,3676):
            rows.append(["faster",n,*state(),walls()])
    # Try to keep the extra unit while moving west to the 1008 side of
    # the seam. These are genuine input changes on the same direct prefix.
    for case, sticks in (
        ("edge", [(-56,-50), (-30,-101), (-65,-107), (-30,-82), (-84,-87)]),
        ("blocked", [(-60,-58), (-57,-75), (-58,-83), (-60,-96), (-83,-106)]),
    ):
        g.load_state(base)
        fast[3599-3585:3604-3585] = [(0,x,y) for x,y in sticks]
        for n in range(3585,3653):
            step(fast[n-3585] if n-3585 < len(fast) else V["NEUTRAL"])
            if n in (3607,3608,3652):
                rows.append([case,n,*state(),walls()])
            if n == 3607:
                assert read("forwardVel") == -(T+64) and read("pos[2]") == 6475
                if held and args.wall and case == "edge":
                    cp = g.save_state()
                    hits = Counter()
                    for i in range(-5997*2048, -5973*2048+1):
                        g.load_state(cp)
                        g.write("gMarioState.pos[0]", i/2048)
                        step(fast[-1])
                        hits[(read("forwardVel"), read("pos[2]"), walls())] += 1
                    print("Prepared 3607 X sweep", hits.most_common(5), flush=True)
                    assert sum(hits.values()) == 49153
                    assert all(s == 0 and z == 6139 and "1650" in w.split() for s,z,w in hits)
                    g.load_state(cp)
            if n == 3608 and case == "blocked":
                assert read("forwardVel") == 0 and walls().split()[-1] == "1650"
                break
            if n == 3652:
                assert read("forwardVel") == -(T+19) and walls().split()[-1] == "1007"
    # This separate diagnostic grants the desired yaw, keeping speed and position.
    g.load_state(point)
    g.write("gMarioState.faceAngle[1]", -7554)
    for j in range(1,6):
        step()
        rows.append(["supplied_yaw",3670+j,*state(),walls()])
        assert not ENTRY["pair"](g)
        if j == 1:
            assert walls().split()[-1] == "1189" and read("faceAngle[1]") == -14096
        if j == 4:
            assert "1038" in walls().split()
    if held and args.offsets:
        offset_test(g, point, step, read, box, floor)
    if held and args.sticks:
        sweep(before)
    return rows, history


def distances(history):
    with (HERE/"finishes.csv").open(newline="") as f:
        points = [(int(r["start_x"]), float(r["start_z"])) for r in csv.DictReader(f) if r["A"] == "1"]
    x,_,z = history[3670][:3]
    print("Nearest of 255 in X/Z", min((math.hypot(a-x,b-z),a,b) for a,b in points))
    # Back up the whole successful strip by seven straight, unpushed
    # quarters, using the same model as the earlier feed-1041 distance test.
    road = runpy.run_path(str(HERE.parent/"feed-1041/distance.py"))
    for u, w in road["GATES"]:
        assert road["section"](0, u, -3200, -2000)[1] == w
    original = road["rows"](HERE.parent/"incoming-1189")["upper","prepared",20]
    assert int(original["yaw"]) == -20470 and road["speed"](original) == T+3
    assert -float(original["vx"])/(T+3) > .9238 and -float(original["vz"])/(T+3) > .3826
    # Allow 1 extra unit of position error per axis over the seven quarters.
    radius = .98*(7*(T+3)+3)/4
    assert 1622.33544921875+.9238*radius-1 > 2124
    assert -5041.17431640625+.3826*radius-1 > -4834
    for n in (3652,3653):
        x,_,z,f,_,_ = history[n]
        full = 3667-n-2
        travel = road["budget"](abs(f), full)+(T+4)/4
        need = road["shortest"]((x,z),(2124,-4834))
        print(n, "seven clear quarters, via road",need,"available",travel,"deficit",need-travel)
        assert need > travel
    # Required pre-1041 speed is T+3 at 3667. Give every remaining movement
    # its full length in the most favorable direction, with no added displacement.
    for n in (3657,3658,3665):
        x,_,z,f,_,_ = history[n]
        left = 3667-n
        travel = left*abs(f) - left*(left+1)/2
        dz = max(-5041.17431640625-z, z+5040.7373046875, 0)
        need = math.hypot(x-1622.33544921875,dz)
        print(n, "minimum chord", need, "available", travel, "deficit", need-travel)
        assert (need > travel) == (n >= 3658)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--sticks", action="store_true")
    ap.add_argument("--offsets", action="store_true")
    ap.add_argument("--wall", action="store_true")
    ap.add_argument("--export", type=Path)
    args = ap.parse_args()
    up = verify(args, False)
    rows, history = verify(args, True)
    assert up == (rows, history)
    distances(history)
    obs = HERE/"observations.csv"
    if args.write:
        with obs.open("w", newline="") as f:
            csv.writer(f,lineterminator="\n").writerows([FIELDS]+rows)
    with obs.open(newline="") as f:
        assert list(csv.reader(f)) == [FIELDS]+[[str(v) for v in r] for r in rows]
    print("Controller and diagnostic checkpoints match for both A histories.")


if __name__ == "__main__":
    main()
