"""Controller-only tests at the near-route 1042 exit. Use -B and the guide's local movie."""
import argparse
import csv
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ALT = runpy.run_path(str(HERE.parent / "alternate-1042/verify.py"))
E, V, A = ALT["E"], ALT["BASE"], ALT["A"]
NEAR = ALT["PADS"]["near"]
ZERO = (0, 0, 0)
# B, Z, L, R, C-up/down/left/right. No Start, D-pad or A change.
MASKS = [((i & 0xc0) << 7) | (i & 63) for i in range(256)]
FIELDS = "branch,sample,action,x,y,z,vx,vy,vz,speed,yaw,floor,walls,first_person,slide_camera".split(",")


def verify(movie, held, sweep):
    g = E["STAGE"]["enter_slide"](held)
    floors = {g.address(f"sSurfacePool[{i}]"): 683+i+sum(i >= c for c in (968, 970, 972, 974, 1094))
              for i in range(1126)}
    rows = []

    def rd(field):
        return g.read("gMarioState." + field)

    def tick(q=ZERO):
        b, x, y = q
        assert not b & A
        E["advance"](g, held, (b | (A if held else 0), x, y))

    def movement():
        return (f"{rd('action'):08x}", *rd("pos"), *rd("vel"), rd("forwardVel"), rd("faceAngle[1]"),
                floors[rd("floor")], " ".join(map(str, V["walls"](g))), int(bool(rd("input") & 0x10)),
                int(rd("area.camera.mode") == 9))

    def check(n):
        assert g.read("gCameraMovementFlags") & 0x2000
        assert movement() == baseline[n], (n, movement(), baseline[n])

    for n, q in E["inputs"](E["pads"](movie)[:3584], held):
        E["advance"](g, held, q)
    assert rd("forwardVel") == E["PEAK"] and len(NEAR) == 43
    for q in NEAR[:41]:
        tick(q)
    before = g.save_state()
    baseline, checkpoints = {}, {}
    for n in range(3626, 3701):
        tick(NEAR[n-3585] if n <= 3627 else ZERO)
        if n in (3626, 3627, 3628, 3629) or n >= 3692:
            baseline[n] = movement()
            rows.append(["near", n, *baseline[n]])
        if 3692 <= n <= 3696:
            checkpoints[n] = g.save_state()
            assert rd("action") == ALT["DECEL"] and rd("input") & 16
            assert g.read("gCameraMovementFlags") & 0x2000
            assert rd("area.camera.mode") == 9
            assert not rd("collidedObjInteractTypes")
            assert V["walls"](g) == {3693: [1042, 1042], 3696: [1189, 1190, 1189]}.get(n, [])
        if n == 3693:
            assert rd("forwardVel") == -294.3921203613281
        if n == 3695:
            assert (rd("forwardVel"), rd("faceAngle[1]")) == ALT["CASES"]["near"][2:4]
        if n == 3696:
            assert rd("forwardVel") == 291.3921203613281 and rd("faceAngle[1]") == -10179
            quarter, pushes = 0, []
            for e in g.frame_log():
                if e["type"] == "FLT_BEGIN_MOVEMENT_STEP":
                    quarter += 1
                if e["type"] == "FLT_WALL_PUSH":
                    pushes.append((quarter, 683+e["surface"]))
            assert pushes == [(3, 1189), (4, 1190), (4, 1189)]

    for delay in (1, 2, None):
        g.load_state(before)
        for n in range(3626, 3631):
            _, x, y = NEAR[n-3585] if n <= 3627 else ZERO
            tick((8 if delay and n == 3626+delay else 0, x, y))
            rows.append([f"delay{delay}" if delay else "omit", n, *movement()])
            if n == 3629:
                assert abs(rd("forwardVel")) < 100

    # Every mask individually, repeated through the turn from each start,
    # with a neutral stick or an alternating pair of large stick deflections.
    count = 0
    for start in range(3693, 3697):
        for b in MASKS:
            for move in (False, True):
                g.load_state(checkpoints[start-1])
                for n in range(start, 3697):
                    x, y = ((127, -128) if n & 1 else (-128, 127)) if move else (0, 0)
                    tick((b, x, y))
                    check(n)
                count += 1
    print("Inherited A" if held else "Released A", count, "holds through 1189", flush=True)

    if sweep == "pairs":
        # Every two-poll combination, followed by a neutral 1189 update.
        for b in MASKS:
            g.load_state(checkpoints[3693])
            tick((b, -128, 127))
            check(3694)
            cp = g.save_state()
            for c in MASKS:
                g.load_state(cp)
                tick((c, 127, -128))
                check(3695)
                tick()
                check(3696)
        print("All 65,536 button pairs", flush=True)
    elif sweep == "sticks":
        for n in (3694, 3695):
            for x in range(-128, 128):
                for y in range(-128, 128):
                    g.load_state(checkpoints[n-1])
                    tick((0, x, y))
                    check(n)
            print("All 65,536 stick pairs at", n, flush=True)
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--sweep", choices=["pairs", "sticks"])
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    off = verify(args.movie, False, args.sweep if args.sweep == "sticks" else None)
    on = verify(args.movie, True, args.sweep if args.sweep == "pairs" else None)
    assert off == on
    out = HERE / "observations.csv"
    if args.write:
        with out.open("w", newline="") as fp:
            csv.writer(fp, lineterminator="\n").writerows([FIELDS] + on)
    assert ALT["ENTRY"]["read_rows"](out) == [dict(zip(FIELDS, map(str, row))) for row in on]
