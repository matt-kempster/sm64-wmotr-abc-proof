"""Replay the 255 prepared even-yaw positions through T11 and the box's own star."""
import argparse
import csv
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
STUDY = runpy.run_path(str(HERE.parent / "incoming-1189/approach.py"))
V = STUDY["V"]
EAST, ENTRY = V["EAST"], V["ENTRY"]
REAR = runpy.run_path(str(HERE.parent / "early-turn/verify.py"))["lines"]()["rear"]
MATCHED = ENTRY["controls"](HERE.parent / "lower-t11/finishes.csv", 1)["matched"]
# Replay the first 58 matched stick directions with the sample 3614 camera.
# Generated once at X=1769 by rotating toward the matched intended yaws.
# All 510 tests use these same raw inputs, with no camera or action edits.
STICKS = [
    (10, -106), (-12, -106), (-50, 96), (-103, 31), (-98, 46), (-94, 54),
    (-90, 60), (-37, 101), (-87, 64), (-70, 83), (-106, 0), (-101, -37),
    (-106, -9), (-105, -23), (-106, 10), (-106, 9), (-106, 9), (-103, 30),
    (-105, 23), (-104, 27), (-100, 40), (-101, 36), (-75, 79), (-69, 84),
    (-72, 81), (-72, 81), (-68, 84), (-72, 81), (-74, 79), (-74, 79),
    (-79, 75), (-81, 72), (-85, 67), (-83, 70), (-94, 54), (-90, 60),
    (-82, 71), (-82, 71), (-99, 43), (-50, -96), (-56, -93), (-52, -95),
    (-54, -94), (-52, -95), (-46, -98), (-81, -72), (-88, -63), (-87, -64),
    (-72, -81), (-77, -77), (-82, -71), (-84, -68), (-82, -71), (-80, -74),
    (-82, -71), (-83, -70), (-83, -70), (-84, -68),
]
TAIL = [(0, x, y) for x, y in STICKS] + MATCHED[len(STICKS):]
HEADER = "start_x,start_y,start_z,floor,bounce_x,bounce_z,pair_x,pair_z,A,land,break,child,pickup".split(",")


def surface(x, z):
    # Same two triangles and height interpolation as incoming-1189/approach.py.
    for floor in (1508, 1507):
        n, poly = STUDY["FLOORS"][floor]
        if all((x-a)*(r-c) - (z-c)*(p-a) >= 0
               for (a, _, c), (p, _, r) in zip(poly, poly[1:] + poly[:1])):
            a, b, c = poly[0]
            return floor, b - ((x-a)*n[0] + (z-c)*n[2]) / n[1]
    raise ValueError((x, z))


def check(movie, held):
    game = EAST["STAGE"]["enter_slide"](held)
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if game.read(p + ".behavior") == game.address("bhvExclamationBox")
            and game.read(p + ".oPosX") == -6385 and game.read(p + ".oPosZ") == 5770]
    star, parent = game.address("bhvSpawnedStar"), game.address(box)

    def read(key):
        return game.read("gMarioState." + key)

    def step(pad=V["NEUTRAL"]):
        b, x, y = pad
        assert not b & V["A"]
        EAST["advance"](game, held, (b | (V["A"] if held else 0), x, y))

    # The two histories arrive at the same rear checkpoint, prior to preparation.
    for _, pad in EAST["inputs"](EAST["pads"](movie)[:3584], held):
        EAST["advance"](game, held, pad)
    assert read("forwardVel") == EAST["PEAK"]
    for pad in REAR + [V["NEUTRAL"]] * (30 - len(REAR)):
        step(pad)
    assert read("action") == V["DECEL"] and game.read("gCameraMovementFlags") & 0x2000
    assert len(TAIL) == 173
    cp = game.save_state()

    def prepare(x):
        # Reconstruct each of the earlier launch witnesses. Only the final
        # placement is continued, with no further edits after the first poll.
        z = -5602.562 - (x - 1720) * 402 / 681
        for _ in range(5):
            game.load_state(cp)
            floor, height = surface(x, z)
            for key, value in (("pos[0]", x), ("pos[1]", height), ("pos[2]", z),
                               ("floor", game.address(f"sSurfacePool[{floor - 683}]")),
                               ("floorHeight", height), ("forwardVel", -314.2113),
                               ("faceAngle[1]", -7554)):
                game.write("gMarioState." + key, value)
            _, y0, z0 = read("pos")
            assert read("forwardVel") == -314.2113037109375
            step()
            bx, _, bz = read("pos")
            err = bz + 5814.76513671875
            if abs(err) < .001:
                break
            z -= err / .742
        nx, _, nz = STUDY["WALLS"][1189][0]
        assert nx*(x-2085) + nz*(z0+5586) >= 50
        assert abs(err) < .001
        assert ENTRY["pushes"](game)[-1]["surface"] + 683 == 1189
        assert read("faceAngle[1]") == -14096 and read("forwardVel") == 313.2113037109375
        for _ in range(4):
            step()
        assert ENTRY["pair"](game) and read("action") == V["AIR"] and read("floorHeight") == -8191
        assert read("forwardVel") == 309.2113037109375
        assert game.read(box + ".oAction") == 2
        px, _, pz = read("pos")
        return [x, y0, z0, floor, bx, bz, px, pz]

    def finish():
        land = hit = spawn = pickup = child = None
        for j, pad in enumerate(TAIL, 1):
            step(pad)
            if j == 1:
                assert read("action") == V["AIR"]
            if j == 2:
                assert read("action") == V["LAND"] and read("floor") == game.address("sSurfacePool[350]")
                land = j
            # The later butt-slide bounce differs on the first ascent update.
            if j in (38, 39):
                assert read("action") == 0x0300088E and read("actionState") == 1
                assert read("vel[1]") == (37.5 if j == 38 else 33.5 if held else 9.375)
            if not held:
                assert game.read(box + ".oAction") == 2
            if hit is None and game.read(box + ".oAction") == 3:
                hit = j
            if hit is not None and child is None:
                kids = [game.address(p) for p in pool if game.read(p + ".behavior") == star
                        and game.read(p + ".parentObj") == parent]
                if kids:
                    child, = kids
                    spawn = j
            if child is not None and read("usedObj") == child and read("action") == 0x1904:
                pickup = j
                break
        events = [land, hit, spawn, pickup]
        assert events == ([2, 61, 70, 173] if held else [2, None, None, None])
        return events

    rows = []
    for x in range(1686, 1941):
        start = prepare(x)
        rows.append(start + [int(held)] + finish())
    print("A held" if held else "A up", len(rows), "landings, pickups", sum(r[-1] is not None for r in rows))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    up = check(args.movie, False)
    held = check(args.movie, True)
    assert [r[:8] for r in up] == [r[:8] for r in held]
    rows = up + held
    out = HERE / "finishes.csv"
    if args.write:
        with out.open("w", newline="") as f:
            csv.writer(f, lineterminator="\n").writerows([HEADER] + rows)
    with out.open(newline="") as f:
        assert list(csv.reader(f)) == [HEADER] + [
            [str(x) if x is not None else "" for x in row] for row in rows]


if __name__ == "__main__":
    main()
