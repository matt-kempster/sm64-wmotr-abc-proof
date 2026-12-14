"""Replay floor 982 approaches one move before wall 1189 and conditional star finishes."""
import argparse
import csv
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ENTRY = runpy.run_path(str(HERE.parent / "sequence-entry/verify.py"))
EAST = ENTRY["EAST"]
A, DECEL, AIR, LAND = (EAST[k] for k in ("A", "DECEL", "AIR", "LAND"))
NEUTRAL = (0, 0, 0)
SAMPLES = {"turn": 3670, "near": 3676, "angle": 3701}
HEADER = "route,trial,step,action,x,y,z,vx,vy,vz,speed,yaw,walls,box_action,child_seen,used_child"
PADS = ENTRY["controls"](HERE / "inputs.csv", 3585)
TAILS = ENTRY["controls"](HERE / "finishes.csv", 1)


def check(held, movie, stock, controls, yaws):
    game = EAST["STAGE"]["enter_slide"](held)
    rows = []
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box = next(p for p in pool if game.read(p + ".behavior") == game.address("bhvExclamationBox")
               and game.read(p + ".oPosX") == -6385 and game.read(p + ".oPosZ") == 5770)
    star = game.address("bhvSpawnedStar")

    def read(key):
        return game.read("gMarioState." + key)

    def put(key, value):
        game.write("gMarioState." + key, value)

    def step(pad=NEUTRAL):
        b, x, y = pad
        assert not b & A
        EAST["advance"](game, held, (b | (A if held else 0), x, y))

    def walls():
        return [ev["surface"] + 683 for ev in ENTRY["pushes"](game) if ev["surface"] < 968]

    def state():
        return read("action"), read("pos"), read("vel"), read("forwardVel"), read("faceAngle[1]")

    def save(trial, n, child=None):
        a, p, v, f, y = state()
        rows.append([name, trial, n, f"{a:08x}", *p, *v, f, y, " ".join(map(str, walls())),
                     game.read(box + ".oAction"), int(child is not None),
                     int(child is not None and read("usedObj") == child)])

    def finish():
        tail, landing, expected = TAILS[name], 2, (61, 70, 173)
        # All offsets start at the confirmed T11 pair, independently of movie time.
        assert held and ENTRY["pair"](game) and read("floorHeight") == -8191
        assert read("action") == AIR
        save("from_pair", 0)
        child = None
        events = {}
        for j, pad in enumerate(tail, 1):
            step(pad)
            if j < landing:
                assert read("action") == AIR
            if j == landing:
                assert read("action") == LAND
            if game.read(box + ".oAction") == 3:
                events.setdefault("box", j)
            if "box" in events and child is None:
                kids = [game.address(p) for p in pool if game.read(p + ".behavior") == star
                        and game.read(p + ".parentObj") == game.address(box)]
                if kids:
                    assert len(kids) == 1
                    child = kids[0]
                    events["child"] = j
            if child is not None and read("usedObj") == child:
                events.setdefault("pickup", j)
            if j <= 3 or j in expected:
                save("from_pair", j, child)
        print(name, events)
        assert events == dict(zip(("box", "child", "pickup"), expected)), events
        assert read("action") in (0x1904, 0x1302, 0x1307) and read("usedObj") == child

    def button_grid(n):
        # A is inherited. All combinations of B, Z, L, R and C-buttons.
        cp = game.save_state()
        step()
        normal = state()
        axes = (-120, 0, 120)
        for mask, x, y in product(range(256), axes, axes):
            game.load_state(cp)
            step(((mask & 63) | ((mask & 192) << 7), x, y))
            assert state() == normal and game.read("gCameraMovementFlags") & 0x2000, (n, mask, x, y)
        if n == 3671:
            for x, y in product(range(-128, 128), repeat=2):
                game.load_state(cp)
                step((0, x, y))
                assert state() == normal, (x, y)
            print("16,128 single-poll cases and all 65,536 raw sticks checked")
        game.load_state(cp)

    def yaw_sweep(cp):
        launches = []
        for yaw in range(-32768, 32768):
            game.load_state(cp)
            put("faceAngle[1]", yaw)
            for j in range(1, 6):
                step()
                if read("action") == AIR:
                    if ENTRY["pair"](game):
                        launches.append((yaw, j))
                    break
        print("All 65,536 supplied facings, T11 on first freefall", launches)
        assert launches == [(-7553, 5)]

    for n, pad in EAST["inputs"](EAST["pads"](movie)[:3584], held):
        EAST["advance"](game, held, pad)
        if stock:
            current = state()
            for log in stock.values():
                EAST["check_stock"](log[n], n, *current)
    assert read("forwardVel") == EAST["PEAK"]
    base = game.save_state()
    for name, goal in SAMPLES.items():
        game.load_state(base)
        pads = PADS[name]
        for n in range(3585, 3721):
            if controls and name == "turn" and 3665 <= n <= 3671:
                button_grid(n)
            prev = read("forwardVel")
            step(pads[n - 3585] if n - 3585 < len(pads) else NEUTRAL)
            if stock:
                EAST["check_stock"](stock[name][n], n, *state())
            assert not ENTRY["pair"](game) and game.read(box + ".oAction") == 2
            if (n in (3614, 3627, 3637, 3720) or goal - 1 <= n <= goal + 5
                    or (read("action") == DECEL and prev * read("forwardVel") < 0)):
                save("controller", n)
            if name == "turn" and 3614 <= n <= goal:
                assert read("action") == DECEL and read("faceAngle[1]") % 2 == 0
            if n == goal:
                assert read("action") == DECEL
                cp = game.save_state()
            if name == "turn" and n == goal + 2:
                assert walls()[-1] == 1187
            if name == "angle" and n == goal + 1:
                assert walls()[-1] == 1189
        if not held or name == "angle":
            continue
        if yaws and name == "turn":
            yaw_sweep(cp)
        if name == "turn":
            for yaw in (-7554, -7552):
                game.load_state(cp)
                put("faceAngle[1]", yaw)
                for j in range(1, 6):
                    step()
                    assert not ENTRY["pair"](game)
                    if j in (1, 4, 5):
                        save(f"yaw{yaw}", goal + j)
                    if j == 4:
                        assert (1037 if yaw == -7554 else 1038) in walls()
        for case in (["yaw"] if name == "turn" else ["speed", "yaw", "both"]):
            game.load_state(cp)
            # For turn, leave the exact achieved position, speed, action and camera alone.
            if case in ("speed", "both"):
                put("forwardVel", -314.2113)
            if case in ("yaw", "both"):
                put("faceAngle[1]", -7553 if name == "turn" else -7554)
            success = name == "turn" or case == "both"
            for j in range(1, 6):
                step()
                save(case, goal + j)
                if j == 1 and success:
                    assert walls()[-1] == 1189 and read("faceAngle[1]") == (-14097 if name == "turn" else -14096)
                assert ENTRY["pair"](game) == (success and j == 5)
            if success:
                assert sum(e["type"] == "FLT_BEGIN_MOVEMENT_STEP" for e in game.frame_log()) == 1
                finish()

    if held:
        # Separate prepared test of the route into 1041 from the other side.
        name = "upper"
        game.load_state(base)
        rear = runpy.run_path(str(HERE.parent / "early-turn/verify.py"))["lines"]()["rear"]
        for q in rear + [NEUTRAL] * (30 - len(rear)):
            step(q)
        assert read("action") == DECEL
        for i, value in enumerate((2225., -1919.6986083984375, -2556.415283203125)):
            put(f"pos[{i}]", value)
        put("floor", game.address("sSurfacePool[858]"))
        put("floorHeight", read("pos[1]"))
        put("faceAngle[1]", -20330)
        put("forwardVel", 337.2113)
        for j in range(1, 29):
            previous = read("forwardVel")
            step()
            if j <= 24 and j % 3 == 0:
                assert previous * read("forwardVel") < 0
                assert walls()[-1] == (1050, 890, 1048, 1185, 1044, 1186, 1041, 1189)[j // 3 - 1]
            if j % 3 == 0 or j in (19, 20, 23, 28):
                save("prepared", j)
            if j == 23:
                assert read("faceAngle[1]") == -7554 and abs(read("forwardVel") + 314.2113) < .00001
        finish()
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--stock", type=Path)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--yaws", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    logs = {}
    if args.stock:
        for name in SAMPLES:
            logs[name] = ENTRY["read_rows"](args.stock / (name + "-us.csv"))
            assert len(logs[name]) == 3721
    a = check(False, args.movie, logs, False, False)
    b = check(True, args.movie, {}, args.controls, args.yaws)
    assert a == [r for r in b if r[1] == "controller"]
    output = HERE / "observations.csv"
    if args.write:
        with output.open("w", newline="") as stream:
            csv.writer(stream, lineterminator="\n").writerows([HEADER.split(",")] + b)
    assert ENTRY["read_rows"](output) == [dict(zip(HEADER.split(","), map(str, r))) for r in b]
    print("Three controller returns in both A histories. Three conditional pickups.")
    if logs:
        print("US comparisons", sum(len(log) - 35 for log in logs.values()))


if __name__ == "__main__":
    main()
