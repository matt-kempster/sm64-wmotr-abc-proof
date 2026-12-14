"""Check controller-only 982 returns and the separate lower-speed T11 pickups."""
import argparse
import csv
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ENTRY = runpy.run_path(str(HERE.parent / "sequence-entry/verify.py"))
EAST = ENTRY["EAST"]
A, DECEL, AIR, LAND = (EAST[k] for k in ("A", "DECEL", "AIR", "LAND"))
NEUTRAL = (0, 0, 0)
DEPARTURES = {"rearfast": 3680, "positivefast": 3689, "matched": 3690}
PREPARED = {
    # Relative to tick 25 on the separate, prepared eight-reflection line.
    # Supply X, Z, signed speed, yaw once. Two movements to T11.
    "delayed": (1511.6627429594182, -5709.745952140978, 308.048, -14480),
    "immediate": (1531.1648892024498, -5718.484649323076, 319.6135, -14384),
}
HEADER = "route,trial,step,action,x,y,z,vx,vy,vz,speed,yaw,walls,box_action,child_seen,used_child"
PADS = ENTRY["controls"](HERE / "inputs.csv", 3585)
TAILS = ENTRY["controls"](HERE / "finishes.csv", 1)


def slide_pads():
    def expand(rows, key):
        return [tuple(int(row[k]) for k in (key, "x", "y"))
                for row in rows for _ in range(int(row["frames"]))]

    rows = ENTRY["read_rows"](ROOT / "rail-entry/aligned-box-inputs.csv")
    approach, tail = (expand([r for r in rows if r["phase"] == section], "extra_buttons")
                      for section in ("approach", "continuation"))
    opening = expand(ENTRY["read_rows"](ROOT / "normal-entry/corner-inputs.csv"), "buttons")
    approach[-2:] = [(0, -86, -8), (0, -95, -3)]
    tail[:3] = [(0, -98, 76), (0, 45, 108), (0, -49, 106)]
    tail[4] = (0, 18, -116)
    return opening[:506] + approach, tail[:263]


def check(held, movie, stock, sweeps):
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

    def finish(tail, landing, expected):
        # All offsets start at the confirmed T11 pair, independently of movie time.
        assert held and ENTRY["pair"](game) and read("floorHeight") == -8191
        assert read("action") == (0x0300088E if name == "slide" else AIR)
        save("from_pair", 0)
        child = None
        events = {}
        for j, pad in enumerate(tail, 1):
            step(pad)
            if j < landing:
                assert read("action") == AIR
            if j == landing:
                assert read("action") == (0x00840452 if name == "slide" else LAND)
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

    if movie is None:
        name = "slide"
        opening, pads = slide_pads()
        assert len(opening) == 656
        for q in opening:
            step(q)
        save("corner", 656)
        assert read("forwardVel") == 42.00053024291992
        before = game.save_state()
        for target in (None, 327.725, 327.75):
            game.load_state(before)
            if target:
                f = read("forwardVel")
                for k in ("forwardVel", "vel[0]", "vel[2]", "slideVelX", "slideVelZ"):
                    put(k, read(k) * target / f)
            step(pads[0])
            assert ENTRY["pair"](game) == (target == 327.75), target
        finish(pads[1:], 1, (171, 180, 262))
        return rows

    for n, pad in EAST["inputs"](EAST["pads"](movie)[:3584], held):
        EAST["advance"](game, held, pad)
        if stock:
            current = state()
            for log in stock.values():
                EAST["check_stock"](log[n], n, *current)
    assert read("forwardVel") == EAST["PEAK"]
    base = game.save_state()
    for name, bounce in DEPARTURES.items():
        game.load_state(base)
        pads = PADS[name]
        for n in range(3585, 3725):
            previous = read("forwardVel")
            step(pads[n - 3585] if n - 3585 < len(pads) else NEUTRAL)
            if stock:
                EAST["check_stock"](stock[name][n], n, *state())
            assert not ENTRY["pair"](game) and game.read(box + ".oAction") == 2
            if n in (3614, 3630, 3637, bounce - 1, bounce, bounce + 4, 3724):
                save("controller", n)
            if name == "matched" and n == bounce - 1:
                incoming = game.save_state()
            if n == bounce:
                assert read("action") == DECEL and walls()[-1] == 1189 and previous * read("forwardVel") < 0
                cp = game.save_state()
        if held and sweeps:
            for yaw in range(-32768, 32768, 16):
                game.load_state(cp)
                put("faceAngle[1]", yaw)
                for _ in range(5):
                    step()
                    assert read("action") != AIR and not ENTRY["pair"](game), (name, yaw)
            print(name, "checked 4096 facings at controller speed")
        if held and name == "matched":
            for case in ("speed", "yaw", "both"):
                game.load_state(cp)
                if case in ("speed", "both"):
                    put("forwardVel", 313.2113)
                if case in ("yaw", "both"):
                    put("faceAngle[1]", -14096)
                for j in range(1, 5):
                    step()
                    save(case, bounce + j)
                    assert ENTRY["pair"](game) == (case == "both" and j == 4)
            assert walls()[:2] == [903, 1034]
            assert sum(e["type"] == "FLT_BEGIN_MOVEMENT_STEP" for e in game.frame_log()) == 1
            finish(TAILS[name], 2, (61, 70, 173))

            # A separate prepared upstream test. Let the game compute the reflection.
            game.load_state(incoming)
            name = "upstream"
            put("pos[0]", 1720.)
            put("pos[2]", -5602.562000480121)
            put("forwardVel", -314.2113)
            put("faceAngle[1]", -7554)
            for j in range(5):
                step()
                if not j:
                    assert walls()[-1] == 1189 and read("faceAngle[1]") == -14096
                save("incoming", bounce + j)
            finish(TAILS["matched"], 2, (61, 70, 173))

    if held:
        # Reuse the preparation from sequence-entry/speeds.py for its camera
        # and action history. No prepared states enter the controller results.
        game.load_state(base)
        rear = runpy.run_path(str(HERE.parent / "early-turn/verify.py"))["lines"]()["rear"]
        for q in rear + [NEUTRAL] * (30 - len(rear)):
            step(q)
        for i, value in enumerate((2225., -1936.918212890625, -2729.605712890625)):
            put(f"pos[{i}]", value)
        put("floor", game.address("sSurfacePool[858]"))
        put("floorHeight", read("pos[1]"))
        put("faceAngle[1]", -19498)
        put("forwardVel", 360.845001220703125)
        for _ in range(25):
            step()
        assert read("pos") == [1558.4228515625, -2292.6201171875, -5753.81591796875]
        tick25 = game.save_state()
        for name, (x, z, f, yaw) in PREPARED.items():
            game.load_state(tick25)
            put("pos[0]", x)
            put("pos[2]", z)
            put("forwardVel", f)
            put("faceAngle[1]", yaw)
            step()
            assert read("action") == DECEL and read("pos[1]") == read("floorHeight")
            save("from_pair", -1)
            step()
            assert walls() == [903, 1034]
            assert sum(e["type"] == "FLT_BEGIN_MOVEMENT_STEP" for e in game.frame_log()) == 4
            print(name, "intended upper point", ENTRY["pushes"](game)[0]["from"])
            if name == "delayed":
                finish(TAILS[name], 2, (62, 71, 174))
            else:
                finish(TAILS[name], 1, (60, 69, 172))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--stock", type=Path)
    parser.add_argument("--sweeps", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    logs = {}
    if args.stock:
        for name in DEPARTURES:
            logs[name] = ENTRY["read_rows"](args.stock / (name + "-us.csv"))
            assert len(logs[name]) == 3725
    a = check(False, args.movie, logs, False)
    b = check(True, args.movie, {}, args.sweeps)
    assert a == [r for r in b if r[1] == "controller"]
    b.extend(check(True, None, {}, False))
    output = HERE / "observations.csv"
    if args.write:
        with output.open("w", newline="") as stream:
            csv.writer(stream, lineterminator="\n").writerows([HEADER.split(",")] + b)
    assert ENTRY["read_rows"](output) == [dict(zip(HEADER.split(","), map(str, r))) for r in b]
    print("Three controller returns in both A histories. Five conditional pickups.")
    if logs:
        print("US comparisons", sum(len(log) - 35 for log in logs.values()))


if __name__ == "__main__":
    main()
