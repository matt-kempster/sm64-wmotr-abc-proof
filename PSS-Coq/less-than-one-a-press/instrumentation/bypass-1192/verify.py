"""Check routes via wall 1192 and two assisted finishes bypassing 1041."""
import argparse
import csv
from pathlib import Path
import runpy
from collections import Counter

HERE = Path(__file__).resolve().parent
ENTRY = runpy.run_path(str(HERE.parent / "sequence-entry/verify.py"))
EAST = ENTRY["EAST"]
A, AIR, LAND, DECEL = (EAST[k] for k in ("A", "AIR", "LAND", "DECEL"))
PADS = ENTRY["controls"](HERE / "inputs.csv", 3585)
FINISH = ENTRY["controls"](HERE / "finishes.csv", 1)
FIELDS = "route,trial,sample,action,x,y,z,vx,vy,vz,speed,yaw,floor,walls,box_action,child_seen,used_child"
NEUTRAL = (0, 0, 0)
LAST = 3755
# 1192 reflection and the end of the section required to avoid 1041.
ROUTES = {
    "fast": (3671, 3675), "edge": (3671, 3675), "high": (3672, 3676),
    "gap": (3700, 3704), "bank": (3699, 3712), "rapid": (3697, 3708),
    "short": (3698, 3707), "positive": (3684, 3698), "bypass": (3700, 3716),
    "corner": (3701, 3706),
}
FALLS = {"gap": 4, "bank": 1, "rapid": 1, "corner": 1}
EXITS = {"short", "positive", "bypass"}
# Each intervention is made exactly once at the end of the named sample.
TRIALS = {
    "bypass": (3716, 313.2113, -14096, 4, (60, 69, 172)),
    "corner": (3705, 317.46871598733424, -14288, 1, (59, 68, 174)),
}


def walls(game):
    return [e["surface"] + 683 for e in ENTRY["pushes"](game) if e["surface"] < 968]


def quarters(game):
    return sum(e["type"] == "FLT_BEGIN_MOVEMENT_STEP" for e in game.frame_log())


def sweep(game, cp):
    """Keep the controller exit at 1192 except for the supplied facing."""
    advance = EAST["STAGE"]["advance"]
    result = Counter()
    examples = {}
    for yaw in range(-32768, 32768):
        game.load_state(cp)
        game.write("gMarioState.faceAngle[1]", yaw)
        for j in range(1, 12):
            advance(game, A, 0, 0)
            a = game.read("gMarioState.action")
            pushes = walls(game)
            if 1041 in pushes:
                result["1041"] += 1
                break
            if a != DECEL:
                if a == AIR:
                    result["freefall"] += 1
                    if ENTRY["pair"](game):
                        result["pair"] += 1
                        examples.setdefault("pair", (yaw, j))
                    x, _, z = game.read("gMarioState.pos")
                    if 800 < x < 1100 and -5700 < z < -5400:
                        result["corner"] += 1
                        examples.setdefault("corner", (yaw, j, x, z))
                        for k in (1, 2):
                            advance(game, A, 0, 0)
                            if game.read("gMarioState.action") == LAND:
                                result["land"] += 1
                                examples.setdefault("land", (yaw, j, k))
                                break
                else:
                    result["other"] += 1
                break
        else:
            result["ground"] += 1
    print("Heading sweep", result, examples, flush=True)
    game.load_state(cp)
    return result


def corner_sweep(game, cp):
    """Keep the actual negative speed and test one neutral update."""
    result = Counter()
    for yaw in range(-32768, 32768):
        game.load_state(cp)
        game.write("gMarioState.faceAngle[1]", yaw)
        EAST["advance"](game, True, (A, 0, 0))
        if ENTRY["pair"](game):
            result["pair"] += 1
        if game.read("gMarioState.action") == AIR:
            result["fall"] += 1
    print("Corner sweep", result, flush=True)
    game.load_state(cp)
    return result


def sticks(game, cp):
    """Check just the first actionable air update, with A inherited."""
    for button, expected in ((0, AIR), (0x4000, 0x010208B0)):
        for x in range(-128, 128):
            for y in range(-128, 128):
                game.load_state(cp)
                EAST["advance"](game, True, (button | A, x, y))
                assert game.read("gMarioState.action") == expected
                assert game.read("gMarioState.floorHeight") == -8191 and walls(game) == [900]
    game.load_state(cp)


def replay(movie, held, logs, yaws, first_air):
    game = EAST["STAGE"]["enter_slide"](held)
    rows = []
    floors = {game.address(f"sSurfacePool[{i}]"): 683 + i + sum(i >= c for c in (968, 970, 972, 974, 1094))
              for i in range(1126)}
    pool = [f"gObjectPool[{n}]" for n in range(240)]
    box = next(p for p in pool if game.read(p + ".behavior") == game.address("bhvExclamationBox")
               and game.read(p + ".oPosX") == -6385 and game.read(p + ".oPosZ") == 5770)
    star = game.address("bhvSpawnedStar")

    def read(key):
        return game.read("gMarioState." + key)

    def state():
        return read("action"), read("pos"), read("vel"), read("forwardVel"), read("faceAngle[1]")

    def step(q=NEUTRAL):
        buttons, x, y = q
        assert not buttons & A
        EAST["advance"](game, held, (buttons | (A if held else 0), x, y))

    def save(case, sample, child=None):
        a, p, v, speed, yaw = state()
        rows.append([name, case, sample, f"{a:08x}", *p, *v, speed, yaw, floors.get(read("floor"), ""),
                     " ".join(map(str, walls(game))),
                     game.read(box + ".oAction"), int(child is not None),
                     int(child is not None and read("usedObj") == child)])

    def finish(launch, offsets):
        assert read("action") == AIR and read("floorHeight") == -8191
        assert sum(e["type"] == "FLT_BEGIN_MOVEMENT_STEP" for e in game.frame_log()) == 1
        events = {}
        child = None
        for j, q in enumerate(FINISH[name], 1):
            step(q)
            if j <= 2:
                assert 1041 not in walls(game)
                assert read("action") == (AIR if j == 1 else LAND)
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
            if j <= 3 or j in events.values():
                save("both", launch + j, child)
        print(name, "assisted, offsets from launch", events)
        assert read("action") in (0x1904, 0x1302, 0x1307) and read("usedObj") == child
        assert events == dict(zip(("box", "child", "pickup"), offsets)), events

    for n, q in EAST["inputs"](EAST["pads"](movie)[:3584], held):
        EAST["advance"](game, held, q)
        if logs:
            current = state()
            for log in logs.values():
                EAST["check_stock"](log[n], n, *current)
    assert read("forwardVel") == EAST["PEAK"]
    base = game.save_state()
    assert PADS.keys() == ROUTES.keys() and FINISH.keys() == TRIALS.keys()
    for name, pads in PADS.items():
        game.load_state(base)
        start, end = ROUTES[name]
        assert len(pads) <= LAST - 3584
        for n in range(3585, LAST + 1):
            prev = read("forwardVel")
            step(pads[n - 3585] if n < 3585 + len(pads) else NEUTRAL)
            if logs:
                EAST["check_stock"](logs[name][n], n, *state())
            assert not ENTRY["pair"](game) and game.read(box + ".oAction") == 2, (name, n)
            turn = read("action") == DECEL and prev * read("forwardVel") < 0
            if n <= end:
                assert 1041 not in walls(game), (name, n)
                if name in FALLS:
                    assert 1189 not in walls(game)
            if n == start:
                assert turn and walls(game)[-1] == 1192, (name, n, walls(game))
            if name == "edge" and n == 3675:
                events = ENTRY["pushes"](game)
                assert walls(game)[:4] == [1038] * 4
                assert events[2]["from"][::2] == [918.9988403320312, -5631.794921875]
                assert events[3]["from"][::2] == [940.009765625, -5670.27685546875]
            if n == end and name in EXITS:
                assert turn and walls(game)[-1] == 1189
            if name in FALLS:
                if n == end:
                    assert read("action") == AIR and quarters(game) == FALLS[name]
                    assert read("floorHeight") == -8191 and pads[end - 3584] == (8192, 0, 0)
                    air = game.save_state()
                if n == end + 16:
                    assert read("action") == 0x80023C and read("forwardVel") == 0
                    assert floors[read("floor")] == 1023
            if turn or start <= n <= end + 1 or n == LAST or (name in FALLS and n == end + 16):
                save("controller", n)
            if (name in TRIALS and n == TRIALS[name][0]) or (name == "fast" and n == start):
                cp = game.save_state()
        if not held:
            continue
        if yaws and name == "fast":
            assert sweep(game, cp) == dict(ground=60410, freefall=64, corner=16, **{"1041": 5062})
        if name in FALLS:
            if first_air and name in ("gap", "bank"):
                sticks(game, air)
            game.load_state(air)
            for j in range(1, 50):
                step()
                assert not ENTRY["pair"](game) and game.read(box + ".oAction") == 2
                if j == 1 or read("pos")[1] < -4700:
                    save("neutral", end + j)
                if read("pos")[1] < -4700:
                    break
            else:
                raise AssertionError(name)
        if name not in TRIALS:
            continue
        tick, speed, yaw, delay, offsets = TRIALS[name]
        if name == "corner":
            if yaws:
                assert corner_sweep(game, cp) == {"fall": 9584}
            # The opposite facing and negative sign can reproduce launch
            # and landing. No claim about the rest of this continuation.
            game.load_state(cp)
            game.write("gMarioState.forwardVel", -speed)
            game.write("gMarioState.faceAngle[1]", yaw + 32768)
            for j, q in enumerate((NEUTRAL, (0, -28, 100), (0, -37, 97)), 1):
                step(q)
                save("negative", tick + j)
                if j == 1:
                    assert quarters(game) == 1 and ENTRY["pair"](game)
                assert read("action") == (AIR if j <= 2 else LAND)
        # Apply the pickup inputs on the original route too. No Z rescue
        # in this comparison unless the finish itself calls for Z.
        game.load_state(cp)
        for j, q in enumerate([NEUTRAL] * delay + FINISH[name], 1):
            step(q)
            assert game.read(box + ".oAction") == 2 and not ENTRY["pair"](game)
            if read("pos")[1] < -4700 or j == delay + len(FINISH[name]):
                save("same_inputs", tick + j)
                break
        for case in ("speed", "yaw", "both"):
            game.load_state(cp)
            if case in ("speed", "both"):
                game.write("gMarioState.forwardVel", speed)
            if case in ("yaw", "both"):
                game.write("gMarioState.faceAngle[1]", yaw)
            for j in range(1, delay + 1):
                step()
                save(case, tick + j)
                assert ENTRY["pair"](game) == (case == "both" and j == delay), (name, case, j)
                if case == "both":
                    assert 1041 not in walls(game) and 1189 not in walls(game)
                    if name == "corner":
                        assert ENTRY["pushes"](game)[0]["from"][::2] == [918.998779296875, -5600.33349609375]
            if case == "both":
                finish(tick + delay, offsets)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--stock", type=Path)
    parser.add_argument("--yaws", action="store_true")
    parser.add_argument("--sticks", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    logs = {}
    if args.stock:
        for name in PADS:
            logs[name] = ENTRY["read_rows"](args.stock / (name + "-us.csv"))
            assert len(logs[name]) == LAST + 1
    a = replay(args.movie, False, logs, False, False)
    b = replay(args.movie, True, {}, args.yaws, args.sticks)
    assert a == [r for r in b if r[1] == "controller"]
    path = HERE / "observations.csv"
    if args.write:
        with path.open("w", newline="") as stream:
            csv.writer(stream, lineterminator="\n").writerows([FIELDS.split(",")] + b)
    assert ENTRY["read_rows"](path) == [dict(zip(FIELDS.split(","), map(str, row))) for row in b]
    print("Ten controller returns in both A histories. Two assisted JP pickups.")
    if logs:
        print("US comparisons", sum(len(log) - 35 for log in logs.values()))


if __name__ == "__main__":
    main()
