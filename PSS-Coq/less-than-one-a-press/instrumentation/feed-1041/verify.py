"""Check seven returns from floor 982 and two assisted approaches to 1041."""
import argparse
import csv
from pathlib import Path
import runpy
import struct

HERE = Path(__file__).resolve().parent
ENTRY = runpy.run_path(str(HERE.parent / "sequence-entry/verify.py"))
EAST = ENTRY["EAST"]
A, AIR, LAND, DECEL = (EAST[k] for k in ("A", "AIR", "LAND", "DECEL"))
PADS = ENTRY["controls"](HERE / "inputs.csv", 3585)
FINISH = ENTRY["controls"](HERE / "finishes.csv", 1)
FIELDS = "route,trial,sample,action,x,y,z,vx,vy,vz,speed,yaw,walls,box_action,child_seen,used_child"
NEUTRAL = (0, 0, 0)
LAST = 3720
CHECKS = {
    "direct": {3637: 1135, 3652: 1008, 3658: 1199, 3665: 1194, 3672: 1187},
    "split": {3637: 1135, 3652: 1007, 3655: 1204, 3691: 1189},
    "approach": {3672: 1008, 3680: 1198, 3692: 1188, 3695: 1045},
    "close": {3679: 1008, 3689: 1197, 3699: 1190, 3703: 1041},
    "rail": {3672: 1008, 3680: 1198, 3691: 1188, 3694: 1041},
    "seam": {3656: 1009, 3662: 1200, 3671: 1192, 3676: 1037, 3679: 1188, 3682: 1041},
    "retimed": {3672: 1008, 3680: 1198, 3692: 1188, 3695: 1045},
}


def walls(game):
    return [e["surface"] + 683 for e in ENTRY["pushes"](game) if e["surface"] < 968]


def sweep(game, cp, name):
    """Single change in facing, no alteration of speed or position."""
    contacts = 0
    results = []
    for yaw in range(-32768, 32768):
        game.load_state(cp)
        game.write("gMarioState.faceAngle[1]", yaw)
        for j in range(1, 9):
            EAST["STAGE"]["advance"](game, A, 0, 0)
            action = game.read("gMarioState.action")
            if j == 1 and 1041 in walls(game):
                contacts += 1
            if action == AIR:
                if ENTRY["pair"](game):
                    results.append((yaw, j))
                break
    print(name, "1041 touched on first update", contacts, "paired launches", results, flush=True)
    game.load_state(cp)
    return contacts, results


def replay(movie, held, logs, yaws):
    game = EAST["STAGE"]["enter_slide"](held)
    rows = []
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
        rows.append([name, case, sample, f"{a:08x}", *p, *v, speed, yaw, " ".join(map(str, walls(game))),
                     game.read(box + ".oAction"), int(child is not None),
                     int(child is not None and read("usedObj") == child)])

    def finish():
        assert read("action") == AIR and read("floorHeight") == -8191
        assert sum(e["type"] == "FLT_BEGIN_MOVEMENT_STEP" for e in game.frame_log()) == 1
        events = {}
        child = None
        for j, q in enumerate(FINISH[name], 1):
            step(q)
            if j <= 2:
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
                save("both", 3702 + j, child)
        print(name, "assisted, offsets from launch", events)
        assert read("action") in (0x1904, 0x1302, 0x1307) and read("usedObj") == child
        assert events == {"box": 60, "child": 69, "pickup": 172}, events

    for n, q in EAST["inputs"](EAST["pads"](movie)[:3584], held):
        EAST["advance"](game, held, q)
        if logs:
            current = state()
            for log in logs.values():
                EAST["check_stock"](log[n], n, *current)
    assert read("forwardVel") == EAST["PEAK"]
    base = game.save_state()
    limits = []
    assert PADS.keys() == CHECKS.keys() and FINISH.keys() == {"approach", "retimed"}
    assert [n for n, (p, q) in enumerate(zip(PADS["direct"], PADS["split"]), 3585)
            if p != q] == [3602, 3603]
    for name, pads in PADS.items():
        game.load_state(base)
        for n in range(3585, LAST + 1):
            prev = read("forwardVel")
            step(pads[n - 3585] if n < 3585 + len(pads) else NEUTRAL)
            if logs:
                EAST["check_stock"](logs[name][n], n, *state())
            assert not ENTRY["pair"](game) and game.read(box + ".oAction") == 2, (name, n)
            turn = read("action") == DECEL and prev * read("forwardVel") < 0
            if n in CHECKS[name]:
                assert turn and walls(game)[-1] == CHECKS[name][n], (name, n, walls(game))
            if n == 3652 and name in ("direct", "split"):
                assert walls(game) == [1008] * 3 + [CHECKS[name][n]]
                limits.append(struct.unpack(">I", struct.pack(">f", abs(read("forwardVel"))))[0])
                if name == "direct":
                    matched = abs(read("forwardVel")) - 16
            if n == 3656 and name == "seam":
                assert walls(game) == [1008, 1009, 1008, 1009]
            if (turn or n in (3608, 3614, 3627, LAST) or (name in FINISH and 3692 <= n <= 3702)
                    or (name == "seam" and 3672 <= n <= 3675)):
                save("controller", n)
            if (name in FINISH and n == 3694) or (name == "seam" and n == 3682):
                cp = game.save_state()
        if not held or (name not in FINISH and name != "seam"):
            continue
        if yaws and name in ("approach", "seam"):
            touches, launches = sweep(game, cp, name)
            assert touches == {"approach": 7968, "seam": 22480}[name] and not launches
        if name == "seam":
            continue
        for case in ("speed", "yaw", "both"):
            game.load_state(cp)
            if case in ("speed", "both"):
                game.write("gMarioState.forwardVel", 317.2113 if name == "approach" else matched)
            if case in ("yaw", "both"):
                game.write("gMarioState.faceAngle[1]", -20470)
            for j in range(1, 9):
                step()
                save(case, 3694 + j)
                assert ENTRY["pair"](game) == (case == "both" and j == 8)
                if j == 1 and case == "yaw":
                    assert not walls(game)
                if j == 1 and case == "speed":
                    assert walls(game)[-1] == 1045
                if case == "both" and j in (1, 4):
                    assert walls(game)[-1] == (1041 if j == 1 else 1189)
                    assert read("faceAngle[1]") == (-7554 if j == 1 else -14096)
            if case == "both":
                finish()
    assert limits[1] == limits[0] + 1
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--stock", type=Path)
    parser.add_argument("--yaws", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    logs = {}
    if args.stock:
        for name in PADS:
            logs[name] = ENTRY["read_rows"](args.stock / (name + "-us.csv"))
            assert len(logs[name]) == LAST + 1
    a = replay(args.movie, False, logs, False)
    b = replay(args.movie, True, {}, args.yaws)
    assert a == [r for r in b if r[1] == "controller"]
    path = HERE / "observations.csv"
    if args.write:
        with path.open("w", newline="") as stream:
            csv.writer(stream, lineterminator="\n").writerows([FIELDS.split(",")] + b)
    assert ENTRY["read_rows"](path) == [dict(zip(FIELDS.split(","), map(str, row))) for row in b]
    print("Seven controller returns in both A histories. Two assisted JP pickups.")
    if logs:
        print("US comparisons", sum(len(log) - 35 for log in logs.values()))


if __name__ == "__main__":
    main()
