"""Test controller entries to the upper sequence and separate conditional finishes."""
import argparse
import csv
import math
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
EAST = runpy.run_path(str(HERE.parent / "east-charge/verify.py"))
A, DECEL = EAST["A"], EAST["DECEL"]
NEUTRAL = (0, 0, 0)
# These are separate movies. The first differing input is 3585.
LAST = dict(chain=3810, contact=3775, right=3757, left=3769, close=3742, single=3705,
            nearpass=3775, timed=3731)
# Sample, wall on that update, supplied speed and yaw, updates remaining to T11.
TESTS = {
    "contact": (3760, 1044, -345.845001220703125, -11826, 12),
    "right": (3742, 1186, 342.845001220703125, -20290, 9),
    "left": (3754, 1041, -339.845001220703125, -7734, 6),
    "close": (3727, 1189, 336.845001220703125, -13900, 3),
    "single": (3693, 1189, 338.125, -14016, 3),
}
CHAIN = {3781: 1044, 3785: 1186, 3790: 1041, 3795: 1189, 3800: 1041}
PAIR_TARGET = (997.484497, -2369.03833, -5618.12109)
HEADER = "route,trial,sample,action,x,y,z,vx,vy,vz,speed,yaw,walls,box_action,child_seen,used_child"


def read_rows(path):
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream))


def controls(filename, first):
    paths = {}
    for row in read_rows(HERE / filename):
        pads = paths.setdefault(row["route"], [])
        assert int(row["first_sample" if first == 3585 else "after_pair"]) == first + len(pads)
        pad = tuple(int(row[k]) for k in ("buttons", "x", "y"))
        assert not pad[0] & A and int(row["count"]) > 0
        pads.extend([pad] * int(row["count"]))
    return paths


def pushes(game):
    return [e for e in game.frame_log() if e["type"] == "FLT_WALL_PUSH"]


def pair(game):
    events = pushes(game)
    return any(a["surface"] == 220 and b["surface"] == 351 and a["to"] == b["from"]
               for a, b in zip(events, events[1:]))


def sweep(game, saved):
    """Vary only facing at the positive 1189 departure, keeping actual speed."""
    for yaw in range(-32768, 32768):
        game.load_state(saved)
        game.write("gMarioState.faceAngle[1]", yaw)
        for tick in range(1, 6):
            EAST["STAGE"]["advance"](game, A, 0, 0)
            if tick >= 3:
                assert game.read("gMarioState.action") != EAST["AIR"], (yaw, tick)
    game.load_state(saved)
    print("All 65,536 supplied yaws checked on single, updates 3 through 5.")


def nearpass_sweep(game, n):
    """One update at each of four positions, without changing the position."""
    original = game.save_state()
    air = [0, 0]
    for index, speed in enumerate((game.read("gMarioState.forwardVel"), 334.845001220703125)):
        for yaw in range(-32768, 32768, 16):
            game.load_state(original)
            game.write("gMarioState.faceAngle[1]", yaw)
            game.write("gMarioState.forwardVel", speed)
            EAST["STAGE"]["advance"](game, A, 0, 0)
            air[index] += game.read("gMarioState.action") == EAST["AIR"]
            assert not {220, 351}.issubset({e["surface"] for e in pushes(game)})
    assert air == [0, 736 if n == 3763 else 0], (n, air)
    game.load_state(original)


def replay(movie, held, logs, all_yaws):
    routes = controls("inputs.csv", 3585)
    tails = controls("finishes.csv", 1)
    assert routes.keys() == LAST.keys() and tails.keys() == TESTS.keys()
    game = EAST["STAGE"]["enter_slide"](held)
    observations = []

    def read(field):
        return game.read("gMarioState." + field)

    def state():
        return read("action"), read("pos"), read("vel"), read("forwardVel"), read("faceAngle[1]")

    def walls():
        # Wall numbers on the upper road precede the first material change.
        return [e["surface"] + 683 for e in pushes(game) if e["surface"] < 968]

    def tick(pad):
        b, x, y = pad
        EAST["advance"](game, held, (b | (A if held else 0), x, y))

    def save(trial, n, child=None):
        a, p, v, speed, yaw = state()
        hits = walls()
        observations.append([name, trial, n, f"{a:08x}", *p, *v, speed, yaw,
                             " ".join(map(str, hits)), game.read(box + ".oAction"),
                             int(child is not None), int(child is not None and read("usedObj") == child)])

    for n, pad in EAST["inputs"](EAST["pads"](movie)[:3584], held):
        EAST["advance"](game, held, pad)
        if logs:
            current = state()
            for log in logs.values():
                EAST["check_stock"](log[n], n, *current)
    assert n == 3584 and read("forwardVel") == EAST["PEAK"] and read("action") == EAST["AIR"]
    release = game.save_state()
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box = next(p for p in pool if game.read(p + ".behavior") == game.address("bhvExclamationBox")
               and game.read(p + ".oPosX") == -6385 and game.read(p + ".oPosZ") == 5770)
    star = game.address("bhvSpawnedStar")

    def diagnostic(saved):
        n, _, speed, yaw, delay = TESTS[name]
        assert len(tails[name]) == 172
        variants = ["unchanged", "speed", "yaw", "both"]
        if name in ("close", "single"):
            variants.append("reference")
        for case in variants:
            game.load_state(saved)
            if case in ("speed", "both", "reference"):
                game.write("gMarioState.forwardVel", 336.845001220703125 if case == "reference" else speed)
            if case in ("yaw", "both", "reference"):
                game.write("gMarioState.faceAngle[1]", -13916 if case == "reference" else yaw)
            for j in range(1, delay + 1):
                tick(NEUTRAL)
                remaining = delay - j
                if case == "both" and remaining in (9, 6, 3):
                    assert walls()[-1] == {9: 1186, 6: 1041, 3: 1189}[remaining]
                    save(case, n + j)
                if pair(game):
                    assert j == delay and case == "both"
            save(case, n + delay)
            assert pair(game) == (case == "both")
            if case != "both":
                continue
            assert read("action") == EAST["AIR"]
            child = None
            events = {}
            for j, pad in enumerate(tails[name], 1):
                tick(pad)
                if j == 1:
                    assert read("action") == EAST["LAND"]
                if game.read(box + ".oAction") == 3:
                    events.setdefault("box", j)
                if "box" in events and child is None:
                    stars = [game.address(p) for p in pool if game.read(p + ".behavior") == star
                             and game.read(p + ".parentObj") == game.address(box)]
                    if stars:
                        assert len(stars) == 1
                        child = stars[0]
                        events["child"] = j
                if child is not None and read("usedObj") == child:
                    events.setdefault("pickup", j)
                if j in (1, 57, 66, 172):
                    save(case, n + delay + j, child)
            assert events == {"box": 57, "child": 66, "pickup": 172}, (name, events)
            print(name, "conditional T11 and pickup", n + delay, n + delay + 172)

    for name, end in LAST.items():
        game.load_state(release)
        pads = routes[name]
        saved = None
        changes = {}
        selected = {end}
        if name in TESTS:
            selected.update((TESTS[name][0] - 1, TESTS[name][0], TESTS[name][0] + 1))
        if name == "chain":
            selected.update([3627, *CHAIN, 3798, 3799])
        if name == "nearpass":
            selected.update([3754, 3758, 3761, 3762, 3763, 3764])
        if name == "timed":
            selected.update([3716, 3719, 3722])
        for n in range(3585, end + 1):
            prev = read("forwardVel")
            tick(pads[n - 3585] if n < 3585 + len(pads) else NEUTRAL)
            action, pos, vel, actual, angle = state()
            if name in logs:
                EAST["check_stock"](logs[name][n], n, action, pos, vel, actual, angle)
            hits = walls()
            assert not {903, 1034}.issubset(hits)
            if n >= 3660 and actual * prev < 0 and action == DECEL:
                changes[n] = hits[-1] if hits else None
            if name in TESTS and n == TESTS[name][0]:
                assert action == DECEL and changes[n] == TESTS[name][1]
                saved = game.save_state()
                if name == "contact":
                    assert pos == [1480.0731201171875, -2142.602294921875, -4360.9228515625]
                if name == "single":
                    assert actual == 297.3362731933594 and angle == -5792
            if name == "nearpass" and n == 3763:
                assert abs(math.dist(PAIR_TARGET, pos) - 4.42159258) < 0.00001
                assert 1037 in hits and actual == 217.4825439453125
            if name == "nearpass" and n == 3764:
                assert 1034 in hits and 903 not in hits
            if n in selected:
                assert game.read(box + ".oAction") == 2
                save("controller", n)
            if held and all_yaws and name == "nearpass" and 3761 <= n <= 3764:
                nearpass_sweep(game, n)
        if name == "chain":
            assert {n: val for n, val in changes.items() if 3781 <= n <= 3800} == CHAIN
        if name == "timed":
            assert [changes[n] for n in (3716, 3719, 3722)] == [1044, 1186, 1045]
        if held and name in TESTS:
            diagnostic(saved)
            if name == "single" and all_yaws:
                sweep(game, saved)
    return observations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--stock", type=Path, help="local folder with released-A US logs")
    parser.add_argument("--all-yaws", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    logs = {}
    if args.stock:
        for name, last in LAST.items():
            if name != "timed":
                logs[name] = read_rows(args.stock / (name + "-us.csv"))
                assert len(logs[name]) == last + 1, (name, len(logs[name]))
    released = replay(args.movie, False, logs, False)
    held = replay(args.movie, True, {}, args.all_yaws)
    assert released == [row for row in held if row[1] == "controller"]
    rows = [HEADER.split(",")] + held
    path = HERE / "observations.csv"
    if args.write:
        with path.open("w", newline="") as stream:
            csv.writer(stream, lineterminator="\n").writerows(rows)
    assert list(csv.DictReader(path.read_text().splitlines())) == [
        dict(zip(rows[0], map(str, row))) for row in rows[1:]]
    print("Eight 982 returns replayed in both A histories, five conditional finishes with A inherited.")
    if logs:
        print("US released-A checks", {name: len(log) - 35 for name, log in logs.items()})


if __name__ == "__main__":
    main()
