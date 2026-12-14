"""Replay the early east turns from floor 982 and test separate 1189 finishes."""
import argparse
import csv
import itertools
import math
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ENTRY = runpy.run_path(str(HERE.parent / "sequence-entry/verify.py"))
EAST, A, DECEL = ENTRY["EAST"], ENTRY["A"], ENTRY["DECEL"]
NEUTRAL, HEADER = ENTRY["NEUTRAL"], ENTRY["HEADER"]
pushes, pair, controls = ENTRY["pushes"], ENTRY["pair"], ENTRY["controls"]
LAST = 3710
# First uphill mouth, bend, east of the rail, and 1189 sign reversal.
CHECKS = dict(quick=(3614, 3630, 3638, None), bypass=(3627, 3646, 3650, 3686),
              positive=(3627, 3649, 3657, 3694), close=(3627, 3649, 3659, 3696))
TESTS = {"bypass": (343.125, -14502), "close": (336.875, -13895)}
REFERENCE = (1881.9072265625, -2254.765380859375, -5831.68701171875)


def steering_grid(game, state):
    rear = runpy.run_path(str(HERE.parent / "early-turn/verify.py"))["lines"]()["rear"]
    assert len(rear) == 24
    for pad in rear:
        EAST["advance"](game, False, pad)
    axes = (-120, 0, 120)
    for n in range(3609, 3638):
        before = game.save_state()
        EAST["advance"](game, False, NEUTRAL)
        normal = state()
        for mask, x, y in itertools.product(range(256), axes, axes):
            game.load_state(before)
            buttons = (mask & 63) | ((mask & 192) << 7)
            EAST["STAGE"]["advance"](game, buttons, x, y)
            assert state() == normal and game.read("gCameraMovementFlags") & 0x2000, (n, mask, x, y)
        game.load_state(before)
        EAST["advance"](game, False, NEUTRAL)
    assert pushes(game)[-1]["surface"] + 683 == 1135
    print("66,816 single-update inputs checked on the original rear turn.")


def replay(movie, held, logs, sweeps):
    routes = controls(HERE / "inputs.csv", 3585)
    tails = controls(HERE / "finishes.csv", 1)
    assert routes.keys() == CHECKS.keys() and tails.keys() == TESTS.keys()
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

    if sweeps and not held:
        steering_grid(game, state)

    def diagnostic(saved):
        n = CHECKS[name][-1]
        speed, yaw = TESTS[name]
        delay = 3
        assert len(tails[name]) == 172
        for case in ("unchanged", "speed", "yaw", "reference", "both"):
            game.load_state(saved)
            if case in ("speed", "both", "reference"):
                game.write("gMarioState.forwardVel", 336.845001220703125 if case == "reference" else speed)
            if case in ("yaw", "both", "reference"):
                game.write("gMarioState.faceAngle[1]", -13916 if case == "reference" else yaw)
            for j in range(1, delay + 1):
                tick(NEUTRAL)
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

    for name, pads in routes.items():
        game.load_state(release)
        mouth, bend, east, bounce = CHECKS[name]
        saved = None
        reached = {}
        changes = {}
        lateral = 0.0
        for n in range(3585, LAST + 1):
            _, old, _, prev, _ = state()
            tick(pads[n - 3585] if n < 3585 + len(pads) else NEUTRAL)
            action, pos, vel, actual, angle = state()
            if name in logs:
                EAST["check_stock"](logs[name][n], n, action, pos, vel, actual, angle)
            hits = walls()
            assert not {903, 1034}.issubset(hits)
            if name == "quick":
                if n <= 3603:
                    assert angle == -32768 and actual < 0
                    u = -vel[0] / 10
                    v = (abs(actual) - abs(prev) + 2.35) / 1.5
                    assert math.hypot(u, v) <= 1.0001
                    if n <= 3599:
                        lateral += u
                    if n == 3599:
                        assert hits == [695, 781] and lateral >= 1.2
                        xp, _, zp = pushes(game)[0]["from"]
                        assert zp <= 4087 and zp - xp >= 9841
                    if n == 3603:
                        landing_speed = abs(actual)
                        assert action == EAST["LAND"]
                if n == mouth:
                    assert landing_speed - abs(actual) >= 8.099
                assert 1189 not in hits, n
            if bounce and n <= bounce:
                assert 1135 not in hits
            x, _, z = pos
            if old[2] > 4067 >= z and n >= 3604:
                reached.setdefault("mouth", n)
            if "mouth" in reached and "bend" not in reached and z <= -1778:
                frac = (-1778 - old[2]) / (z - old[2])
                assert 0 < frac <= 1 and old[0] + frac * (x - old[0]) <= -5740
                reached["bend"] = n
            if "bend" in reached:
                for limit in (-5740, -4000, -2000, 0):
                    if x > limit:
                        reached.setdefault(limit, n)
            if mouth <= n <= (bounce or 3653):
                assert action == DECEL
                if n > mouth:
                    assert abs(actual) == abs(prev) - 1
                if abs(actual) >= 336.845:
                    assert math.hypot(old[0] - x, old[2] - z) <= abs(actual) + 0.001
                if actual * prev < 0:
                    changes[n] = hits[-1]
            if n == bounce:
                assert changes[n] == 1189
                saved = game.save_state()
                if name == "close":
                    assert round(math.dist(REFERENCE, pos), 3) == 0.196
            if n in reached.values() or n in changes or n in (3599, 3603, 3608, 3626, 3627, LAST) or (
                    bounce and n in (bounce - 1, bounce + 1, bounce + 3)):
                assert game.read(box + ".oAction") == 2
                save("controller", n)
        print(name, reached, changes)
        assert reached["mouth"] == mouth and reached[-5740] == east
        assert reached["bend"] == bend
        if name == "quick":
            assert changes[3637] == 1135
        if name == "bypass":
            assert changes == {3655: 1140, 3666: 1001, 3676: 1198, 3686: 1189}
        if held and name in TESTS:
            diagnostic(saved)
        if held and sweeps and saved is not None:
            for yaw in range(-32768, 32768, 16):
                game.load_state(saved)
                game.write("gMarioState.faceAngle[1]", yaw)
                for _ in range(5):
                    tick(NEUTRAL)
                    assert read("action") != EAST["AIR"], (name, yaw)
            print(name, "4,096 supplied headings checked at reached speed.")
    return observations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--stock", type=Path, help="local folder with released-A US logs")
    parser.add_argument("--sweeps", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    logs = {}
    if args.stock:
        for name in CHECKS:
            logs[name] = ENTRY["read_rows"](args.stock / (name + "-us.csv"))
            assert len(logs[name]) == LAST + 1, (name, len(logs[name]))
    released = replay(args.movie, False, logs, args.sweeps)
    held = replay(args.movie, True, {}, args.sweeps)
    assert released == [row for row in held if row[1] == "controller"]
    rows = [HEADER.split(",")] + held
    path = HERE / "observations.csv"
    if args.write:
        with path.open("w", newline="") as stream:
            csv.writer(stream, lineterminator="\n").writerows(rows)
    assert list(csv.DictReader(path.read_text().splitlines())) == [
        dict(zip(rows[0], map(str, row))) for row in rows[1:]]
    print("Four returns replayed in both A histories, two conditional finishes with A inherited.")
    if logs:
        print("US released-A checks", {name: len(log) - 35 for name, log in logs.items()})


if __name__ == "__main__":
    main()
