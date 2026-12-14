"""Replay finish-room turns from the same floor 982 departure in both A histories."""
import argparse
import csv
import math
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
BASE = runpy.run_path(str(HERE.parent / "east-charge/verify.py"))
A, DECEL = BASE["A"], BASE["DECEL"]
LAST = 3690
TARGET = (997.484497, -2369.03833, -5618.12109)
DIRECTION = math.atan2(-324.573, 78.1337)
# First uphill deceleration, chute mouth, first bend, closest full update.
TIMES = {
    "front": (3608, 3611, 3628, 3678),
    "edge":  (3608, 3611, 3628, 3678),
    "rear":  (3608, 3614, 3630, 3674),
    "west":  (3627, 3627, 3650, 3686),
    "short": (3609, 3612, 3629, 3679),
    "near":  (3612, 3618, 3635, 3679),
    "fast":  (3612, 3618, 3634, 3675),
}
STOCK = ("edge", "front", "rear", "near", "west")


def lines():
    result = {}
    with (HERE / "inputs.csv").open(newline="") as stream:
        for row in csv.DictReader(stream):
            pads = result.setdefault(row["line"], [])
            assert int(row["sample"]) == 3585 + len(pads)
            q = tuple(int(row[k]) for k in ("buttons", "x", "y"))
            assert q[0] in (0, 8)
            pads.append(q)
    # Change just the last air input to the winner from the 3603 sweep.
    result["edge"] = result["front"].copy()
    result["edge"][18] = (0, 91, 37)
    assert result.keys() == TIMES.keys()
    return result


def controls(game, held, tick, before, front, exhaustive):
    # Hold the first 18 air inputs fixed. Distinguish contact from retention.
    game.load_state(before)
    for pad in front[:18]:
        tick(pad)
    landing = game.save_state()
    z = "gMarioState.pos[2]"
    tick((0, 77, 32))
    assert game.read(z) == 5271
    tick((0, 0, 0))
    assert game.read("gMarioState.pos[0]") == -5923 and game.read(z) > 5500
    assert any(e["type"] == "FLT_WALL_PUSH" and e["surface"] == 964 for e in game.frame_log())
    for when in (None, 3606, 3608):
        game.load_state(landing)
        for n, (_, x, y) in enumerate(front[18:] + [(0, 0, 0)] * 3, 3603):
            tick((8 if n == when else 0, x, y))
        assert game.read(z) == 5271 and game.read("gMarioState.forwardVel") == 0
    if exhaustive and not held:
        retained = 0
        best = (0,)
        for x in range(-128, 128):
            for y in range(-128, 128):
                game.load_state(landing)
                tick((0, x, y))
                assert game.read(z) == 5271
                speed = game.read("gMarioState.forwardVel")
                tick((0, 0, 0))
                if game.read(z) == 5271:
                    retained += 1
                    best = min(best, (speed, x, y))
        assert retained == 4148 and best == (-363.2684631347656, 91, 37)
        print("3603 sweep: 65536 contacts, 4148 retained, best", best, flush=True)


def replay(prefix, held, logs, exhaustive):
    game = BASE["STAGE"]["enter_slide"](held)
    labels = [683 + i + sum(i >= cut for cut in (968, 970, 972, 974, 1094))
              for i in range(1126)]
    floors = {game.address(f"sSurfacePool[{i}]"): label for i, label in enumerate(labels)}

    def read(field):
        return game.read("gMarioState." + field)

    def state():
        return read("action"), read("pos"), read("vel"), read("forwardVel"), read("faceAngle[1]")

    def tick(q):
        b, x, y = q
        BASE["advance"](game, held, (b | (A if held else 0), x, y))

    for n, pad in BASE["inputs"](prefix, held):
        BASE["advance"](game, held, pad)
        if logs:
            current = state()
            for log in logs.values():
                BASE["check_stock"](log[n], n, *current)
        if n == 3583:
            assert floors[read("floor")] == 982 and read("action") == BASE["LAND"]
    assert n == 3584 and read("forwardVel") == BASE["PEAK"] and read("action") == BASE["AIR"]
    release = game.save_state()
    branches = lines()
    controls(game, held, tick, release, branches["front"], exhaustive)
    results = []
    for name, (turn, mouth, bend, nearest) in TIMES.items():
        game.load_state(release)
        pads = branches[name]
        observed = []
        closest = (math.inf,)
        previous = BASE["PEAK"]
        lateral = 0.0
        wall_x = 0.0
        selected = {3585, 3590, 3603, 3604, 3607, turn, mouth, bend, nearest, LAST}
        if name == "west":
            selected.update((3626, 3630, 3633, 3634))
        if name == "edge":
            selected.update((3602, 3606, 3635, 3682))
        for n in range(3585, LAST + 1):
            tick(pads[n - 3585] if n - 3585 < len(pads) else (0, 0, 0))
            action, p, v, speed, yaw = state()
            if name in logs:
                BASE["check_stock"](logs[name][n], n, action, p, v, speed, yaw)
            events = [e for e in game.frame_log() if e["type"] == "FLT_WALL_PUSH"]
            walls = list(dict.fromkeys(labels[e["surface"]] for e in events))
            assert not {903, 1034}.issubset(walls), (name, n, walls)
            if not observed and action == DECEL and v[2] < 0:
                observed.append(n)
            if len(observed) == 1 and p[2] <= 4067:
                observed.append(n)
            if len(observed) == 2 and p[2] <= -1778:
                observed.append(n)
            distance = math.dist(p, TARGET)
            error = abs(math.degrees(math.remainder(math.atan2(v[0], v[2]) - DIRECTION, math.tau)))
            closest = min(closest, (distance, n, speed, error))
            if name in ("front", "edge", "rear"):
                early = name != "rear"
                if n == 3603:
                    assert action == BASE["LAND"] and (1646 in walls) == early
                if n == 3607:
                    assert p[2] == (5271 if early else 6475) and (1646 if early else 735) in walls
                    assert read("actionState") == 1 and read("actionArg") == 0
                if n == 3608:
                    assert yaw == 0 and v[2] == speed
            if name == "edge":
                if n <= 3603:
                    assert yaw == -32768 and speed < 0
                    assert action == (BASE["LAND"] if n == 3603 else BASE["AIR"])
                    lateral -= v[0] / 10
                    thrust = (previous - speed + 2.35) / 1.5
                    assert math.hypot(v[0] / 10, thrust) <= 1.0001
                    wall_x += sum(e["from"][0] - e["to"][0] for e in events)
                    previous = speed
                if n == 3604:
                    assert events[0]["from"][0] == -6023.00390625 and 1647 not in walls
                    assert lateral >= 18 and wall_x == 99.97119140625
                    assert v[0] == -9.542281150817871
                if n == mouth:
                    assert speed == -358.16845703125
                    assert previous - speed <= -5.099
            if name == "rear" and n == mouth:
                assert speed == -376.78179931640625
            if name == "west" and 3630 <= n <= 3634:
                assert action == DECEL and abs(speed) == 358.8816833496094 - (n - 3630)
                assert (speed > 0 and v[0] < 0) if n < 3634 else (speed < 0 and 779 in walls)
            if name == "near" and n == nearest:
                assert abs(distance - 23.655345) < 0.00001 and abs(error - 70.57618) < 0.00001
                assert walls == [1038, 1037]
            if n in selected:
                results.append([name, n, floors.get(read("floor"), ""), f"{action:08x}", *p, *v,
                                speed, yaw, " ".join(map(str, walls)), round(distance, 5), round(error, 5)])
        assert (*observed, closest[1]) == TIMES[name], (name, observed, closest)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--stock", type=Path, help="directory of released-A <line>-us.csv files")
    parser.add_argument("--all-sticks", action="store_true")
    parser.add_argument("--write", action="store_true", help="refresh the selected observations")
    args = parser.parse_args()
    prefix = BASE["pads"](args.movie)[:3584]
    logs = {}
    if args.stock:
        for name in STOCK:
            with (args.stock / (name + "-us.csv")).open(newline="") as stream:
                logs[name] = list(csv.DictReader(stream))
            assert len(logs[name]) == LAST + 1
    released = replay(prefix, False, logs, args.all_sticks)
    assert released == replay(prefix, True, {}, False)
    rows = [["line", "sample", "floor", "action", "x", "y", "z", "vx", "vy", "vz",
             "forward", "face_yaw", "walls", "distance_3d", "heading_error_deg"]] + released
    path = HERE / "observations.csv"
    if args.write:
        with path.open("w", newline="") as stream:
            csv.writer(stream, lineterminator="\n").writerows(rows)
    with path.open(newline="") as stream:
        assert list(csv.reader(stream)) == [list(map(str, row)) for row in rows]
    print("Verified all seven turns through 3690 with A released and inherited.")
    if logs:
        print("Stock US matches all 3656 released-A samples per line:", ", ".join(STOCK))


if __name__ == "__main__":
    main()
