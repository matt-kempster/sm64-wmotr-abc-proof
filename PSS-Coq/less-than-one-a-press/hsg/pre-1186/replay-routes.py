"""Check normal PSS entry, wall order, and the conditional box-star finish on JP."""
import argparse
import csv
from hashlib import sha256
from itertools import product
from pathlib import Path
import runpy
import struct


HERE = Path(__file__).resolve().parent
ENTRY = runpy.run_path(str(HERE.parents[1] / "normal-entry/replay.py"))
HELD = runpy.run_path(str(HERE / "held-replay.py"))
RELEASED_HASH = "db753f5dfd491f3aed79217f4796d24716562bc627a1047268e3d353b14b4b01"


def rows(filename):
    with (HERE / filename).open(newline="") as stream:
        return list(csv.DictReader(stream))


def prefix(movie, held):
    count = 1988 if held else 1987
    data = movie.read_bytes()[1024:1024 + 4 * count]
    assert sha256(data).hexdigest() == (HELD["PREFIX_SHA"] if held else RELEASED_HASH)
    return list(struct.iter_unpack(">Hbb", data))


def continuation(branch):
    held = branch in ("natural", "both")
    route = []
    if held:
        for row in rows("held-inputs.csv"):
            assert int(row["raw_input_index"]) == 1988 + len(route)
            buttons = 0x8000 | int(row["extra_buttons_hex"], 16)
            route.extend([(buttons, int(row["x"]), int(row["y"]))] * int(row["count"]))
        assert len(route) == 2114 - 1988
    for row in rows("routes.csv"):
        if row["branch"] != ("both" if held else branch):
            continue
        assert int(row["raw_input_index"]) == (1988 if held else 1987) + len(route)
        buttons = int(row["buttons_hex"], 16)
        route.extend([(buttons, int(row["stick_x"]), int(row["stick_y"]))] * int(row["count"]))
    return route


def paired(events):
    return any(a["type"] == b["type"] == "FLT_WALL_PUSH" and
               a["surface"] == 220 and b["surface"] == 351 and a["to"] == b["from"]
               for a, b in zip(events, events[1:]))


def check_stock(game, row):
    for axis, key in enumerate("xyz"):
        assert abs(game.read(f"gMarioState.pos[{axis}]") - float(row[key])) < .001, row
    assert abs(game.read("gMarioState.forwardVel") - float(row["forward"])) < .001, row
    assert game.read("gMarioState.faceAngle[1]") == int(row["face_yaw"]), row
    assert game.read("gMarioState.action") == int(row["action"], 16), row


def check_steering(game):
    angles = (-127, -64, 0, 64, 127)
    before = game.save_state()
    observations = set()
    for mask, x, y in product(range(16), angles, angles):
        buttons = sum(bit for i, bit in enumerate((0x4000, 0x2000, 0x10, 8)) if mask & (1 << i))
        game.load_state(before)
        ENTRY["advance"](game, buttons, x, y)
        observations.add((*game.read("gMarioState.pos"), game.read("gMarioState.forwardVel"),
                          game.read("gMarioState.faceAngle[1]"), game.read("gMarioState.action"),
                          game.read("gCameraMovementFlags")))
    assert len(observations) == 1
    game.load_state(before)


def sweep_angles(game):
    before = game.save_state()
    counts = [0, 0, 0, 0]
    for yaw in range(-32768, 32768):
        game.load_state(before)
        game.write("gMarioState.faceAngle[1]", yaw)
        progress = 0
        for update in range(1, 21):
            speed = game.read("gMarioState.forwardVel")
            ENTRY["advance"](game, 0x8000, 0, 0)
            events = game.frame_log()
            if paired(events):
                counts[3] += 1
                break
            if progress < 3 and speed * game.read("gMarioState.forwardVel") < 0:
                faces = [e["surface"] for e in events if e["type"] == "FLT_WALL_PUSH"]
                if (503, 358, 506)[progress] not in faces:
                    break
                counts[progress] += 1
                progress += 1
            if progress == 0:
                break
    assert counts == [16736, 3488, 2537, 0], counts
    game.load_state(before)
    print("All initial yaws at the reached speed", counts)


def replay(branch, movie, exhaustive):
    held = branch in ("natural", "both")
    game = ENTRY["enter_slide"](held)
    sequence = prefix(movie, held) + continuation(branch)
    stock = {int(r["sample"]): r for r in rows("routes-us.csv") if r["branch"] == branch}
    walls = {
        "released": {2098: 503},
        "double": {2144: 503, 2148: 358, 2152: 505},
        "natural": {2115: 503, 2119: 365},
        "both": {2115: 503, 2118: 358, 2121: 506},
    }[branch]
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box = next(obj for obj in pool if game.read(obj + ".behavior") == game.address("bhvExclamationBox")
               and game.read(obj + ".oPosX") == -6385)
    child = None
    contacts = []
    for index in range(34, len(sequence)):
        if branch == "double" and exhaustive and 2139 <= index <= 2151:
            check_steering(game)
        ENTRY["advance"](game, *sequence[index])
        sample = index + 1
        assert bool(game.read("gPlayer1Controller.buttonDown") & 0x8000) == held
        assert game.read("gPlayer1Controller.buttonPressed") & 0x8000 == 0
        if sample == 2114 and branch == "both":
            check_stock(game, next(r for r in rows("routes-us.csv") if r["branch"] == "natural"
                                   and r["sample"] == "2114"))
            if exhaustive:
                sweep_angles(game)
            game.write("gMarioState.forwardVel", HELD["SPEED"])
            game.write("gMarioState.faceAngle[1]", HELD["YAW"])
        if sample in stock and stock[sample]["level"] == "27":
            check_stock(game, stock[sample])
        if sample >= 1987:
            events = game.frame_log()
            if sample in walls:
                assert walls[sample] in [e["surface"] for e in events if e["type"] == "FLT_WALL_PUSH"]
            if paired(events):
                contacts.append(sample)
        if branch == "natural" and sample == 2238:
            break  # Last PSS sample in the US control. JP's host does not reload the castle.
        if branch != "both":
            assert game.read(box + ".oAction") != 3
            continue
        if sample in (2180, 2181):
            assert game.read(box + ".oAction") == (3 if sample == 2181 else 2)
        if sample in (2189, 2190):
            stars = [game.address(obj) for obj in pool
                     if game.read(obj + ".behavior") == game.address("bhvSpawnedStar")
                     and game.read(obj + ".parentObj") == game.address(box)]
            assert len(stars) == int(sample == 2190)
            if stars:
                child = stars[0]
        if child is not None:
            assert (game.read("gMarioState.usedObj") == child) == (sample == 2296)
    assert contacts == ([2124] if branch == "both" else []), contacts
    if branch == "both":
        assert child is not None and game.read("gMarioState.action") == 0x1904
    print(branch, "matches stock US milestones. Paired contacts", contacts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("released_movie", type=Path, help="Buildup movie with Kieran’s first 1987 inputs")
    parser.add_argument("held_movie", type=Path, help="Held-A buildup variant with 1988 prefix inputs")
    parser.add_argument("--exhaustive", action="store_true", help="Check all initial yaws and the steering grid")
    args = parser.parse_args()
    for name in ("released", "double", "natural", "both"):
        replay(name, args.held_movie if name in ("natural", "both") else args.released_movie, args.exhaustive)
