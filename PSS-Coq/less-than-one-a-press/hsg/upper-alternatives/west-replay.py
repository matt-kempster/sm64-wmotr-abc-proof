"""Verify controller-only normal-entry routes to 1044 and the diagnostic finishes."""
import argparse
import csv
from hashlib import sha256
from pathlib import Path
import runpy
import struct


HERE = Path(__file__).resolve().parent
STAGE = runpy.run_path(str(HERE.parents[1] / "normal-entry/replay.py"))
PREFIX = {
    1987: "db753f5dfd491f3aed79217f4796d24716562bc627a1047268e3d353b14b4b01",
    1988: "f53041bb612f8e32b5a7ea4cf1c3f08ea9728b207deb44dac77eae0b45b93ad6",
}
BRANCH = dict(triple=2140, fast=2090, before=2083, released=2082, contact=2156)


def approach(movie, route):
    inherited = route in ("contact", "before")
    bit = 0x8000 if inherited else 0
    count = 1987 + int(inherited)
    data = movie.read_bytes()[1024:1024 + 4 * count]
    assert sha256(data).hexdigest() == PREFIX[count]
    game = STAGE["enter_slide"](inherited)
    opening = list(struct.iter_unpack(">Hbb", data))
    tail = []
    with (HERE / "west-inputs.csv").open(newline="") as stream:
        for row in csv.DictReader(stream):
            if row["route"] != route:
                continue
            assert int(row["raw_input_index"]) == len(opening) + len(tail)
            seq = opening if row["phase"] == "entry" else tail
            seq.extend([tuple(int(row[k]) for k in ("buttons", "x", "y"))] * int(row["count"]))
    assert len(opening) == BRANCH[route]

    def advance(pad=None):
        ctl = pad if pad is not None else (bit, 0, 0)
        assert ctl[0] & 0x8000 == bit
        STAGE["advance"](game, *ctl)
        assert game.read("gCurrLevelNum") == 27
        assert game.read("gPlayer1Controller.buttonPressed") & 0x8000 == 0
        assert game.read("gPlayer1Controller.buttonDown") & 0x8000 == bit

    for pad in opening[34:]:
        advance(pad)
    assert game.read("gMarioState.action") == 0x0400044A
    return game, advance, tail


def replay(movie, route):
    game, advance, tail = approach(movie, route)
    output = []
    held = game.save_state()
    pool = [f"gObjectPool[{n}]" for n in range(240)]
    box = next(obj for obj in pool if game.read(obj + ".behavior") == game.address("bhvExclamationBox")
               and game.read(obj + ".oPosX") == -6385 and game.read(obj + ".oPosZ") == 5770)
    star = game.address("bhvSpawnedStar")

    def read(field):
        return game.read("gMarioState." + field)

    def pushes():
        return [e for e in game.frame_log() if e["type"] == "FLT_WALL_PUSH"]

    def record(label, tick, walls):
        output.append([route, label, BRANCH[route] + tick, tick, *read("pos"), read("forwardVel"),
                       read("faceAngle[1]"), *read("vel"), f'{read("action"):08x}',
                       " ".join(str(w) for w in walls), game.read(box + ".oAction"),
                       int(child is not None), int(child is not None and read("usedObj") == child)])

    child = None
    walls = [e["surface"] + 683 for e in pushes()]
    record("reached", 0, walls)
    if route in ("triple", "fast", "contact"):
        assert walls[-1] == 1044
    if route == "contact":
        assert read("pos") == [1480.0732421875, -2142.602294921875, -4360.919921875]
        assert read("forwardVel") == -212.4263916015625 and read("faceAngle[1]") == -17064
    if route == "before":
        assert read("forwardVel") == 311.413330078125 and read("faceAngle[1]") == -4196
    for case in (["natural"] if route in ("triple", "fast") else ["natural", "speed", "yaw", "both"]):
        game.load_state(held)
        if case in ("speed", "both"):
            game.write("gMarioState.forwardVel", -345.845001220703125 if route == "contact" else 346.845001220703125)
        if case in ("yaw", "both"):
            game.write("gMarioState.faceAngle[1]", -11826 if route == "contact" else -19742)
        events = {}
        child = None
        for tick, pad in enumerate(tail, 1):
            if route == "contact" and tick > 13 and case in ("speed", "yaw"):
                break
            advance(pad)
            log = pushes()
            # The numbered walls in this trial are all in the initial block of triangles.
            walls = [e["surface"] + 683 for e in log if e["surface"] < 968]
            if route == "triple" and tick in (4, 8, 12):
                assert walls[-1] == {4: 1186, 8: 1041, 12: 1188}[tick]
            if route in ("before", "released") and tick in (1, 4, 7, 10) and case in ("yaw", "both"):
                assert walls[-1] == {1: 1044, 4: 1186, 7: 1041, 10: 1189}[tick]
            if route in ("before", "released") and tick == 1 and case in ("natural", "speed"):
                assert walls[-1] == 1048
            if route in ("before", "released") and tick == 13 and case == "yaw":
                assert walls[-1] == 1037
            if route == "contact" and case == "natural":
                assert game.read(box + ".oAction") == 2
            if route == "contact" and tick in (3, 6, 9) and case == "both":
                assert walls[-1] == {3: 1186, 6: 1041, 9: 1189}[tick]
            if walls == [903, 1034] and log[0]["to"] == log[1]["from"]:
                assert read("action") == 0x0100088C
                events["T11"] = tick
            if "T11" in events and tick == events["T11"] + 1:
                assert read("action") == 0x04000471
                events["land"] = tick
            if game.read(box + ".oAction") == 3:
                events.setdefault("box", tick)
            if "box" in events and child is None:
                for obj in pool:
                    if game.read(obj + ".behavior") == star and game.read(obj + ".parentObj") == game.address(box):
                        child = game.address(obj)
                        events["child"] = tick
                        break
            if child is not None and read("usedObj") == child:
                events.setdefault("used", tick)
            if tick <= 14 or tick in (68, 69, 77, 78, 183, 184):
                record(case, tick, walls)
        print(route, case, events)
        if case == "both":
            if route == "contact":
                assert events == {"T11": 12, "land": 13, "box": 69, "child": 78, "used": 184}
            else:
                assert events == {"T11": 13, "land": 14}
        else:
            assert not events
    return output


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("released", type=Path)
    parser.add_argument("inherited", type=Path)
    parser.add_argument("--write", action="store_true", help="Refresh JP checkpoints")
    args = parser.parse_args()
    measurements = []
    for route in BRANCH:
        movie = args.inherited if route in ("contact", "before") else args.released
        measurements.extend(replay(movie, route))
    path = HERE / "west-jp.csv"
    if args.write:
        with path.open("w", newline="") as stream:
            writer = csv.writer(stream, lineterminator="\n")
            writer.writerow("route case sample update x y z speed face_yaw vx vy vz action walls box_action child_seen used_child".split())
            writer.writerows(measurements)
    with path.open(newline="") as stream:
        assert list(csv.reader(stream))[1:] == [list(map(str, row)) for row in measurements]
