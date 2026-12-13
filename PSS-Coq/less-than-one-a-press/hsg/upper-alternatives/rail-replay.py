"""Upper road, from Kieran's approach via wall 881 to the 1044 bounce."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import runpy
import struct

HERE = Path(__file__).resolve().parent
UPPER = HERE.parent / "upper-charge"
ROUTE = runpy.run_path(str(UPPER / "route-replay.py"))
STAGE = ROUTE["STAGE"]
AIR, LAND = 0x0100088C, 0x04000471
WAYPOINTS = {3212, 3222, 3223, 3224, 3225, 3473, 3723, 3973, 4223, 4473,
             4656, 4657, 4658, 4659, 4660, 4676, 4677}


def rows(path):
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream))


def f32(value):
    return struct.unpack(">f", struct.pack(">f", float(value)))[0]


def count_sticks(game, step, read):
    start = game.save_state()
    counts, fastest = Counter(), {}
    for x in range(-128, 128):
        for y in range(-128, 128):
            game.load_state(start)
            step((0, x, y))
            px, _, pz = read("pos")
            if read("action") == AIR:
                label = "freefall"
            else:
                assert read("action") == LAND
                if 2275 <= px < 2276 and abs(pz + 2760) < .05:
                    label = "edge"
                else:
                    assert px < 2226
                    label = "inside"
            counts[label] += 1
            speed = read("forwardVel")
            if label not in fastest or speed < fastest[label][0]:
                fastest[label] = (speed, x, y)
    game.load_state(start)
    print("From sample 4657", counts, fastest)
    assert counts == {"edge": 4380, "inside": 5208, "freefall": 55948}
    assert fastest["edge"] == (-199.98709106445312, 16, -73)
    assert fastest["inside"] == (-200.00332641601562, -7, -128)


def play(movie, held=False, sweep=False):
    bit = 0x8000 if held else 0
    prefix = movie.read_bytes()[1024:1024 + 4 * (513 + int(held))]
    digest = ROUTE["HELD_DIGEST"] if held else ROUTE["ENTRY"]["PREFIX_SHA256"]
    assert sha256(prefix).hexdigest() == digest
    game = STAGE["enter_slide"](held)
    log = []

    def read(key):
        return game.read("gMarioState." + key)

    def step(pad):
        buttons, x, y = pad
        STAGE["advance"](game, buttons | bit, x, y)
        assert game.read("gCurrLevelNum") == 27
        assert game.read("gPlayer1Controller.buttonDown") & 0x8000 == bit
        assert game.read("gPlayer1Controller.buttonPressed") & 0x8000 == 0

    def pushes():
        return [e for e in game.frame_log() if e["type"] == "FLT_WALL_PUSH"]

    def walls():
        # The first 968 surfaces precede all changes of collision type.
        return [e["surface"] + 683 for e in pushes() if e["surface"] < 968]

    def record(name, sample):
        log.append([int(held), name, sample + int(held), *read("pos"), read("forwardVel"),
                    read("faceAngle[1]"), *read("vel"), read("floorHeight"),
                    f'{read("action"):08x}', " ".join(map(str, walls()))])

    for pad in struct.iter_unpack(">Hbb", prefix[34 * 4:]):
        assert pad[0] & 0x8000 == bit
        step(pad)

    controls = (rows(UPPER / "entry-inputs.csv") + rows(UPPER / "release-inputs.csv")[:1]
                + rows(HERE / "rail-inputs.csv"))
    for t, row in enumerate(controls, 514):
        assert t == int(row["sample"])
        pad = tuple(int(row[k]) for k in ("buttons", "x", "y"))
        assert pad[0] & 0x8000 == 0
        step(pad)
        if 3223 <= t <= 4657:
            x, y, z = read("pos")
            assert y == -1940.01123046875 and abs(z + 2760) < .012
            assert read("forwardVel") < 0 and set(walls()) == {881}
            if t % 2:
                assert read("action") == AIR and 2276 <= x < 2276.06
                assert read("floorHeight") == -8191
            else:
                assert read("action") == LAND and 2275.92 < x < 2276
                assert read("floor") == game.address("sSurfacePool[858]")
        if t in WAYPOINTS:
            record("controller", t)
        if t == 4657:
            assert read("forwardVel") == -200.85333251953125
            if sweep:
                count_sticks(game, step, read)
        if t == 4658:
            assert walls() == [881, 890]
        if 4659 <= t < 4677:
            assert not walls()
    assert t == 4677 and walls() == [1044]
    ref = next(row for row in rows(HERE.parent / "pre-1186/geometry-us.csv")
               if int(row["tick"]) == 15)
    assert read("pos") == [f32(ref[k]) for k in ("x", "y", "z")]
    assert read("forwardVel") == -83.58592987060547
    assert read("faceAngle[1]") == 8950 and read("action") == ROUTE["STOMACH"]
    assert not game.read("gCameraMovementFlags") & ROUTE["C_UP_MODE"]
    start = game.save_state()
    print("Matched all three 1044 coordinates", read("pos"), "inherited A", held)

    def supply(mask):
        game.load_state(start)
        if mask & 1:
            game.write("gMarioState.action", ROUTE["DECEL"])
        if mask & 2:
            game.write("gMarioState.forwardVel", f32(ref["forward"]))
        if mask & 4:
            game.write("gMarioState.faceAngle[1]", int(ref["face_yaw"]))
        if mask & 8:
            game.write("gCameraMovementFlags", game.read("gCameraMovementFlags") | ROUTE["C_UP_MODE"])

    successes = []
    for mask in range(16):
        supply(mask)
        contacts = []
        for dt in range(1, 13):
            step((0, 0, 0))
            if mask in (0, 15):
                record("supplied" if mask else "controller", t + dt)
            if walls():
                contacts.append((dt, walls()[-1]))
            if mask == 15 and dt == 2:
                assert read("forwardVel") == -343.845001220703125
                assert read("faceAngle[1]") == -11826
        if mask == 0:
            assert contacts == []
        if (contacts == [(3, 1186), (6, 1041), (9, 1189), (12, 1034)] and
                walls() == [903, 1034] and pushes()[0]["to"] == pushes()[1]["from"] and
                read("action") == AIR):
            successes.append(mask)
        if mask in (0, 15):
            step((0, -97, 76))
            record("supplied" if mask else "controller", t + 13)
            if mask == 15:
                assert read("action") == LAND and read("forwardVel") == 333.99493408203125
    assert successes == [15], successes
    print("Only all four supplied launch values gave the scheduled contacts and T11.")
    return log, game, supply, step, read, walls


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("released", type=Path)
    parser.add_argument("held", type=Path)
    parser.add_argument("--all-sticks", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    output = play(args.released, False, args.all_sticks)[0] + play(args.held, True)[0]
    path = HERE / "rail-jp.csv"
    if args.write:
        with path.open("w", newline="") as stream:
            w = csv.writer(stream, lineterminator="\n")
            w.writerow("carry_A branch sample x y z speed yaw vx vy vz floor_y action wall_lines".split())
            w.writerows(output)
    with path.open(newline="") as stream:
        assert list(csv.reader(stream))[1:] == [list(map(str, r)) for r in output]
