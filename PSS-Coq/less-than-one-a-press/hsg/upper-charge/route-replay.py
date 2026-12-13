"""Check the normal PSS rail charge, actual exit and isolated launch conditions."""
import argparse
import csv
from hashlib import sha256
import math
from pathlib import Path
import runpy
import struct


HERE = Path(__file__).resolve().parent
ENTRY = runpy.run_path(str(HERE / "entry-replay.py"))
STAGE = ENTRY["STAGE"]
HELD_DIGEST = "0b4661ebab1e41d7a0b44f89f289fb6111567ea3e8343fca7aa43fdf795dac9e"
WALL_ORDER = [1050, 890, 1048, 1183, 1044, 1186, 1041, 1189]
LAUNCH = (2225.0, -1936.918212890625, -2729.605712890625)
STOMACH = 0x008C0453
DECEL = 0x0400044A
C_UP_MODE = 0x2000


def records(filename):
    with (HERE / filename).open(newline="") as stream:
        return list(csv.DictReader(stream))


def check(movie, held, scan):
    bit = 0x8000 if held else 0
    cut = 513 + int(held)
    prefix = movie.read_bytes()[1024:1024 + cut * 4]
    assert sha256(prefix).hexdigest() == (HELD_DIGEST if held else ENTRY["PREFIX_SHA256"])
    game = STAGE["enter_slide"](held)
    checkpoints = {int(row["sample"]): row for row in records("route-us.csv")
                   if int(row["carry_A"]) == int(held)}

    def read(key):
        return game.read("gMarioState." + key)

    def step(pad):
        buttons, x, y = pad
        STAGE["advance"](game, buttons | bit, x, y)
        assert game.read("gPlayer1Controller.buttonPressed") & 0x8000 == 0
        assert game.read("gPlayer1Controller.buttonDown") & 0x8000 == bit
        assert game.read("gCurrLevelNum") == 27

    def compare(i):
        if i not in checkpoints:
            return
        row = checkpoints.pop(i)
        assert int(row["down"]) & 0x8000 == bit and not int(row["pressed"]) & 0x8000
        assert int(row["action"], 16) == read("action")
        assert int(row["face_yaw"]) == read("faceAngle[1]")
        assert int(row["slide_yaw"]) == read("slideYaw")
        vals = read("pos") + read("vel") + [read(k) for k in
                                           ("forwardVel", "slideVelX", "slideVelZ", "floorHeight")]
        for k, v in zip("x y z vx vy vz forward slide_vx slide_vz floor_y".split(), vals):
            assert struct.pack("f", float(row[k])) == struct.pack("f", v), (i, k, v, row[k])

    for i, pad in enumerate(struct.iter_unpack(">Hbb", prefix[34 * 4:]), 35):
        assert pad[0] & 0x8000 == bit
        step(pad)
        compare(i)
    for t, row in enumerate(records("entry-inputs.csv") + records("release-inputs.csv"), 514):
        assert int(row["sample"]) == t
        pad = tuple(int(row[k]) for k in ("buttons", "x", "y"))
        assert pad[0] & 0x8000 == 0
        step(pad)
        compare(t + int(held))
        if 586 <= t <= 3211:
            x, y, z = read("pos")
            assert y == -1826.068359375 and z == -1618 and read("forwardVel") < 0
            if t % 2:
                assert x >= 2276 and read("action") == ENTRY["AIR"] and read("floorHeight") == -8191
            else:
                assert 2275 <= x < 2276 and read("action") == ENTRY["LAND"]
                assert read("floor") == game.address("sSurfacePool[858]")
        if t == 3212:
            side = game.save_state()
        if t == 3223:
            assert math.dist(read("pos"), LAUNCH) < .008
            assert read("action") == STOMACH and not game.read("gCameraMovementFlags") & C_UP_MODE
            start = game.save_state()
    assert t == 3251 and not checkpoints
    print("Stock milestones and 1,312 cycles matched. Inherited A =", held)

    if scan:
        sticks = [(round(121 * math.sin(i * math.tau / 48)),
                   round(121 * math.cos(i * math.tau / 48))) for i in range(48)] + [(0, 0)]
        peak = [0.0] * 3
        for buttons in [0, 8, 8192, 8200, 16384, 16392, 24576, 24584]:
            for x, y in sticks:
                game.load_state(side)
                for i in range(3):
                    step((buttons, x, y))
                    assert read("action") == STOMACH
                    peak[i] = max(peak[i], abs(read("forwardVel")))
        assert peak[1] < 101
        print("392 constant three-update controls, maximum speed magnitudes", peak)

    # Supply a subset of four fields once. The reached position and floor stay intact.
    # The +683 line mapping is used only for the first block of 968 triangles.
    success = []
    for mask in range(16):
        game.load_state(start)
        if mask & 1:
            game.write("gMarioState.action", DECEL)
        if mask & 2:
            game.write("gMarioState.forwardVel", 360.845001220703125)
        if mask & 4:
            game.write("gMarioState.faceAngle[1]", -19498)
        if mask & 8:
            game.write("gCameraMovementFlags", game.read("gCameraMovementFlags") | C_UP_MODE)
        scheduled = []
        pair = False
        for tick in range(1, 28):
            step((0, 0, 0))
            events = [e for e in game.frame_log() if e["type"] == "FLT_WALL_PUSH"]
            if tick <= 24 and tick % 3 == 0:
                scheduled.append(events[-1]["surface"] + 683 if events else None)
            if tick == 17 and mask == 15:
                assert read("forwardVel") == -343.845001220703125 and read("faceAngle[1]") == -11826
            if tick == 27:
                pair = ([e["surface"] + 683 for e in events] == [903, 1034]
                        and events[0]["to"] == events[1]["from"] and read("action") == ENTRY["AIR"])
        if pair and scheduled == WALL_ORDER:
            success.append(mask)
        if mask == 15:
            assert read("forwardVel") == 333.845001220703125
            corner = game.save_state()
            step((0, -127, -127))
            assert read("action") == ENTRY["AIR"]
            game.load_state(corner)
            step((0, -100, 74))
            assert read("action") == ENTRY["LAND"] and read("forwardVel") == 333.9949951171875
    assert success == [15], success
    print("Only the full four-field test made all eight scheduled reflections and T11.")
    return game, start, step, read


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--held", action="store_true", help="Use the inherited-A movie prefix")
    parser.add_argument("--scan", action="store_true", help="Test 392 exits from the side landing")
    args = parser.parse_args()
    check(args.movie, args.held, args.scan)
