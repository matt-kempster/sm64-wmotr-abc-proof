"""Replay the upper-rail charging experiment after a supplied backward landing."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
import math
from pathlib import Path
import runpy
import struct


HERE = Path(__file__).resolve().parent
STAGE = runpy.run_path(str(HERE.parents[1] / "normal-entry/replay.py"))
FREEFALL = 0x0100088C
LAND = 0x04000471
LAST_THREE = [(-30, -95), (18, -119), (-8, -120)]
PREFIX_SHA256 = "db753f5dfd491f3aed79217f4796d24716562bc627a1047268e3d353b14b4b01"
# Pool indices do not count COL_TRI_INIT lines. Use the actual source lines
# for the faces observed by the probes in levels/pss/areas/1/collision.inc.c.
WALL_LINE = {974: 1661, 975: 1662, 980: 1667}
SWEEPS = {
    "prior": (6862, 5475, 53199, (-199.9965057373047, 13, -67)),
    "revised": (6813, 5725, 52998, (-199.99578857421875, 20, -66)),
}


def prepare(movie):
    payload = movie.read_bytes()[1024:1024 + 1987 * 4]
    assert sha256(payload).hexdigest() == PREFIX_SHA256
    game = STAGE["enter_slide"]()
    for pad in list(struct.iter_unpack(">Hbb", payload))[34:810]:
        STAGE["advance"](game, *pad)
    assert game.read("gMarioState.action") == LAND
    # Same conditional landing as trial 1541 in replay-alternate-seams.py.
    assert game.read("sSurfacePool[858].vertex1") == [2275, -1812, -1477]
    assert game.read("sSurfacePool[974].vertex2") == [2275, -2343, -1668]
    assert game.read("sSurfacePool[975].vertex3") == [2275, -1443, -1719]
    assert game.read("sSurfacePool[980].vertex2") == [2327, -1421, -1668]
    for axis, value in enumerate([2275.75, -1826.068359375, -1618.0]):
        game.write(f"gMarioState.pos[{axis}]", value)
        game.write(f"gMarioObject.header.gfx.pos[{axis}]", value)
    fields = {
        "floor": game.address("sSurfacePool[858]"), "floorHeight": -1826.068359375,
        "vel[0]": 100 * math.sin(math.pi), "vel[1]": -4.0, "vel[2]": -100.0,
        "slideVelX": 100 * math.sin(math.pi), "slideVelZ": -100.0,
        "forwardVel": -100.0, "slideYaw": -32768, "faceAngle[1]": 0,
    }
    for field, value in fields.items():
        game.write("gMarioState." + field, value)
    return game


def check_all_sticks(game, branch, start):
    counts = Counter()
    fastest = {}
    for x in range(-128, 128):
        for y in range(-128, 128):
            game.load_state(start)
            STAGE["advance"](game, 0, x, y)
            px, _, pz = game.read("gMarioState.pos")
            action = game.read("gMarioState.action")
            if action == LAND:
                assert game.read("gMarioState.floor") == game.address("sSurfacePool[858]")
                if px == 2225:
                    group = "side wall"
                elif 2275 <= px < 2276 and pz == -1618:
                    group = "edge"
                else:
                    group = "other landing"
            else:
                assert action == FREEFALL
                group = "airborne"
            counts[group] += 1
            speed = game.read("gMarioState.forwardVel")
            if group not in fastest or speed < fastest[group][0]:
                fastest[group] = (speed, x, y)
    print(branch, counts, fastest, flush=True)
    assert sum(counts.values()) == 65536
    assert (counts["edge"], counts["side wall"], counts["airborne"], fastest["edge"]) == SWEEPS[branch]
    assert fastest["edge"][0] >= -200.0
    return counts


def replay(movie, all_sticks):
    game = prepare(movie)
    with (HERE.parent / "alternate-seam-inputs.csv").open(newline="") as stream:
        sticks = [(int(r["x"]), int(r["y"])) for r in csv.DictReader(stream) if r["trial"] == "1541"]
    assert len(sticks) == 1609
    scale = game.read("sSurfacePool[858].normal.y")
    assert scale == 0.9950593709945679

    def read(field):
        return game.read("gMarioState." + field)

    def advance(stick):
        STAGE["advance"](game, 0, *stick)
        assert not game.read("gPlayer1Controller.buttonDown") & 0x8000
        assert not game.read("gPlayer1Controller.buttonPressed") & 0x8000

    def check_cycle(update):
        assert read("action") == (FREEFALL if update % 2 else LAND)
        if update % 2:
            assert read("floorHeight") == -8191
        else:
            assert read("floor") == game.address("sSurfacePool[858]")
        x, y, z = read("pos")
        assert 2275 <= x <= 2277 and y == -1826.068359375 and z == -1618

    for update, stick in enumerate(sticks[:1606], 1):
        advance(stick)
        check_cycle(update)
    shared = game.save_state()
    results = []
    for branch, suffix in [("prior", sticks[1606:]), ("revised", LAST_THREE)]:
        game.load_state(shared)
        for update, stick in enumerate(suffix, 1607):
            advance(stick)
            check_cycle(update)
            pushes = [e for e in game.frame_log() if e["type"] == "FLT_WALL_PUSH"]
            first = pushes[0]
            results.append([branch, update, *stick, *read("pos"), read("forwardVel"),
                            read("vel[0]"), read("vel[2]"), read("faceAngle[1]"),
                            f'{read("action"):08x}', WALL_LINE[first["surface"]], first["from"][2]])
            if branch == "prior" and update == 1608:
                near_limit = game.save_state()
        assert read("forwardVel") == (-200.97454833984375 if branch == "prior" else -200.99180603027344)
        if all_sticks:
            check_all_sticks(game, branch, game.save_state())
    print("Ground wall-normal speed at the 50-unit quarter-step threshold", 200 / scale)

    # Keep the incoming direction and replace the magnitude just before update 1609.
    for magnitude in (200.01, 200.1, 360.0):
        game.load_state(near_limit)
        ratio = magnitude / -read("forwardVel")
        for key in ["vel[0]", "vel[2]", "slideVelX", "slideVelZ"]:
            game.write("gMarioState." + key, read(key) * ratio)
        game.write("gMarioState.forwardVel", -magnitude)
        advance(sticks[-1])
        first = next(e for e in game.frame_log() if e["type"] == "FLT_WALL_PUSH")
        results.append([f"scaled-{magnitude}", 1609, *sticks[-1], *read("pos"), read("forwardVel"),
                        read("vel[0]"), read("vel[2]"), read("faceAngle[1]"),
                        f'{read("action"):08x}', WALL_LINE[first["surface"]], first["from"][2]])
        assert read("action") == (FREEFALL if magnitude == 200.01 else 0x008C0453)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path, help="Workspace variant exact-incoming-room.m64")
    parser.add_argument("--all-sticks", action="store_true", help="Test every unbuttoned next stick from both endpoints")
    parser.add_argument("--write", action="store_true", help="Refresh the local JP sample table")
    args = parser.parse_args()
    values = replay(args.movie, args.all_sticks)
    trace = HERE / "charge-jp.csv"
    if args.write:
        with trace.open("w", newline="") as stream:
            writer = csv.writer(stream, lineterminator="\n")
            writer.writerow("case update stick_x stick_y x y z signed_speed vx vz yaw action first_wall first_test_z".split())
            writer.writerows(values)
    with trace.open(newline="") as stream:
        assert list(csv.reader(stream))[1:] == [list(map(str, row)) for row in values]
    print("Both upper-rail charges and three diagnostic cases verified.")
