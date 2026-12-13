"""Replay the A-released upper rail approach and charge from normal PSS spawn."""

import argparse
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import runpy
import struct


HERE = Path(__file__).resolve().parent
STAGE = runpy.run_path(str(HERE.parents[1] / "normal-entry/replay.py"))
PREFIX_SHA256 = "164b8491cb68bb5f58e3b2127a2480120ff9011a664a854205e55efbf9cdfc63"
AIR = 0x0100088C
LAND = 0x04000471
MILESTONES = {
    514, 530, 543, 562, 567, 570, 573, 578, 586, 587, 588, 606,
    1086, 1586, 2086, 2586, 3086, 3208, 3209, 3210, 3211,
}


def inputs(movie):
    # Number samples starting at 1 in the local Kieran-based movie.
    # As in the other HSG checks, the JP entry routine replaces samples 1–34.
    prefix = movie.read_bytes()[1024:1024 + 4 * 513]
    assert sha256(prefix).hexdigest() == PREFIX_SHA256
    yield from enumerate(struct.iter_unpack(">Hbb", prefix[34 * 4:]), 35)
    with (HERE / "entry-inputs.csv").open(newline="") as stream:
        for row in csv.DictReader(stream):
            yield int(row["sample"]), tuple(int(row[k]) for k in ("buttons", "x", "y"))


def replay(movie):
    game = STAGE["enter_slide"]()
    rows = []
    floor = game.address("sSurfacePool[858]")
    assert game.read("sSurfacePool[858].vertex1") == [2275, -1812, -1477]

    def read(key):
        return game.read("gMarioState." + key)

    for expected, (sample, pad) in enumerate(inputs(movie), 35):
        assert sample == expected
        assert pad[0] & 0x8000 == 0
        STAGE["advance"](game, *pad)
        assert game.read("gPlayer1Controller.buttonPressed") & 0x8000 == 0
        assert game.read("gCurrLevelNum") == 27
        if sample < 586 and sample not in MILESTONES:
            continue
        x, y, z = read("pos")
        action = read("action")
        speed = read("forwardVel")
        if sample == 530:
            assert y == -1370 and action == 0x0C400201 and speed == 0
        if sample == 570:
            assert action == AIR and read("faceAngle[1]") == 0
        if sample >= 586:
            assert y == -1826.068359375 and z == -1618 and speed < 0
            if sample % 2 == 0:
                assert action == LAND and 2275 <= x < 2276 and read("floor") == floor
            else:
                assert action == AIR and x >= 2276 and read("floorHeight") == -8191
        if sample in MILESTONES:
            rows.append([sample, f"{action:08x}", x, y, z, speed, read("faceAngle[1]"),
                         *read("vel"), read("floorHeight")])
    assert sample == 3211 and x == 2276.02099609375
    assert speed == -200.87362670898438 and read("faceAngle[1]") == 0
    return game, rows


def next_sticks(game):
    start = game.save_state()
    counts = Counter()
    best = {}
    for x in range(-128, 128):
        for y in range(-128, 128):
            game.load_state(start)
            STAGE["advance"](game, 0, x, y)
            px, _, pz = game.read("gMarioState.pos")
            action = game.read("gMarioState.action")
            speed = game.read("gMarioState.forwardVel")
            if action != LAND:
                group = f"{action:08x}"
            elif px == 2225:
                group = "side"
            elif 2275 <= px < 2276 and pz == -1618:
                group = "edge"
            else:
                group = "other landing"
            counts[group] += 1
            if group not in best or speed < best[group][0]:
                best[group] = (speed, x, y)
    print("All sticks after 3211", counts, best)
    assert counts == {"0100088c": 54426, "side": 2690, "edge": 8420}
    assert best["edge"] == (-199.99952697753906, 18, -72)
    assert best["side"] == (-200.02362060546875, -7, -128)
    return counts, best


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path, help="Local exact-incoming-room.m64")
    parser.add_argument("--write", action="store_true", help="Refresh the JP milestone CSV")
    parser.add_argument("--all-sticks", action="store_true", help="Try every unbuttoned next stick")
    args = parser.parse_args()
    game, rows = replay(args.movie)
    filename = HERE / "entry-jp.csv"
    if args.write:
        with filename.open("w", newline="") as stream:
            writer = csv.writer(stream, lineterminator="\n")
            writer.writerow("sample action x y z signed_speed yaw vx vy vz floor_height".split())
            writer.writerows(rows)
    with filename.open(newline="") as stream:
        assert list(csv.reader(stream))[1:] == [list(map(str, row)) for row in rows]
    print("Checked the upper entry and 1,312 full cycles plus one departure, A released.")
    if args.all_sticks:
        branch = game.save_state()
        next_sticks(game)
        game.load_state(branch)

    # Sample 3211 is a branch point. A slower return preserves lateral control.
    STAGE["advance"](game, 0, 8, -69)
    assert game.read("gMarioState.action") == LAND
    assert game.read("gMarioState.pos") == [2275.94287109375, -1826.068359375, -1618]
    assert game.read("gMarioState.forwardVel") == -199.9778289794922
    STAGE["advance"](game, 0, -11, -123)
    assert game.read("gMarioState.action") == AIR
    assert game.read("gMarioState.pos") == [2276.0009765625, -1826.068359375, -1618]
    assert game.read("gMarioState.forwardVel") == -200.96717834472656
    print("The next departure on the alternate branch reached -200.967178.")
