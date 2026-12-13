"""Replay the held-A approach to wall 1186 and three diagnostic branches on JP."""

import argparse
import csv
from hashlib import sha256
import math
from pathlib import Path
import runpy
import struct


HERE = Path(__file__).resolve().parent
PREFIX_SHA = "f53041bb612f8e32b5a7ea4cf1c3f08ea9728b207deb44dac77eae0b45b93ad6"
GOAL = (2050.0, -2173.18115234375, -4647.66943359375)
SPEED = -343.845001220703125
YAW = -11826


def check_sampled_angles(game, before, play):
    counts = [0, 0, 0, 0]
    for yaw in range(-32768, 32768, 16):
        game.load_state(before)
        game.write("gMarioState.faceAngle[1]", yaw)
        progress = 0
        for update in range(1, 20):
            play(0, 0, 0)
            events = game.frame_log()
            faces = [e["surface"] for e in events if e["type"] == "FLT_WALL_PUSH"]
            if progress < 3:
                if (503, 358, 506)[progress] in faces:
                    counts[progress] += 1
                    progress += 1
                elif update == 1 or faces:
                    break
            elif any(a["type"] == b["type"] == "FLT_WALL_PUSH"
                     and {a["surface"], b["surface"]} == {220, 351} and a["to"] == b["from"]
                     for a, b in zip(events, events[1:])):
                counts[3] += 1
                break
    assert counts == [1046, 218, 158, 0], counts
    print("Sampled yaw progression through 1186, 1041, 1189, and T11", counts)


def replay(held_movie, angles):
    stage = runpy.run_path(str(HERE.parents[1] / "normal-entry/replay.py"))
    game = stage["enter_slide"](True)

    def read(key):
        return game.read("gMarioState." + key)

    def play(buttons, x, y):
        stage["advance"](game, buttons | 0x8000, x, y)
        assert game.read("gPlayer1Controller.buttonDown") & 0x8000
        assert not game.read("gPlayer1Controller.buttonPressed") & 0x8000

    prefix = held_movie.read_bytes()[1024:1024 + 1988 * 4]
    assert sha256(prefix).hexdigest() == PREFIX_SHA
    for buttons, x, y in list(struct.iter_unpack(">Hbb", prefix))[34:]:
        assert buttons & 0x8000
        play(buttons, x, y)
    assert read("forwardVel") == -401.16815185546875
    with (HERE / "held-inputs.csv").open(newline="") as stream:
        index = 1988
        for row in csv.DictReader(stream):
            assert index == int(row["raw_input_index"])
            for _ in range(int(row["count"])):
                play(int(row["extra_buttons_hex"], 16), int(row["x"]), int(row["y"]))
                index += 1
    assert index == 2114
    assert math.dist(read("pos"), GOAL) < 0.066
    assert read("forwardVel") == -260.024078369140625
    assert read("faceAngle[1]") == -21971
    assert read("action") == 0x0400044A
    before = game.save_state()
    rows = []
    for case in ("natural", "speed-only", "yaw-only", "both"):
        game.load_state(before)
        if case in ("speed-only", "both"):
            game.write("gMarioState.forwardVel", SPEED)
        if case in ("yaw-only", "both"):
            game.write("gMarioState.faceAngle[1]", YAW)
        pairs = []
        walls = []
        for update in range(12):
            if update:
                stick = (104, -56) if update == 11 else (0, 0)
                play(0, *stick)
            pushes = [e for e in game.frame_log() if e["type"] == "FLT_WALL_PUSH"] if update else []
            faces = [e["surface"] for e in pushes]
            if faces:
                walls.append((update, faces))
            if any(a["surface"] == 220 and b["surface"] == 351 and a["to"] == b["from"]
                   for a, b in zip(pushes, pushes[1:])):
                pairs.append(update)
            if case == "natural" and update == 1:
                assert 503 in faces and read("forwardVel") > 0
            if case == "both":
                expected = {1: 503, 4: 358, 7: 506}
                if update in expected:
                    assert expected[update] in faces
                if update == 10:
                    assert read("action") == 0x0100088C
                if update == 11:
                    assert read("action") == 0x04000471
            rows.append([case, 2114 + update, *read("pos"), read("forwardVel"), read("faceAngle[1]"),
                         read("vel[0]"), read("vel[2]"), f"{read('action'):08x}",
                         " ".join(map(str, faces)), int(update in pairs)])
        print(case, walls, pairs)
        assert pairs == ([10] if case == "both" else [])
    if angles:
        check_sampled_angles(game, before, play)
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path, help="Local held-adaptive.m64 variant of Kieran's buildup")
    parser.add_argument("--write", action="store_true", help="Regenerate held-jp.csv")
    parser.add_argument("--angles", action="store_true", help="Check 4,096 sampled initial yaws")
    args = parser.parse_args()
    rows = replay(args.movie, args.angles)
    output = HERE / "held-jp.csv"
    if args.write:
        with output.open("w", newline="") as stream:
            writer = csv.writer(stream, lineterminator="\n")
            writer.writerow(["branch", "sample", "x", "y", "z", "signed_speed", "yaw",
                             "vx", "vz", "action_hex", "wafel_wall_indices", "t11_pair"])
            writer.writerows(rows)
    with output.open(newline="") as stream:
        assert list(csv.reader(stream))[1:] == [list(map(str, row)) for row in rows]
