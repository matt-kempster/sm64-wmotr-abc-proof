"""Replay the zero-A uphill variations and check them against stock US observations."""
import argparse
import csv
import hashlib
from itertools import repeat
import math
from pathlib import Path
import runpy
import struct

HERE = Path(__file__).resolve().parent
STAGE = runpy.run_path(str(HERE.parents[1] / "normal-entry/replay.py"))
T11_FACES = {220, 351}


def paired_contact(game):
    previous = None
    for event in game.frame_log():
        if event["type"] != "FLT_WALL_PUSH":
            previous = None
            continue
        if previous and previous["to"] == event["from"]:
            if {previous["surface"], event["surface"]} == T11_FACES:
                return True
        previous = event
    return False


def check_reflection_controls(game, all_headings):
    obtained = game.save_state()
    actual_speed = game.read("gMarioState.forwardVel")
    actual_yaw = game.read("gMarioState.faceAngle[1]")
    reference_speed = 336.845001220703125
    reference_yaw = -13916
    for speed in (actual_speed, reference_speed):
        for yaw in (actual_yaw, reference_yaw):
            game.load_state(obtained)
            if speed != actual_speed:
                game.write("gMarioState.forwardVel", speed)
            if yaw != actual_yaw:
                game.write("gMarioState.faceAngle[1]", yaw)
            paired = []
            actions = []
            for tick, pad in enumerate([(0, 0, 0)] * 3 + [(0, 104, -56)], 1):
                STAGE["advance"](game, *pad)
                if paired_contact(game):
                    paired.append(tick)
                actions.append(game.read("gMarioState.action"))
            if speed == reference_speed and yaw == reference_yaw:
                assert paired == [3] and actions[2:] == [0x0100088C, 0x04000471]
            else:
                assert not paired
            print("Wall 1189 control", speed, yaw, "paired on", paired)
    if all_headings:
        for index in range(4096):
            yaw = (index * 16 + (actual_yaw & 15) + 32768) % 65536 - 32768
            game.load_state(obtained)
            game.write("gMarioState.faceAngle[1]", yaw)
            for _ in range(7):
                STAGE["advance"](game, 0, 0, 0)
                assert not paired_contact(game)
        print("All 4,096 initial heading bins missed over seven neutral updates.")
    game.load_state(obtained)


def main(movie, all_headings):
    raw = movie.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == "4c23be7497b889dc065f0beea0704d1cff5a4ffddeaa2e5d843219a9fdf44a8c"
    original = list(struct.iter_unpack(">Hbb", raw[1024:]))
    with (HERE / "us-milestones.csv").open(newline="") as f:
        checks = list(csv.DictReader(f))
    with (HERE / "zero-a-suffixes.csv").open(newline="") as f:
        suffixes = list(csv.DictReader(f))
    game = STAGE["enter_slide"]()
    start = 1987
    for pad in original[34:start]:
        STAGE["advance"](game, *pad)
    peak = game.save_state()
    for branch in dict.fromkeys(row["branch"] for row in suffixes):
        game.load_state(peak)
        sequence = []
        for row in suffixes:
            if row["branch"] != branch:
                continue
            assert int(row["first_input_index"]) == start + len(sequence)
            pad = (int(row["buttons_hex"], 16), int(row["stick_x"]), int(row["stick_y"]))
            assert not pad[0] & 0x8000
            sequence.extend(repeat(pad, int(row["updates"])))
        milestones = {int(row["sample"]): row for row in checks if row["branch"] == branch}
        through = max(milestones)
        sequence.extend(repeat((0, 0, 0), through - start - len(sequence)))
        for sample, pad in enumerate(sequence, start + 1):
            STAGE["advance"](game, *pad)
            assert not game.read("gPlayer1Controller.buttonDown") & 0x8000
            assert not game.read("gPlayer1Controller.buttonPressed") & 0x8000
            assert not paired_contact(game)
            if sample in milestones:
                row = milestones[sample]
                expected = [float(row[k]) for k in "xyz"]
                assert math.dist(game.read("gMarioState.pos"), expected) < .02
                assert abs(game.read("gMarioState.forwardVel") - float(row["signed_speed"])) < .001
                assert game.read("gMarioState.action") == int(row["action_hex"], 16)
                if branch == "matched-wall" and sample == 2122:
                    check_reflection_controls(game, all_headings)
        print(branch, "matched US observations through sample", through)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path, help="Kieran's pss_hsg.m64")
    parser.add_argument("--all-headings", action="store_true", help="test 4,096 initial game headings from the reached +262.475 wall state")
    args = parser.parse_args()
    main(args.movie, args.all_headings)
