"""Replay the archived zero-A routes from Kieran's western PSS speed buildup."""

import argparse
import csv
import hashlib
import math
from pathlib import Path
import runpy
import struct


HERE = Path(__file__).resolve().parent
WALL_1189 = 506
T11_FACES = {220, 351}
START = 1987
NEUTRAL = (0, 0, 0)


def load_csv(name):
    with (HERE / name).open(newline="") as stream:
        return list(csv.DictReader(stream))


def replay(movie):
    raw = movie.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == "4c23be7497b889dc065f0beea0704d1cff5a4ffddeaa2e5d843219a9fdf44a8c"
    pads = list(struct.iter_unpack(">Hbb", raw[1024:]))
    assert all(buttons & 0x8000 == 0 for buttons, _, _ in pads)
    stage = runpy.run_path(str(HERE.parents[1] / "normal-entry/replay.py"))
    game = stage["enter_slide"]()

    def advance(pad):
        stage["advance"](game, *pad)
        assert game.read("gPlayer1Controller.buttonDown") & 0x8000 == 0
        assert game.read("gPlayer1Controller.buttonPressed") & 0x8000 == 0

    for pad in pads[34:START]:
        advance(pad)
    peak = game.save_state()
    observations = load_csv("west-stock-us.csv")
    inputs = load_csv("west-inputs.csv")
    for branch in dict.fromkeys(row["branch"] for row in observations):
        game.load_state(peak)
        expected = [r for r in observations if r["branch"] == branch]
        predecessor = next(int(r["stock_sample"]) for r in expected if r["event"] == "predecessor")
        commands = []
        for row in inputs:
            if row["branch"] != branch:
                continue
            assert int(row["first_input_index"]) == START + len(commands)
            pad = int(row["buttons_hex"], 16), int(row["stick_x"]), int(row["stick_y"])
            commands.extend([pad] * int(row["updates"]))
        commands.extend([NEUTRAL] * (predecessor + 35 - START - len(commands)))
        for sample, pad in enumerate(commands, START + 1):
            advance(pad)
            previous = None
            walls = []
            for event in game.frame_log():
                if event["type"] != "FLT_WALL_PUSH":
                    previous = None
                    continue
                walls.append(event["surface"])
                if previous and previous["to"] == event["from"]:
                    assert {previous["surface"], event["surface"]} != T11_FACES
                previous = event
            if sample == predecessor + 1:
                assert WALL_1189 in walls
            for row in expected:
                if int(row["stock_sample"]) != sample:
                    continue
                position = [float(row[k]) for k in "xyz"]
                velocity = game.read("gMarioState.vel")
                assert math.dist(game.read("gMarioState.pos"), position) < 0.02
                assert math.dist((velocity[0], velocity[2]), (float(row["vx"]), float(row["vz"]))) < 0.002
                assert abs(game.read("gMarioState.forwardVel") - float(row["forward_speed"])) < 0.002
                assert game.read("gMarioState.action") == int(row["action_hex"], 16)
        print(f"{branch}: US positions and velocities matched, wall 1189 reached on {predecessor + 1}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    replay(parser.parse_args().movie)
