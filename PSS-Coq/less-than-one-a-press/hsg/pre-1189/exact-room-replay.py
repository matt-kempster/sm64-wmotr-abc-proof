"""Replay the controller-only finish-room velocity match and its wall-constrained motion."""

import argparse
import csv
from hashlib import sha256
from pathlib import Path
import runpy
import struct

HERE = Path(__file__).resolve().parent
STAGE = runpy.run_path(str(HERE.parents[1] / "normal-entry/replay.py"))


def verify(movie):
    data = movie.read_bytes()
    assert sha256(data).hexdigest() == "4c23be7497b889dc065f0beea0704d1cff5a4ffddeaa2e5d843219a9fdf44a8c"
    inputs = list(struct.iter_unpack(">Hbb", data[1024:]))
    with (HERE / "exact-room-inputs.csv").open(newline="") as stream:
        for row in csv.DictReader(stream):
            inputs[int(row["original_input_index"])] = tuple(int(row[k]) for k in ("buttons", "stick_x", "stick_y"))
    game = STAGE["enter_slide"]()
    previous = None
    for index in range(34, 2050):
        pad = inputs[index] if index < 2049 else (0, 0, 0)
        assert not pad[0] & 0x8000
        STAGE["advance"](game, *pad)
        assert not game.read("gPlayer1Controller.buttonDown") & 0x8000
        assert not game.read("gPlayer1Controller.buttonPressed") & 0x8000
        if index == 2047:
            previous = game.read("gMarioState.pos")
        elif index == 2048:
            pos = game.read("gMarioState.pos")
            velocity = game.read("gMarioState.vel")
            delta = [b - a for a, b in zip(previous, pos)]
            assert pos == [-5178.0, -4587.0, 4691.59375]
            assert game.read("gMarioState.forwardVel") == -337.845001220703125
            assert velocity == [228.41453552246094, 0.0, -248.92979431152344]
            assert game.read("gMarioState.faceAngle[1]") == -7737
            assert game.read("gMarioState.action") == 0x04000440
            assert delta[0] == 0.0 and delta[1] == 0.0 and abs(delta[2] - velocity[2]) < .001
            print("US sample 2049 reproduced in JP", pos, "velocity", velocity, "displacement", delta)
        elif index == 2049:
            assert game.read("gMarioState.vel") == [0.0, 0.0, 0.0]
            assert game.read("gMarioState.forwardVel") == 0.0
            assert game.read("gMarioState.pos") == pos


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path, help="Path to Kieran’s pss_hsg.m64")
    verify(parser.parse_args().movie)
