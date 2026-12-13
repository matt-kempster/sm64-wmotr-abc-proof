"""Replay the zero-A finish-room-to-chute velocity match from normal entry."""

import argparse
import csv
from hashlib import sha256
from math import dist, hypot
from pathlib import Path
import runpy
import struct

HERE = Path(__file__).resolve().parent
STAGE = runpy.run_path(str(HERE.parents[1] / "normal-entry/replay.py"))


def verify(movie):
    data = movie.read_bytes()
    assert sha256(data).hexdigest() == "4c23be7497b889dc065f0beea0704d1cff5a4ffddeaa2e5d843219a9fdf44a8c"
    inputs = list(struct.iter_unpack(">Hbb", data[1024:]))
    with (HERE / "moving-vector-inputs.csv").open(newline="") as stream:
        for row in csv.DictReader(stream):
            inputs[int(row["original_input_index"])] = tuple(int(row[k]) for k in ("buttons", "stick_x", "stick_y"))
    game = STAGE["enter_slide"]()
    for index in range(34, 2051):
        pad = inputs[index] if index <= 2048 else (0, 0, 0)
        assert not pad[0] & 0x8000
        STAGE["advance"](game, *pad)
        assert not game.read("gPlayer1Controller.buttonDown") & 0x8000
        assert not game.read("gPlayer1Controller.buttonPressed") & 0x8000
        if index == 2047:
            previous = game.read("gMarioState.pos")
            assert previous == [-6816.17626953125, -4587.0, 4084.88720703125]
        if index == 2048:
            pos = game.read("gMarioState.pos")
            velocity = game.read("gMarioState.vel")
            assert pos == [-6588.53857421875, -4564.91943359375, 3836.804931640625]
            assert velocity == [228.41453552246094, 0.0, -248.92979431152344]
            assert game.read("gMarioState.forwardVel") == -337.845001220703125
            assert game.read("gMarioState.action") == 0x04000440
            fraction = (1 + 3 * 816 / hypot(816, 78)) / 4
            delta = [pos[k] - previous[k] for k in (0, 2)]
            assert dist(delta, [fraction * velocity[k] for k in (0, 2)]) < .001
            print("Sample 2049", pos, "velocity", velocity, "horizontal displacement", delta)
        if index in (2049, 2050):
            assert game.read("gMarioState.action") == 0x00840452
            expected = -330.401611 if index == 2049 else -97.3161621
            assert abs(game.read("gMarioState.forwardVel") - expected) < .00001


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path, help="Path to Kieran’s pss_hsg.m64")
    verify(parser.parse_args().movie)
