"""Replay the A-held variant of Kieran's PSS speed buildup on the JP game."""

import argparse
import csv
import hashlib
from pathlib import Path
import runpy
import struct


HERE = Path(__file__).resolve().parent
MOVIE_HASH = "4c23be7497b889dc065f0beea0704d1cff5a4ffddeaa2e5d843219a9fdf44a8c"


def check_buildup(movie):
    raw = movie.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == MOVIE_HASH
    original = list(struct.iter_unpack(">Hbb", raw[1024:]))
    startup = runpy.run_path(str(HERE.parent / "normal-entry" / "replay.py"))
    game = startup["enter_slide"](True)

    def advance(button, x, y):
        startup["advance"](game, button | 0x8000, x, y)
        assert game.read("gPlayer1Controller.buttonDown") & 0x8000
        assert not game.read("gPlayer1Controller.buttonPressed") & 0x8000

    # Replaces original zero-based controller indices 34 through 92 inclusive.
    # The extra poll means subsequent labels are aligned to the original movie.
    finish_y = {51: 69, 57: 58, 58: 70, 59: 69}
    for i in range(60):
        advance(0x4000 if i in (33, 44) else 0, 0, finish_y.get(i, 127))
    assert game.read("gMarioState.pos") == [3713.72265625, 6144.0, -5631.0]

    edits = {514: (0x2000, -9, 69)}
    with (HERE / "held-buildup-inputs.csv").open(newline="") as stream:
        for row in csv.DictReader(stream):
            edits[int(row["original_input_index"])] = (0, int(row["x"]), int(row["y"]))
    best = 0.0
    crossing = None
    for index in range(93, max(edits) + 1):
        advance(*edits.get(index, original[index]))
        if index < 795:
            continue
        x, y, z = game.read("gMarioState.pos")
        speed = game.read("gMarioState.forwardVel")
        assert -6973 < x < -6971 and y == -3926.23779296875 and z == -1828.0
        assert game.read("gMarioState.action") == (0x0100088C if index % 2 == 0 else 0x04000471)
        best = max(best, -speed)
        if crossing is None and -speed >= 333.0:
            crossing = (index + 1, x, y, z, speed)
    assert crossing is not None and best >= 400
    print("First original-aligned sample with |forwardVel| >= 333:", *crossing)
    print("Peak |forwardVel|:", best)
    return game


def check_return(game, movie):
    original = list(struct.iter_unpack(">Hbb", movie.read_bytes()[1024:]))
    advance = runpy.run_path(str(HERE.parent / "normal-entry" / "replay.py"))["advance"]
    checkpoints = {
        1988: (-400.3153076171875, -1427.6845703125),
        2010: (-383.5116882324219, 6475.0),
        2038: (355.5116882324219, -3700.723876953125),
        2071: (-322.5116882324219, -6044.1171875),
    }
    for index in range(1987, 2071):
        button, x, y = (0, 72, -82) if index == 1994 else original[index]
        advance(game, button | 0x8000, x, y)
        assert game.read("gPlayer1Controller.buttonDown") & 0x8000
        assert not game.read("gPlayer1Controller.buttonPressed") & 0x8000
        if index + 1 in checkpoints:
            position = game.read("gMarioState.pos")
            speed = game.read("gMarioState.forwardVel")
            assert (speed, position[2]) == checkpoints[index + 1]
            print("Return, original-aligned sample", index + 1, *position, speed)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path, help="Kieran's original pss_hsg.m64")
    movie = parser.parse_args().movie
    check_return(check_buildup(movie), movie)
