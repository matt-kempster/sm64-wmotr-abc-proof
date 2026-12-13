"""Replay the independent JP controller sequences from the castle's slide warp."""
import argparse
import csv
import math
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PILOT = HERE.parents[2] / "SSL-Coq/less-than-one-a-press/instrumentation/wafel-jp-pilot"
sys.path.insert(0, str(PILOT))
from replay import create_game


def advance(game, buttons=0, x=0, y=0):
    for field, value in [("button", buttons), ("stick_x", x), ("stick_y", y)]:
        game.write("gControllerPads[0]." + field, value)
    game.advance()


def enter_slide(carry_a=False):
    game = create_game()
    held = 0
    for poll in range(1, 501):
        level = game.read("gCurrLevelNum")
        button = 0x1000 if 150 <= poll < 156 or 400 <= poll < 406 else 0
        if 210 <= poll < 390 and poll % 4 == 0 and level != 6:
            button = 0x400 if level < 6 else 0x800
        if carry_a and level == 6 and game.read("gMarioState.pos")[0] != 0:
            held = 0x8000
        advance(game, button | held)
    assert game.read("gCurrLevelNum") == 6
    # The prepared position is outside PSS. The castle object performs the warp.
    for axis, value in enumerate([2013.0, 850.0, -2014.0]):
        game.write("gMarioState.pos[%d]" % axis, value)
    for _ in range(200):
        advance(game, held)
        if held and game.read("gCurrLevelNum") == 27:
            assert game.read("gPlayer1Controller.buttonPressed") & held == 0
        if (game.read("gCurrLevelNum") == 27 and
                game.read("gMarioState.action") == 0x0C400201 and
                game.read("gMarioState.pos") == [5632.0, 6144.0, -5631.0]):
            break
    else:
        raise AssertionError("The castle window did not produce the expected idle stage entry")
    for _ in range(15):
        advance(game, held)
        assert game.read("gPlayer1Controller.buttonPressed") & held == 0
    return game


def replay(game, filename, carry_a=False):
    with (HERE / filename).open(newline="") as stream:
        for row in csv.DictReader(stream):
            count, buttons, x, y = [int(row[field]) for field in ("frames", "buttons", "x", "y")]
            assert count > 0 and buttons in (0, 0x4000)
            for _ in range(count):
                advance(game, buttons | (0x8000 if carry_a else 0), x, y)
                assert game.read("gPlayer1Controller.buttonPressed") & 0x8000 == 0


def check_sticks(game):
    start = game.save_state()
    for x in range(-128, 128):
        for y in range(-128, 128):
            game.load_state(start)
            advance(game, 0, x, y)
            assert game.read("gMarioState.action") == 0x00840452
            walls = {event["surface"] for event in game.frame_log()
                     if event["type"] == "FLT_WALL_PUSH"}
            assert walls == {355}, (x, y, walls)
    print("65,536 next-frame stick pairs stayed grounded and contacted only face 1038")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-sticks", action="store_true", help="also check the exact corner state")
    parser.add_argument("--carry-a", action="store_true", help="hold A continuously from the castle")
    args = parser.parse_args()
    cases = [
        ("corner-inputs.csv", [998.373413, -2368.90259, -5618.99805], 64.693314, 0x00840452),
        ("rail-top-inputs.csv", [918.571838, -2277.01465, -5599.7959], 81.175194, 0x00840452),
    ]
    for name, position, speed, action in cases:
        game = enter_slide(args.carry_a)
        replay(game, name, args.carry_a)
        assert math.dist(game.read("gMarioState.pos"), position) < 0.001
        assert abs(game.read("gMarioState.forwardVel") - speed) < 0.0001
        assert game.read("gMarioState.action") == action
        if name == "rail-top-inputs.csv":
            triangle = [game.read("gMarioState.floor.vertex%d" % i) for i in (1, 2, 3)]
            assert triangle == [[656, -2357, -5798], [919, -2267, -5544], [993, -2267, -5614]]
        print(name, *game.read("gMarioState.pos"), game.read("gMarioState.forwardVel"))
        if args.all_sticks and name == "corner-inputs.csv":
            check_sticks(game)
