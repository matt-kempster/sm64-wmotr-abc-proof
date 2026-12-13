"""Check Kieran's rail exit and a 0-A dive into wall 698 in Wafel JP."""
import argparse
import csv
from hashlib import sha256
from pathlib import Path
import runpy
import struct


STAGE = runpy.run_path(str(Path(__file__).resolve().parents[2] / "normal-entry/replay.py"))
PREFIX = "db753f5dfd491f3aed79217f4796d24716562bc627a1047268e3d353b14b4b01"
SUFFIX = [(0, 0, -100)] * 14 + [(0x4000, 0, -100)] + [(0, 0, -100)] * 5
BACKWARD_AIR_KB = 0x010208B0
FREEFALL = 0x0100088C
WALL_698 = [[-6920, -3460, 4118], [-7586, -4587, 4118], [-6920, -4587, 4118]]
NEGATIVE = -401.37518310546875
POSITIVE = 373.625091552734375


def sweep(game, sample, button, expected_action, extreme, expected_speed, expected_count, overall):
    before = game.save_state()
    count = 0
    best = None
    best_action = None
    for x in range(-128, 128):
        for y in range(-128, 128):
            game.load_state(before)
            STAGE["advance"](game, button, x, y)
            speed = game.read("gMarioState.forwardVel")
            if game.read("gMarioState.action") == expected_action:
                count += 1
                best_action = speed if best_action is None else extreme(best_action, speed)
            if best is None or extreme(speed, best[0]) != best[0]:
                best = speed, x, y
    game.load_state(before)
    print("After sample", sample, "best (speed, X, Y)", best,
          "matching action", count, "of 65536, best within action", best_action, flush=True)
    assert best[0] == overall and best_action == expected_speed and count == expected_count


def check_us(rows, n, game):
    r = rows[n]
    assert int(r["action"], 16) == game.read("gMarioState.action")
    actual = [game.read("gMarioState.forwardVel"), *game.read("gMarioState.pos"),
              *game.read("gMarioState.vel")]
    for field, value in zip(("forward", "x", "y", "z", "vx", "vy", "vz"), actual):
        observed = struct.unpack(">f", struct.pack(">f", float(r[field])))[0]
        assert observed == value, (n, field, observed, value)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path, help="local reference movie with Kieran's opening")
    parser.add_argument("--stock", type=Path, help="optional complete stock US observation CSV")
    parser.add_argument("--all-sticks", action="store_true", help="sweep samples 1987 and 2002")
    args = parser.parse_args()
    prefix = args.movie.read_bytes()[1024:1024 + 1987 * 4]
    assert sha256(prefix).hexdigest() == PREFIX
    pads = list(struct.iter_unpack(">Hbb", prefix)) + SUFFIX
    assert all(button & 0x8000 == 0 for button, x, y in pads)
    if args.stock:
        with args.stock.open(newline="") as stream:
            stock = list(csv.DictReader(stream))
        assert len(stock) == len(pads) + 1
        for n, row in enumerate(stock[1:], 1):
            assert int(row["sample"]) == n and row["level"] == "27"
            assert (int(row["down"]) | int(row["pressed"])) & 0x8000 == 0
        assert stock[2002]["wall"] == ":".join(str(c) for v in WALL_698 for c in v)

    game = STAGE["enter_slide"]()
    speeds = {}
    for n, (button, x, y) in enumerate(pads[34:], 35):
        if args.all_sticks and n == 1987:
            sweep(game, 1986, 0, FREEFALL, min, NEGATIVE, 30357, -401.3779296875)
        if args.all_sticks and n == 2002:
            sweep(game, 2001, 0x4000, BACKWARD_AIR_KB, max, POSITIVE, 65536, POSITIVE)
        if n == 1987:
            before = game.save_state()
            STAGE["advance"](game, 0, -7, -128)
            assert game.read("gMarioState.action") == 0x008C0453
            assert game.read("gMarioState.forwardVel") == -401.3779296875
            assert game.read("gMarioState.vel") == [0.13805821537971497, 0.0, -89.99989318847656]
            STAGE["advance"](game, 0, 0, -100)
            assert game.read("gMarioState.forwardVel") == 85.07561492919922
            game.load_state(before)
        STAGE["advance"](game, button, x, y)
        assert game.read("gCurrLevelNum") == 27
        assert game.read("gPlayer1Controller.buttonPressed") & 0x8000 == 0
        assert game.read("gPlayer1Controller.buttonDown") & 0x8000 == 0
        if args.stock:
            check_us(stock, n, game)
        speeds[n] = game.read("gMarioState.forwardVel")
        if n == 1987:
            assert game.read("gMarioState.action") == FREEFALL
            assert game.read("gMarioState.pos") == [-6972.01123046875, -3926.23779296875, -1828.0]
        if n == 2002:
            assert game.read("gMarioState.action") == BACKWARD_AIR_KB
            assert game.read("gMarioState.pos") == [-6972.01123046875, -4346.23779296875, 4168.0]
            assert game.read("gMarioState.vel") == [0.0, -60.0, -POSITIVE]
            assert game.read("gMarioState.faceAngle[1]") == -32768
            assert [game.read(f"gMarioState.wall.vertex{i}") for i in (1, 2, 3)] == WALL_698
        if n == 2003:
            assert speeds[n] == -16.0
        if n in (1986, 1987, 2001, 2002, 2003):
            print(n, speeds[n], game.read("gMarioState.pos"))
    assert min(speeds.values()) == speeds[1987] == NEGATIVE
    assert max(speeds.values()) == speeds[2002] == POSITIVE
    if args.stock:
        print("US and JP agree on action, position, velocity and forward speed at samples 35-2007.")


if __name__ == "__main__":
    main()
