"""Verify the box-star route from a speed-adjusted corner or a prepared incoming flight."""

import argparse
import csv
from itertools import islice, repeat
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
NORMAL = HERE.parent / "normal-entry"
startup = runpy.run_path(str(NORMAL / "replay.py"))
parser = argparse.ArgumentParser(description=__doc__)
branch = parser.add_mutually_exclusive_group()
branch.add_argument("--speed-333", action="store_true",
                    help="supply +333 at the controller-reached corner")
branch.add_argument("--incoming", action="store_true",
                    help="supply a descending airborne butt slide upstream of the corner")
args = parser.parse_args()
supplied_speed = 333.0 if args.speed_333 else 357.0
game = startup["enter_slide"](carry_a=True)


def play(extra, x, y):
    startup["advance"](game, 0x8000 | extra, x, y)
    assert game.read("gPlayer1Controller.buttonPressed") & 0x8000 == 0


def prefix():
    with (NORMAL / "corner-inputs.csv").open(newline="") as stream:
        for row in csv.DictReader(stream):
            pad = tuple(int(row[k]) for k in ("buttons", "x", "y"))
            yield from repeat(pad, int(row["frames"]))


def section(rows, name):
    for row in rows:
        if row["phase"] == name:
            pad = tuple(int(row[k]) for k in ("extra_buttons", "x", "y"))
            assert pad[0] in (0, 0x2000)
            yield from repeat(pad, int(row["frames"]))


with (HERE / "aligned-box-inputs.csv").open(newline="") as stream:
    rows = list(csv.DictReader(stream))
for pad in islice(prefix(), 506):
    play(*pad)
for pad in section(rows, "approach"):
    play(*pad)

assert game.read("gMarioState.pos") == [997.4844970703125, -2369.038330078125, -5618.12109375]
assert game.read("gMarioState.forwardVel") == 40.926998138427734
assert game.read("gMarioState.faceAngle[1]") & 0xFFFF == 51505
assert game.read("gMarioState.action") == 0x00840452
box_behavior = game.address("bhvExclamationBox")
box_slot = next(i for i in range(240)
                if game.read(f"gObjectPool[{i}].behavior") == box_behavior
                and game.read(f"gObjectPool[{i}].oPosX") == -6385.0)
box = f"gObjectPool[{box_slot}]"
assert game.read(box + ".oPosZ") == 5770.0 and game.read(box + ".oAction") == 2
star_behavior = game.address("bhvSpawnedStar")
box_address = game.address(box)

if args.incoming:
    # The incoming pose shares the corner's camera, yaw and inherited A hold.
    for axis, value in enumerate((1404.5120869932096, -2290.038330078125, -5711.492848918861)):
        game.write(f"gMarioState.pos[{axis}]", value)
    for field, value in (("action", 0x0300088E), ("actionTimer", 1), ("actionState", 0),
                         ("forwardVel", 335.7), ("vel[1]", -64.0)):
        game.write("gMarioState." + field, value)
    play(0, 0, 0)
    assert game.read("gMarioState.action") == 0x0300088E
    play(0, 0, 0)
    assert game.read("gMarioState.action") == 0x00840452
    assert abs(game.read("gMarioState.forwardVel") - 333.0) < 0.0001
    print("Incoming flight landed in butt slide", game.read("gMarioState.pos"))
else:
    original = game.read("gMarioState.forwardVel")
    for field in ("forwardVel", "vel[0]", "vel[2]", "slideVelX", "slideVelZ"):
        key = "gMarioState." + field
        game.write(key, game.read(key) * supplied_speed / original)

broken = False
star = None
for poll, pad in enumerate(section(rows, "continuation"), 1):
    if poll == 1 and args.incoming:
        pad = (0, -80, 85)
    elif poll == 1 and args.speed_333:
        pad = (0, -85, 82)
    play(*pad)
    if poll == 1:
        pushes = [e for e in game.frame_log() if e["type"] == "FLT_WALL_PUSH"]
        assert [e["surface"] for e in pushes[:2]] == [220, 351]
        assert pushes[0]["to"] == pushes[1]["from"]
        assert game.read("gMarioState.action") == 0x0300088E
        assert game.read("gMarioState.floorHeight") == -8191.0
        print("Two-wall entry", poll, game.read("gMarioState.pos"))
    if not broken and game.read(box + ".oAction") == 3:
        broken = True
        print("Star box attacked", poll)
    if broken and star is None:
        star = next((i for i in range(240)
                     if game.read(f"gObjectPool[{i}].behavior") == star_behavior
                     and game.read(f"gObjectPool[{i}].parentObj") == box_address), None)
        if star is not None:
            print("Star spawned from that box", poll)
    if star is not None and game.read("gMarioState.usedObj") == game.address(f"gObjectPool[{star}]"):
        assert game.read("gMarioState.action") in (0x00001904, 0x00001302, 0x00001307)
        print("Mario collected the box's star", poll, game.read("gMarioState.pos"))
        break
else:
    raise AssertionError("The box star was not collected")
