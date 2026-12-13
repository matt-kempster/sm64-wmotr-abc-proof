"""Reproduce a climb from the PSS finish room to T11 with one supplied speed."""
import csv
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
normal = runpy.run_path(str(HERE.parent / "normal-entry/replay.py"))
advance = normal["advance"]
game = normal["enter_slide"]()

with (HERE / "finish-return-inputs.csv").open(newline="") as source:
    for row in csv.DictReader(source):
        count, button, x, y = (int(row[key]) for key in ("frames", "buttons", "x", "y"))
        assert button in (0, 8)
        for _ in range(count):
            advance(game, button, x, y)

origin = game.read("gMarioState.pos")
assert origin == [-6168.46533203125, -4587.0, 4169.625]
assert game.read("gMarioState.action") == 0x0400044A
assert game.read("gMarioState.forwardVel") == 8.162176132202148
assert game.read("gMarioState.faceAngle[1]") == -31985
start = game.save_state()

for supplied in (False, True):
    game.load_state(start)
    if supplied:
        # Decelerating recomputes both movement vectors from forwardVel and yaw.
        game.write("gMarioState.forwardVel", 466.0)
    for tick in range(1, 47):
        advance(game)
        if tick == 45 and supplied:
            pairs = []
            previous = None
            for event in game.frame_log():
                if event["type"] == "FLT_BEGIN_MOVEMENT_STEP":
                    quarter = event["stepNum"]
                if event["type"] == "FLT_WALL_PUSH":
                    if previous and previous["to"] == event["from"]:
                        pairs.append((quarter, previous["surface"], event["surface"]))
                    previous = event
                else:
                    previous = None
            # These static JP surface indices correspond to stock source lines 903 and 1034.
            assert (2, 220, 351) in pairs
            assert game.read("gMarioState.forwardVel") == -421.0
            assert game.read("gMarioState.action") == 0x0100088C
            assert game.read("gMarioState.floorHeight") == -8191.0
            print("Supplied +466 reached both T11 walls on update 45, quarter 2, at signed speed -421.")
    if supplied:
        assert game.read("gMarioState.action") == 0x0100088C
        assert game.read("gMarioState.floorHeight") == -8191.0
        print("Mario was still in freefall on update 46.")
    else:
        assert game.read("gMarioState.pos")[2] > 4000
        print("At the reached +8.162 speed, Mario stayed in the finish room.")
