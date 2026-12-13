"""Replay a synthetic under-road PSS trajectory through both T11 wall planes."""

import math
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
startup = runpy.run_path(str(HERE.parent / "normal-entry" / "replay.py"))
game = startup["enter_slide"]()
advance = startup["advance"]

# This airborne position and velocity are assumed. The track directly above
# the starting center is collision line 1515 at Y = -2334.359375.
position = (1105.8218068087233, -2636.31713045521, -5481.199893717925)
velocity = (-46.04693232742479, 45.921593442150694, -28.651066850200344)
vx, vy, vz = velocity
freefall = 0x0100088C
for field, value in {
    "action": freefall,
    "prevAction": freefall,
    "actionState": 0,
    "actionTimer": 0,
    "actionArg": 0,
    "peakHeight": position[1],
    "floorHeight": -8191.0,
    "forwardVel": math.hypot(vx, vz),
    "slideVelX": vx,
    "slideVelZ": vz,
    "faceAngle[1]": round(math.atan2(vx, vz) * 65536 / math.tau),
}.items():
    game.write("gMarioState." + field, value)
for axis in range(3):
    game.write(f"gMarioState.pos[{axis}]", position[axis])
    game.write(f"gMarioState.vel[{axis}]", velocity[axis])
    game.write(f"gMarioObject.header.gfx.pos[{axis}]", position[axis])


def vertices(surface):
    return tuple(tuple(game.read(surface + ".vertex%d" % i)) for i in (1, 2, 3))


for frame in range(1, 19):
    advance(game)
    pushes = [e for e in game.frame_log() if e["type"] == "FLT_WALL_PUSH"]
    if frame < 5:
        assert not pushes
    if frame == 5:
        outer, inner = pushes[:2]
        assert vertices("sSurfacePool[%d]" % outer["surface"]) == (
            (620, -2357, -5702), (919, -3291, -5544), (919, -2267, -5544))
        assert vertices("sSurfacePool[%d]" % inner["surface"]) == (
            (656, -2459, -5798), (656, -2357, -5798), (993, -2267, -5614))
        assert outer["to"] == inner["from"]
        assert math.dist(outer["from"], (912.967224, -2311.668701, -5601.261230)) < 0.001
        print("Frame 5 upper air probe", outer["from"], "hit faces 903 and 1034")
    if frame < 18:
        assert game.read("gMarioState.action") == freefall

assert game.read("gMarioState.action") == 0x04000471  # ACT_FREEFALL_LAND
landing = game.read("gMarioState.pos")
assert game.read("gMarioState.floorHeight") == landing[1]
assert math.dist(landing, (421.123596, -2419.315674, -5776.027832)) < 0.001
assert vertices("gMarioState.floor?") == (
    (300, -2457, -5819), (620, -2357, -5702), (656, -2357, -5798))
print("Frame 18 landed on downstream rail face 1029", landing)
