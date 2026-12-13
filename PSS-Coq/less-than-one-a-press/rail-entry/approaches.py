"""Verify T11 approaches from controller-reached states with a supplied speed."""

import csv
from itertools import islice, repeat
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
NORMAL = HERE.parent / "normal-entry"
startup = runpy.run_path(str(NORMAL / "replay.py"))
advance = startup["advance"]
OUTER = [(620, -2357, -5702), (919, -3291, -5544), (919, -2267, -5544)]
INNER = [(656, -2459, -5798), (656, -2357, -5798), (993, -2267, -5614)]


def pads(path):
    with path.open(newline="") as stream:
        for row in csv.DictReader(stream):
            assert int(row["buttons"]) == 0
            yield from repeat((0, int(row["x"]), int(row["y"])), int(row["frames"]))


def reach(frame_count, use_suffix=False):
    game = startup["enter_slide"]()
    for pad in islice(pads(NORMAL / "corner-inputs.csv"), frame_count):
        advance(game, *pad)
    if use_suffix:
        for pad in pads(HERE / "approach-suffix.csv"):
            advance(game, *pad)
    assert game.read("gMarioState.action") == 0x00840452
    return game


def test(game, name, speed, stick, expected_quarter):
    state = game.save_state()
    forward = game.read("gMarioState.forwardVel")
    # Preserve the reached action, facing, slide yaw, course position and floor.
    if speed is not None:
        for field in ("forwardVel", "vel[0]", "vel[2]", "slideVelX", "slideVelZ"):
            game.write("gMarioState." + field, game.read("gMarioState." + field) * speed / forward)
    advance(game, 0, *stick)
    quarter = 0
    previous = None
    paired = None
    for event in game.frame_log():
        if event["type"] == "FLT_BEGIN_MOVEMENT_STEP":
            quarter += 1
        if event["type"] != "FLT_WALL_PUSH":
            previous = None
            continue
        if previous and previous["to"] == event["from"]:
            def vertices(index):
                return [tuple(game.read("sSurfacePool[%d].vertex%d" % (index, n)))
                        for n in (1, 2, 3)]
            if vertices(previous["surface"]) == OUTER and vertices(event["surface"]) == INNER:
                paired = quarter
        previous = event
    assert paired == expected_quarter, (name, paired, expected_quarter)
    if paired:
        assert game.read("gMarioState.action") == 0x0300088E
        assert game.read("gMarioState.floorHeight") == -8191.0
    else:
        assert game.read("gMarioState.action") == 0x00840452
    print(name, "original", forward, "supplied", speed, "stick", stick,
          "paired quarter", paired, "movement speed", game.read("gMarioState.forwardVel"))
    game.load_state(state)


if __name__ == "__main__":
    upstream = reach(583)
    assert upstream.read("gMarioState.pos") == [1278.467041015625, -2338.204345703125, -5651.3955078125]
    test(upstream, "upstream", 376, (-113, 41), 4)
    corner = reach(588)
    assert corner.read("gMarioState.pos") == [998.3734130859375, -2368.902587890625, -5618.998046875]
    test(corner, "recorded corner", None, (0, 0), None)
    test(corner, "recorded corner", 334, (0, 0), None)
    test(corner, "recorded corner", 340, (0, 0), 1)
    test(corner, "recorded corner", 331, (-92, 77), 1)
    closer = reach(552, use_suffix=True)
    assert closer.read("gMarioState.pos") == [993.079833984375, -2369.000244140625, -5614.91357421875]
    test(closer, "closer corner", None, (-25, 71), None)
    test(closer, "closer corner", 307, (-25, 71), 1)
