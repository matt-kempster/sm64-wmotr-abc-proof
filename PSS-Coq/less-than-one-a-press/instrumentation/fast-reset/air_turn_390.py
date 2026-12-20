"""JP steering from the last kick input through the first sliding update.

Run with the workspace Wafel Python and Kieran's fast44 opening. A is held
before the PSS warp or remains up. The upper-road example uses poll numbers
since normal entry. The kick examples use the movie's sample numbers.
"""
import argparse
from math import hypot
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import CENTER, _driver, _suffix, tick
from controller_transitions import alternatives
from movement1512 import advance


def kick_cases():
    for name, walk, air, slide in (
        ("kick-plus390", (-75, -126), (-85, 85), (44, -124)),
        ("kick-minus390", (-35, 47), (115, 25), (-18, -114)),
    ):
        pads = dict(enumerate(_suffix("kick-punch"), 3585))
        pads.update({3625: (0, *walk), 3628: CENTER, 3629: (0, *air), 3630: (0, *slide)})
        yield name, pads


# Changes in facing from the last kick to the first butt slide. Columns are
# both centered, air stick alone, slide stick alone, and both sticks.
EXPECTED = {"kick-plus390": (-21, 212, 153, 390), "kick-minus390": (-13, -309, -96, -390)}


def verify_rollout(game, floors, root, held):
    from rollout20560 import schedule
    pads = schedule()
    game.load_state(root)
    for t in range(3585, 3603):
        p = advance(game, floors, pads[t], held)
    assert p["action"] == "dive" and p["yaw"] == -32768
    before_landing = game.save_state()
    for target, air, slide, expected in (
        (512, (-113, 40), (-65, 101), [-51, 234, 224, 512]),
        (-512, (94, 75), (60, 104), [-51, -275, -295, -512]),
    ):
        # Use the original (0,127) landing stick for both comparison polls.
        changes = []
        for a, b in (((0, 127), (0, 127)), (air, (0, 127)), ((0, 127), slide), (air, slide)):
            game.load_state(before_landing)
            land = advance(game, floors, (0, *a), held)
            turn = advance(game, floors, (0, *b), held)
            assert land["action"] == turn["action"] == "dive slide"
            assert land["yaw"] == -32768 and not land["pushes"] and not turn["pushes"]
            changes.append((turn["yaw"] - land["yaw"] + 32768) % 65536 - 32768)
        assert changes == expected and changes[-1] == target
        out = advance(game, floors, pads[3605], held)
        distance = hypot(out["x"]-turn["x"], out["z"]-turn["z"])
        assert out["action"] == "backward rollout" and out["yaw"] == turn["yaw"]
        assert turn["speed"] < -357 and out["speed"] < -356 and distance > 356
        wall = advance(game, floors, pads[3606], held)
        assert 735 in wall["pushes"]
        print("rollout", held, changes, turn["speed"], out["speed"], distance, out["yaw"])


def verify_kick(movie, held):
    game, floors = _driver()["S"]["start"](movie, held)
    root = game.save_state()
    verify_rollout(game, floors, root, held)
    for name, pads in kick_cases():
        game.load_state(root)
        for t in range(3585, 3629):
            start = advance(game, floors, pads[t], held)
            if t == 3626:
                assert start["action"] == ("jump kick" if held else "move punching")
        checkpoint = game.save_state()
        changes = []
        for use_air, use_slide in ((False, False), (True, False), (False, True), (True, True)):
            game.load_state(checkpoint)
            a = advance(game, floors, pads[3629] if use_air else CENTER, held)
            b = advance(game, floors, pads[3630] if use_slide else CENTER, held)
            changes.append(b["yaw"] - a["yaw"])
            distance = hypot(b["x"] - a["x"], b["z"] - a["z"])
            if held:
                assert start["action"] == "jump kick" and a["action"] == "freefall land"
                assert a["floor"] == 782 and a["yaw"] == start["yaw"]
                assert b["action"] == "butt slide" and not a["pushes"] and not b["pushes"]
                assert game.read("gMarioState.slideYaw") == b["yaw"] + 32768
            else:
                assert b["action"] == "butt slide" and abs(b["speed"]) < 100
            print(name, held, use_air, use_slide, a["yaw"], b["yaw"], changes[-1],
                  a["speed"], b["speed"], distance, b["floor"])
        if not held:
            continue
        assert tuple(changes) == EXPECTED[name]
        assert b["speed"] < -351 and hypot(b["vx"], b["vz"]) > 351 and distance > 349
        # The active velocity is still large. The vector for the next slide is capped.
        stored = hypot(game.read("gMarioState.slideVelX"), game.read("gMarioState.slideVelZ"))
        assert abs(stored-100) < 0.001
        fork = game.save_state()
        choices = {CENTER} | {seq[0] for _, _, seq in alternatives(CENTER)}
        values = {}
        for pad in sorted(choices):
            game.load_state(fork)
            c = advance(game, floors, pad, held)
            assert c["action"] == "butt slide" and abs(c["speed"]) < 100
            values[pad] = c["speed"]
        print(name, "3631 centered", values[CENTER], "best of", len(values),
              max(values.values(), key=abs))


def verify_upper(held, sweep):
    from heading_replays import upper
    game = _driver()["S"]["E"]["STAGE"]["enter_slide"](held)
    for pad in dict(upper())["upper-889"][:521]:
        tick(game, pad, held)
    start = game.save_state()
    action = game.read("gMarioState.action")
    yaw = game.read("gMarioState.faceAngle[1]")
    assert game.mario_action_names()[action] == "ACT_BUTT_SLIDE_AIR" and yaw == -29618

    def step(x, y):
        game.load_state(start)
        tick(game, (0, x, y), held)
        assert game.read("gMarioState.action") == action
        return game.read("gMarioState.faceAngle[1]") - yaw

    for x, y, change in ((-128, 110, 390), (60, 52, -390), (-124, 13, 512), (70, -7, -512)):
        assert step(x, y) == change
        print("upper-889", held, 522, x, y, change, game.read("gMarioState.forwardVel"))
    if sweep:
        changes = {step(x, y) for x in range(-128, 128) for y in range(-128, 128)}
        assert changes == set(range(-512, 513))
        print("upper-889", held, "distinct changes", len(changes), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--sweep", action="store_true", help="try every raw stick on upper poll 522")
    args = parser.parse_args()
    for history in (True, False):
        verify_kick(args.movie, history)
        verify_upper(history, args.sweep)
