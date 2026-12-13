"""Check the controller-only held-A approach and its conditional finish against the US trace on JP."""

import argparse
import csv
import hashlib
import math
from pathlib import Path
import runpy
import struct


HERE = Path(__file__).resolve().parent
HANDOFF = 2098
FINISH_HASH = "28383427d4dc39faacae24ec39620c71382efbbe0e720a2b24f233285a5e2f80"


def read_rows(name):
    with (HERE / name).open(newline="") as stream:
        return list(csv.DictReader(stream))


def had_t11_pair(events):
    previous = None
    for event in events:
        if event["type"] != "FLT_WALL_PUSH":
            previous = None
            continue
        if previous and previous["to"] == event["from"] and {previous["surface"], event["surface"]} == {220, 351}:
            return True
        previous = event
    return False


def replay(buildup_movie, finish_movie):
    raw = finish_movie.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == FINISH_HASH
    reference = list(struct.iter_unpack(">Hbb", raw[1024:]))
    buildup = runpy.run_path(str(HERE.parent / "replay-held-buildup.py"))
    game = buildup["check_buildup"](buildup_movie)
    advance = runpy.run_path(str(HERE.parents[1] / "normal-entry/replay.py"))["advance"]

    def step(pad):
        buttons, x, y = pad
        advance(game, buttons | 0x8000, x, y)
        assert game.read("gPlayer1Controller.buttonDown") & 0x8000
        assert not game.read("gPlayer1Controller.buttonPressed") & 0x8000

    append = []
    changed_finish = {}
    for row in read_rows("held-route-inputs.csv"):
        index = int(row["input_index"])
        pad = (int(row["extra_buttons_hex"], 16), int(row["stick_x"]), int(row["stick_y"]))
        assert pad[0] & 0x8000 == 0
        if row["phase"] == "after_buildup":
            assert index == 1987 + len(append)
            append.append(pad)
        else:
            assert row["phase"] == "finish_reference_changes" and 9 <= index < 260
            assert index not in changed_finish
            changed_finish[index] = pad
    # The held-A buildup has one additional poll relative to Kieran's buildup movie.
    assert 1988 + len(append) + 67 == HANDOFF
    for pad in append + [(0, 0, 0)] * 67:
        step(pad)
    assert game.read("gMarioState.forwardVel") == -291.844482421875
    assert game.read("gMarioState.faceAngle[1]") == -29935
    ingress = game.save_state()

    box_behavior = game.address("bhvExclamationBox")
    star_behavior = game.address("bhvSpawnedStar")
    objects = [f"gObjectPool[{i}]" for i in range(240)]
    box = next(obj for obj in objects if game.read(obj + ".behavior") == box_behavior
               and game.read(obj + ".oPosX") == -6385)
    parent = game.address(box)
    observations = read_rows("held-route-stock-us.csv")
    for case in ("held-control", "held-conditioned"):
        game.load_state(ingress)
        conditional = case == "held-conditioned"
        if conditional:
            # Only these two fields are supplied. The next movement recomputes vel.
            game.write("gMarioState.forwardVel", -337.845001220703125)
            game.write("gMarioState.faceAngle[1]", -7734)
        expected = {int(r["sample"]): r for r in observations if r["condition"] == case}
        star = None
        for sample in range(HANDOFF, HANDOFF + (260 - 5) + 1):
            if sample > HANDOFF:
                index = 5 + sample - HANDOFF - 1
                step(changed_finish.get(index, reference[index]))
                if sample == 2099:
                    walls = [e["surface"] for e in game.frame_log() if e["type"] == "FLT_WALL_PUSH"]
                    assert (506 in walls) == conditional, (case, walls)
                if sample == 2102:
                    assert had_t11_pair(game.frame_log()) == conditional
            # Independently identify the child on the JP game; addresses differ between versions.
            if sample in (2167, 2168):
                found = [obj for obj in objects if game.read(obj + ".behavior") == star_behavior
                         and game.read(obj + ".parentObj") == parent]
                assert len(found) == int(conditional and sample == 2168)
                if found:
                    star = game.address(found[0])
            if conditional and 2168 <= sample <= 2274:
                assert (game.read("gMarioState.usedObj") == star) == (sample == 2274)
            if sample not in expected:
                continue
            row = expected[sample]
            if case == "held-control" and sample == 2274:
                # The stock US game has completed the castle warp. The JP host
                # still reads the last falling position with the box intact.
                assert row["level"] == "6" and not row["box_child"]
                assert game.read("gCurrLevelNum") == 27
                assert game.read("gMarioState.pos") == [5537.361328125, -7669.71875, 8191.45361328125]
                assert game.read(box + ".oAction") == 2 and star is None
                continue
            assert game.read("gCurrLevelNum") == int(row["level"]), (case, sample, "level")
            assert math.dist(game.read("gMarioState.pos"), [float(row[k]) for k in "xyz"]) < 0.02, (case, sample, "position")
            vx, _, vz = game.read("gMarioState.vel")
            assert math.dist((vx, vz), [float(row[k]) for k in ("vx", "vz")]) < 0.002, (case, sample, "velocity")
            assert abs(game.read("gMarioState.forwardVel") - float(row["forward_speed"])) < 0.002
            assert game.read("gMarioState.faceAngle[1]") == int(row["facing_yaw"])
            assert game.read("gMarioState.action") == int(row["action_hex"], 16), (case, sample, "action")
            if row["level"] == "27":
                assert game.read(box + ".oAction") == int(row["box_action"]), (case, sample, "box")
                us_star = int(row["box_child"], 16)
                assert bool(us_star) == bool(star)
                assert (star is not None and game.read("gMarioState.usedObj") == star) == (
                    bool(us_star) and us_star == int(row["used_object"], 16))
            assert row["A_down"] == "1" and row["A_pressed"] == "0"
        if conditional:
            print("Held-A conditional finish matched the US milestones through the box-child grab at 2274.")
        else:
            print("Identical-input control missed the box on JP and US. PSS milestones matched through 2215.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("buildup_movie", type=Path, help="Kieran's pss_hsg.m64")
    parser.add_argument("finish_movie", type=Path, help="Kieran's psstylerT11.speed334.m64")
    args = parser.parse_args()
    replay(args.buildup_movie, args.finish_movie)
