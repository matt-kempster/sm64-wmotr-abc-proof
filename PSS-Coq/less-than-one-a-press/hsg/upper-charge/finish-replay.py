"""Test the eight-reflection finish with and without a supplied launch in JP."""
import argparse
import csv
from pathlib import Path
import runpy
import struct


HERE = Path(__file__).resolve().parent
ROUTE = runpy.run_path(str(HERE / "route-replay.py"))
CHECKS = {1, 3, 6, 9, 12, 15, 17, 18, 21, 24, 27, 28, 64, 65, 76, 81, 83, 84, 92, 93, 198, 199}


def replay(movie, held):
    game, start, step, read = ROUTE["check"](movie, held, False)
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    star_behavior = game.address("bhvSpawnedStar")
    pads = ROUTE["records"]("finish-inputs.csv")
    assert len(pads) == 199
    log = []
    for supply in [False, True]:
        game.load_state(start)
        stock = {int(r["sample"]) - 3224: r for r in ROUTE["records"]("finish-us.csv")
                 if held and int(r["supplied_launch"]) == int(supply)}
        box = next(obj for obj in pool if game.read(obj + ".behavior") == game.address("bhvExclamationBox")
                   and game.read(obj + ".oPosX") == -6385 and game.read(obj + ".oPosZ") == 5770)
        if supply:
            game.write("gMarioState.action", ROUTE["DECEL"])
            game.write("gMarioState.forwardVel", 360.845001220703125)
            game.write("gMarioState.faceAngle[1]", -19498)
            game.write("gCameraMovementFlags", game.read("gCameraMovementFlags") | ROUTE["C_UP_MODE"])
        assert read("pos") == [2224.994140625, -1936.918212890625, -2729.6005859375]
        child = None
        events = {}
        for tick, row in enumerate(pads, 1):
            assert int(row["update"]) == tick
            pad = tuple(int(row[k]) for k in ("buttons", "x", "y"))
            assert pad[0] & 0x8000 == 0
            if tick <= 27:
                assert pad == (0, 0, 0)
            step(pad)
            status = game.read(box + ".oAction")
            if status == 3:
                events.setdefault("hit", tick)
            if child is None and tick >= 83:
                found = [game.address(obj) for obj in pool if game.read(obj + ".behavior") == star_behavior
                         and game.read(obj + ".parentObj") == game.address(box)]
                if found:
                    assert len(found) == 1
                    child = found[0]
                    events["child"] = tick
            used = child is not None and read("usedObj") == child
            if used:
                events.setdefault("collected", tick)
            if tick in stock:
                us = stock[tick]
                assert int(us["down"]) & 0x8000 and not int(us["pressed"]) & 0x8000
                assert int(us["box_action"]) == status
                assert (us["child"] != "00000000") == (child is not None)
                assert (us["child"] != "00000000" and us["used"] == us["child"]) == used
                assert int(us["action"], 16) == read("action")
                assert int(us["face_yaw"]) == read("faceAngle[1]")
                values = read("pos") + [read("forwardVel"), read("vel")[1]]
                for col, value in zip(("x", "y", "z", "forward", "vy"), values):
                    assert struct.pack("f", float(us[col])) == struct.pack("f", value), (tick, col)
            if tick in CHECKS:
                pushes = [e for e in game.frame_log() if e["type"] == "FLT_WALL_PUSH"]
                walls = [e["surface"] + 683 for e in pushes if e["surface"] < 968]
                if supply and tick <= 24 and tick % 3 == 0:
                    assert walls[-1] == ROUTE["WALL_ORDER"][tick // 3 - 1]
                if tick == 27:
                    assert (walls == [903, 1034]) == supply
                    if supply:
                        assert pushes[0]["to"] == pushes[1]["from"]
                        assert read("action") == ROUTE["ENTRY"]["AIR"]
                if supply and tick == 28:
                    assert read("action") == ROUTE["ENTRY"]["LAND"]
                log.append([int(held), int(supply), tick, 3223 + int(held) + tick,
                            *read("pos"), read("forwardVel"), read("faceAngle[1]"), read("vel")[1],
                            f'{read("action"):08x}', " ".join(map(str, walls)) if tick <= 27 else "",
                            status, int(child is not None), int(used)])
        print("Held A", held, "supplied launch", supply, "events", events, "box", status)
        if held and supply:
            assert events == {"hit": 84, "child": 93, "collected": 199}
        else:
            assert not events and status == 2
    return log


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("released", type=Path)
    parser.add_argument("held", type=Path)
    parser.add_argument("--write", action="store_true", help="Refresh JP checkpoints")
    args = parser.parse_args()
    rows = replay(args.released, False) + replay(args.held, True)
    path = HERE / "finish-jp.csv"
    if args.write:
        with path.open("w", newline="") as stream:
            writer = csv.writer(stream, lineterminator="\n")
            writer.writerow(("carry_A supplied_launch update sample x y z speed yaw vy action "
                             "wall_lines_through_27 box_action child_seen used_child").split())
            writer.writerows(rows)
    with path.open(newline="") as stream:
        assert list(csv.reader(stream))[1:] == [list(map(str, row)) for row in rows]
