"""Check the controls and one-time supplied 1044 departure through pickup in JP."""
import argparse
import csv
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
RAIL = runpy.run_path(str(HERE / "rail-replay.py"))
CHECKPOINTS = {1, 2, 3, 6, 8, 9, 12, 13, 49, 50, 67, 68, 69, 77, 78, 183, 184}


def check(movie, held):
    _, game, supply, step, read, walls = RAIL["play"](movie, held)
    inputs = RAIL["rows"](HERE / "rail-finish.csv")
    assert len(inputs) == 184
    objects = [f"gObjectPool[{i}]" for i in range(240)]
    star_behavior = game.address("bhvSpawnedStar")
    log = []
    for change in (False, True):
        supply(15 if change else 0)
        assert read("pos") == [1480.072998046875, -2142.602294921875, -4360.9228515625]
        box = next(p for p in objects if game.read(p + ".behavior") == game.address("bhvExclamationBox")
                   and game.read(p + ".oPosX") == -6385 and game.read(p + ".oPosZ") == 5770)
        child = None
        events = {}
        for update, row in enumerate(inputs, 1):
            assert update == int(row["update"])
            pad = tuple(int(row[k]) for k in ("buttons", "x", "y"))
            assert pad[0] & 0x8000 == 0
            if update <= 12:
                assert pad == (0, 0, 0)
            step(pad)
            status = game.read(box + ".oAction")
            if status == 3:
                events.setdefault("hit", update)
            if child is None and update >= 67:
                stars = [game.address(p) for p in objects if game.read(p + ".behavior") == star_behavior
                         and game.read(p + ".parentObj") == game.address(box)]
                if stars:
                    assert len(stars) == 1
                    child = stars[0]
                    events["child"] = update
            used = child is not None and read("usedObj") == child
            if used:
                events.setdefault("collected", update)
            if update in CHECKPOINTS:
                if change and update in [3, 6, 9]:
                    assert walls()[-1] == {3: 1186, 6: 1041, 9: 1189}[update]
                if update == 12:
                    assert (walls() == [903, 1034]) == change
                if change and update == 13:
                    assert read("action") == RAIL["LAND"]
                log.append([int(held), int(change), 4677 + int(held) + update, update, *read("pos"),
                            read("forwardVel"), read("faceAngle[1]"), read("vel")[1],
                            f'{read("action"):08x}', " ".join(map(str, walls())) if update <= 12 else "",
                            status, int(child is not None), int(used)])
        print("Inherited A", held, "supplied departure", change, events, "box", status, flush=True)
        if change and held:
            assert events == {"hit": 69, "child": 78, "collected": 184}
        else:
            assert not events and status == 2
    return log


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("released", type=Path)
    parser.add_argument("held", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    rows = check(args.released, False) + check(args.held, True)
    path = HERE / "rail-finish-jp.csv"
    if args.write:
        with path.open("w", newline="") as stream:
            w = csv.writer(stream, lineterminator="\n")
            w.writerow(("carry_A supplied_departure sample update x y z speed yaw vy action "
                        "wall_lines_to_12 box_action child_seen used_child").split())
            w.writerows(rows)
    with path.open(newline="") as stream:
        assert list(csv.reader(stream))[1:] == [list(map(str, r)) for r in rows]
