"""Sensitivity of the prepared eight-reflection line to a lower entry magnitude."""
import argparse
import csv
import math
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
V = runpy.run_path(str(HERE / "verify.py"))
EAST = V["EAST"]
A = EAST["A"]
REFERENCE = V["read_rows"](HERE.parents[1] / "hsg/pre-1186/geometry-us.csv")
# 0 to 5 in steps of 0.05, then 5.25 to 160 in steps of 0.25.
LOSSES = [i / 20 for i in range(101)] + [i / 4 for i in range(21, 641)]


def check(movie):
    game = EAST["STAGE"]["enter_slide"](True)
    for _, pad in EAST["inputs"](EAST["pads"](movie)[:3584], True):
        EAST["advance"](game, True, pad)
    rear = runpy.run_path(str(HERE.parent / "early-turn/verify.py"))["lines"]()["rear"]
    for b, x, y in rear + [(0, 0, 0)] * (30 - len(rear)):
        EAST["advance"](game, True, (b | A, x, y))

    def get(k):
        return game.read("gMarioState." + k)

    def put(k, v):
        game.write("gMarioState." + k, v)

    def step():
        EAST["STAGE"]["advance"](game, A, 0, 0)

    # Enter the PREPARED reference at the chute-mouth sample 3614. This
    # supplies position, floor, yaw and speed. It is not a controller route.
    assert get("action") == V["DECEL"] and get("forwardVel") == -376.78179931640625
    y = -1936.918212890625
    for axis, value in enumerate((2225.0, y, -2729.605712890625)):
        put(f"pos[{axis}]", value)
    put("floor", game.address("sSurfacePool[858]"))
    put("floorHeight", y)
    put("faceAngle[1]", -19498)
    put("forwardVel", 360.845001220703125)
    snapshots = []
    for k, r in enumerate(REFERENCE[:28]):
        if k:
            step()
        assert all(abs(a - float(r[key])) < 0.00001 for a, key in zip(get("pos"), "xyz"))
        assert get("faceAngle[1]") == int(r["face_yaw"])
        assert abs(get("forwardVel") - float(r["forward"])) < 0.00001
        assert get("action") == int(r["action"], 16)
        snapshots.append(game.save_state())
    assert V["pair"](game)

    def test(k, speed):
        game.load_state(snapshots[k])
        put("forwardVel", speed)
        for t in range(k + 1, 28):
            step()
            if t % 3 == 0 and t < 27:
                pushes = V["pushes"](game)
                r = REFERENCE[t]
                if (not pushes or pushes[-1]["surface"] + 683 != int(r["quarter4_upper_surfaces"])
                        or get("action") != V["DECEL"] or get("forwardVel") * float(r["forward"]) <= 0):
                    return 0
        return 2 if get("action") == EAST["AIR"] and V["pair"](game) else 1

    rows = [["tick", "after_wall", "reference_speed", "trials", "remaining_walls", "pair",
             "largest_successful_drop", "successful_drops"]]
    for k in range(27):
        game.load_state(snapshots[k])
        start = get("forwardVel")
        results = [test(k, math.copysign(abs(start) - d, start)) for d in LOSSES]
        assert results[0] == 2
        passed = [d for d, result in zip(LOSSES, results) if result == 2]
        rows.append([k, REFERENCE[k]["quarter4_upper_surfaces"], start, len(results),
                     sum(r >= 1 for r in results), len(passed), max(passed), " ".join(map(str, passed))])
        print(k, rows[-1][4:], flush=True)
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = check(args.movie)
    output = HERE / "speeds.csv"
    if args.write:
        with output.open("w", newline="") as stream:
            csv.writer(stream, lineterminator="\n").writerows(result)
    with output.open(newline="") as stream:
        assert list(csv.reader(stream)) == [list(map(str, row)) for row in result]
