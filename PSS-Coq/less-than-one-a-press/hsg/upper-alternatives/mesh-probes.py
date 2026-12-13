"""Prepared JP trials at the right rail entrance above the first eight-reflection leg."""
import argparse
import csv
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
BASE = runpy.run_path(str(HERE.parent / "upper-charge/charge-replay.py"))
FREEFALL = BASE["FREEFALL"]
LAND = BASE["LAND"]
STOMACH = 0x008C0453
ORIGIN = (2275.949951171875, -1940.01123046875, -2760.0068359375)
KEEP = {1, 2, 4, 200, 400, 600, 800, 1000, 1200, 1400, 1422, 1423, 1424, 1425, 1426}


def test(movie, scan):
    # The earlier JP verifier supplies a backward landing on this same floor.
    game = BASE["prepare"](movie)
    initial = game.save_state()
    rows = []

    def read(key):
        return game.read("gMarioState." + key)

    def supply(speed):
        game.load_state(initial)
        for j, value in enumerate(ORIGIN):
            game.write(f"gMarioState.pos[{j}]", value)
            game.write(f"gMarioObject.header.gfx.pos[{j}]", value)
        game.write("gMarioState.floorHeight", ORIGIN[1])
        for field in ("vel[0]", "slideVelX"):
            game.write("gMarioState." + field, -0.0)
        for field in ("vel[2]", "slideVelZ", "forwardVel"):
            game.write("gMarioState." + field, -speed)
        assert read("action") == LAND and read("faceAngle[1]") == 0
        assert read("floor") == game.address("sSurfacePool[858]")

    def step(x, y):
        BASE["STAGE"]["advance"](game, 0, x, y)
        assert not game.read("gPlayer1Controller.buttonPressed") & 0x8000
        assert not game.read("gPlayer1Controller.buttonDown") & 0x8000

    def record(name, tick, x, y):
        pushes = [e for e in game.frame_log() if e["type"] == "FLT_WALL_PUSH"]
        assert all(e["surface"] < 968 for e in pushes)
        ids = [e["surface"] + 683 for e in pushes]
        rows.append([name, tick, x, y, *read("pos"), read("forwardVel"), read("faceAngle[1]"),
                     f'{read("action"):08x}', read("floorHeight"),
                     pushes[0]["from"][2] if pushes else "", " ".join(map(str, ids))])
        return ids

    supply(100.0)
    with (HERE / "mesh-inputs.csv").open(newline="") as stream:
        for tick, row in enumerate(csv.DictReader(stream), 1):
            assert tick == int(row["update"])
            x, y = int(row["x"]), int(row["y"])
            step(x, y)
            if tick <= 1423:
                px, py, pz = read("pos")
                assert py == ORIGIN[1] and abs(pz + 2760) < .02
                if tick % 2:
                    assert read("action") == FREEFALL and read("floorHeight") == -8191
                    assert 2276 <= px < 2276.06
                else:
                    assert read("action") == LAND and read("floor") == game.address("sSurfacePool[858]")
                    assert 2275.92 < px < 2276
            if tick in KEEP:
                walls = record("prepared_100", tick, x, y)
            if tick == 1423:
                assert read("forwardVel") == -200.9008026123047
            if tick == 1424:
                assert walls == [881, 890] and read("pos")[0] == 2225.485595703125
    assert tick == 1426
    print("Prepared -100, 711 complete cycles, one departure and side push verified.")

    supply(360.845001220703125)
    upper = game.save_state()
    for tick, (x, y) in enumerate([(40, -66), (0, 0)], 1):
        step(x, y)
        walls = record("prepared_360.845", tick, x, y)
        assert read("action") == STOMACH
        if tick == 1:
            assert walls[0] == 890 and read("forwardVel") == -361.83782958984375
        else:
            assert abs(read("forwardVel")) < 101

    if scan:
        peak = 0
        low, high = 10000, -10000
        for x in range(-128, 128):
            for y in range(-128, 128):
                game.load_state(upper)
                step(x, y)
                assert read("action") == STOMACH
                px = read("pos")[0]
                low, high = min(low, px), max(high, px)
                peak = max(peak, abs(read("forwardVel")))
        assert (low, high, peak) == (2211.821533203125, 2225, 361.83782958984375)
        print("All 65,536 sticks at prepared -360.845 entered a stomach slide.", low, high, peak)
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--all-sticks", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    rows = test(args.movie, args.all_sticks)
    path = HERE / "mesh-jp.csv"
    if args.write:
        with path.open("w", newline="") as stream:
            writer = csv.writer(stream, lineterminator="\n")
            writer.writerow(("branch tick stick_x stick_y x y z speed yaw action floor_y "
                             "first_push_input_z wall_lines").split())
            writer.writerows(rows)
    with path.open(newline="") as stream:
        assert list(csv.reader(stream))[1:] == [list(map(str, r)) for r in rows]
