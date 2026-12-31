"""Check the slow west turn from the normal PSS window with inherited A.

Use the exact pad export from climb_continuous.py. No position, speed,
action, camera, or checkpoint is supplied during the replay.
"""
import csv
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from climb_continuous import A, HERE, observe, read_csv, start, tick, verify_stream


# Walking from 4459, jump kick on 4471, last two stomach slides on 4482-83.
STICKS = (
    (15, -13), (12, -11), (14, -12), (12, -11), (11, -10), (13, -11),
    (15, -12), (13, -10), (12, -10), (13, -10), (13, -10), (12, -9),
    (49, 74), (41, 64), (41, 67), (41, 70), (47, 85), (36, 67), (40, 79),
    (35, 72), (34, 74), (32, 73), (32, 77), (30, 75), (36, 97),
)


def inputs():
    stream = read_csv(Path("build/climb-continuous.csv"))
    verify_stream(stream)
    for n in range(34, 4411):
        yield n, stream[n]
    for name, end in (("west_climb.csv", 4445), ("west_turn.csv", 4458)):
        with (HERE / name).open(newline="") as f:
            for row in csv.DictReader(f):
                n = int(row["sample"])
                if n > end:
                    break
                yield n, (A | int(row["buttonsWithoutA"]),
                          int(row["stickX"]), int(row["stickY"]))
    for n, (x, y) in enumerate(STICKS, 4459):
        yield n, (A | (0x4000 if n == 4471 else 0), x, y)


def check():
    g, surfaces = start()
    for expected, (n, pad) in enumerate(inputs(), 34):
        assert n == expected and pad[0] & A
        assert all(-128 <= v <= 127 for v in pad[1:])
        tick(g, pad)
        if n < 4245:
            continue
        p = observe(g, surfaces)
        if n == 4245:
            assert "box" in p["events"]
        if n >= 4254:
            assert "child" in p["events"] and "pickup" not in p["events"]
        if n == 4458:
            assert p["action"] == "standing against wall" and p["speed"] == 0
        if 4459 <= n <= 4470:
            assert p["action"] == "walking"
        if 4471 <= n <= 4480:
            assert p["action"] == "jump kick"
        if n == 4481:
            assert p["action"] == "freefall land" and p["floor"] == 778
            assert p["yaw"] == 17577
            assert p["x"] + 6819 == 17.638671875
        if n >= 4482:
            assert p["action"] == "stomach slide" and p["floor"] == 778
        if n in (4458, 4470, 4471, 4481, 4482, 4483):
            print(n, p["action"], p["floor"], p["x"], p["y"], p["z"],
                  p["yaw"], p["speed"], p["pushes"])
    assert n == 4483


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Replay validation requires assertions.")
    check()
