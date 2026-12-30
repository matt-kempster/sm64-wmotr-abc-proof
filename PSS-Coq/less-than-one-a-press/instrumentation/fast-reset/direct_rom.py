"""Compare the saved JP Mupen64Plus measurements with fresh JP Wafel runs.

Run from the workspace root with the project Wafel Python. The first
twelve cases use direct_jp_inputs.txt. The other five use direct_tail_jp
with inherited A and the first height. No ROM or states are in the CSV.
"""
import csv
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

import direct_jp as launch
import direct_tail_jp as late

FIELDS = "act x y z speed yaw floor vy timer state".split()
REAL = {"x", "y", "z", "speed", "vy"}
MODES = ("direct", "spent", "inside", "east", "free")
TRACE = Path(__file__).with_name("direct_rom.csv")


def exact(name, value):
    if name in REAL:
        return struct.pack(">f", float(value))
    return int(value)


def cases():
    g, s = launch.S["start"](launch.OPEN, True)
    root = g.save_state()
    for speed, yaw, action, pads in launch.controls():
        launch.setup(g, s, root, speed, yaw)
        batch = []
        for x, y, _, _ in pads:
            p = launch.frame(g, s, (0, x, y), True)
            p["timer"] = g.read("gMarioState.actionTimer")
            p["state"] = g.read("gMarioState.actionState")
            batch.append(p)
        yield f"{action}_{speed}_{yaw}", 0, batch

    table = late.raw_table(g)
    for mode in MODES:
        yield mode, 31, late.run(g, s, root, table, True, late.HEIGHTS[0], mode)


def main():
    count = 0
    with TRACE.open(newline="") as file:
        rows = csv.DictReader(file)
        assert rows.fieldnames == ["case", "update", *FIELDS]
        for case, start, batch in cases():
            for n, p in enumerate(batch, start):
                row = next(rows)
                assert row["case"] == case and int(row["update"]) == n
                for field in FIELDS:
                    if exact(field, row[field]) != exact(field, p[field]):
                        raise ValueError((case, n, field, row[field], p[field]))
                count += 1
            print(case, len(batch), "matched")
        assert next(rows, None) is None
    assert count == 12 * 34 + 5 * 5
    print(count, "updates matched across", len(FIELDS), "fields")


if __name__ == "__main__":
    main()
