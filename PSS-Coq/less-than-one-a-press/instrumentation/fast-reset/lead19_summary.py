"""Reconcile the three separate tests, keeping the j,n timing key."""
import csv
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
build = here.parents[1] / "build"
with (here / "airlead_regions.csv").open() as f:
    groups = {(int(r["floor"]), int(r["bounce_update"]), int(r["subsequent_moves"])): r
              for r in csv.DictReader(f)
              if r["target"] == "wide" and int(r["retained_yaw_bins"])}
assert len(groups) == 19 and sum(int(r["cells"]) for r in groups.values()) == 465250
entry, forward = {}, {}
for line in (build / "lead19.log").read_text().splitlines():
    if line.startswith("edge1597"):
        continue
    r = line.split()
    key = int(r[0]), int(r[1][1:]), int(r[2][1:])
    assert int(groups[key]["cells"]) == int(r[3]) and key not in entry
    entry[key] = list(map(int, r[4:9]))
    assert (r[9] == "Q0") == (entry[key][-1] == 0)
for line in (build / "leadprojection.log").read_text().splitlines():
    if line.startswith("group "):
        f, j, n, kept, total = map(int, line.split()[1:6])
        assert int(groups[f, j, n]["retained_yaw_bins"]) == total
        forward[f, j, n] = kept
assert entry.keys() == groups.keys() == forward.keys()
assert [k for k in entry if entry[k][-1]] == [(1597, 1, 32)]
assert sum(forward.values()) == 479 and sum(bool(v) for v in forward.values()) == 13
assert all(forward[k] == 0 for k in groups if k[1] == 4)
with (build / "lead1597.csv").open() as f:
    strip = {(int(r["x"]), int(r["z"])): r for r in csv.DictReader(f)}
assert len(strip) == 449 and sum(int(r["angle_bins"]) for r in strip.values()) == 11837
assert all(5016 <= x < 5066 and 5424 <= z < 5502 for x, z in strip)
assert min(int(r["min_yaw"]) for r in strip.values()) == -39312
assert max(int(r["max_yaw"]) for r in strip.values()) == -38369
hit = strip[5031, 5474]
assert int(hit["quarter_mask"]) & 1
assert int(hit["min_yaw"]) <= 26697-65536 <= int(hit["max_yaw"])
assert float(hit["min_speed"]) <= 317.1602783203125 <= float(hit["max_speed"])
w = csv.writer(sys.stdout, lineterminator="\n")
w.writerow(("floor", "bounce_update", "subsequent_moves", "cells", "original_bins",
            "remaining_flight_bins", "speed_reject", "early_reject", "drop_or_support_reject",
            "support_reject", "open_leaves", "ordinary_entry"))
for key, r in sorted(groups.items()):
    w.writerow((*key, r["cells"], r["retained_yaw_bins"], forward[key], *entry[key],
                "conditional JP example" if entry[key][-1] else "excluded in calculator"))
