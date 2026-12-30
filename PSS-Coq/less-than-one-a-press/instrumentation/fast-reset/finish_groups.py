"""Backward ledger for the specified spent-bounce entry to 1541 or 1220.

Run under Ubuntu-24.04 after the calculations in docs/{airlead,supported-1597,
deep-1599,edge-1591}.md. Requires build/leadprojection.log, build/widegap.log,
build/leadbend and build/lowpoll. --check compares the tracked table. --write
regenerates it. build_rows() returns a list of dictionaries and reruns the
two local geometry checks. No executable code is loaded from the CSVs.

The key is (first rebound floor, movement j through the rebound, movements n
from rebound to the pre-landing poll). All rows assume zero initial lift and
no further reset until that poll. A fresh reset starts another j,n clock.
Regions are necessary bounds with holes. Retained yaw intervals use an
unwrapped scale around -23728. Speeds are conservative outer bounds before
the joint angle, speed and position filters. Counts are not probabilities.
"""
import argparse
import ast
import csv
import io
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
BUILD = HERE.parents[1] / "build"
MESH = HERE.parents[4] / "build/pss-tyler/corner-study"
OUTPUT = HERE / "finish_groups.csv"
SUPPORTED = (1597, 1, 32)
KEY = ("floor", "bounce_update", "subsequent_moves")
MASKS = ("free_mask", "live_slope_mask", "downhill_mask", "downhill_above_mask",
         "downhill_off_mask", "any_facing_above_mask")


def require(test, what):
    if not test:
        raise ValueError(f"Inconsistent PSS evidence for {what}")


def read(name):
    with (HERE / name).open(newline="") as f:
        return list(csv.DictReader(f))


def indexed(records, fields=KEY):
    result = {}
    for row in records:
        key = tuple(int(row[name]) for name in fields)
        require(key not in result, f"duplicate {key}")
        result[key] = row
    return result


def run(name, *args):
    return subprocess.run([BUILD / name, *map(str, args)], check=True, cwd=MESH,
                          capture_output=True, text=True).stdout.splitlines()


def bend():
    """Recheck the whole 1597 strip in the default final-facing mode."""
    strip = indexed(read("lead1597.csv"), ("x", "z"))
    require(len(strip) == 449 and sum(int(r["angle_bins"]) for r in strip.values()) == 11837,
            "1597 strip")
    require(all(5016 <= x < 5066 and 5424 <= z < 5502 and
                -39312 <= int(r["min_yaw"]) <= int(r["max_yaw"]) <= -38369 and
                313 <= float(r["min_speed"]) <= float(r["max_speed"]) <= 358
                for (x, z), r in strip.items()), "1597 bounds")
    lines = run("leadbend", HERE / "lead1597.csv")
    require(lines[-2:] == ["regions 1 survivors 0", "q 27 count 1"] and
            lines[-3].startswith("7.3 0 ") and lines[-4].startswith("7.2 11 "), "1597 bend")
    return len(strip)


def flight_bins(entry):
    bins = defaultdict(list)
    seen = set()
    for line in (BUILD / "leadprojection.log").read_text().splitlines():
        a = line.split()
        if a[0] == "bin":
            f, j, lo, hi, n = map(int, a[1:])
            require(-23728 - 513*n <= lo <= hi <= -23721 + 513*n, line)
            bins[f, j, n].append((lo, hi))
        elif a[0] == "group":
            f, j, n, kept, original = map(int, a[1:6])
            key = f, j, n
            require(key not in seen and original == int(entry[key]["original_bins"]) and
                    kept == int(entry[key]["remaining_flight_bins"]), line)
            seen.add(key)
    require(seen == set(entry) and set(bins) <= seen, "flight groups")
    result = {}
    for key in entry:
        spans = []
        require(len(bins[key]) == int(entry[key]["remaining_flight_bins"]), key)
        for lo, hi in sorted(bins[key]):
            require(not spans or spans[-1][1] < lo, f"overlap {key}")
            if spans and spans[-1][1] + 1 == lo:
                spans[-1] = spans[-1][0], hi
            else:
                spans.append((lo, hi))
        result[key] = spans
    require(sum(map(bool, result.values())) == 13, "flight count")
    return result


def slopes(gap):
    """Use the source slope IDs, never the eventual rebound floor as a proxy."""
    boxes, seen = {}, set()
    for line in (BUILD / "widegap.log").read_text().splitlines():
        a = line.split()
        if a[0] == "group":
            key = tuple(map(int, a[1:4]))
            cols = ("cells", "flight_bins", *MASKS)
            require(key not in seen and list(map(int, a[4:6] + a[7:])) ==
                    [int(gap[key][c]) for c in cols], line)
            seen.add(key)
        if a[0] == "box" and a[4] == "2":  # gap::Down includes feet below the slope
            key = tuple(map(int, a[1:4]))
            ids = set(map(int, a[11:]))
            require(key not in boxes and ids and min(ids) > 0, line)
            # best = largest upper bound of feet Y minus slope Y.
            # log rounded to .001, so subtract another .001 from any inferred minimum.
            depth = max(0, -round(1000 * float(a[7])) - 1) / 1000
            boxes[key] = ids, depth
    require(seen == set(gap) and set(boxes) ==
            {k for k, r in gap.items() if int(r["downhill_mask"])}, "slope groups")
    return boxes


def body_check(boxes):
    # lowpoll reverses one or both body passes to a prior static floor snap.
    # For no horizontal motion the separate Layers result excludes a rise
    # strictly greater than .25 outside the finish stairs. Restrict the
    # combined interpretation to these non-stair faces and depths (.25,79.03].
    ids = set().union(*(ids for ids, _ in boxes.values()))
    require(not ids.intersection(int(r["new"]) for r in read("stairpairs.csv")), "stairs")
    result = {}
    for line in run("lowpoll", *sorted(ids)):
        a = line.split()
        f, cells, tile, moved, support = map(int, a[0:9:2])
        require(a[1:8:2] == ["cells", "tile", "moved", "support"] and f not in result and
                cells >= tile >= moved >= support == 0 and cells > 0, line)
        result[f] = (cells, moved)
    require(set(result) == ids, "source coverage")
    print(f"Checked {len(ids)} slopes in {sum(v[0] for v in result.values())} face/cell pairs, "
          f"{sum(v[1] for v in result.values())} possible last pushes before requiring a snap, "
          "zero after.", file=sys.stderr)


def supplied_replays(groups, ranges):
    """Cross-check recorded JP examples, without calling the game."""
    found = {}

    def register(key, pose, buttons, name):
        x, y, z, speed, yaw = pose
        row = groups[key]
        n = key[2]
        require(int(row["x_min"]) <= x < int(row["x_exclusive"]) and
                int(row["z_min"]) <= z < int(row["z_exclusive"]) and
                float(row["y_min"])-.001 <= y <= float(row["y_max"])+.001 and
                292.614-.16*n <= speed <= 292.616+2.86*n and
                any(lo <= yaw+t <= hi for lo, hi in ranges[key] for t in (-65536, 0, 65536)),
                f"JP rebound outside interval {key}")
        require(len(buttons) == n+184 and
                [(i, b) for i, b in enumerate(buttons, -n-1) if b] == [(66, 8192)],
                f"JP button history {key}")
        require(key not in found, key)
        found[key] = name

    # This older replay stores its start in the script and the inputs separately.
    def recorded(script, key):
        tree = ast.parse((HERE / script).read_text(encoding="utf-8"))
        value, = [ast.literal_eval(stmt.value) for stmt in tree.body if isinstance(stmt, ast.Assign)
                  and any(isinstance(v, ast.Name) and v.id == key for v in stmt.targets)]
        return value

    pose = recorded("spent1541_jp.py", "START")
    old = read("spent1541_jp.csv")
    require([int(r["update"]) for r in old] == list(range(-32, 183)), "1601 timing")
    register((1601, 2, 31), pose, [int(r["buttons_without_a"]) for r in old], "spent1541_jp.py")
    for row in read("airlead_jp.csv"):
        key = tuple(int(row[k]) for k in ("floor", "age", "moves"))
        pose = [float(row[k]) for k in ("x", "y", "z", "speed", "yaw")]
        inputs = list(map(int, row["pads_without_a"].split()))
        require(len(inputs) % 3 == 0, "JP pads")
        register(key, pose, inputs[::3], "airlead_jp.py")
        if key == (1599, 1, 32):
            require(recorded("leadremote_jp.py", "TARGET") == (*pose, 1599), "1599 active join")
    require(len(found) == 4, "recorded rebound pickups")
    require((1599, 1, 32) in found, "1599 prepared join")
    starts = defaultdict(list)
    for filename in ("leadremote_jp.csv", "deep1599_jp.csv"):
        for row in read(filename):
            starts[row.get("case", "active")].append(
                (int(row["update"]), int(row["buttons_without_inherited_a"])))
    require(set(starts) == {"active", "turn", "depth"} and
            all(pads == [(i, 8192 if i == 66 else 0) for i in range(-35, 183)]
                for pads in starts.values()), "1599 prepared inputs")
    return found


def build_rows():
    groups = indexed(r for r in read("airlead_regions.csv") if r["target"] == "wide")
    entry = indexed(read("lead19.csv"))
    gap = indexed(read("widegap.csv"))
    require(len(groups) == 51 and sum(int(r["cells"]) for r in groups.values()) == 1021922,
            "original partition")
    require(entry.keys() == gap.keys() ==
            {k for k, v in groups.items() if int(v["retained_yaw_bins"])} and len(entry) == 19
            and sum(int(v["cells"]) for v in entry.values()) == 465250, "first filter")
    require({k for k, v in entry.items() if int(v["open_leaves"])} == {SUPPORTED},
            "ordinary entry")
    require(sum(int(v["tested_schedules"]) for v in gap.values()) == 4414 and
            sum(int(v["supplied_active_joins"]) for v in gap.values()) == 726, "samples")
    ranges = flight_bins(entry)
    boxes = slopes(gap)
    require(len(boxes) == 13, "eligible source sets")
    body_check(boxes)
    examples = supplied_replays(groups, ranges)
    checked = bend()
    rows = []
    for key, g in sorted(groups.items()):
        f, j, n = key
        spans = ranges.get(key, [])
        ids, depth = boxes.get(key, (set(), None))
        a = gap.get(key)
        if a:
            require(g["cells"] == entry[key]["cells"] == a["cells"] and
                    g["retained_yaw_bins"] == entry[key]["original_bins"] and
                    g["forward_schedules"] == a["tested_schedules"] and
                    entry[key]["remaining_flight_bins"] == a["flight_bins"] and
                    0 <= int(a["supplied_active_joins"]) <= int(a["tested_schedules"]), key)
            require([int(a[c]) for c in MASKS] ==
                    [15 if spans else 0]*3 + [0, 0, 15 if key == SUPPORTED else 0], key)
        else:
            require(g["forward_schedules"] == "0", key)

        # Only propagate exclusions along the corresponding branch. An
        # empty finite sample is inconclusive. The 1597 bend certificate
        # applies to the 449 ordinary cells, never to all 21,489 cells.
        flight = "cone excluded" if not a else "projection excluded" if not spans else "open"
        blocked = "flight excluded"
        supported = "entry excluded" if key != SUPPORTED else "local JP only; bend excluded"
        jp = examples.get(key, "")
        below = "conditional JP" if key == (1599, 1, 32) else "open"
        rows.append({
            **{k: g[k] for k in (*KEY, "x_min", "x_exclusive", "y_min", "y_max",
                                  "z_min", "z_exclusive", "cells")},
            "rebound_vy": 2*j, "rebound_timer": j, "target_timer": j+n,
            "speed_min_outer": f"{292.614-.16*n:.3f}", "speed_max_outer": f"{292.616+2.86*n:.3f}",
            "initial_bins": g["total_yaw_bins"], "cone_bins": g["retained_yaw_bins"],
            "flight_bins": a["flight_bins"] if a else 0,
            "flight_yaw_intervals": " ".join(f"{lo}..{hi}" for lo, hi in spans),
            "flight": flight, "ordinary": supported if a else blocked,
            "ordinary_bend_cells": checked if key == SUPPORTED else "",
            "fresh_downhill_at_or_above": "excluded" if spans else blocked,
            "remote_gt100_any_facing": "excluded" if spans else blocked,
            "downhill_below": below if spans else blocked,
            "downhill_source_faces": " ".join(map(str, sorted(ids))),
            "min_depth_bound": f"{depth:.3f}" if ids else "",
            "snap_plus_body_depth_gt0.25_to79.03": "excluded" if ids else blocked,
            "active_slide": below if spans else blocked,
            "tested_schedules": g["forward_schedules"],
            "supplied_active_joins": a["supplied_active_joins"] if a else "",
            "supplied_rebound_JP_pickup": jp,
        })
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    modes = p.add_mutually_exclusive_group()
    modes.add_argument("--check", action="store_true")
    modes.add_argument("--write", action="store_true")
    args = p.parse_args()
    rows = build_rows()
    stream = io.StringIO()
    w = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
    text = stream.getvalue()
    if args.check:
        require(OUTPUT.read_text(encoding="utf-8") == text, "stale finish_groups.csv")
        print("Verified 51 groups, 19 through the cone, 13 through projection, "
              "four recorded JP pickups from supplied rebounds.")
    elif args.write:
        OUTPUT.write_bytes(text.encode("utf-8"))
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
