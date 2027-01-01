"""Check the nested sweeps and report timing + floor rows, never plays."""

import csv
import math
import sys
from collections import Counter, defaultdict

columns = ("old_grade", "any_slope", "local", "strict")


def key(row):
    return (row["target"], *(int(row[k]) for k in ("t", "f", "n", "floor")))


def check(original, filtered, early):
    with open(original, newline="") as file:
        keys = [key(r) for r in csv.DictReader(file)]
    pending = set(keys)
    assert len(pending) == len(keys)
    assert Counter(k[0] for k in keys) == {"Measured band": 41615, "Full rail": 77352}
    counts = defaultdict(Counter)
    shortest = defaultdict(list)
    by_time = defaultdict(Counter)
    short = set()
    with open(filtered, newline="") as file:
        for r in csv.DictReader(file):
            k = key(r)
            pending.remove(k)
            target, t, f, n, floor = k
            assert 2 <= t <= 30 and min(f, n) >= 1 and f + n <= 30
            levels = [1, *(int(r[c]) for c in columns)]
            assert levels == sorted(levels, reverse=True) and min(levels) >= 0
            if target == "Measured band":
                assert levels[-1] == levels[-2]
            for stage, passed in zip(("original", *columns), levels):
                if passed:
                    counts[target][stage] += 1
                    by_time[target, t][stage] += 1
                    shortest[target, stage].append((t + f + n, t, f, n, floor))
            if not int(r["local"]):
                assert not any(list(r.values())[9:])
                continue
            assert 1 <= int(r["q"]) <= 4
            assert int(r["landing"]) > 0 and int(r["selected"]) > 0
            assert int(r["need_milli"]) <= int(r["gain_milli"]) <= 10500
            assert int(r["yaw_lo"]) <= int(r["yaw_hi"])
            for axis in "xyz":
                lo, hi = (float(r[axis + k]) for k in ("min", "max"))
                assert math.isfinite(lo) and math.isfinite(hi) and lo <= hi
            if t + f + n <= (19 if target == "Measured band" else 15):
                short.add(k)
    assert not pending
    scan = defaultdict(Counter)
    samples = Counter()
    with open(early, newline="") as file:
        for r in csv.DictReader(file):
            k = key(r)
            short.remove(k)
            target, t, f, n, floor = k
            state = int(r["reach"])
            assert state in (0, 1, 2) and int(r["tested"]) > 0
            if state:
                assert 1 <= int(r["q"]) <= 4
                assert int(r["landing"]) > 0 and int(r["slope"]) > 0
                for axis in "xyz":
                    lo, hi = (float(r[axis + j]) for j in ("min", "max"))
                    assert math.isfinite(lo) and math.isfinite(hi) and lo <= hi
            else:
                assert not any(list(r.values())[7:])
            scan[target, t + f + n][state] += 1
            if state == 2:
                samples[target, t + f + n, r["landing"], r["slope"], r["q"]] += 1
    assert not short
    for (target, time), c in sorted(scan.items()):
        print(target, time, "local", sum(c.values()), "reach B2", c[1] + c[2], "reach 1033", c[2])
    print("First passing example by target, time, landing, selected floor, takeoff quarter")
    for sample, size in sorted(samples.items()):
        print(*sample, size)
    for target in ("Measured band", "Full rail"):
        print(target)
        for stage in ("original", *columns):
            times = shortest[target, stage]
            if not times:
                print(stage, "empty")
                continue
            least = min(times)[0]
            first = sorted(w for w in times if w[0] == least)
            print(stage, len(times), "earliest", least, "rows", len(first), first[:4])
        c = counts[target]
        print("lost to coupling", c["any_slope"] - c["local"],
              "lost since original", c["original"] - c["local"])
        print("t, original, old-grade, any-slope, local, strict")
        for t in range(2, 31):
            print(t, *(by_time[target, t][s] for s in ("original", *columns)))


if __name__ == "__main__":
    check(*sys.argv[1:])
