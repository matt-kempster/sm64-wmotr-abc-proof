"""Turn the latealt calculator raw table into per-floor counts and cuboids."""
import csv
from collections import defaultdict
from pathlib import Path
import sys

BANDS = ((-23632, -23201), (-24145, -23633), (-23200, -22688), (-14800, -13700))

def report(src, directory):
    groups = defaultdict(list)
    evidence = []
    total_east = 0
    for csv_path in src:
        with open(csv_path, newline="") as f:
            for r in csv.DictReader(f):
                key = (int(r["band"]), int(r["floor"]), r["xlo"], r["xhi"],
                       r["ylo"], r["yhi"], r["zlo"], r["zhi"])
                groups[key].append(r)
                if key[0] == 3:
                    assert int(r["last"]) < int(r["first"])
                    total_east += float(r["fail_xlo"]) >= 2380
                    if key[1] not in (1510, 1515):
                        continue
                    assert float(r["fail_xlo"]) >= 2380 and float(r["fail_xhi"]) <= 2720
                    assert float(r["fail_ylo"]) >= -1835 and float(r["fail_yhi"]) <= -1609
                    assert float(r["fail_zlo"]) >= -6544 and float(r["fail_zhi"]) <= -4167
                    assert int(r["first"]) >= 43 and int(r["max_polls"]) <= 9
                    evidence.append(r)
                if key[:2] == (0, 1541):
                    assert int(r["last"]) < int(r["first"])
                    if int(r["rounds"]) > 1:
                        assert int(r["first"]) == 39 and int(r["q"]) == 1
                        assert float(r["unsnapped_lo"]) >= -1950.002
                        if int(r["max_polls"]) == 7:
                            assert float(r["fail_xlo"]) >= 2349 and float(r["fail_xhi"]) <= 2627
                            assert float(r["fail_ylo"]) >= -1431 and float(r["fail_yhi"]) <= -1392
                            assert float(r["fail_zlo"]) >= -1697 and float(r["fail_zhi"]) <= -1396
                        else:
                            assert int(r["max_polls"]) == 4
                            assert float(r["fail_xlo"]) >= 2321 and float(r["fail_xhi"]) <= 2549
                            assert float(r["fail_ylo"]) >= -1651 and float(r["fail_yhi"]) <= -1613
                            assert float(r["fail_zlo"]) >= -2185 and float(r["fail_zhi"]) <= -1609
                        evidence.append(r)
    assert total_east == 597
    assert sum(r["band"] == "0" for r in evidence) == 4
    assert len(groups) == 2187 * 3 + 205
    with open(directory / "latealt-polls.csv", "w", newline="") as f:
        writer = csv.DictWriter(f, list(evidence[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(evidence)
    counts = defaultdict(lambda: [0, 0, 0, 0])
    with open(directory / "latealt.csv", "w", newline="") as f:
        write = csv.writer(f, lineterminator="\n").writerow
        write(["band", "floor", "xlo", "xhi", "ylo", "yhi", "zlo", "zhi",
               "speed_lo", "speed_hi", "yaw_lo", "yaw_hi",
               "q1_lo", "q1_hi", "q2_lo", "q2_hi", "q3_lo", "q3_hi", "q4_lo", "q4_hi"])
        for key, rows in groups.items():
            assert [r["q"] for r in rows] == list("1234")
            c = counts[key[:2]]
            c[0] += 1
            window = []
            for r in rows:
                first, hi, last = map(int, (r["first"], r["hi"], r["last"]))
                assert 0 < first <= hi and last <= hi
                if first <= last:
                    window += [first, last]
                    c[1] += 1
                    c[2] += max(0, last - max(31, first) + 1)
                else:
                    window += ["", ""]
            if any(window):
                c[3] += 1
                speed = (305, 315) if key[0] == 3 else (288.390625, 292)
                write([*key, *speed, *BANDS[key[0]], *window])
    with open(directory / "latealt-counts.csv", "w", newline="") as f:
        write = csv.writer(f, lineterminator="\n").writerow
        write(["band", "floor", "tiles", "eliminated_quarter_cases", "open_quarter_cases",
               "late_update_quarter_pairs_in_bounds", "open_tiles"])
        for (b, floor), (tiles, count, times, good) in sorted(counts.items()):
            write([b, floor, tiles, 4 * tiles - count, count, times, good])
    for b in range(4):
        values = [x for (band, floor), x in counts.items() if b == band]
        if not values:
            continue
        print("band", b, "tiles / open quarters / open late timing pairs / open tiles",
              tuple(map(sum, zip(*values))), "open floors", sum(t[1] > 0 for t in values),
              "of", len(values))

if __name__ == "__main__":
    assert len(sys.argv) == 4
    report(sys.argv[1:3], Path(sys.argv[3]))
