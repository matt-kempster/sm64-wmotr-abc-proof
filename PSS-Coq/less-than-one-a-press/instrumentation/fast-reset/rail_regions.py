"""Check the two passes of the PSS departure census. No replay input needed."""
import argparse
import csv
import math
from collections import Counter
from pathlib import Path

HERE = Path(__file__).parent


def read(path, split):
    data = {}
    with path.open(newline="", encoding="ascii") as source:
        for row in csv.reader(source):
            assert len(row) == 15 + split and row[split] == "wide"
            key = int(row[split + 1])
            assert key not in data
            data[key] = row
    return data


def distance(a, b, c, d):
    return min(max(0, a - d - i, c + i - b) for i in (-65536, 0, 65536))


def allowance(n, k):
    # Round the square-root term up, entirely in integer arithmetic.
    assert k <= n * 513
    base = 51200
    lateral = max(0, 100 * k - 101 * n)
    d = 1000001 * (n * base) ** 2 - 1000000 * lateral ** 2
    assert d >= 0
    h = math.isqrt(9 * d) // (2 * base)
    if 4 * h * h * base * base < 9 * d:
        h += 1
    return h - 1347 * n


def check_match(values, a, b, u, earliest, latest, target, show_cost):
    t, lo, hi, bound, f, j = map(int, values)
    if not t:
        assert not any(map(int, values))
        return False
    assert earliest <= t <= latest and f >= 1 and j >= 1 and f + j <= 30
    assert lo <= hi and lo // 4096 == hi // 4096
    assert lo % 256 == 0 and hi % 256 == 255
    k = max(0, distance(a, b, lo, hi) - 512)
    # Give the intermediate slide the full gain permitted by the model.
    assert bound <= u + allowance(t, k) + 10500
    left, right, required = target
    k = max(0, distance(lo, hi, left, right) - 512)
    min_launch = required - allowance(f + j, k)
    assert bound >= min_launch
    # Use the TOTAL absolute turn. Optimizing the two flights separately
    # inside a broad intermediate band can give Mario different headings.
    turn = max(0, distance(a, b, left, right) - 1024)
    gain = required - u - allowance(t + f + j, turn)
    assert gain <= 10500
    if show_cost:
        print("First yaw", a, b, "target", required, "ground gain >=", gain,
              "second launch >=", min_launch, "launch slack", bound - min_launch)
    return True


def check_timings(path, refined):
    todo = {(key, kind): tuple(map(int, r[i:i + 6])) for key, r in refined.items()
            for kind, i in enumerate((0, 6)) if int(r[i])}
    passed = {}
    seen = set()
    bands = successes = 0
    for line in path.read_text(encoding="ascii").splitlines():
        if line.startswith("Remaining "):
            continue
        label, *data = line.split()
        num, kind, *values = map(int, data)
        key = num, kind
        t, lo, hi, _, f, n = todo[key]
        if label == "overlap":
            start, end = values
            assert lo <= start <= end <= hi and end == start + 255 and start % 256 == 0
            assert (key, start) not in seen
            seen.add((key, start))
            passed[key] = passed.get(key, 0) + 1
        else:
            assert label == "checked" and values[:3] == [t, f, n]
            counts = values[3:]
            assert len(counts) == 5 and min(counts) >= 0
            assert 256 * sum(counts) == hi - lo + 1
            assert passed.get(key, 0) == counts[4]
            bands += sum(counts)
            successes += bool(counts[4])
            del todo[key]
    assert not todo
    print("Heading slices", bands, "overlaps", len(seen), "timings with overlap", successes)


def main(base, joined, write, timings):
    broad = read(base, 0)
    refined = read(joined, 12)
    assert set(broad) == set(range(len(broad)))
    assert set(refined) == {i for i, row in broad.items() if row[7] == "5"}
    with (HERE / "rail-boxes.csv").open(newline="", encoding="ascii") as source:
        boxes = list(csv.reader(source))
    assert len(boxes) == len(broad) == 105
    assert sum(int(row[5]) for row in boxes) == 193596
    assert sum(int(row[6]) for row in boxes) == 152256
    for i, box in enumerate(boxes):
        assert len(box) == 13 and box[:6] == broad[i][1:7]
        assert 0 < int(box[6]) <= int(box[5])
        for j in (7, 9, 11):
            lo, hi = map(float, box[j:j + 2])
            assert -8192 <= lo <= hi <= 8192
    stages, faces = Counter(), Counter()
    projected = dropped = 0
    wide, tight, fresh = [], [], []
    for i in sorted(broad):
        row = broad[i]
        face, a, b, u, count, stage, bounce, land, first, last, drop, _, optional = map(int, row[2:])
        assert a <= b and -32768 <= a and b <= 32767 and u > 0 and count > 0
        assert 0 <= stage <= 5 and optional >= 0
        assert (stage >= 1) == bool(bounce)
        assert (stage >= 2) == bool(land)
        assert (stage >= 3) == bool(drop)
        assert (2 <= first <= last <= 30) if land else (first == 31 and last == 0)
        projected += count
        faces[face] += count
        stages[stage] += 1
        if stage < 5:
            dropped += count
            continue
        r = refined[i]
        assert r[12:19] == row[:7] and r[20:24] == row[8:12]
        full = check_match(r[:6], a, b, u, first, last, (-14322, -13298, 300500), bool(timings))
        small = check_match(r[6:12], a, b, u, first, last, (-13872, -13857, 301079), bool(timings))
        assert full == (r[19] == "5") and (not small or full)
        if full:
            wide.append(i)
        if small:
            tight.append(i)
        if distance(a, b, -9716, -9581) and distance(a, b, -4196, -4196):
            fresh.append(i)
    print(len(broad), "groups,", len(faces), "initial floors,", projected, "projections")
    print("Furthest stages", [stages[i] for i in range(6)])
    print("Projections in broad survivor groups", projected - dropped)
    print("Broad survivors outside both earlier yaw ranges", fresh)
    print("After splitting by time and heading", wide)
    print("Also overlap the recorded landing", tight)
    if timings:
        check_timings(timings, refined)
    if write:
        for name, rows in (("base", broad), ("joined", refined)):
            with (HERE / f"{write}-{name}.csv").open("x", newline="", encoding="ascii") as out:
                csv.writer(out, lineterminator="\n").writerows(rows[k] for k in sorted(rows))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("base", type=Path)
    cli.add_argument("joined", type=Path)
    cli.add_argument("--archive", choices=("rail64", "rail16"))
    cli.add_argument("--timings", type=Path)
    args = cli.parse_args()
    if not __debug__:
        raise RuntimeError("Enable Python assertions for this check.")
    main(args.base, args.joined, args.archive, args.timings)
