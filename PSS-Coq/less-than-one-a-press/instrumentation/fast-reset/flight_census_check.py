"""Audit the saved PSS takeoffs and the flight-census result tables.

Requires only Python and the adjacent text tables. Counts and necessary
height, angle and speed checks are independent of C++ collision traversal.
This does not establish that any cuboid is reachable by controller.
"""
import argparse
import csv
import math
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

from rail_regions import allowance, distance

HERE = Path(__file__).parent
YAW = -13863
TARGET_Y = (-2348.82, -2348.81)  # Contains the full requested landing patch.
TICKS = range(1, 31)


@dataclass(frozen=True)
class Launch:
    floor: int
    entries: int
    tiles: int
    left: int
    right: int
    cap: int  # Thousandths of speed after takeoff
    low: float
    high: float
    tile_ids: tuple


def read_starts(which, ids, totals, original):
    """Check every g line and the exact partition of c lines beneath it."""
    path = HERE / f"reopen-{which}105.txt"
    groups = {}
    projected = distinct = 0
    with path.open(encoding="ascii") as stream:
        for index in ids:
            kind, *values = next(stream).split()
            assert kind == "g" and len(values) == 13, index
            fields = list(map(int, values))
            i, floor, a, b, u, count, members, n, mask, left, right, cap, tiles = fields
            assert i == index and floor > 0 and -32768 <= a <= b <= 32767 and u > 0, i
            assert 0 < members <= count and 0 <= n <= count, i
            assert 0 <= mask <= 15 and tiles >= 0 and bool(n) == bool(mask) == bool(tiles), i
            if original is not None:
                assert fields[:7] == original[i], i
            projected += count
            distinct += members
            if not tiles:
                assert (left, right, cap) == (100000, -100000, 0), i
                continue
            assert a <= left <= right <= b and 0 < cap <= u, i
            low, high = math.inf, -math.inf
            previous = -1
            tile_ids = []
            for _ in range(tiles):
                kind, key, *bounds = next(stream).split()
                key = int(key)
                assert kind == "c" and previous < key < 1024**2, (i, key)
                previous = key
                tile_ids.append(key)
                x, x1, y, y1, z, z1 = map(float, bounds)
                col, row = divmod(key, 1024)
                # At negative coordinates the engine truncates toward zero.
                assert col*16-8193 <= x <= x1 <= col*16-8176, (i, key)
                assert row*16-8193 <= z <= z1 <= row*16-8176, (i, key)
                assert -8192 <= y <= y1 <= 8192 and y1 >= -2930, (i, key)
                low, high = min(low, y), max(high, y1)
            groups[i] = Launch(floor, n, tiles, left, right, cap, low, high, tuple(tile_ids))
        assert not stream.read().strip(), which
    got = (projected, distinct, len(groups), sum(g.entries for g in groups.values()),
           sum(g.tiles for g in groups.values()))
    assert got == totals, (which, got)
    print(f"{which}: {len(groups)}/{len(ids)} groups, {got[3]} projections in surviving bins, "
          f"{got[4]} group/tile pairs, {len({g.floor for g in groups.values()})} starting floors")
    return groups


def inputs():
    with (HERE / "rail-boxes.csv").open(newline="", encoding="ascii") as stream:
        old = [list(map(int, row[:7])) for row in csv.reader(stream)]
    assert len(old) == 105
    a = read_starts("first", range(105), (193596, 152256, 28, 45670, 280), old)
    b = read_starts("fine", range(105), (193596, 152256, 27, 44657, 253), old)
    assert set(a) == set(b) | {49} and 49 not in b
    c = read_starts("extra", range(105, 1989), (722169, 651862, 544, 227458, 6134), None)
    return b, c


def segment(rebound, length):
    """Vertical range before the landing test with a generous correction."""
    # Eighths of a unit per quarter. Gravity reduces full-update VY by 4.
    start = min(75, 4 * rebound)
    quarters = [max(-150, start - 8*t) for t in range(length)]
    full = 4 * sum(quarters[:-1])
    last = quarters[-1]
    return ((full + min(last, 4*last))/8 - .25,
            (full + max(last, 4*last))/8 + 81.25)


def vertical(length, rebound):
    if not rebound:
        return segment(0, length)
    a, b = segment(0, rebound)
    c, d = segment(rebound, length - rebound)
    return a+c, b+d


def bounds(n):
    # Enclose straight descents, every possible first rebound, and all
    # landing quarters in each phase. A hull may include unusable heights.
    alternatives = [vertical(n, f) for f in range(n)]
    return min(a for a, _ in alternatives), max(b for _, b in alternatives)


HEIGHT = {n: bounds(n) for n in TICKS}


def budget(g, ticks, legs):
    # One 512-unit ground turn per leg. Only the second ground movement
    # could add speed to the first launch speed recorded in the input.
    k = max(0, distance(g.left, g.right, YAW, YAW) - 512 * legs)
    if k > 513*ticks:
        return None
    return g.cap + (legs - 1)*10500 + allowance(ticks, k)


def y_possible(g, a, b):
    return g.high + b + .001 >= TARGET_Y[0] and g.low + a - .001 <= TARGET_Y[1]


def coarse(g, legs):
    # Ignore walls, horizontal position, and which slope gives the gain.
    # Report the most generous necessary budget across viable durations.
    best = None
    for t, (lo, hi) in HEIGHT.items():
        for m, (lower, upper) in (HEIGHT.items() if legs == 2 else [(0, (0, 0))]):
            if not y_possible(g, lo+lower-301*(legs-1), hi+upper+238*(legs-1)):
                continue
            cap = budget(g, t+m, legs)
            if cap is not None and (best is None or cap > best):
                best = cap
    return best


def screening(groups, goal, prices):
    passing = []
    for legs in (1, 2):
        ceilings = {i: coarse(g, legs) for i, g in groups.items()}
        possible = {i: v for i, v in ceilings.items() if v is not None}
        keep = {i for i, v in possible.items() if v >= goal}
        passing.append(keep)
        print(f"{legs} leg(s) at least {goal/1000:g}, necessary height/turn/speed only: "
              f"{len(keep)}/{len(groups)} groups")
        if prices:
            for cost in prices:
                count = sum(v >= cost for v in possible.values())
                print(f"  {cost / 1000:g}, {count} groups")
    return passing

HEADER = ("group,floor,entries,tiles,goal,direct,two,firstLanding,near,remote,"
          "hardDirect,hardFirst,hardSecond,directB,directN,twoN,twoB,twoEnd").split(",")


def results(path, groups, goal, passing):
    counts = Counter()
    survivors = {}
    with path.open(encoding="ascii", newline="") as stream:
        rows = csv.reader(stream)
        assert next(rows) == HEADER, path
        for index, g in groups.items():
            line = list(map(int, next(rows)))
            assert line[:5] == [index, g.floor, g.entries, g.tiles, goal], (index, line)
            direct, two, land, near, remote, hd, hf, hs, db, dn, t, b, n = line[5:]
            assert set(line[5:10]) <= {0, 1} and min(hd, hf, hs) >= 0, index
            assert not (near or remote) or land, index
            assert not two or near or remote, index
            for key, value in zip(HEADER[5:13], line[5:13]):
                counts[key] += bool(value)
            if direct:
                assert 0 <= db < dn <= 30, index
                assert index in passing[0], index
                cap = budget(g, dn, 1)
                assert cap is not None and cap >= goal, index
                assert y_possible(g, *vertical(dn, db)), index
            else:
                assert db == dn == 0, index
            if two:
                assert 0 <= b < n <= 30 and 0 <= t <= 30, index
                assert index in passing[1], index
                cap = budget(g, (t or 30)+n, 2)
                assert cap is not None and cap >= goal, index
            else:
                assert t == b == n == 0, index
            counts["relaunch"] += near or remote
            counts["nearOnly"] += near and not remote
            counts["remoteOnly"] += remote and not near
            if direct or two:
                survivors[index] = line
        assert next(rows, None) is None, path
    print(path.name, dict(counts), "groups with a possible overlap", sorted(survivors))
    return {i for i, row in survivors.items() if row[5]}


def check_direct(path, groups, direct, goal, width):
    """Reconstruct all compatible direct timings, before horizontal geometry."""
    expected = []
    for index in sorted(direct):
        group = groups[index]
        for n in TICKS:
            ceiling = budget(group, n, 1)
            if ceiling is None or ceiling < goal:
                continue
            for b in range(n):
                low, high = vertical(n, b)
                if group.low + low <= -2348.819091796875 <= group.high + high:
                    expected.append([index, group.floor, goal, width, b, n, ceiling])
    hits = Counter()
    with path.open(encoding="ascii", newline="") as stream:
        rows = csv.reader(stream)
        assert next(rows) == "group,floor,goal,band,bounce,landing,budget,overlap".split(",")
        for timing in expected:
            *fields, overlap = map(int, next(rows))
            assert timing == fields and overlap in {0, 1}, (timing, fields)
            hits[fields[0]] += overlap
        assert next(rows, None) is None, path
    print(path.name, "direct timings", len(expected), "overlaps", dict(hits))
    return {i for i, count in hits.items() if count}


def pooled_direct(groups, goal):
    path = HERE / f"flight-direct-{goal}.csv"
    direct = set()
    with path.open(encoding="ascii", newline="") as stream:
        rows = csv.reader(stream)
        assert next(rows) == "group,floor,goal,direct,bounce,landing,hard".split(",")
        for index, group in groups.items():
            i, floor, speed, overlap, b, n, hard = map(int, next(rows))
            assert (i, floor, speed) == (index, group.floor, goal)
            assert overlap in {0, 1} and hard >= 0
            if overlap:
                assert 0 <= b < n <= 30
                cap = budget(group, n, 1)
                assert cap is not None and cap >= goal
                assert y_possible(group, *vertical(n, b))
                direct.add(i)
            else:
                assert b == n == 0
        assert next(rows, None) is None, path
    print(path.name, "direct candidates", len(direct), sorted(direct))
    return direct


def cross_check_direct(combined, pooled):
    """Compare the direct stage against a separate sweep with no second leg."""
    with combined.open(encoding="ascii", newline="") as c, pooled.open(encoding="ascii", newline="") as d:
        right = csv.DictReader(d)
        for row in csv.DictReader(c):
            direct = next(right)
            for name, column in (("group", "group"), ("floor", "floor"), ("goal", "goal"),
                                 ("direct", "direct"), ("bounce", "directB"),
                                 ("landing", "directN"), ("hard", "hardDirect")):
                assert row[column] == direct[name], (row["group"], column)
        assert next(right, None) is None
    print(combined.name, "direct stage matches", pooled.name)


def no_new_sweep(groups, path, prices):
    """Count groups still open after weaker collision checks and a new budget.

    A failed trajectory box at the lower price remains closed above it.
    Keep every unexamined group and every pooled overlap, then apply only
    the necessary height/steering/speed budget at each requested price.
    """
    with path.open(encoding="ascii", newline="") as stream:
        excluded = {int(r["group"]) for r in csv.DictReader(stream) if not int(r["two"])}
    possible = {i: coarse(g, 2) for i, g in groups.items() if i not in excluded}
    counts = {}
    for speed in prices:
        assert speed >= 246806
        counts[speed] = sum(c is not None and c >= speed for c in possible.values())
    return counts


def check_shared_starts(groups):
    """The same 16-unit map tile can contain distinct positions and headings."""
    members = {}
    for i, group in groups.items():
        for tile in group.tile_ids:
            members.setdefault((group.floor, tile), set()).add(i)
    shared = [s for s in members.values() if len(s) > 1]
    assert len(groups) == 52 and sum(map(len, members.values())) == 192
    assert len(members) == 73 and len(shared) == 39 and len(set.union(*shared)) == 49
    assert len(members[1509, 605366]) == 12
    assert {34, 35, 37} <= members[1509, 605366]
    assert max(groups[34].left, groups[35].left) <= min(groups[34].right, groups[35].right)
    assert groups[35].right < groups[37].left
    print("+270.480: 49 of 52 groups share at least one starting floor and tile, "
          "192 entries in 73 distinct floor/tile pairs")


def check_lower(a, b, prices):
    goal = 246806
    direct = results(HERE / "flight-lower-original.csv", a, goal, screening(a, goal, None))
    original = check_direct(HERE / "flight-direct-original.csv", a, direct, goal, 512)
    assert not original
    cheap = pooled_direct(b, goal)
    earlier = pooled_direct(b, 270480)
    assert earlier <= cheap
    survivors = check_direct(HERE / "flight-direct-extra.csv", b, cheap, goal, 512)
    assert survivors == {1300, 1301, 1302, 1303}
    with (HERE / "flight-direct-extra.csv").open(encoding="ascii", newline="") as stream:
        cases = [(int(r["group"]), int(r["bounce"]), int(r["landing"]))
                 for r in csv.DictReader(stream) if int(r["overlap"])]
    assert len(cases) == len(survivors)
    with (HERE / "flight-short.csv").open(encoding="ascii", newline="") as stream:
        rows = csv.reader(stream)
        assert next(rows) == ("group,landing,goal,startMin,startCap,budget,tiles,bins,"
                              "paths,hard,landings,overlaps,checks,refined").split(",")
        checks = 0
        for index, rebound, n in cases:
            g = b[index]
            start = goal - allowance(n, 0)
            bins = 1 + (g.cap-start)//500
            row = list(map(int, next(rows)))
            assert row[:8] == [index, n, goal, start, g.cap, budget(g, n, 1), g.tiles, bins]
            paths, hard, landings, hits, refined, left = row[8:]
            assert g.floor == 1510 and rebound == 0 and 2 <= n <= 3
            assert paths > 0 and hard >= 0 and landings >= hits == refined >= 0
            assert left == 0
            checks += refined
        assert next(rows, None) is None and checks == 389
    print("flight-short.csv", checks, "subdivided cases, no direct overlap")
    partial = {i: g for i, g in b.items() if i < 217 or 1307 <= i < 1686}
    assert len(partial) == 134
    observed = results(HERE / "flight-lower-partial.csv", partial, goal, screening(partial, goal, None))
    assert observed == cheap.intersection(partial)
    overlaps = {}
    for cohort, groups, count in (("original", a, 6), ("extra", b, 46)):
        revised = HERE / f"flight-270480-{cohort}.csv"
        results(revised, groups, 270480, screening(groups, 270480, None))
        if cohort == "extra":
            cross_check_direct(revised, HERE / "flight-direct-270480.csv")
        def kept(path):
            with path.open(newline="", encoding="ascii") as stream:
                return {int(r["group"]) for r in csv.DictReader(stream) if int(r["two"])}
        second = kept(revised)
        assert kept(HERE / f"flight-{cohort}.csv") <= second and len(second) == count
        overlaps.update({i: groups[i] for i in second})
    check_shared_starts(overlaps)
    original_bounds = no_new_sweep(a, HERE / "flight-lower-original.csv", prices)
    extra_bounds = no_new_sweep(b, HERE / "flight-lower-partial.csv", prices)
    for speed in prices:
        print(f"At least {speed/1000:g}, two-flight upper counts using only the +246.806 "
              f"collision exclusions and the new budget: {original_bounds[speed]} + {extra_bounds[speed]}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--goal", type=int, default=284000, help="speed in thousandths")
    parser.add_argument("--inputs-only", action="store_true")
    parser.add_argument("--only-original", action="store_true")
    parser.add_argument("--lower", action="store_true", help="also check the lower-threshold tables")
    parser.add_argument("--prices", nargs="+", type=int,
                        help="additional thresholds for arithmetic only, in thousandths")
    parser.add_argument("--original", type=Path, default=HERE / "flight-original.csv")
    parser.add_argument("--extra", type=Path, default=HERE / "flight-extra.csv")
    parser.add_argument("--direct-original", type=Path)
    parser.add_argument("--direct-extra", type=Path)
    parser.add_argument("--width", type=int, default=512)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run this checker with Python assertions enabled.")
    data = inputs()
    for groups, path, finer in zip(data, (args.original, args.extra),
                                   (args.direct_original, args.direct_extra)):
        keep = screening(groups, args.goal, args.prices)
        if not args.inputs_only:
            direct = results(path, groups, args.goal, keep)
            if finer:
                check_direct(finer, groups, direct, args.goal, args.width)
        if args.only_original:
            break
    if args.lower:
        check_lower(*data, args.prices or (246806, 252100, 252663, 269000, 270000,
                                           270209, 270250, 270480))
