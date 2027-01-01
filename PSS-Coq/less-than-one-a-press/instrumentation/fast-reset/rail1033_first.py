"""Check the join against every row from the earlier 1033 sweep."""
import csv
import math
from collections import Counter
from pathlib import Path
import sys


def check(ok):
    if not ok:
        raise ValueError("inconsistent 1033 tables")


def rows(path):
    with open(path, newline="", encoding="utf-8") as f:
        for r in csv.DictReader(f):
            check(None not in r and None not in r.values())
            yield r


def key(r):
    return (r["target"], *(int(r[s]) for s in ("t", "f", "n", "floor")))


def time(k):
    return sum(k[1:4])


def release(r, old):
    return tuple(int(r[s]) for s in ("landing", "slope" if old else "selected",
                                    "cell_x", "cell_z", "yaw_lo" if old else "turn", "q"))


def check_short(short, tested):
    sample = {key(r): release(r, True) for r in rows(short) if r["reach"] == "2"}
    check(len(sample) == 235)
    unique, pairs, counts = set(), Counter(), Counter()
    for r in rows(tested):
        k = key(r)
        u = release(r, False)
        check(u == sample.pop(k) and 2 <= k[1] <= 13)
        unique.add((k[1], *u))
        pairs[k[0], u[0], u[1]] += 1
        for field in ("first_height", "first_xyz", "landing_boxes", "post_boxes", "alternate_local"):
            if int(r[field]):
                counts[k[0], field] += 1
        check(0 <= int(r["first_xyz"]) <= int(r["first_height"]) < k[1])
        check(int(r["landing_boxes"]) == int(r["post_boxes"]) == int(r["alternate_local"]) == 0)
    check(not sample and len(unique) == 43)
    print("Short release keys", len(unique))
    print("Landing and selected slope", sorted(pairs.items()))
    print("Nonzero short checks", sorted(counts.items()))


def check_all(near, edge, scanned, short, extra, directed):
    keys = set()
    for r in rows(near):
        k = key(r)
        check(k not in keys)
        keys.add(k)
    check(len(keys) == 118967)
    old, keep, strict, fresh = set(), set(), set(), set()
    for r in rows(edge):
        k = key(r)
        keys.remove(k)
        if int(r["local"]):
            old.add(k)
    check(not keys and len(old) == 29717 + 57861)
    slopes, distances = Counter(), []
    for r in rows(scanned):
        k = key(r)
        check(k not in keys and int(r["strict"]) <= int(r["local"]))
        keys.add(k)
        if int(r["local"]):
            u = release(r, False)
            check(int(r["margin_milli"]) >= 0 and not {1506, 1509}.intersection(u[:2]))
            (keep if k in old else fresh).add(k)
            if k in old and time(k) == (27 if k[0] == "Measured band" else 22):
                slopes[k[0], u[0], u[1]] += 1
                if k[0] == "Measured band" and u[0] == 1516:
                    # Pad the 16-unit tile beyond its truncated X and Z ends.
                    x, z = u[2:4]
                    check(x > 700 and z > -5700)
                    distances.extend((math.hypot(x-1-691.251, z-1+5777.854),
                                      math.hypot(x+16-691.145, z+16+5777.912)))
            if int(r["strict"]) and k in old:
                strict.add(k)
    check(keys == {key(r) for r in rows(near)})
    short_keys = {key(r) for r in rows(short)}
    check(short_keys == {k for k in old if time(k) <= (19 if k[0] == "Measured band" else 15)})
    check(not short_keys.intersection(keep))
    early = {k for k in keep if time(k) <= (26 if k[0] == "Measured band" else 21)}
    check(all(17 <= k[1] <= 19 for k in early))
    left, reached = set(early), Counter()
    broad_reach = {}
    for r in rows(extra):
        k = key(r)
        left.remove(k)
        check(int(r["tested"]) > 0 and r["reach"] in ("0", "1", "2"))
        broad_reach[k] = int(r["reach"])
        reached[k[0], time(k), broad_reach[k]] += 1
    # Shorter-duration hulls can discard a row before the forward test.
    # No row may be silently lost between the two runs.
    check(not left)
    print("Second leg by target, air updates, reach", sorted(reached.items()))
    remaining = set()
    checked = set()
    alternatives = Counter()
    for r in rows(directed):
        k = key(r)
        check(k in early and k not in checked)
        checked.add(k)
        all_options, options = int(r["eligible"]), int(r["filtered"])
        check(0 <= options <= all_options and all_options > 0)
        alternatives[k[0], "before"] += all_options
        alternatives[k[0], "after"] += options
        check(0 <= int(r["finish"]) <= int(r["bounce"]) <= options)
        check(int(r["finish"]) == int(r["bounce"]) == 0)
        if options:
            check(broad_reach[k] == 0)
            check(k[1] == 19 or int(r["turn"]) < -15360)
            check(int(r["need_milli"]) <= int(r["gain_milli"]))
            remaining.add(k)
    check(checked == early)
    check(len(early) == 87 and len(remaining) == 2)
    print("Next examples by landing and slope", sorted(slopes.items()))
    print("1516 tile distances", len(distances)//2, min(distances), max(distances))
    # In X/Z project P onto the 1033 edge from A to B. The two
    # perpendicular support lines separate the two closed triangles.
    p, a, b = (1280, -5272), (919, -5544), (993, -5614)
    edge = (b[0]-a[0], b[1]-a[1])
    def dot(u, v):
        return sum(x*y for x, y in zip(u, v))
    def sub(u, v):
        return (u[0]-v[0], u[1]-v[1])
    u = dot(sub(p, a), edge) / dot(edge, edge)
    check(0 < u < 1)
    q = (a[0]+u*edge[0], a[1]+u*edge[1])
    normal = sub(p, q)
    check(dot(sub((656, -5798), q), normal) <= 0)
    for v in ((1410, -4710), (1375, -5309)):
        check(dot(sub(v, p), normal) >= 0)
    print("1516 to edge and measured box", math.dist(p, q), math.dist(p, (691.2503662109375, -5777.8544921875)))
    print("Release options", sorted(alternatives.items()))
    print("After arrival heading check", sorted(Counter((k[0], time(k)) for k in remaining).items()))
    for name in ("Measured band", "Full rail"):
        print(name)
        for label, group in (("initial", keys), ("prior local", old), ("new only", fresh),
                             ("both", keep), ("both, new stricter test", strict)):
            sub = [k for k in group if k[0] == name]
            print(label, len(sub), "least total air updates", min(map(time, sub), default="-"))
        sub = [k for k in keep if k[0] == name]
        print("Earliest outside second check", min(time(k) for k in sub if k not in early))
        print("By first duration", sorted(Counter(k[1] for k in sub).items()))
        print("Earliest examples", sorted(sub, key=lambda k: (time(k), k))[:3])


def check_vertical():
    y = [sum(-4*j for j in range(b-1)) - (b-1)*q
         + sum(2*b - 4*j for j in range(6-b)) + (2*b - 4*(6-b))*r/4
         for b in range(1, 7) for q in range(1, 5) for r in range(1, 5)]
    check(len(y) == 96 and min(y) == -57)
    print("Seven updates", len(y), "timings, max descent before rounding", -min(y))
    check(sum(max(0, 37.5 - 4*i) for i in range(30)) == 195)


if __name__ == "__main__":
    if len(sys.argv) != 8:
        sys.exit("usage: rail1033_first.py near.csv edge.csv edge-short.csv first-short.csv first-all.csv first-next.csv first-filter.csv")
    near, edge, short, tested, scanned, extra, directed = map(Path, sys.argv[1:])
    check_vertical()
    check_short(short, tested)
    check_all(near, edge, scanned, short, extra, directed)
