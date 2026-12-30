"""Cross-check the launch maps, static witnesses and six-bank projection."""
import csv
from collections import Counter
from pathlib import Path

src = Path(__file__).resolve().parent
build = src.parents[1] / "build"


def read(name, folder=src):
    with (folder / (name + ".csv")).open(newline="") as stream:
        return list(csv.DictReader(stream))


def key(r):
    return tuple(int(r[k]) for k in ("air_updates", "rebound_q", "last_support"))


summary = read("aimlaunch")
tiles = Counter(map(key, read("aimlaunch-tiles")))
assert tiles == {key(r): int(r["tiles"]) for r in summary}
assert len(tiles) == 968 and sum(tiles.values()) == 12623
assert len({f for n, q, f in tiles}) == 178
assert {n for n, q, f in tiles} == set(range(19, 50))
assert {f for n, q, f in tiles if n == 40} == {888,889,895,1047,1220,1541,1583,1584}


def expand(name):
    cells = {}
    for r in read(name):
        q, f, z = (int(r[k]) for k in ("quarter", "last_support", "z"))
        for x in range(int(r["x_min"]), int(r["x_max"])+1):
            assert (q,f,x,z) not in cells
            cells[q,f,x,z] = int(r.get("reference_vector", 1))
    return cells


air = expand("aimturn-strips")
fixed = expand("aimfixed")
assert len(air) == 63328 and sum(air.values()) == 20026
assert all(q == 2 and air[q,f,x,z] for q,f,x,z in fixed)
assert Counter(f for q,f,x,z in fixed) == {1220:163, 1541:213, 1584:17}
walls = read("aim1584")
assert {(2,1584,int(r["x"]),int(r["z"])) for r in walls} == {
    k for k in air if k[1] == 1584 and air[k]}
assert all(r["selected"] != "1584" or r["body"] == r["ground20"] == "0" for r in walls)
rows = read("aimwitness")
assert {(2,int(r["floor"]),int(r["ix"]),int(r["iz"])) for r in rows} == {
    k for k in fixed if k[1] != 1584}
assert Counter(int(r["floor"]) for r in rows if int(r["clear_fresh"])) == {1220:15,1541:105}

visits = read("aimnear-results", build)
hits = [r for r in visits if int(r["same_position"])]
fast = [r for r in hits if float(r["speed"]) >= 291.2647399902344]
assert (len(visits), len(hits), len(fast)) == (33042, 32715, 855)
assert all(int(r["floor"]) == 1541 and not int(r["unchanged_slide"]) for r in visits)
assert all(1476 <= float(r["x"]) <= 1477 and -1943 <= float(r["y"]) <= -1942
           and -2789 <= float(r["z"]) <= -2783 and 296.5 <= float(r["speed"]) <= 297.5
           and int(r["yaw"]) == -4196 for r in fast)
assert len({(r["x"],r["z"]) for r in fast}) == 316
with (build / "aimfast.csv").open("w", newline="") as stream:
    out = csv.DictWriter(stream, fieldnames=fast[0].keys(), lineterminator="\n")
    out.writeheader()
    out.writerows(fast)
print("All maps consistent. 855 fast projected visits at 316 positions.")
