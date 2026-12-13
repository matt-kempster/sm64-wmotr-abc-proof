"""Geometric screen for straight, backward, one-ground/one-air PSS rail loops."""
import argparse
from collections import defaultdict
import csv
import math
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[4] / "reference-sm64-decomp/levels/pss/areas/1/collision.inc.c"


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0])


def mesh():
    vertices, floors, walls = [], {}, {}
    for i, line in enumerate(SOURCE.read_text().splitlines(), 1):
        if "COL_VERTEX(" in line:
            vertices.append(tuple(map(int, re.findall(r"-?\d+", line))))
        if "COL_TRI(" in line:
            a, b, c = [vertices[int(j)] for j in re.findall(r"\d+", line)]
            v = cross(sub(b, a), sub(c, b))
            length = math.sqrt(dot(v, v))
            n = tuple(x / length for x in v)
            if n[1] > .01:
                floors[i] = (n, (a, b, c))
            elif abs(n[1]) <= .01:
                walls[i] = (n, (a, b, c))
    assert (len(vertices), len(floors), len(walls)) == (677, 467, 606)
    return floors, walls


def survey():
    floors, walls = mesh()
    edges = defaultdict(list)
    for i, (_, vs) in floors.items():
        for j in range(3):
            edges[tuple(sorted([vs[j], vs[(j + 1) % 3]]))].append(i)
    outside = [(a, b, f[0]) for (a, b), f in edges.items() if len(f) == 1]
    assert len(outside) == 359
    found = defaultdict(list)
    for a, b, i in outside:
        floor, _ = floors[i]
        if floor[1] < .2923717:  # common_landing_cancels would push off
            continue
        for k, (wall, vs) in walls.items():
            # Wall distance is measured at floor level as a geometric proxy.
            u = dot(sub(a, vs[0]), wall) - 50
            v = dot(sub(b, vs[0]), wall) - 50
            if u == v or u * v > 0:
                continue
            pt = tuple(x + u / (u - v) * (y - x) for x, y in zip(a, b))
            # Generous bounds on the projected wall. Retain false positives.
            axis = 2 if abs(wall[0]) > .707 else 0
            if not min(x[axis] for x in vs) - 101 <= pt[axis] <= max(x[axis] for x in vs) + 101:
                continue
            if min(x[1] for x in vs) - 4 > pt[1] + 150 or max(x[1] for x in vs) + 4 < pt[1] + 30:
                continue
            downhill = -floor[0] * wall[0] - floor[2] * wall[2]
            key = (i, *(round(x, 2) for x in pt), round(downhill, 5))
            found[key].append(k)
    rows = [[*key, " ".join(map(str, ids))] for key, ids in sorted(found.items())]
    promising = [r for r in rows if r[4] >= .08]
    print(len(rows), "clusters,", len(promising), "at or above the 0.08 screen")
    for row in promising:
        print(*row)
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    rows = survey()
    path = HERE / "mesh-centres.csv"
    if parser.parse_args().write:
        with path.open("w", newline="") as stream:
            writer = csv.writer(stream, lineterminator="\n")
            writer.writerow(["floor", "edge_x", "edge_y", "edge_z", "downhill_projection", "wall_lines"])
            writer.writerows(rows)
    with path.open(newline="") as stream:
        assert list(csv.reader(stream))[1:] == [list(map(str, r)) for r in rows]
