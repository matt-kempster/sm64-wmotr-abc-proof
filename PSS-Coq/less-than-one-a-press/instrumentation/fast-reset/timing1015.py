"""Test the empirical timing and distance assumptions on two JP pad paths."""
import argparse
from math import dist
from pathlib import Path

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from launch1184 import CENTER, _driver, advance, paths

SURFACES = Path("build/pss-tyler/corner-study/surfaces")


def inside(a, b, p):
    return (b[0]-a[0])*(p[1]-a[1]) - (b[1]-a[1])*(p[0]-a[0])


def check_geometry(trace):
    faces = {}
    for line in SURFACES.read_text().splitlines():
        row = line.split()
        if not row:
            continue
        faces[int(row[0])] = [(int(row[i]), int(row[i+2])) for i in (5, 8, 11)]

    def point(t):
        return trace[t]["x"], trace[t]["z"]

    # These vertices have only two distinct XZ projections per wall.
    for t, wall in [(3630, 770), (3634, 779), (3638, 770), (3642, 779),
                    (3659, 1135), (3683, 1015)]:
        assert trace[t]["wall"] == wall
        a, b = sorted(set(faces[wall]))
        x, z = point(t)
        dx, dz = b[0]-a[0], b[1]-a[1]
        r = min(1., max(0., ((x-a[0])*dx+(z-a[1])*dz)/(dx*dx+dz*dz)))
        assert dist((x,z), (a[0]+r*dx,a[1]+r*dz)) <= 120

    # Intersections of straight chords between completed updates with the
    # two road sections. A geometric check only, not extra game updates.
    for t, axis, value in [(3655, 1, -3173), (3664, 0, -4716)]:
        p, q = point(t), point(t+1)
        f = (value-p[axis])/(q[axis]-p[axis])
        assert 0 <= f <= 1
        cross = tuple(x + f*(y-x) for x,y in zip(p,q))
        matches = []
        for i in range(1400, 1432):
            tri = faces[i]
            edges = [inside(tri[j-1], tri[j], cross) for j in range(3)]
            if min(edges) >= 0 or max(edges) <= 0:
                matches.append(i)
        assert matches
        print("section", t, cross, matches)

    for t in range(3627, 3700):
        v = abs(trace[t]["speed"])
        assert v == 11834858/32768 - (t-3626)
        assert dist(point(t-1), point(t)) <= v
    print("distance to 1015", sum(dist(point(t-1), point(t)) for t in range(3627,3684)))


def verify(movie, held):
    game, surfaces = _driver()["S"]["start"](movie, held)
    base = game.save_state()
    for name, pads, *_ in list(paths())[:2]:
        game.load_state(base)
        direct = name == "direct"
        turn, exit_turn, end = (3658,3661,3661) if direct else (3683,3687,3700)
        trace = {t: advance(game, surfaces, pads.get(t, CENTER), held)
                 for t in range(3585, end+1)}
        assert next(t for t,p in trace.items() if 1015 in p["pushes"]) == turn
        assert trace[turn-1]["speed"] > 0 > trace[turn]["speed"]
        assert (trace[turn]["wall"],trace[exit_turn]["wall"]) == (1015,1201)
        assert [trace[t]["yaw"] for t in (turn-1, turn, exit_turn)] == (
            [18536,9448,18402] if direct else [19536,8448,19402])
        if not direct:
            check_geometry(trace)
            assert trace[3699]["action"] == "freefall"
            assert not trace[3700]["request"] and not trace[3700]["first"]
        for t in sorted({max(pads)-1, turn-1, turn, exit_turn, end-1, end}):
            print(name, held, t, *(trace[t][k] for k in ("wall","action","yaw","speed")))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("movie", type=Path)
    args = parser.parse_args()
    for held in (True, False):
        verify(args.movie, held)
