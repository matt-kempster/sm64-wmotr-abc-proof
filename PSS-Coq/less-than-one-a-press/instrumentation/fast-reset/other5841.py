"""Verify the east-side 779 approach on the 3571 charge in JP.

The first case uses angled-downhill/gen.starts row 2415. Kieran
made the opening movie. nim identified T11. All in-stage changes are inputs.
"""
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_starts import _driver, tick, MOVE, CENTER
from controller_observe import observe
from heading3618 import start


def replay(movie, held, extended):
    g, surfaces = start(movie, held)
    fast44 = _driver()["S"]["paths"]()["fast44"]
    east = runpy.run_path(str(HERE.parent / "rear-walk/alternatives.py"))["EAST"]
    path = fast44[:25] + [(0, x, y) for x, y in east[:22]]
    assert 3572 + len(path) == 3619
    if extended:
        path.extend([(0, 22, -29), (0, 26, -29), (8, 127, -126), MOVE])
        expected = [
            (3626, 779, 26423), (3631, 770, 6345), (3636, 779, 26423),
            (3641, 770, 6345), (3646, 1130, 25853), (3653, 1139, -19239),
            (3667, 1009, -29251), (3671, 1204, -8281), (3682, 1194, 5687),
        ]
    else:
        path.extend([(0, *east[22]), (8, 56, -37), MOVE])
        expected = [
            (3625, 779, 25086), (3629, 770, 7682), (3634, 779, 25086),
            (3639, 770, 7682), (3644, 785, 24516),
        ]
    previous = g.read("gMarioState.forwardVel")
    turns = []
    print("held", held)
    for t in range(3572, expected[-1][0] + 1):
        pad = path[t - 3572] if t - 3572 < len(path) else CENTER
        tick(g, pad, held)
        p = observe(g, surfaces)
        turn = previous * p["speed"] < 0
        previous = p["speed"]
        if t in (3593, 3605, 3620, 3621) or turn:
            print(t, p["action"], p["wall"], p["x"], p["z"], p["speed"], p["yaw"])
        if t >= 3621 + extended:
            assert p["action"] == "decelerating"
            if turn:
                turns.append((t, p["wall"], p["yaw"], p["speed"]))
    assert [row[:3] for row in turns] == expected
    return turns


if __name__ == "__main__":
    movie = Path(sys.argv[1])
    for extended in (False, True):
        held = replay(movie, True, extended)
        up = replay(movie, False, extended)
        assert held == up
