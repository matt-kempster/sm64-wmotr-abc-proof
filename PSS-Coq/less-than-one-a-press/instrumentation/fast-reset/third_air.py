"""JP controller replays from 1188 through the next drop in two via1136 cases."""
import argparse
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from air_landing import air_sticks, describe
from controller_starts import B, Z, UP, CENTER, _driver
from rory_approach import advance, alternatives, rows
from west1193_rory import physical


# west1193_rory.py choice, prefix edits, sample turning on 1188, first freefall.
CASES = (
    ((3602, 80), [(0, -23, -118)], 3676, 3686),
    ((3604, 1), [(0, 8, 0), (0, -34, -128)], 3679, 3690),
)
STEPS = 32


def inputs():
    # Hold the stick, press any extra buttons for a single poll.
    for delay in range(5):
        buttons = (0, B, Z, B | Z, UP, UP | B, UP | Z, UP | B | Z) if delay == 0 else (B, Z)
        for b in buttons:
            for stick in air_sticks():
                yield delay, b, stick


def split_sticks(g, s, held, checkpoint):
    """Change stick after two freefall polls. Check the Z crossing on poll four."""
    before = []
    after = []
    for first in air_sticks():
        g.load_state(checkpoint)
        for _ in range(2):
            q = advance(g, s, first, held)
            assert q["action"] == "freefall" and not q["pushes"] and q["z"] < -1719
        second = g.save_state()
        for stick in air_sticks():
            g.load_state(second)
            p = advance(g, s, stick, held)
            q = advance(g, s, stick, held)
            assert p["z"] < -1719 <= q["z"]
            assert all(a["action"] == "freefall" and not a["pushes"] for a in (p, q))
            before.append(p["x"])
            after.append(q["x"])
    return len(before), max(before), max(after)


def run(movie, held):
    g, s = _driver()["S"]["start"](movie, held)
    for j in range(1126):
        surface = f"sSurfacePool[{j}]"
        wall = s.get(g.address(surface))
        if wall in (894, 1690):
            print(wall, [g.read(f"{surface}.vertex{i}") for i in (1, 2, 3)])
    root = g.save_state()
    name, _, pads, _, _ = next(rows())
    assert name == "via11363686"
    results = []
    for choice, edits, turn, drop in CASES:
        g.load_state(root)
        route = dict(pads)
        route.update(enumerate(edits, choice[0]))
        before, baseline = {}, {}
        for n in range(3585, drop + 1):
            if n >= turn:
                before[n] = g.save_state()
            p = advance(g, s, route.get(n, CENTER), held)
            if n == turn:
                assert last["speed"] < 0 < p["speed"] and p["wall"] == 1188
            if n >= turn:
                baseline[n] = physical(p)
                assert p["yaw"] == -4196 and p["speed"] > 0
                assert p["action"] == ("freefall" if n == drop else "decelerating")
                if n == turn or n >= drop - 1 or p["pushes"]:
                    print(held, choice, n, describe(p), p["pushes"])
            last = p
        checkpoint = g.save_state()
        # Apply each ground alternative through the drop only.
        ground = 0
        for start, state in before.items():
            for _, _, path in alternatives(CENTER):
                g.load_state(state)
                ground += 1
                for n in range(start, drop + 1):
                    pad = path[n - start] if n - start < len(path) else CENTER
                    q = advance(g, s, pad, held)
                    assert physical(q) == baseline[n], (choice, start, path, n, q)

        counts = Counter()
        walls = Counter()
        best = {}
        east = 0
        for delay, b, stick in inputs():
            g.load_state(checkpoint)
            prev = p
            pushes = set()
            counts["paths"] += 1
            for i in range(1, STEPS + 1):
                pad = CENTER if i <= delay else stick
                if i == delay + 1:
                    pad = (b, *stick[1:])
                q = advance(g, s, pad, held)
                pushes.update(q["pushes"])
                assert "air" in q["events"] and q["yaw"] == -4196
                assert not pushes.intersection((894, 1690)), (choice, delay, b, stick, i, q)
                if i == delay + 1:
                    counts[q["action"]] += 1
                if delay == 0 and stick == CENTER and b in (0, B, Z) and i in (1, 4, 10, 18):
                    print("center", b, drop + i, describe(q), q["pushes"])
                if prev["z"] < -1719 <= q["z"]:
                    if prev["y"] >= -2600:
                        east = max(east, prev["x"], q["x"])
                    key = delay, q["action"]
                    counts["cross", key] += 1
                    rec = (q["y"], prev["x"], q["x"], drop + i, stick)
                    if key not in best or rec > best[key]:
                        best[key] = rec
                prev = q
            walls.update(pushes)
            assert q["y"] < -2600
        assert (counts["paths"], counts["freefall"], counts["ground pound"], counts["dive"]) == (1040, 130, 390, 520)
        assert set(walls) == {1051, 1052}
        split = split_sticks(g, s, held, checkpoint)
        print(held, choice, "ground", ground, "air", counts, "walls", walls, "highest crossing", best, flush=True)
        print(held, choice, "eastmost endpoint of crossing starting at Y >= -2600", east,
              "split trials, max X before and after", split, flush=True)
        results.append((baseline, ground, counts, walls, best, east, split))
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    args = parser.parse_args()
    held = run(args.movie, True)
    up = run(args.movie, False)
    assert held == up
