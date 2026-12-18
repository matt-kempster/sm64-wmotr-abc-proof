"""Replay second jump kicks and post-landing turns from the JP lip checkpoint.

Run with the local fast44 movie as argument. --survey adds the finite tests.
Kieran supplied the original recordings. nim identified T11. All continuations
here use only pads from the normal slide warp following the castle setup.
"""
import argparse
from pathlib import Path
import sys

# The local embedded Wafel interpreter omits the script directory.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import begin, tick, B, Z, UP, CENTER
from controller_observe import observe

# Start at 3638. The second kick begins one update later except on direct.
ZERO = [(0, 19, -30), (B, -120, 0), (0, -51, 97)] + [(0, -52, 97)] * 7 + [(0, -53, 97)] * 2
WEST = [(0, 14, -18), (B, -120, 0)] + [(0, -36, 108)] * 10
FLAT = [CENTER] * 3
WALK = [(0, -120, 0)] * 3
MOVE = (0, 0, -120)
LINES = {
    "zero": ZERO + FLAT + [(UP, 17, -30), MOVE],
    "west": WEST + FLAT + WALK + [(UP, -120, 0), MOVE],
    "match": WEST[:-1] + [(0, -23, 107)] + FLAT + WALK + [(UP, -54, -126), MOVE],
    "direct": [(B | UP, 10, -18)] + [CENTER] * 4,
}


def check(movie, held, sweep):
    g, surfaces, _ = begin(movie, held, "lip-landing")
    root = g.save_state()
    for name, pads in LINES.items():
        g.load_state(root)
        mouth = 3637 + len(pads)
        rows = {}
        turns = []
        for n in range(3638, 3793):
            tick(g, pads[n-3638] if n <= mouth else CENTER, held)
            row = rows[n] = observe(g, surfaces)
            assert not {"pair", "box", "child", "pickup"}.intersection(row["events"])
            turn = n > mouth and row["pushes"] and rows[n-1]["speed"] * row["speed"] < 0
            if turn:
                turns.append((n, row["pushes"][-1], row["yaw"]))
            if n in (3638, 3639, 3649, 3652, mouth-1, mouth, 3722, 3735) or (
                    n > mouth and row["action"] == "freefall"):
                print(name, held, n, row["action"], row["floor"], row["speed"],
                      row["yaw"], row["x"], row["y"], row["z"], row["pushes"])
            if n >= mouth and (name == "direct" or not held or row["action"] != "decelerating"):
                break
        if not held:
            assert rows[3638]["action"] == "move punching"
            if name != "direct":
                assert rows[3639]["action"] == "walking"
            continue
        if name == "direct":
            assert rows[3638]["action"] == "jump kick" and rows[3638]["floor"] == 778
            assert rows[3640]["action"] == "freefall land" and rows[3640]["floor"] == 778
            assert rows[3642]["action"] == "butt slide" and abs(rows[3642]["speed"]) < 100
            continue
        print(name, "turns", turns)
        assert all(rows[n]["action"] == "jump kick" for n in range(3639, 3649))
        assert all(rows[n]["action"] == "freefall land" and rows[n]["floor"] == 1790
                   and rows[n]["speed"] == rows[3649]["speed"] for n in range(3649, 3653))
        assert all(rows[n]["action"] == "walking" for n in range(3653, mouth))
        assert 773 in rows[mouth-1]["pushes"] and rows[mouth-1]["request"]
        assert not rows[mouth-1]["first"] and rows[mouth]["first"]
        assert rows[mouth]["floor"] == 778 and rows[mouth]["action"] == "decelerating"
        assert rows[mouth]["yaw"] == rows[mouth-1]["yaw"]
        assert (rows[mouth]["speed"], rows[mouth]["yaw"]) == {
            "zero": (-343.4787292480469, -802),
            "west": (-340.1447448730469, -7242),
            "match": (-340.15411376953125, -7150),
        }[name]
        if name == "zero":
            assert [wall for _, wall, _ in turns] == [1136, 1007, 1203, 1018, 1198, 1027, 1194]
            assert rows[3733]["action"] == "freefall"
        else:
            assert rows[3792]["action"] == "freefall"
            assert turns[-2:] == ([(3722, 1202, 19808), (3735, 1191, -32078)] if name == "match"
                                  else [(3722, 1201, 19900), (3735, 1191, -32170)])
    if held and sweep:
        survey(g, surfaces, root)


def survey(g, surfaces, root):
    """Finite screens on the post-kick stick and the timing of the walk."""
    from collections import Counter
    from itertools import product
    axes = [*range(-128, 128, 16), 127]
    r = lambda key: g.read("gMarioState." + key)

    def replay(pads):
        g.load_state(root)
        for p in pads:
            tick(g, p, True)
        return g.save_state()

    direct = replay(LINES["direct"][:1])
    for b in (0, UP, B, Z):
        counts = Counter()
        top = 0
        for x, y in product(axes, repeat=2):
            g.load_state(direct)
            history = []
            for n in range(3639, 3643):
                tick(g, (b, x, y), True)
                history.append((hex(r("action")), surfaces.get(r("floor"))))
            counts[tuple(history)] += 1
            top = max(top, abs(r("forwardVel")))
        print("direct", b, sum(counts.values()), top, counts)

    launch = replay(WEST[:2])
    landings = Counter()
    speeds, xs = [], []
    for x, y in product(axes, repeat=2):
        g.load_state(launch)
        for _ in range(10):
            tick(g, (0, x, y), True)
        landings[hex(r("action")), surfaces.get(r("floor")), r("faceAngle[1]")] += 1
        speeds.append(r("forwardVel"))
        xs.append(r("pos")[0])
    print("west", landings, "v", min(speeds), max(speeds), "x", min(xs), max(xs))

    # Take one representative per predicted final walking heading. This
    # checks a selected set of sticks, not all button or camera histories.
    import runpy
    aim = runpy.run_path(str(Path(__file__).with_name("aim-control.py")))
    wrap = aim["wrap"]
    for name in ("zero", "west"):
        point = replay(LINES[name][:-2])
        h, cam = r("faceAngle[1]"), r("area.camera.yaw")
        choices = {}
        for angle, xy in aim["W"]["sticks"](g).items():
            delta = wrap(angle + cam - h)
            choices.setdefault(wrap(h + max(-2048, min(2048, delta))), xy)
        passed = []
        for predicted, xy in choices.items():
            if predicted > 0:
                continue
            g.load_state(point)
            tick(g, (UP, *xy), True)
            walk = r("faceAngle[1]")
            tick(g, MOVE, True)
            if (r("action") == 0x0400044A and r("faceAngle[1]") == walk
                    and r("pos")[2] < 4067 and r("pos")[1] > -4600):
                passed.append(walk)
        print(name, "representative preserved facings", len(set(passed)), min(passed), max(passed))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--survey", action="store_true")
    args = parser.parse_args()
    for keep in (True, False):
        check(args.movie, keep, args.survey)
