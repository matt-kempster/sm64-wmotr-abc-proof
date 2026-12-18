"""Earlier delayed east turn from the JP floor 982 charge. No in-level edits.

The normal PSS warp follows the prepared castle approach. Kieran developed
the opening movies and nim identified T11. Pass the project opening movie.
"""
from collections import Counter
from pathlib import Path
import argparse
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_starts import begin, tick, CENTER, MOVE, UP
from controller_observe import observe

W = runpy.run_path(str(HERE.parent / "rear-walk/walk.py"))
WALK, DECEL = W["WALK"], W["E"]["DECEL"]
wrap = W["wrap"]


def study(movie):
    g, surfaces, base = begin(movie, True, "rear-aim")
    read = lambda k: g.read("gMarioState." + k)
    sticks = W["sticks"](g)
    for n in range(3607, 3610):
        tick(g, base(n), True)
    assert read("faceAngle[1]") == 26624
    root = g.save_state()

    def aim(yaw, button=0):
        rel = wrap(yaw - read("area.camera.yaw"))
        for distance in range(120):
            for sign in (1, -1):
                xy = sticks.get(wrap(rel + distance * sign))
                if xy is not None:
                    pad = (button, *xy)
                    tick(g, pad, True)
                    return pad
        raise ValueError(rel)

    # Turn east after three west walks, varying the instant that Mario
    # reaches wall 733. At 3630 aim back toward the flat lip.
    entries = {}
    for offset in range(0, 1530, 35):
        g.load_state(root)
        first = []
        for i in range(20):
            first.append(aim(26624 + offset if i == 0 else read("faceAngle[1]") + 4096))
            if read("action") != WALK:
                break
        if len(first) < 20:
            continue
        at_3629 = g.save_state()
        for a in range(2000, 5100, 38):
            g.load_state(at_3629)
            second = [aim(y) for y in (a, a, a, 3190)]
            if not -5790 < read("pos[0]") < -5680:
                continue
            at_3633 = g.save_state()
            for target in range(1096, 1161, 5):
                g.load_state(at_3633)
                last = aim(target, UP)
                if read("actionState") != 0 or surfaces.get(read("floor")) != 1783:
                    continue
                tick(g, MOVE, True)
                yaw = read("faceAngle[1]")
                if not 1096 <= yaw <= 1160 or read("action") != DECEL:
                    continue
                key = (*read("pos"), read("forwardVel"), yaw)
                entries.setdefault(key, first + second + [last, MOVE])
    print("distinct entries", len(entries), flush=True)
    assert len(entries) == 218

    counts, examples, pushes = Counter(), {}, Counter()
    for key, pads in entries.items():
        g.load_state(root)
        assert len(pads) == 3635 - 3609
        for pad in pads:
            tick(g, pad, True)
        assert (*read("pos"), read("forwardVel"), read("faceAngle[1]")) == key
        turns, trace = [], []
        assert key[3] == -353.08380126953125
        for n in range(3636, 3756):
            before = read("forwardVel")
            tick(g, CENTER, True)
            p = observe(g, surfaces)
            assert not set(p["events"]).intersection({"pair", "box", "pickup"})
            trace.append((p["action"], p["floor"], p["speed"], p["yaw"],
                          p["x"], p["y"], p["z"], p["pushes"]))
            if p["action"] != "decelerating":
                break
            if p["speed"] * before < 0:
                turns.append((n, p["wall"], p["yaw"], p["speed"], p["x"], p["z"]))
        assert turns[0][:2] == (3658, 1136)
        second = turns[1][1]
        counts[second] += 1
        pushes[second, 1063 in trace[3662-3636][-1], 1064 in trace[3662-3636][-1]] += 1
        if second not in examples or turns[0][4] > examples[second][0]:
            examples[second] = (turns[0][4], pads, key, turns, n, trace)
    print("second turn", counts, flush=True)
    assert counts == {1063: 202, 1062: 16}
    print("pushes at 3662", pushes)
    assert examples[1062][1][:-2] == examples[1063][1][:-2]
    assert examples[1062][1][-2] == (UP, -40, -112)
    assert examples[1063][1][-2] == (UP, -42, -119)
    assert [t[1] for t in examples[1062][3][:9]] == [
        1136, 1062, 1211, 1054, 1192, 1034, 1191, 1037, 1189]
    assert examples[1062][3][8][:4] == (3707, 1189, -8212, 281.08380126953125)

    for second, (_, pads, key, turns, end, trace) in examples.items():
        print("example", second, "pads from 3610", pads, "start", key, "turns", turns, "end", end)
        # A up is an independent replay of the same sticks from the warp.
        for held in (True, False):
            game, walls, reference = begin(movie, held, "rear-aim")
            for n in range(3607, end + 1):
                pad = reference(n) if n < 3610 else pads[n - 3610] if n <= 3635 else CENTER
                tick(game, pad, held)
                p = observe(game, walls)
                if n in (3635, 3658, 3662, 3663, end):
                    print(held, n, p["action"], p["floor"], p["speed"], p["yaw"],
                          p["x"], p["z"], p["pushes"])
                if n >= 3636:
                    assert (p["action"], p["floor"], p["speed"], p["yaw"],
                            p["x"], p["y"], p["z"], p["pushes"]) == trace[n-3636]
                    assert not set(p["events"]).intersection({"pair", "box", "pickup"})
                if n == 3635:
                    assert tuple(p[x] for x in ("x", "y", "z", "speed", "yaw")) == key


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    study(parser.parse_args().movie)
