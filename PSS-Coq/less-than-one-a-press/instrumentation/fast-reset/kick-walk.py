"""Compare walking instead of the east-side second kick. See second-kick.md."""
import argparse
from collections import Counter
import math
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_starts import begin, tick, CENTER, UP, MOVE
from controller_observe import observe


def compare(movie):
    routes = runpy.run_path(str(HERE / "kick-prefix.py"))
    w = runpy.run_path(str(HERE.parent / "rear-walk/walk.py"))
    g, surfaces, _ = begin(movie, True, "rear-aim")
    prefix = routes["east"]("1189")[:32] + [(0, 79, -116), (0, 23, -27)]
    for pad in prefix:
        tick(g, pad, True)
        assert 698 not in observe(g, surfaces)["pushes"]
    root = g.save_state()  # after 3640
    sticks, wrap = w["sticks"](g), w["wrap"]
    read = lambda k: g.read("gMarioState." + k)
    entries = {}

    def aim(yaw):
        relative = wrap(yaw - read("area.camera.yaw"))
        for distance in range(60):
            for sign in (1, -1):
                xy = sticks.get(wrap(relative + distance * sign))
                if xy is not None:
                    return (0, *xy)
        raise ValueError(relative)

    def walk(targets):
        g.load_state(root)
        pads = []
        for target in targets:
            pad = aim(target)
            pads.append(pad)
            tick(g, pad, True)
        anchor = g.save_state()
        cam, h = read("area.camera.yaw"), read("faceAngle[1]")
        angles = {}
        for angle, xy in sticks.items():
            delta = wrap(angle + cam - h)
            yaw = wrap(h + max(-2048, min(2048, delta)))
            if 0 < yaw <= 2800:
                angles.setdefault(yaw, xy)
        for yaw, xy in angles.items():
            g.load_state(anchor)
            cue = (UP, *xy)
            tick(g, cue, True)
            if surfaces.get(read("floor")) != 1783 or read("actionState") != 0:
                continue
            tick(g, MOVE, True)
            if read("action") != 0x0400044A or read("faceAngle[1]") != yaw:
                continue
            key = (3642 + len(targets), *read("pos"), yaw)
            entries.setdefault(key, (pads + [cue, MOVE], read("forwardVel")))

    for a in range(5550, 6191, 12):
        walk([a, 1000])
    for a in range(1920, 2751, 16):
        walk([4500, 3000, a])
    starts = Counter(key[0] for key in entries)
    assert starts == {3644: 1218, 3645: 1147}
    print(starts, flush=True)

    best, counts = {}, Counter()
    in_band, direct = Counter(), []
    for (t, x, y, z, yaw), (pads, v) in entries.items():
        g.load_state(root)
        for pad in pads:
            tick(g, pad, True)
        p = observe(g, surfaces)
        assert [p[a] for a in ("x", "y", "z", "yaw", "speed")] == [x, y, z, yaw, v]
        flags, turns = set(), []

        def record(name, score):
            flags.add(name)
            if name not in best or score > best[name][0]:
                best[name] = (score, t, pads, yaw, n, p["wall"], p["speed"],
                              p["yaw"], p["x"], p["z"], turns.copy())

        for n in range(t + 1, t + 121):
            prev = p
            tick(g, CENTER, True)
            p = observe(g, surfaces)
            assert 903 not in p["pushes"] and "pair" not in p["events"]
            if p["action"] != "decelerating":
                record("left", abs(p["speed"]))
                break
            if p["speed"] * prev["speed"] >= 0:
                continue
            turns.append(p["wall"])
            if p["wall"] in (1190, 1189) and p["speed"] > 0:
                d = math.hypot(p["x"] - 1899.43042, p["z"] + 5802.00293)
                record("fast", p["speed"])
                record("close", -d)
                if -14592 <= p["yaw"] <= -13984:
                    record("sector", -d)
            if p["wall"] in (1037, 1038, 1034, 1033):
                record("late", abs(p["speed"]))
            if p["wall"] in (1191, 1192):
                record("1191/1192", abs(p["speed"]))
        if 1096 <= yaw <= 1160:
            in_band[tuple(turns[:2])] += 1
        if len(turns) >= 2 and turns[0] in (1135, 1136) and turns[1] in (1008, 1009):
            direct.append(yaw)
        counts.update(flags)
    print(counts)
    print("Target band", in_band, "direct", len(direct), min(direct), max(direct))
    assert in_band == {(1136, 1064): 64}
    assert (len(direct), min(direct), max(direct)) == (72, 531, 671)
    for name, score in best.items():
        print(name, score)
    assert counts["fast"] == 291 and counts["sector"] == 0
    assert best["fast"][0] == 275.1227111816406
    assert best["late"][0] == 287.1227111816406


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    compare(parser.parse_args().movie)
