"""Find the last controller steering opportunity on the JP +19402 branch.

Run from the workspace root with the Wafel interpreter and the fast44 movie.
Kieran supplied the opening. nim found T11. Restore controller checkpoints only.
"""
import argparse
import runpy
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from launch1184 import CENTER, UP, MOVE, B, Z, _driver, advance, alternatives, MOTION

cases = runpy.run_path(str(HERE / "after-drop1191.py"))["cases"]


def tests(baseline, cu, drop):
    # Every starting poll in the locked interval. Truncate at the drop.
    for t in range(cu + 1, drop + 1):
        for name, sub, seq in alternatives(baseline.get(t, CENTER)):
            yield "local", t, name + " " + sub, seq[:drop - t + 1]
    # Also test long runs, to catch delayed changes. Replay all 73 updates.
    for mask in (0, UP, B, B | UP, Z, Z | UP, B | Z, B | Z | UP, 1, 2, 16, 32):
        for x, y in ((0, 0), (7, 0), (8, 0), (0, 127), (0, -128), (-128, 0), (127, 0)):
            yield "long", cu + 1, str((mask, x, y)), [(mask, x, y)] * (drop - cu)


def check(g, s, held, row, drop, pads):
    cu = drop - 73
    assert pads[cu][0] == UP
    snaps, trace = {}, {}
    for t in range(3585, drop + 1):
        if t >= cu:
            snaps[t] = g.save_state()
        p = advance(g, s, pads.get(t, CENTER), held)
        trace[t] = p
        if t == cu:
            assert p["yaw"] == -7866 and p["request"] and not p["first"]
        if cu < t <= drop:
            assert p["request"] and p["first"]
            assert p["action"] == ("decelerating" if t < drop else "freefall")
    assert p["yaw"] == 19402 and p["speed"] > 0
    print("start/drop", held, row, cu, trace[cu]["speed"], drop, p["speed"], flush=True)
    counts = {"local": Counter(), "long": Counter()}
    for group, t, name, seq in tests(pads, cu, drop):
        flags = {"tests"}
        g.load_state(snaps[t])
        for i, pad in enumerate(seq, t):
            q = advance(g, s, pad, held)
            counts[group]["updates"] += 1
            if q is None:
                flags.add("exit")
                break
            if any(q[k] != trace[i][k] for k in MOTION + ("wall",)):
                flags.add("motion")
            for k in ("request", "first", "action", "yaw", "cam", "neutral"):
                if q[k] != trace[i][k]:
                    flags.add(k)
        if flags - {"tests", "cam", "neutral"} and not counts[group]["changes"]:
            print("difference", row, held, group, t, name, flags, flush=True)
        if flags - {"tests", "cam", "neutral"}:
            flags.add("changes")
        counts[group].update(flags)
    print(held, row, counts, flush=True)
    return counts


def sticks(g, s, held, pads):
    # For each full 8-bit pair at sample 3626, retain one representative per
    # observed physical result of the first walk. This is not state merging.
    from controller_starts import tick
    for t in range(3585, 3626):
        p = advance(g, s, pads[t], held)
    snap = g.save_state()
    starts = {}
    for x in range(-128, 128):
        for y in range(-128, 128):
            g.load_state(snap)
            tick(g, (UP, x, y), held)
            key = tuple(g.read("gMarioState." + k) for k in
                        ("action", "faceAngle[1]", "forwardVel", "pos[0]", "pos[1]", "pos[2]"))
            starts.setdefault(key, (x, y))
    print("distinct", held, len(starts), Counter(k[0] for k in starts), flush=True)
    # Include the original raw inputs and the nearby two-unit change.
    selected = sorted(set(starts.values()) | {(-72, -125), (-70, -125)})
    counts, best, samples = Counter(), {}, []
    for x, y in selected:
        g.load_state(snap)
        flags = set()
        last = 0
        turns = []
        for t in range(3626, 3721):
            pad = (UP, x, y) if t == 3626 else MOVE if t == 3627 else CENTER
            p = advance(g, s, pad, held)
            if p is None:
                break
            if t == 3626:
                h = p["yaw"]
            if p["speed"] * last < 0:
                turns.append(p["wall"])
            last = p["speed"]
            if p["events"]:
                flags.update(p["events"])
            if abs(last) < 250:
                break
            def mark(label):
                flags.add(label)
                r = (abs(last), h, x, y, t, round(p["x"], 3), round(p["z"], 3),
                     p["speed"], p["yaw"], p["floor"], turns.copy())
                if label not in best or r[0] > best[label][0]:
                    best[label] = r
                if (x, y) == (-70, -125):
                    samples.append((label, r))
            if p["wall"] == 1201 and p["yaw"] == 19402:
                mark("1201+19402")
            if "air" in p["events"] and p["x"] > 0 and p["z"] < -5000:
                mark("late air")
                if p["vx"] < 0:
                    mark("late west air")
            if p["wall"] == 1191 and p["vx"] < 0:
                mark("west1191")
            if p["floor"] == 1509 and p["vx"] < 0:
                mark("west1509")
                if 1184 in turns:
                    mark("via1184")
        counts.update(flags)
    print("sweep", held, len(selected), counts, best, samples, flush=True)


def buttons(g, s, held, row, drop, pads):
    cu = drop - 73
    for t in range(3585, cu - 1):
        advance(g, s, pads[t], held)
    before = g.save_state()
    advance(g, s, pads[cu - 1], held)
    snap = g.save_state()
    out = Counter()
    for b in range(256):
        mask = (b & 63) | ((b & 192) << 7)
        g.load_state(snap)
        seq = [(mask, *pads[cu][1:]), MOVE] + [CENTER] * 6
        trace = [advance(g, s, pad, held) for pad in seq]
        # Identify identical action and motion histories across all 8 polls.
        out[tuple((p["action"], p["yaw"], p["speed"], p["x"], p["y"], p["z"],
                   p["vx"], p["vy"], p["vz"], p["floor"], tuple(p["pushes"]))
                  for p in trace)] += 1
    print("masks", held, row, len(out), [(n, tr[0][:3], tr[1][:3], tr[-1][:3])
                                          for tr, n in out.items()], flush=True)
    if row != 103553:
        return
    prev, aim = pads[cu - 1][1:], pads[cu][1:]
    for label, seq in [
            ("early", [(UP, *prev), (0, *aim), MOVE]),
            ("normal", [(0, *prev), (UP, *aim), MOVE]),
            ("late", [(0, *prev), (0, *aim), (UP, *MOVE[1:])]),
            ("B", [(0, *prev), (B | UP, *aim), MOVE]),
            ("Z", [(0, *prev), (Z | UP, *aim), MOVE]),
            ("7", [(0, *prev), (UP, 7, 0), MOVE]),
            ("8", [(0, *prev), (UP, 8, 0), MOVE]),
            ("brake left", [(0, *prev), (Z | UP, *aim), CENTER, (B, -120, 0)]),
            ("brake right", [(0, *prev), (Z | UP, *aim), CENTER, (B, 120, 0)]),
            ("slide left", [(0, *prev), (0, *aim), (UP, *MOVE[1:]), (0, -120, 0)]),
            ("slide right", [(0, *prev), (0, *aim), (UP, *MOVE[1:]), (0, 120, 0)])]:
        g.load_state(before)
        trace = [advance(g, s, pad, held) for pad in seq + [CENTER] * (9 - len(seq))]
        print("timing", held, label, [(p["action"], p["yaw"], round(p["speed"], 3),
                                      round(p["vx"], 3), round(p["vz"], 3))
                                     for p in trace], flush=True)


def picks(g, s, held, pads):
    # No archived banks are needed here. Only the raw stick on 3626 varies.
    for t in range(3585, 3626):
        advance(g, s, pads[t], held)
    snap = g.save_state()
    for stick, initial, checkpoints in [
            ((-72, -125), -7866, {3687: (1201, 1476, 19402), 3699: (None, 1653, 19402)}),
            ((-70, -125), -7733, {3705: (1191, 1501, 26785), 3716: (None, 1509, 23343)}),
            ((-71, -127), -7725, {3715: (None, 1509, 23351)}),
            ((-65, -128), -7281, {3693: (1191, 1501, -885)}),
            ((-42, -128), -5575, {3690: (1190, 1507, -6647), 3692: (None, 1509, -6647),
                                  3693: (1042, 1515, -11561), 3696: (1189, 1507, -10089)})]:
        g.load_state(snap)
        for t in range(3626, 3721):
            pad = (UP, *stick) if t == 3626 else MOVE if t == 3627 else CENTER
            p = advance(g, s, pad, held)
            assert p and {"pair", "box", "child", "pickup"}.isdisjoint(p["events"])
            if t == 3626:
                assert p["yaw"] == initial
            if t in checkpoints:
                print("pick", held, stick, t, p["action"], p["wall"], p["floor"],
                      p["x"], p["z"], p["speed"], p["yaw"], p["vx"], flush=True)
                assert (p["wall"], p["floor"], p["yaw"]) == checkpoints[t]
                assert abs(abs(p["speed"]) - (361.171204 - (t - 3626))) < .001
                if p["floor"] == 1509:
                    assert p["vx"] < 0


def brake(g, s, held):
    # Keep 1456's aim but add Z on the last walk. Probe the long brake on 779.
    table = runpy.run_path(str(HERE / "turn-drop1191.py"))["PADS"]
    numbers = iter(map(int, table[(5, 1456, 34877, 3696)].split()))
    pads = dict(enumerate(zip(numbers, numbers, numbers), 3585))
    assert pads[3634] == (UP, 8, -67)
    pads[3634] = (Z | UP, 8, -67)
    saves = {}
    for t in range(3585, 3659):
        if t >= 3636:
            saves[t] = g.save_state()
        p = advance(g, s, pads.get(t, CENTER), held)
        if t >= 3635:
            assert p["action"] == ("braking" if t < 3658 else "braking stop")
            if t in (3635, 3640, 3653, 3657, 3658):
                print("brake", held, t, p["speed"], p["yaw"], p["floor"], p["wall"])
    counts = Counter()
    for t, state in saves.items():
        for name, sub, seq in alternatives(CENTER):
            g.load_state(state)
            line = [advance(g, s, pad, held) for pad in seq + [CENTER] * (7 - len(seq))]
            flags = {"tests"}
            changed = [i for i, p in enumerate(line[:6]) if p["yaw"] != 5117 and abs(p["speed"]) > 300]
            if changed:
                flags.add("turned")
                if any(abs(line[i + 1]["speed"]) > 300 for i in changed):
                    flags.add("kept")
            if any("air" in p["events"] and abs(p["speed"]) > 300 for p in line):
                flags.add("air")
            if ("kept" in flags or "air" in flags) and counts["kept"] + counts["air"] < 3:
                print(held, t, name, sub, [(p["action"], p["yaw"], p["speed"]) for p in line])
            counts.update(flags)
    print(held, counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sticks", action="store_true")
    mode.add_argument("--buttons", action="store_true")
    mode.add_argument("--picks", action="store_true")
    mode.add_argument("--brake", action="store_true")
    args = parser.parse_args()
    for held in (True, False):
        g, s = _driver()["S"]["start"](args.movie, held)
        base = g.save_state()
        if args.brake:
            brake(g, s, held)
            continue
        if args.sticks or args.picks:
            replay = sticks if args.sticks else picks
            replay(g, s, held, next(cases(False))[2])
            continue
        totals = {"local": Counter(), "long": Counter()}
        for row, drop, pads in cases(True):
            g.load_state(base)
            if args.buttons:
                buttons(g, s, held, row, drop, pads)
                continue
            result = check(g, s, held, row, drop, pads)
            for k, v in result.items():
                totals[k].update(v)
        if not args.buttons:
            print("total", held, totals, flush=True)


if __name__ == "__main__":
    main()
