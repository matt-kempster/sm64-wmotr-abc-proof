"""Try to steer into air from seven JP braking entries, with and without A held."""
import argparse
import runpy
import sys
from collections import Counter
from math import sin, cos, tau
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from launch1184 import CENTER, UP, MOVE, B, Z, _driver, advance

PADS = runpy.run_path(str(HERE / "turn-drop1191.py"))["PADS"]


def sticks(n):
    return [(round(120 * sin(i * tau / n)), round(120 * cos(i * tau / n))) for i in range(n)]


def menu(g, s, root, held, detailed):
    totals = Counter()
    high = {}
    for key, src in PADS.items():
        row = key[1]
        if detailed and row != 1456:
            continue
        numbers = iter(map(int, src.split()))
        pads = dict(enumerate(zip(numbers, numbers, numbers), 3585))
        cu = max(pads) - 1
        g.load_state(root)
        snaps = {}
        for t in range(3585, cu + 1):
            if t >= cu - (0 if detailed else 6):
                snaps[t] = g.save_state()
            advance(g, s, pads[t], held)
        stats = Counter()
        for start, snap in snaps.items():
            for xy in sticks(64 if detailed else 32) + [pads[start][1:]]:
                g.load_state(snap)
                stats["entry"] += 1
                states = []
                left = False
                for t in range(start, start + 68):
                    before = g.save_state() if t >= start + 2 else None
                    pad = (UP | Z, *xy) if t == start else MOVE if t == start + 1 else CENTER
                    p = advance(g, s, pad, held)
                    if not p:
                        break
                    if t >= start + 2 and not left and prev["action"] == "braking":
                        states.append((before, t, prev["yaw"]))
                    if not left and abs(p["speed"]) <= 300:
                        break
                    if not left and "air" in p["events"]:
                        left = True
                        stats["free"] += 1
                        record(high, "free", row, start, xy, t, p)
                    if left and "air" not in p["events"]:
                        stats["land"] += 1
                        record(high, "land", row, start, xy, t, p)
                        break
                    prev = p
                # On the longer 1456 brake, cover every high-speed braking poll.
                # Otherwise focus on the last braking poll before the edge or stop.
                for state, t, yaw in states if detailed else states[-1:]:
                    for steer in [*sticks(16 if detailed else 8), (0, 0)]:
                        g.load_state(state)
                        stats["B"] += 1
                        q = advance(g, s, (B, *steer), held)
                        r = advance(g, s, CENTER, held)
                        if abs(q["speed"]) <= 300:
                            continue
                        turned = q["yaw"] != yaw
                        if turned:
                            stats["turn"] += 1
                            if abs(r["speed"]) > 300:
                                stats["keep"] += 1
                                record(high, "keep", row, start, xy, t, q, steer)
                        if "air" in q["events"]:
                            stats["B-air"] += 1
                            if turned:
                                stats["turn-air"] += 1
                            record(high, "B-air", row, start, xy, t, q, steer)
                            for i in range(1, 51):
                                if i != 1:
                                    r = advance(g, s, CENTER, held)
                                if not r:
                                    break
                                if "air" not in r["events"]:
                                    stats["B-land"] += 1
                                    if abs(r["speed"]) > 300:
                                        stats["B-land300"] += 1
                                    record(high, "B-land", row, start, xy, t + i, r, steer, t)
                                    break
        totals.update(stats)
        print(held, row, stats, flush=True)
    print(held, totals, high, flush=True)


def record(high, label, row, start, xy, t, p, steer=None, B_at=None):
    key = (abs(p["speed"]), row, start, xy, t, p["action"], p["speed"], p["yaw"],
           round(p["x"], 3), round(p["z"], 3), p["floor"], steer, B_at)
    if label not in high or key[0] > high[label][0]:
        high[label] = key


def kick(g, s, held):
    numbers = iter(map(int, PADS[(5, 1456, 34877, 3696)].split()))
    pads = dict(enumerate(zip(numbers, numbers, numbers), 3585))
    for t in range(3585, 3628):
        advance(g, s, pads[t], held)
    snap = g.save_state()
    for b in (False, True):
        g.load_state(snap)
        for t in range(3628, 3644):
            pad = {3628: (UP | Z, 120, 0), 3629: MOVE,
                   3630: (B, -120, 0) if b else CENTER}.get(t, CENTER)
            p = advance(g, s, pad, held)
            if t == 3630 and b:
                assert p["action"] == ("jump kick" if held else "move punching")
            if t == 3631 and not b:
                assert p["action"] == "freefall" and abs(p["speed"] + 346.659607) < .001
            if held and b and t >= 3640:
                assert p["action"] == "freefall land" and p["yaw"] == -4353
                assert p["floor"] == 1787 and abs(p["speed"] + 322.122131) < .001
            if t in (3630, 3631, 3640, 3643):
                print(held, b, t, p["action"], p["speed"], p["yaw"], p["floor"], p["x"], p["z"])
        if not b or not held:
            continue
        land = g.save_state()
        directions = []
        counts = Counter()
        for xy in sticks(64) + [(0, 0)]:
            g.load_state(land)
            p = advance(g, s, (0, *xy), held)
            if xy == (120, 0):
                assert p["action"] == "freefall" and p["yaw"] == -2305
                assert abs(p["speed"] + 321.022125) < .001
            counts[p["action"]] += 1
            if p["action"] != "freefall":
                continue
            directions.append(p["yaw"])
            for t in range(3644, 3721):
                if t != 3644:
                    p = advance(g, s, CENTER, held)
                if p is None:
                    counts["exit"] += 1
                    break
                if xy == (120, 0) and t in (3644, 3645, 3665, 3675):
                    print("release", t, p["action"], p["speed"], p["yaw"], p["x"], p["y"], p["z"])
                if t == 3645 and abs(p["speed"]) > 300:
                    counts["keep"] += 1
                if "air" not in p["events"]:
                    counts["land"] += 1
                    break
        print("release summary", counts, sorted(set(directions)))


def walking(g, s):
    root = g.save_state()
    rows = [
        ((5, 1456, 34877, 3696), 3628, (120, 0), 3630, (-120, 0), 3643),
        ((3, 8963, 29448, 3707), 3621, (-46, -111), 3624, (0, 120), 3634),
    ]
    for key, start, aim, launch, attack, last in rows:
        g.load_state(root)
        numbers = iter(map(int, PADS[key].split()))
        pads = dict(enumerate(zip(numbers, numbers, numbers), 3585))
        for t in range(3585, last + 1):
            if t < start:
                pad = pads[t]
            else:
                pad = {start: (UP | Z, *aim), start + 1: MOVE, launch: (B, *attack)}.get(t, CENTER)
            p = advance(g, s, pad, True)
        land = g.save_state()
        if last == 3634:
            assert p["floor"] == 1790 and abs(p["speed"] + 333.398193) < .001
            outcomes = Counter()
            for mask in (0, UP, B, B | UP, Z, Z | UP):
                for xy in sticks(64) + [(0, 0)]:
                    g.load_state(land)
                    p = advance(g, s, (mask, *xy), True)
                    outcomes[(p["action"], p["floor"], p["yaw"])] += 1
            print("1790", outcomes, flush=True)
            continue
        assert p["floor"] == 1787 and abs(p["speed"] + 322.122131) < .001
        entries, summary, fast = Counter(), {}, Counter()
        for xy in sticks(64):
            g.load_state(land)
            p = advance(g, s, (0, *xy), True)
            if p["action"] != "walking":
                continue
            entries[p["yaw"]] += 1
            assert (p["x"], p["z"]) == (-5178, 4168)
            for label, seq in lines(xy):
                g.load_state(land)
                stats = summary.setdefault(label, Counter())
                stats["trials"] += 1
                moved = False
                for i in range(20):
                    q = advance(g, s, seq[i] if i < len(seq) else CENTER, True)
                    if q is None or abs(q["speed"]) <= 300:
                        stats["slow"] += 1
                        break
                    if (q["x"], q["z"]) != (-5178, 4168):
                        moved = True
                    if q["floor"] in (776, 777, 778, 782):
                        stats["chute"] += 1
                        if stats["chute"] < 2:
                            print("chute", label, seq, 3644 + i, q, flush=True)
                        break
                    if q["action"] == "jump kick":
                        continue
                    if "air" in q["events"]:
                        stats["air"] += 1
                        if q["vx"] <= 0 or q["x"] <= -5178:
                            stats["west"] += 1
                        if q["action"] == "freefall":
                            stats["freefall"] += 1
                        break
                    if i == 19:
                        stats["still fast"] += 1
                        if moved:
                            stats["moved"] += 1
                        fast[(q["action"], q["x"], q["z"], q["yaw"], q["floor"])] += 1
        print("1787", entries, summary, fast, flush=True)


def lines(xy):
    first = (0, *xy)
    yield "immediate", [(UP, *xy), MOVE]
    for d in sticks(16) + [(0, 0)]:
        yield "next", [first, (UP, *d), MOVE]
        yield "later", [first, (0, *d), (UP, *d), MOVE]
        yield "walk", [first, (0, *d), (0, *d), (0, *d)]
        yield "kick", [first, (B | UP, *d), MOVE]
        yield "brake", [first, (Z | UP, *d), MOVE]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--late", action="store_true")
    mode.add_argument("--kick", action="store_true")
    mode.add_argument("--walk", action="store_true")
    args = parser.parse_args()
    for held in (True, False):
        g, s = _driver()["S"]["start"](args.movie, held)
        if args.walk:
            walking(g, s)
            break
        if args.kick:
            kick(g, s, held)
        else:
            menu(g, s, g.save_state(), held, args.late)
