"""JP controller search for the lower bend, from the ordinary PSS warp."""
import argparse
from collections import Counter
from math import hypot
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_observe import observe
from controller_starts import B, UP, Z, tick, begin
from controller_transitions import alternatives, MOTION
from rory_arch import archpad, charged, check_a, compact
from rory_landing import steer

X, Y, Z0 = -1910.282593, -3095.611816, -4100.054688
VOID = (1652, 1653, None)
GOAL = (1458, 1466, 1467)
EXAMPLE = (UP, -53, -112)


def advance(g, s, pad, held):
    tick(g, pad, held)
    check_a(g, held)
    return observe(g, s)


def paired(g):
    # Two consecutive walls in observe().pushes can belong to different
    # queries. Check that the first logged push ends where the next begins.
    logs = [e for e in g.frame_log() if e["type"] == "FLT_WALL_PUSH"
            and e["surface"] + 683 in (1155, 1195)]
    return any(a["surface"] != b["surface"] and a["to"] == b["from"]
               for a, b in zip(logs, logs[1:]))


def entry(g, s, held, release):
    # The game is right before poll 513 of the arch walk. Compare braking
    # immediately after a walking turn and after one more walking poll.
    start = g.save_state()
    for last in (513, 514):
        stats, walls = Counter(), Counter()
        angles = set()
        for yaw in range(-25920, -25100, 8):
            g.load_state(start)
            if last == 514:
                advance(g, s, archpad(513), held)
            pad = steer(yaw, g.read("gMarioState.area.camera.yaw"))
            p = advance(g, s, pad, held)
            if not -25856 <= p["yaw"] <= -25169:
                continue
            stats["walks"] += 1
            angles.add(p["yaw"])
            first_wall = None
            for n in range(last+1, last+61):
                p = advance(g, s, (UP, 0, 0), held and not release)
                if n == last+1:
                    stats["start " + p["action"]] += 1
                if p["pushes"] and first_wall is None:
                    first_wall = p["pushes"][0]
                    walls[first_wall] += 1
                if p["floor"] in VOID:
                    stats["unsupported"] += 1
                    stats["first unsupported " + str(n)] += 1
                    break
                if p["action"] != "braking":
                    stats["stop " + p["action"]] += 1
                    break
            else:
                stats["continued"] += 1
        print("entry", last, len(angles), stats, walls, flush=True)
        assert stats["start braking"] == stats["unsupported"] == (94 if last == 513 else 52)
        assert stats["walks"] == (94 if last == 513 else 89)
        assert walls == ({} if last == 513 else {1692: 15})


def screen(g, s, base):
    # Broad survey only on the inherited-A history. Duplicates are retained.
    root = g.save_state()
    for buttons in (UP, UP|Z, UP|B, 0):
        stats, close, best = Counter(), Counter(), {}
        step = 1 if buttons == UP else 4
        for x in range(-76, -39, step):
            for y in range(-128, -60, step):
                g.load_state(root)
                pad = buttons, x, y
                stats["branches"] += 1
                for n in range(3626, 3691):
                    tick(g, pad if n == 3626 else base(n), True)
                    floor = s.get(g.read("gMarioState.floor"))
                    if floor in VOID:
                        stats["unsupported"] += 1
                        break
                    if n < 3650:
                        continue
                    px, py, pz = g.read("gMarioState.pos")
                    d = hypot(px-X, pz-Z0)
                    if d > 200 or abs(py-Y) > 120:
                        continue
                    p = observe(g, s)
                    if "air" in p["events"] or abs(py-p["floorHeight"]) > .1:
                        continue
                    check_a(g, True)
                    close[p["action"]] += 1
                    tags = ["near"]
                    if floor in GOAL:
                        tags.append(str(floor))
                    if 1155 in p["pushes"] and 1195 in p["pushes"]:
                        tags.append("both")
                        if paired(g):
                            tags.append("same query")
                    if p["speed"] > 190 and -25856 <= p["yaw"] <= -25169:
                        tags.append("positive heading")
                    if p["speed"] < -190 and 6912 <= p["yaw"] <= 7599:
                        tags.append("reverse heading")
                    for key in tags:
                        stats[key] += 1
                        if key not in best or d < best[key][0]:
                            best[key] = d, n, pad, compact(p)
        print("screen", buttons, stats, close, best, flush=True)
        if buttons == UP:
            assert close == {"decelerating": 190}
            assert (stats["1466"], stats["1467"], stats["both"]) == (108, 68, 42)
            assert stats["same query"] == 0 and abs(best["near"][0]-43.013232) < .0001
        else:
            assert not close



def replay(g, s, base, held, release):
    # Try alternate actions before meeting 1155 and 1195, on the contact
    # update itself, and directly afterwards.
    root = g.save_state()
    current = held and not release
    checkpoints, original = {}, {}
    for n in range(3626, 3679):
        if n >= 3669:
            checkpoints[n] = g.save_state()
        p = advance(g, s, EXAMPLE if n == 3626 else base(n), current)
        assert p["floor"] not in VOID
        original[n] = p
        if n in (3626, 3673, 3674, 3675):
            print("return", n, compact(p), p["first"], p["request"])
        if n == 3674:
            assert (p["floor"], p["action"], p["speed"], p["yaw"]) == (
                1466, "decelerating", -312.83734130859375, -7374)
            assert p["pushes"] == [1157]*5 + [1155,1195] and not paired(g)
            hits = [e for e in g.frame_log() if e["type"] == "FLT_WALL_PUSH"]
            print("two probes", [(e["surface"]+683,e["from"],e["to"]) for e in hits[-2:]])
            assert hits[-1]["from"][1] != hits[-2]["from"][1]
    stats = Counter()
    for start in range(3669, 3676):
        for _, _, seq in alternatives(base(start)):
            g.load_state(checkpoints[start])
            changed = set()
            for n in range(start, start+4):
                pad = seq[n-start] if n-start < len(seq) else base(n)
                q = advance(g, s, pad, current)
                if q["floor"] in VOID:
                    changed.add("unsupported")
                    break
                if q["action"] != original[n]["action"]:
                    changed.add("action")
                if any(q[k] != original[n][k] for k in MOTION):
                    changed.add("motion")
                if q["action"] == "braking":
                    changed.add("braking")
            stats["trials"] += 1
            stats.update(changed)
    print("comparisons", stats)
    assert stats == {"trials": 210}
    g.load_state(root)
    for n in range(3626, 3633):
        p = advance(g, s, (UP|Z, *EXAMPLE[1:]) if n == 3626 else base(n), current)
        if n in (3627, 3631, 3632):
            print("early brake", n, compact(p))
    assert p["action"] == "braking stop" and p["speed"] == 0 and 770 in p["pushes"]


def run(movie, broad):
    for held in (True, False):
        g, s, base = begin(movie, held, "approach-1191")
        root = g.save_state()
        for release in ([False, True] if held else [False]):
            g.load_state(root)
            print("return A held, release at 3626", held, release)
            replay(g, s, base, held, release)
            if broad and held and not release:
                # Restore the exact controller prefix before the survey.
                g.load_state(root)
                screen(g, s, base)
        g, s = charged(movie, held, 513)
        for release in ([False, True] if held else [False]):
            print("entry A held, release at C-up", held, release)
            start = g.save_state()
            entry(g, s, held, release)
            g.load_state(start)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--broad", action="store_true")
    args = ap.parse_args()
    run(args.movie, args.broad)
