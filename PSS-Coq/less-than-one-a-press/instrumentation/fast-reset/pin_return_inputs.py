"""Controller-only JP alternatives for the +281.884 return toward Rory's pin."""
from collections import Counter, defaultdict
from math import hypot
from pathlib import Path
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rory_access import cases, pairs
from controller_starts import _driver, CENTER, Z, UP, tick
from controller_observe import observe
from controller_transitions import alternatives, MOTION, WIDTH
from movement1512 import advance
from rory_arch import check_a


def summary(p):
    return (p["action"], p["floor"], round(p["x"], 5), round(p["z"], 5),
            round(p["speed"], 6), p["yaw"], round(p["vx"], 3), round(p["vz"], 3),
            int(p["first"]), int(p["request"]), p["pushes"])


def baseline(movie, held):
    name, walk, pads, arrival = next(x for x in cases() if x[0] == 'camera')
    g, s = _driver()["S"]["start"](movie, held)
    reference, checkpoints = {}, {}
    for n in range(3585, 3715):
        if 3620 <= n <= 3709:
            checkpoints[n] = g.save_state()
        p = advance(g, s, pads.get(n, CENTER), held)
        check_a(g, held)
        reference[n] = p
        if 3620 <= n <= 3629 or n >= 3702 or (n >= 3630 and p["pushes"]):
            print("original", held, n, pads.get(n, CENTER), summary(p))
    a = reference[arrival]
    assert walk == 3626 and arrival == 3707
    assert a["floor"] == 1541 and pairs(a) == 1 and a["yaw"] == -8901
    assert abs(a["speed"] - 281.883850) < 1e-5 and a["action"] == "decelerating"
    return g, s, reference, checkpoints, pads


def menu(g, s, reference, checkpoints, pads, held):
    stats = defaultdict(Counter)
    closest = {}
    actions = Counter()
    for n, state in checkpoints.items():
        group = "walk" if n <= 3625 else "cup" if n == 3626 else "travel" if n <= 3707 else "drop"
        counts = stats[group]
        for family, label, seq in alternatives(pads.get(n, CENTER)):
            g.load_state(state)
            tags = set()
            first_change = None
            for j in range(n, 3715):
                pad = seq[j-n] if j-n < len(seq) else pads.get(j, CENTER)
                p = advance(g, s, pad, held)
                if not p:
                    tags.add("exit")
                    break
                check_a(g, held)
                if j <= 3708:
                    ref = reference[j]
                    if any(p[k] != ref[k] for k in MOTION):
                        tags.add("motion")
                        if first_change is None:
                            first_change = j
                    if p["act"] != ref["act"]:
                        tags.add("action")
                    if j >= 3628 and (not p["first"] or not p["request"]):
                        tags.add("clear")
                if j >= 3709 and any(p[k] != reference[j][k] for k in MOTION):
                    tags.add("late")
                if pairs(p):
                    tags.add("pair")
                    if p["action"] == "braking":
                        tags.add("brake_pair")
                    if pairs(p) > 1:
                        tags.add("repeat")
                if p["floor"] in (1220,1541) and "air" not in p["events"]:
                    tags.add("road")
                    if p["vx"] < 0 and p["vz"] < 0:
                        tags.add("diagonal")
                speed = p["speed"]
                dist = hypot(p["x"]-1480, p["z"]+2786.16)
                if p["action"] == "braking":
                    tags.add("brake")
                    if speed > 0:
                        tags.add("positive_brake")
                    if abs(speed) >= 280:
                        tags.add("fast_brake")
                keys = []
                if p["action"] == "braking":
                    keys += ["braking"]
                    if speed > 0:
                        keys += ["positive braking"]
                if speed >= 281.5 and p["vx"] < 0 and p["vz"] < 0:
                    keys += ["diagonal fast"]
                if first_change and j <= 3707:
                    keys += ["changed motion"]
                    if "air" in p["events"]:
                        keys += ["airborne"]
                for key in keys:
                    if key not in closest or dist < closest[key][0]:
                        closest[key] = dist, n, family, label, first_change, j, summary(p)
                tags.update(set(p["events"]).intersection(("box","child","pickup")))
                if j == 3707:
                    actions[group, p["action"]] += 1
                    if p["floor"] == 1541 and p["speed"] > 281.5:
                        tags.add("fast1541")
            counts.update(tags)
            counts["trials"] += 1
        if n % 15 == 0 or 3625 <= n <= 3628:
            print("partial", held, n, dict(counts), flush=True)
    print("menu totals", held, sum(c["trials"] for c in stats.values()))
    assert sum(c["trials"] for c in stats.values()) == len(checkpoints)*WIDTH
    for key, c in stats.items():
        print("group", held, key, dict(c))
    print("actions", held, actions)
    for key, info in closest.items():
        print("nearest", held, key, info)
    print("menu complete", held, flush=True)


def braking(g, s, reference, checkpoints, pads, held):
    """Test every signed-byte stick for Z plus C-up on the last walk."""
    counts = Counter()
    nearest = {}
    angles = set()
    first = checkpoints[3626]
    for x in range(-128, 128):
        for y in range(-128, 128):
            g.load_state(first)
            for pad in [(Z | UP, x, y), CENTER]:
                tick(g, pad, held)
                check_a(g, held)
            counts["tests"] += 1
            if g.read("gMarioState.action") != 0x04000445:
                continue
            counts["braking"] += 1
            p = observe(g, s)
            assert p["action"] == "braking"
            if p["speed"] > 0:
                counts["positive"] += 1
            if p["speed"] <= -281.5:
                counts["backward_fast"] += 1
            angles.add(p["yaw"])
            # Continue each actual braking branch until the brake ends.
            for n in range(3627, 3715):
                if n != 3627:
                    p = advance(g, s, CENTER, held)
                    if not p:
                        counts["exit"] += 1
                        break
                    check_a(g, held)
                    if p["action"] != "braking":
                        counts["ended"] += 1
                        break
                if p["speed"] >= 281.5:
                    counts["positive_fast_steps"] += 1
                if p["floor"] in (1220, 1541):
                    counts["road_steps"] += 1
                k = hypot(p["x"]-1480, p["z"]+2786.16)
                if not nearest or k < nearest["distance"]:
                    nearest = dict(distance=k, raw=(x,y), sample=n, state=summary(p))
    print("Z+C-up", held, dict(counts), len(angles), min(angles), max(angles), nearest, flush=True)


def buttons(g, s, reference, checkpoints, pads, held):
    """One poll of B, Z, L, R and the four C buttons in all combinations."""
    counts = Counter()
    examples = {}
    for n in range(3627, 3708):
        for mask in range(256):
            keys = (mask & 63) | ((mask >> 6) << 13)
            for x, y in [(0, 0), (8, 0), (-47, -116), (100, 3)]:
                g.load_state(checkpoints[n])
                counts["tests"] += 1
                for j, pad in [(n, (keys, x, y)), (n+1, CENTER)]:
                    p = advance(g, s, pad, held)
                    check_a(g, held)
                    tags = []
                    if any(p[k] != reference[j][k] for k in MOTION):
                        tags.append("motion")
                    if p["act"] != reference[j]["act"]:
                        tags.append("action")
                    if not p["first"] or not p["request"]:
                        tags.append("clear")
                    if tags:
                        for tag in tags:
                            counts[tag] += 1
                            examples.setdefault(tag, (n, keys, x, y, j, summary(p)))
                        break
    print("buttons", held, dict(counts), examples, flush=True)


def explicit(g, s, reference, checkpoints, pads, held):
    """Compare the older written follow-up against the archived input."""
    g.load_state(checkpoints[3627])
    print("follow-up", held, pads[3627])
    for n in range(3627, 3715):
        p = advance(g, s, (0, 0, -120) if n == 3627 else CENTER, held)
        check_a(g, held)
        assert all(p[k] == reference[n][k] for k in (*MOTION, "act", "request", "first"))
    print("matched 3627-3714", held, flush=True)

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--menu", action="store_true")
    ap.add_argument("--braking", action="store_true")
    ap.add_argument("--buttons", action="store_true")
    args = ap.parse_args()
    for held in (True, False):
        trial = baseline(args.movie, held)
        explicit(*trial, held)
        if args.menu:
            menu(*trial, held)
        if args.braking:
            braking(*trial, held)
        if args.buttons:
            buttons(*trial, held)
