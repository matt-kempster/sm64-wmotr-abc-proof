"""JP controller checks for the backward approach to Rory's corner, row 3106/18433.

Kieran's opening, normal PSS window warp following the castle setup.
Only controller inputs from the level entry. Branches restore whole checkpoints.
"""
import argparse
from collections import Counter, defaultdict
from math import hypot
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from drop_checks import plan, fields
from controller_starts import _driver, UP, Z, CENTER
from controller_transitions import MOTION, alternatives
from movement1512 import advance
from rory_arch import check_a
from rory_access import pairs

# rory_access.cpp tags seed i as i+12. Seed 3094 is this 42-poll prefix.
# The final walk stick has index (x+128)*256+(y+128) = 18433.
WALK, PADS = plan(dict(template="batch10-6917", length=42,
                       changes={3602: (0, -49, -94), 3626: (0, -56, -123)},
                       final=(-56, -127)))
STATE = (2237.83984375, -1866.3773193359375, -2022.56982421875,
         -284.689056396484375, -27107, 1541)
TURNS = [770, 779, 770, 785, 1140, 1009, 1203, 1193, 1186, 1050]
LAST = 3713


def show(p):
    return (p["action"], *fields(p), p["vx"], p["vz"], p["request"], p["first"], p["pushes"])


def replay(movie, held):
    g, surfaces = _driver()["S"]["start"](movie, held)
    ref, checkpoints, turns = {}, {}, []
    for n in range(3585, LAST + 1):
        if 3620 <= n <= 3706:
            checkpoints[n] = g.save_state()
        p = advance(g, surfaces, PADS.get(n, CENTER), held)
        check_a(g, held)
        ref[n] = p
        if n > WALK and p["speed"] * ref[n-1]["speed"] < 0:
            turns.append((n, p["wall"]))
        if n in (3626, WALK, WALK + 1) or (n >= 3629 and p["pushes"]) or n >= 3700:
            print(n, show(p))
    print("turns", held, turns, flush=True)
    assert fields(ref[3704]) == STATE
    assert [w for n, w in turns if n <= 3704] == TURNS
    return g, surfaces, ref, checkpoints


def local_menu(g, surfaces, ref, checkpoints, held):
    stats = defaultdict(Counter)
    choices = {}
    for n, checkpoint in checkpoints.items():
        group = "early" if n <= WALK else "locked" if n <= 3704 else "drop" if n == 3705 else "free"
        for family, label, pads in alternatives(PADS.get(n, CENTER)):
            g.load_state(checkpoint)
            flags = {"tests"}
            for j in range(n, LAST+1):
                pad = pads[j-n] if j-n < len(pads) else PADS.get(j, CENTER)
                p = advance(g, surfaces, pad, held)
                if not p:
                    flags.add("exit")
                    break
                check_a(g, held)
                changed = any(p[k] != ref[j][k] for k in (*MOTION, "act"))
                if changed:
                    flags.add("changed" if j <= 3705 else "later")
                if WALK+1 <= j <= 3705 and (not p["request"] or not p["first"]):
                    flags.add("clear")
                if p["action"] == "braking":
                    flags.add("brake")
                    if p["speed"] > 0:
                        flags.add("positive brake")
                if p["floor"] in (1220,1541) and "air" not in p["events"]:
                    flags.add("road")
                    if p["speed"] >= 280 and p["vx"] < 0 and p["vz"] < 0:
                        flags.add("diagonal")
                    if j == 3704 and fields(p) == STATE:
                        flags.add("source")
                    if p["action"] == "braking":
                        flags.add("road brake")
                    if changed:
                        k = hypot(p["x"]-2237.83984375, p["z"]+2022.56982421875)
                        if group not in choices or k < choices[group][0]:
                            choices[group] = (k, n, family, label, j, show(p))
                if pairs(p):
                    flags.add("pair")
            stats[group].update(flags)
    for group, counts in stats.items():
        print("menu", held, group, dict(counts), choices.get(group), flush=True)


def buttons(g, surfaces, ref, checkpoints, held):
    # One poll each, through both last road samples and the drop.
    sticks = [(0, 0), (8, 0), (-56, -127), (120, 0), (-120, 0), (0, 120)]
    for n in (3699,3701,3702,3703,3704,3705,3706):
        stats = Counter()
        actions = Counter()
        for mask in range(256):
            keys = (mask & 63) | ((mask >> 6) << 13)
            for x, y in sticks:
                g.load_state(checkpoints[n])
                p = advance(g, surfaces, (keys, x, y), held)
                check_a(g, held)
                actions[p["action"]] += 1
                stats["tests"] += 1
                if any(p[k] != ref[n][k] for k in (*MOTION, "act")):
                    stats["changed"] += 1
                if not p["request"] or not p["first"]:
                    stats["clear"] += 1
                if p["speed"] > 0:
                    stats["positive"] += 1
        print("buttons", held, n, dict(stats), actions, flush=True)


def early_brakes(g, surfaces, ref, checkpoints, held):
    """Try the last walk with Z+C-up on every stick, then keep centered."""
    counter = Counter()
    endpoints = Counter()
    angles = set()
    nearest = None
    for x in range(-128, 128):
        for y in range(-128, 128):
            g.load_state(checkpoints[WALK])
            counter["tests"] += 1
            for pad in [(Z|UP, x, y), CENTER]:
                p = advance(g, surfaces, pad, held)
                check_a(g, held)
            if p["action"] != "braking":
                continue
            counter["brake"] += 1
            if p["speed"] < -280:
                counter["fast backward"] += 1
            angles.add(p["yaw"])
            for j in range(WALK+1, LAST+1):
                if j > WALK+1:
                    p = advance(g, surfaces, CENTER, held)
                    if not p:
                        endpoints["level exit"] += 1
                        break
                    check_a(g, held)
                    if p["action"] != "braking":
                        endpoints[p["action"]] += 1
                        break
                if p["speed"] > 0:
                    counter["positive steps"] += 1
                if p["floor"] in (1220, 1541):
                    counter["road steps"] += 1
                distance = hypot(p["x"]-1480, p["z"]+2786.16)
                if nearest is None or distance < nearest[0]:
                    nearest = distance, (x, y), j, show(p)
    print("brakes", held, dict(counter), dict(endpoints),
          len(angles), min(angles), max(angles), nearest, flush=True)


def last_brake(g, surfaces, ref, checkpoints, held):
    """Change actions on the closest early-brake branch, while still fast."""
    g.load_state(checkpoints[WALK])
    forks = {}
    for n in range(WALK, 3661):
        if n >= 3650:
            forks[n] = g.save_state()
        p = advance(g, surfaces, (Z|UP, -127, -57) if n == WALK else CENTER, held)
        check_a(g, held)
        if n >= 3656:
            print("early", held, n, show(p))
    actions, stats = Counter(), Counter()
    nearest = {}
    for n, mark in forks.items():
        for family, label, seq in alternatives(CENTER):
            g.load_state(mark)
            tags = {"tests"}
            for j in range(n, LAST+1):
                pad = seq[j-n] if j-n < len(seq) else CENTER
                p = advance(g, surfaces, pad, held)
                if not p:
                    tags.add("exit")
                    break
                check_a(g, held)
                if n == 3656 and family == "Braking with B" and label == "-120" and j in (3658,3659):
                    print("B steer", held, j, show(p), hypot(p["vx"], p["vz"]))
                if n == j:
                    actions[p["action"]] += 1
                if p["floor"] in (1220, 1541) and "air" not in p["events"]:
                    tags.add("road")
                if p["speed"] >= 280:
                    tags.add("positive")
                if p["action"] == "braking" and p["speed"] > 0:
                    tags.add("positive brake")
                distance = hypot(p["x"]-1480, p["z"]+2786.16)
                keys = ["all"]
                if abs(p["speed"]) >= 280:
                    keys.append("fast")
                for k in keys:
                    if k not in nearest or distance < nearest[k][0]:
                        nearest[k] = (distance, j, n, family, label, show(p))
            stats.update(tags)
    print("late menu", held, actions, stats, nearest, flush=True)


def angles():
    """Necessary heading conditions only, never feed a simulated pose to JP."""
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "docs"))
    from charge_sites import MESH, WALLS, EXTENTS, SIN, yaw, wrap
    from wall_geometry import _f32 as f

    # Compare the travel vectors at equal magnitude, before action-specific costs.
    for v, a in ((STATE[3], STATE[4]), (-STATE[3], -24640)):
        print("velocity", v, a, [f(v*SIN[(a//16+k) % 4096]) for k in (0, 1024)])

    facing = STATE[4]
    target = set(range(-24640, -24624))
    required = [a for a in range(-32768, 32768) if wrap(2*a-facing) in target]
    normals = {i: yaw(MESH[i][0], MESH[i][2]) for i in WALLS}
    assert not set(required).intersection(normals.values())
    nearest = min(abs(wrap(2*a-facing-t)) for a in normals.values() for t in target)
    print("normal needed", required, "walls", len(normals), "closest miss", nearest)
    print("nearest walls", [(i, a, wrap(2*a-facing)) for i,a in normals.items()
                           if any(abs(wrap(2*a-facing-t)) == nearest for t in target)])

    # Restrict only the wall lists. Deliberately allow any order, repetition,
    # and angle of contact. Each ordinary reflection negates signed speed.
    for radius in (2000, 2500):
        nearby = [i for i in WALLS if all(
            EXTENTS[i][k][0]-radius <= STATE[k] <= EXTENTS[i][k][1]+radius
            for k in (0, 2))]
        axes = {normals[i] % 32768 for i in nearby}
        offsets = {a % 16384 for a in axes}
        print("normal offsets", radius, sorted(offsets))
        possible = {facing}
        for length in range(1, 136):
            possible = {wrap(2*a-y) for y in possible for a in axes}
            if length % 2 and possible & target:
                assert (len(nearby), length) == {2000: (62, 135), 2500: (112, 23)}[radius]
                # At length-2, even the largest possible positive correction
                # cannot enter the target interval modulo 32768. The negative
                # corrections are smaller still in absolute value.
                assert (length-1)*max(offsets) < min((t+facing) % 32768 for t in target)
                print("square", radius, len(nearby), sorted(axes),
                      "first odd length", length, sorted(possible & target))
                break
        else:
            raise AssertionError("no angular match")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--menu", action="store_true")
    ap.add_argument("--buttons", action="store_true")
    ap.add_argument("--brakes", action="store_true")
    ap.add_argument("--last-brake", action="store_true")
    ap.add_argument("--angles", action="store_true")
    args = ap.parse_args()
    if args.angles:
        angles()
    for held in (True, False):
        trial = replay(args.movie, held)
        if args.menu:
            local_menu(*trial, held)
        if args.buttons:
            buttons(*trial, held)
        if args.last_brake:
            last_brake(*trial, held)
        if args.brakes:
            early_brakes(*trial, held)
