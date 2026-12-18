"""JP negative-speed dive, one steered slide update, then backward rollout.

All paths take the floor 982 charge through the ordinary PSS window warp.
The two A histories are fixed before entry. No in-stage state is assigned.
"""
import argparse
from collections import Counter
from itertools import product
from math import hypot
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from air1026 import DIRECT
from controller_starts import B, UP, CENTER, MOVE, tick, _driver
from controller_transitions import alternatives, WIDTH
from movement1512 import advance

AIM = (-124, 18)
WALK = [(-100, -7), (-99, -13), (-96, -28), (-87, -50),
        (-81, -58), (-75, -66), (-111, -123)]
WINDOWS = (3601, 3602, 3603, 3604, 3605, 3606, 3619, 3620, 3621, 3626, 3627, 3628)
EVENTS = {"pair", "box", "child", "pickup"}


def schedule(second=3605, steer=AIM):
    path = {t: DIRECT[t] for t in range(3585, 3602)}
    for t in range(3602, 3621):
        path[t] = (B if t in (3602, second) else 0, 0, 127)
    if steer is not None:
        assert second == 3605
        path[3604] = (0, *steer)
    for t, xy in enumerate(WALK, 3621):
        path[t] = (0, *xy)
    path[3628] = (B | UP, 0, -120)
    path[3629] = MOVE
    return path


def summary(t, p, prev):
    return [t, p["action"], p["yaw"], p["floor"], p["wall"],
            *[round(p[k], 6) for k in ("x", "y", "z", "speed", "vy")],
            round(hypot(p["x"]-prev["x"], p["z"]-prev["z"]), 6)]


def timing(g, s, root, held):
    for second in (3604, 3605, 3606, None):
        g.load_state(root)
        path = schedule(second, None)
        for t in range(3601, 3607):
            p = advance(g, s, path[t], held)
            if t == 3603:
                assert p["action"] == "dive slide"
            if t == second or (second is None and t == 3605):
                if second is not None:
                    assert p["action"] == "backward rollout"
                assert (abs(p["speed"]) > 306) == (second in (3604, 3605))
                print("timing", held, second, summary(t, p, prev))
            prev = p


def all_sticks(g, held, checkpoint):
    # Exhaust all slide sticks. Carry the fastest representative of each
    # facing into the next action. Other fields can differ within a group.
    best = {}
    weakest = -1e6
    read = lambda k: g.read("gMarioState."+k)
    for x, y in product(range(-128, 128), repeat=2):
        g.load_state(checkpoint)
        tick(g, (0, x, y), held)
        assert read("action") == 0x00880456  # dive slide
        offset = (read("faceAngle[1]") % 65536) - 32768
        speed = read("forwardVel")
        weakest = max(weakest, speed)
        if offset not in best or speed < best[offset][0]:
            best[offset] = (speed, x, y)

    assert (len(best), min(best), max(best)) == (101, -512, 499)
    print("all sticks", held, len(best), min(best.values()), weakest, sorted(best), flush=True)
    speeds = []
    for offset, (_, x, y) in best.items():
        g.load_state(checkpoint)
        tick(g, (0, x, y), held)
        stored = hypot(read("slideVelX"), read("slideVelZ"))
        x0, _, z0 = read("pos")
        tick(g, (B, 0, 127), held)
        assert read("action") == 0x010008AD  # backward rollout
        assert read("faceAngle[1]") % 65536 - 32768 == offset
        x1, _, z1 = read("pos")
        assert stored <= 100.001 and hypot(x1-x0, z1-z0) >= 306
        speeds.append(read("forwardVel"))
    print("representatives", held, len(best), min(speeds), max(speeds), flush=True)
    return best


def compare(g, s, states, held, path):
    counts = Counter()
    for t in WINDOWS:
        for family, name, pads in alternatives(path[t]):
            g.load_state(states[t])
            tags = set()
            for i in range(t, 3701):
                pad = pads[i-t] if i-t < len(pads) else path.get(i, CENTER)
                p = advance(g, s, pad, held)
                if p is None:
                    break
                tags.update(EVENTS.intersection(p["events"]))
                if p["action"] == "backward rollout" and p["speed"] <= -306:
                    tags.add("fastRollout")
                if p["yaw"] == 20560 and abs(p["speed"]) >= 306:
                    tags.add("yawFast")
                if 1201 in p["pushes"]:
                    tags.add("push1201")
                    if p["yaw"] == 20560:
                        tags.add("targetYaw1201")
            if tags.intersection(EVENTS | {"targetYaw1201"}):
                print("inspect", held, t, family, name, sorted(tags))
            counts.update(tags)
            counts["trials"] += 1
    assert counts["trials"] == len(WINDOWS) * WIDTH
    print("alternatives", held, sorted(counts.items()), flush=True)


def replay(movie, held, grid):
    g, s = _driver()["S"]["start"](movie, held)
    path = schedule()
    for t in range(3585, 3601):
        tick(g, path[t], held)
    root = g.save_state()
    timing(g, s, root, held)
    g.load_state(root)
    states = {}
    for t in range(3601, 3701):
        if t in WINDOWS:
            states[t] = g.save_state()
        p = advance(g, s, path.get(t, CENTER), held)
        if p is None:
            break
        assert EVENTS.isdisjoint(p["events"])
        if t in (3602, 3603, 3604, 3605, 3620, 3621, 3627, 3628, 3629, 3630):
            print("line", held, summary(t, p, prev))
        if t == 3604:
            assert p["action"] == "dive slide" and p["yaw"] == -32269
        if t == 3605:
            assert p["action"] == "backward rollout" and p["yaw"] == -32269
            assert hypot(p["x"]-prev["x"], p["z"]-prev["z"]) >= 352
        if t == 3627:
            assert p["action"] == "walking" and p["yaw"] == 20560 and p["wall"] == 735
        if held and t == 3630:
            assert p["action"] == "jump kick" and p["wall"] == 737
            assert p["x"] == prev["x"] and p["z"] == prev["z"]
        prev = p
    compare(g, s, states, held, path)
    if grid:
        return all_sticks(g, held, states[3604])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("movie", type=Path)
    parser.add_argument("--grid", action="store_true", help="also sweep all sticks at 3604")
    args = parser.parse_args()
    held = replay(args.movie, True, args.grid)
    released = replay(args.movie, False, args.grid)
    if args.grid:
        assert held == released
