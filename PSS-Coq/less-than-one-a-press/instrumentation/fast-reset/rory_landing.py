"""Test two alternatives to the prepared braking line. See docs/rory-pin.md."""
import argparse
from collections import Counter
import math
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from air_landing import air_sticks
from rory_pin import S, BRAKE, TURN, advance, air_stick, compact, initial, read_inputs

FREEFALL = 0x0100088C
CENTER = (0, 0, 0)


def backwards(g, s, root, pose):
    """Opposite facing and opposite sign, preserving initial direction of travel."""
    initial(g, root, s, (*pose[:3], -pose[3], pose[4]+32768))
    for _ in range(154):
        p = advance(g, s, (8, 0, 0), True)
        assert p["act"] == BRAKE
    print("negative hold", compact(p))
    assert p["pushes"] == [894, 1050]*4 and abs(p["speed"]+315.233276) < .00001
    checkpoint = g.save_state()
    outcomes = Counter()
    for _, x, y in [(0, -117, -49)] + list(air_sticks()):
        g.load_state(checkpoint)
        p = advance(g, s, (0x4000, x, y), True)
        outcomes[p["action"]] += 1
        if (x, y) == (-117, -49):
            print("negative release", compact(p))
    print(outcomes)
    assert outcomes == {"freefall": 8, "stomach slide": 58}


def reference_angles(g, s, root, pads):
    """Record stick intentions in the +288 replay for a different camera."""
    initial(g, root, s, TURN)
    for _ in range(151):
        advance(g, s, (8, 0, 0), True)
    targets = {}
    for t in range(154, 220):
        b, x, y = pads[t-1]
        if t == 154:
            x, y = -127, -12
        elif t == 155:
            x, y = -127, 0
        elif t <= 210:
            x, y = air_stick(g, t)
        advance(g, s, (b, x, y), True)
        assert g.read("gMarioState.intendedMag") == 32
        targets[t] = g.read("gMarioState.intendedYaw")
    return targets


def steer(angle, camera):
    a = (angle-camera)*math.pi/32768

    def raw(v):
        v = round(v*115)
        return v+(6 if v > 0 else -6 if v < 0 else 0)

    return 0, raw(math.sin(a)), raw(-math.cos(a))


def prepare(g, s, root, dx, dz):
    # All 17 x 17 starts are above the same road. Restore once before each
    # branch. The first freefall step computes horizontal motion from the pad.
    x, y, z = 2199.198797066551+dx, -1863, -2095.07897776927+dz
    initial(g, root, s, (x, y, z, 306.58091, -24368))
    floor = -(int(z)*(-.09928198903799057)+1656.4080810546875)/.9950593709945679
    assert y > floor
    for field, value in (("action", FREEFALL), ("vel[1]", -20),
                         ("floorHeight", floor), ("peakHeight", y)):
        g.write("gMarioState."+field, value)
    g.write("gCameraMovementFlags", 0)


def route(g, s, root, goals, held, dx=0, dz=0, record=None, replay=None, verbose=False):
    prepare(g, s, root, dx, dz)
    events = {}
    for t in range(150, 337):
        if replay is not None:
            pad = replay[t]
        elif t < 220:
            target = goals[t] if t >= 154 else -24368
            pad = steer(target, g.read("gMarioState.area.camera.yaw"))
        else:
            pad = (0x2000, 0, 0) if t == 220 else CENTER
        assert pad[0] == (0x2000 if t == 220 else 0)
        if record is not None:
            record[t] = pad
        p = advance(g, s, pad, held)
        if p is None:
            return "left level"
        if verbose and t in (150,151,152,153,154,194,195,210,211,220,336):
            print("landing", held, t, pad, compact(p), "gap", p["y"]-p["floorHeight"])
        if t == 153 and p["action"] != "freefall land":
            return "other landing timing"
        if t == 154 and p["action"] != "butt slide air":
            return "other launch"
        for event in {"box", "child", "pickup", "pair"}.intersection(p["events"]):
            events.setdefault(event, t)
        if t == 211 and p["act"] != FREEFALL and not verbose:
            return "other flight timing"
        if t == 228 and "box" not in events and not verbose:
            return "no box on schedule"
        if "pickup" in events:
            break
    if verbose:
        print("landing events", held, events)
    if "pickup" in events:
        assert events == {"box":224, "child":233, "pickup":336}
        return "pickup"
    return "no pickup"


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for key in ("state", "movie", "opening"):
        ap.add_argument(key, type=Path)
    args = ap.parse_args()
    pose, pads = read_inputs(args.state, args.movie)
    g, s = S["start"](args.opening, True)
    root = g.save_state()
    backwards(g, s, root, pose)
    goals = reference_angles(g, s, root, pads)
    controls = {}
    assert route(g, s, root, goals, True, record=controls) == "pickup"
    # Verify the selected path with fixed raw stick and Z inputs.
    assert route(g, s, root, goals, True, replay=controls, verbose=True) == "pickup"
    grid = range(-48, 49, 6)
    for fixed in (None, controls):
        counts = Counter(route(g, s, root, goals, True, dx, dz, replay=fixed)
                         for dx in grid for dz in grid)
        print("landing grid", "fixed" if fixed else "camera", counts)
        assert counts["pickup"] == (63 if fixed is None else 7)
    g, s = S["start"](args.opening, False)
    root = g.save_state()
    assert route(g, s, root, goals, False, replay=controls, verbose=True) == "no pickup"
