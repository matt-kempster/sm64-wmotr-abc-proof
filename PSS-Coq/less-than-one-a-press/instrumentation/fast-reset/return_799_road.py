"""Finite controller checks from each of the four +799 start conditions.

The first test varies the stick on three sections of the road. The second
changes one input at a time on the original center line. A release of A
ends the test at that poll, so it never adds a press.
"""
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from climb_continuous import STAGE
from return_799 import A, B, Z, RUNS, prepare

DIRECTIONS = tuple(range(-8192, 8193, 2048))
FINISH = (0, -8192, 8192, -16384, 16384, 32768)
RAILS = {977, 981, 982, 983, 984, 985, 987, 988, 1125, 1131, 1132, 1133, 1137}


def test(name):
    g, faces, _, aim, steer = prepare(name)
    root = g.save_state()
    original = g.read("gMarioState.action")
    actions = g.mario_action_names()

    def read(k):
        return g.read("gMarioState." + k)

    def advance(pad):
        STAGE["advance"](g, *pad)
        assert not g.read("gPlayer1Controller.buttonPressed") & A

    def drive(theta, count):
        for _ in range(count):
            advance(aim(theta))
            action = read("action")
            if action & 0x800:
                return actions[action]
            if faces.get(g.read("gMarioState.floor")) in RAILS:
                return "rail"
            if read("floor.normal.y") >= 0.9998477:
                return "flat"
            if action != original:
                return actions[action]
        return None

    outcomes = Counter()
    for a in DIRECTIONS:
        g.load_state(root)
        first = drive(a, 28)
        turn = g.save_state()
        for b in DIRECTIONS:
            g.load_state(turn)
            second = first or drive(b, 40)
            tunnel = g.save_state()
            for c in FINISH:
                g.load_state(tunnel)
                outcomes[second or drive(c, 112) or "still sliding"] += 1
    assert sum(outcomes.values()) == 486
    print(name, "three directions", dict(outcomes), flush=True)
    g.load_state(root)
    probes = Counter()
    for n in range(1, 150):
        if read("floor.normal.y") >= 0.9998477:
            break
        here = g.save_state()
        for bits in range(16):
            buttons = sum(mask for k, mask in enumerate((A, B, Z, 8)) if bits & (1 << k))
            g.load_state(here)
            advance((buttons, *steer(n)[1:]))
            probes[actions[read("action")]] += 1
        g.load_state(here)
        advance(steer(n))
    print(name, "first flat", n-1, "button probes", dict(probes), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use assertions")
    for name in RUNS:
        test(name)
