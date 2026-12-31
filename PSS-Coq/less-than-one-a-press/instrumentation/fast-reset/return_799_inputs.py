"""Probe inputs at the exposed star and on the interrupted top step.

Reuse one prepared +799 start per wall and motion. Every branch restores
a state reached by the recorded inputs for that start, with no further edits.
"""
from collections import Counter
from itertools import product
import math
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from climb_continuous import STAGE
from return_799 import A, B, Z, STAR, RUNS, prepare
from return_799_moves import program

BUTTONS = tuple(sum(mask for k, mask in enumerate((A, B, Z, 8)) if bits & (1 << k))
                for bits in range(16))
STICKS = tuple(product((-128, -64, 0, 64, 127), repeat=2))


def test(name):
    g, _, _, aim, steer = prepare(name)
    root = g.save_state()
    actions = g.mario_action_names()

    def read(k):
        return g.read("gMarioState." + k)

    def step(pad):
        STAGE["advance"](g, *pad)
        assert not g.read("gPlayer1Controller.buttonPressed") & A

    for kind in ("roll", "jump", "slide", "dive", "punch"):
        g.load_state(root)
        outcomes = Counter()
        polls = []
        if kind == "roll":
            control, last = steer, RUNS[name][4] + 18
        else:
            control, last = program(name, kind, aim, steer, read)
        for n in range(1, last+1):
            act = actions[read("action")]
            x, y, z = read("pos")
            near = (y >= -4435 and math.hypot(x-STAR[0], z-STAR[2]) < 117
                    and act in ("ACT_JUMP_KICK", "ACT_DIVE", "ACT_FORWARD_ROLLOUT",
                                "ACT_BACKWARD_ROLLOUT"))
            # Slide kick has its own lower apex. Include its time in the disk too.
            near |= (act == "ACT_SLIDE_KICK" and math.hypot(x-STAR[0], z-STAR[2]) < 117)
            stop = (kind == "punch" and act == "ACT_FREEFALL_LAND_STOP"
                    and y == -4484 and read("vel")[1] == 26 and n > 300)
            if (kind != "punch" and near) or stop:
                held = g.read("gPlayer1Controller.buttonDown") & A
                legal = [b for b in BUTTONS if held or not (b & A)]
                here = g.save_state()
                polls.append(n)
                for buttons, (sx, sy) in product(legal, STICKS):
                    g.load_state(here)
                    step((buttons, sx, sy))
                    outcomes[actions[read("action")], read("vel")[1] == 26] += 1
                g.load_state(here)
            step(control(n))
            if kind == "punch" and read("action") == 0x800380:
                break
        print(name, kind, polls, sum(outcomes.values()), dict(outcomes), flush=True)
        assert polls and sum(outcomes.values()) == (600 if kind == "punch" else len(polls) * 400)
        if kind == "punch":
            # One unchanging requested direction for up to 11 airborne moves.
            # Try every Z timing after a completed freefall movement at sufficient Y.
            assert actions[read("action")] == "ACT_PUNCHING" and read("vel")[1] == 26
            launch = g.save_state()
            best = (float("inf"),)
            count = 0
            for angle in range(-32768, 32768, 256):
                g.load_state(launch)
                for j in range(1, 12):
                    step((0, *aim(angle)[1:]))
                    if actions[read("action")] != "ACT_FREEFALL":
                        break
                    x, y, z = read("pos")
                    if y < -4435:
                        continue
                    q = g.save_state()
                    step((Z, 0, 0))
                    if actions[read("action")] == "ACT_GROUND_POUND":
                        d = math.hypot(x-STAR[0], z-STAR[2])
                        best = min(best, (d, angle, j, y))
                        count += 1
                    g.load_state(q)
            print(name, "Z starts at height", count, "nearest", best, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use assertions")
    for side in RUNS:
        test(side)
