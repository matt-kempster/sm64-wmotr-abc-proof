"""Check for a controller interruption at a kick or a sliding landing.

All branch points come from one of the PSS window histories. For each
specified poll, change only that poll. A may be held or released there.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from climb_continuous import A, STAGE, observe, read_csv, start, tick, verify_stream
from climb_retreat import sticks
from west_rhythm import route


def branches(g, faces, n, entire=False):
    before = observe(g, faces)
    assert "child" in before["events"] and "pickup" not in before["events"]
    source = g.save_state()
    counts = Counter()
    for key in range(16):
        buttons = ((A if key & 1 else 0) | (0x4000 if key & 2 else 0)
                   | (0x2000 if key & 4 else 0) | (0x0008 if key & 8 else 0))
        samples = range(-128, 128) if entire else (-128,-64,-8,-7,0,7,8,64,127)
        for x, y in product(samples, repeat=2):
            g.load_state(source)
            STAGE["advance"](g, buttons, x, y)
            assert not g.read("gPlayer1Controller.buttonPressed") & A
            counts[g.read("gMarioState.action")] += 1
    g.load_state(source)
    names = g.mario_action_names()
    print(n, before["action"], "all sticks" if entire else "grid",
          {names[a]: k for a, k in counts.items()}, flush=True)


def test(label, opening):
    g, faces = start()
    if label == "west":
        stream = route(g, 183)
        polls = (4489, 7109, 7110)
    else:
        stream = iter(opening.items())
        polls = {"east": (4458, 6701, 6702), "flat": (4478,),
                 "stairs": (4473, 4474, 4475)}[label]
    if label == "stairs":
        table = sticks(g)
    for n, pad in stream:
        if n in polls:
            branches(g, faces, n, n in (4474, 4478))
        if n == polls[-1]:
            break
        if n >= 4411 and label == "stairs":
            if n <= 4467:
                _, x, y = table[-g.read("gMarioState.area.camera.yaw") % 65536]
            else:
                x = y = 0
            pad = (A | (0x4000 if n in (4437,4455,4469) else 0), x, y)
        if n >= 4411 and label == "flat":
            pad = (A | (0x4000 if n % 2 and n < 4477 else 0), 0, 0)
        tick(g, pad)
        if n == 4245:
            assert "box" in observe(g, faces)["events"]
    assert n == polls[-1]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    pads = read_csv(Path("build/climb-continuous.csv"))
    verify_stream(pads)
    for side in ("east", "west", "stairs", "flat"):
        test(side, pads)
