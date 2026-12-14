"""Can one tap end first-person deceleration early enough to change these returns?"""
import argparse
from collections import Counter
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
V = runpy.run_path(str(HERE / "verify.py"))
EAST, A = V["EAST"], V["A"]
BUTTONS = {"B": 0x4000, "Z": 0x2000, "C-down": 4, "C-left": 2, "C-right": 1}


def test(movie):
    game = EAST["STAGE"]["enter_slide"](True)
    for _, q in EAST["inputs"](EAST["pads"](movie)[:3584], True):
        EAST["advance"](game, True, q)
    base = game.save_state()

    def movement():
        return tuple(game.read("gMarioState." + k)
                     for k in ("action", "pos", "vel", "forwardVel", "faceAngle[1]"))

    results = Counter()
    for name, pads in V["PADS"].items():
        _, end = V["ROUTES"][name]
        power = next(n for n, pad in enumerate(pads, 3585) if pad[0] & 8)
        game.load_state(base)
        states, expected = {}, {}
        for n in range(3585, end + 1):
            b, x, y = pads[n - 3585] if n < 3585 + len(pads) else V["NEUTRAL"]
            if n >= power + 2:
                assert (b, x, y) == V["NEUTRAL"]
                states[n] = game.save_state()
            EAST["advance"](game, True, (A | b, x, y))
            expected[n] = movement()
        for n, cp in states.items():
            for key, button in BUTTONS.items():
                game.load_state(cp)
                for j in range(n, end + 1):
                    EAST["advance"](game, True, (A | (button if n == j else 0), 0, 0))
                    assert movement() == expected[j], (name, key, n, j)
                results[key] += 1
        print(name, min(states), end, len(states), flush=True)
    print("Same movement through each route target", results, sum(results.values()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    test(parser.parse_args().movie)
