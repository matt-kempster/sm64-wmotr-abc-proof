"""Controller-only JP replay through the wall 1192 and 1038 contacts."""
import argparse
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
C = runpy.run_path(str(HERE.parent / "fast-reset/controls.py"))
S, N, ENTRY = (C[k] for k in ("S", "N", "ENTRY"))
PADS = ENTRY["controls"](HERE / "inputs.csv", 3585)
ROUTES = {"high": 3672, "fast": 3671, "edge": 3671}


def replay(movie, held):
    g, floors = S["start"](movie, held)
    base = g.save_state()

    def state():
        return (C["movement"](g, floors),
                tuple(p["surface"] + 683 for p in ENTRY["pushes"](g)))

    def tick(pad, keep):
        S["tick"](g, pad, keep)
        return state()

    for name, hit in ROUTES.items():
        g.load_state(base)
        pads = PADS[name]
        for pad in pads:
            S["tick"](g, pad, held)
        for _ in range(3585 + len(pads), hit - 1):
            S["tick"](g, N, held)
        before, log = {}, {}
        for n in range(hit - 1, hit + 6):
            before[n] = g.save_state()
            log[n] = tick(N, held)
            assert not ENTRY["pair"](g)
            assert log[n][0][4] == S["E"]["DECEL"]
        for n, wall, yaw in [(hit, 1192, 31702), (hit + 4, 1038, 31702), (hit + 5, 1037, 15626)]:
            row, walls = log[n]
            assert walls[-1] == wall and row[3] == yaw
            print(name, held, n, row[0], row[2], row[3], walls, flush=True)
        total = 0
        # One changed poll, then center the stick and release all non-A buttons.
        # When dropping inherited A, leave it up through the end.
        for n, cp in before.items():
            for keep in ([True, False] if held else [False]):
                for mask, x, y in product(C["MASKS"], (-128, 0, 127), (-128, 0, 127)):
                    g.load_state(cp)
                    for j in range(n, hit + 6):
                        current = tick((mask, x, y) if j == n else N, keep)
                        assert current == log[j], (name, held, n, keep, mask, x, y, j, current, log[j])
                    total += 1
        print(name, held, "matching trials", total, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    movie = parser.parse_args().movie
    for held in (True, False):
        replay(movie, held)
