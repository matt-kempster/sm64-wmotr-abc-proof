"""Late inputs on the two positive arrivals, without changing in-stage state."""
from itertools import product
from pathlib import Path
import argparse
import runpy

HERE = Path(__file__).resolve().parent
P = runpy.run_path(str(HERE/"positive-join.py"))
C = runpy.run_path(str(HERE.parent/"fast-reset/controls.py"))
S, N = P["S"], P["N"]
MASKS = C["MASKS"]


def test(movie, held):
    g, floors = S["start"](movie, held)
    base = g.save_state()

    def state():
        return C["movement"](g, floors), tuple(p["surface"]+683 for p in S["ENTRY"]["pushes"](g))

    for case, j, c, x, z, s, inner in P["CASES"]:
        g.load_state(base)
        pads = S["paths"]()["fork"].copy()
        pads[17] = (pads[17][0], *j)
        pads[-2] = (8, *c)
        before, log = {}, {}
        for n in range(3585, 3676):
            if n >= 3669:
                before[n] = g.save_state()
            S["tick"](g, pads[n-3585] if n <= 3608 else N, held)
            if n >= 3669:
                log[n] = state()
                row, pushes = log[n]
                assert row[4] == S["E"]["DECEL"] and row[6:] == (16, 0x2000, 9)
                assert row[3] == 8508 and row[2] == s + (3674-n)
                if n == 3669:
                    assert pushes[-1] == 1184
                else:
                    assert not pushes
        assert log[3674][0][0][::2] == (x,z)
        for keep in ([True, False] if held else [False]):
            trials = 0

            def check(n, seq):
                nonlocal trials
                g.load_state(before[n])
                for t, pad in enumerate(seq, n):
                    S["tick"](g, pad, keep)
                    assert state() == log[t], (case, held, keep, n, seq, t, state(), log[t])
                trials += 1

            for first, mask, mode in product(range(3669,3676), MASKS, range(3)):
                seq = []
                for i in range(3676-first):
                    b = mask if mode==0 or i%2==0 else (0 if mode==1 else 0x603f^mask)
                    stick = ((0,0),(8,0),(7,0),(-128,127),(127,-128))[(i+mode*2)%5]
                    seq.append((b,*stick))
                check(first, seq)
            for a,b in product((m for m in MASKS if not (m&3)), repeat=2):
                check(3674, [(a,-128,127),(b,127,-128)])
            assert trials == 9472
            print(case, held, keep, trials, flush=True)


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    args = ap.parse_args()
    for held in (True,False):
        test(args.movie,held)
