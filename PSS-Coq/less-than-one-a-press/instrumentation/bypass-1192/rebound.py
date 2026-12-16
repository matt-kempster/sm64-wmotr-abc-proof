"""Compare A up, inherited A and releases on the prepared 1191 finish."""
import argparse
from pathlib import Path
import runpy

D = runpy.run_path(str(Path(__file__).with_name("late-neighbor.py")))
P, S, N, T91 = (D[k] for k in ("P", "S", "N", "T91"))
SLIDE_AIR = 0x0300088E
SLIDE = 0x00840452


def replay(movie, held):
    g = P["early"](movie, held)
    r = lambda k: g.read("gMarioState." + k)
    pads = P["pads"](*D["C"]["CASES"][1191])
    for k in range(3583, 3680):
        S["tick"](g, pads[k-3583] if k-3583 < len(pads) else N, held)
    # Same single preparation as late-join.py. All later changes are inputs.
    for key, value in [("pos[0]", 1294.105224609375), ("pos[2]", -5689.0205078125),
                       ("forwardVel", 315.683746337890625), ("faceAngle[1]", -13952)]:
        g.write("gMarioState." + key, value)
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior")==g.address("bhvExclamationBox")
            and g.read(p+".oPosX")==-6385 and g.read(p+".oPosZ")==5770]
    for k, pad in enumerate([N, N] + T91[:28], 3680):
        S["tick"](g, pad, held)
        if k == 3681:
            assert [p["surface"]+683 for p in S["ENTRY"]["pushes"](g)] == [903, 1038]
            assert r("forwardVel") == 313.683746337890625
        if k == 3683:
            assert r("floor") == g.address("sSurfacePool[350]")
    assert k == 3709
    base = g.save_state()
    before = []
    for release in ([None, *range(3710, 3733)] if held else [None]):
        g.load_state(base)
        win = held and (release is None or release >= 3725)
        trace = {}
        for k, pad in enumerate(T91[28:], 3710):
            down = held and (release is None or k < release)
            S["tick"](g, pad, down)
            if k <= 3740:
                trace[k] = (r("pos[1]"), r("vel[1]"), r("action"))
            if k <= 3720:
                assert r("action") == SLIDE_AIR and r("flags") & 0x100
                assert (r("input") & 0x82) == (0x80 if down else 0)
                if release is None:
                    before.append((r("pos"), r("forwardVel")))
            if k == 3718:
                assert r("vel[1]") == -75 and r("actionState") == 0
            if k == 3719:
                assert r("vel[1]") == 37.5 and r("actionState") == 1
            if k == 3720:
                assert r("vel[1]") == (33.5 if down else 9.375)
            if k == 3732 and release is None:
                gap = r("pos[1]") - r("floorHeight")
                assert (gap > 500) == held and r("actionTimer") >= 30
            if k == 3740 and release is None:
                assert pad == (0x2000, 0, 0)
                assert r("action") == (0x008008A9 if held else SLIDE)
            if k < 3742 or not win:
                assert g.read(box+".oAction") == 2
            if k == 3742 and win:
                assert g.read(box+".oAction") == 3
            if k == 3751 and win:
                child, = [g.address(p) for p in pool
                          if g.read(p+".behavior")==g.address("bhvSpawnedStar")
                          and g.read(p+".parentObj")==g.address(box)]
        assert k == 3854
        if win:
            assert r("action") == 0x1904 and r("usedObj") == child
        else:
            assert r("action") != 0x1904
        rise = max(trace[i][0] for i in range(3719, 3740)) - trace[3719][0]
        if release is None:
            assert rise == (195 if held else 53.625)
            assert trace[3733][2] == (0x0100088C if held else SLIDE_AIR)
            assert trace[3737][2] == (0x0100088C if held else SLIDE)
            print("gap at 3732", gap)
        print("held", held, "release", release, "rise", rise, "pickup", win)
    return before


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    movie = ap.parse_args().movie
    inherited = replay(movie, True)
    up = replay(movie, False)
    assert inherited == up
