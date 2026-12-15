"""Replay controller-only 1186 departures from floor 982 in JP.

The optional --positions file is the output of positions.cpp on the 40,854
starts from air-1044/starts.py, through sample 3795 or earlier ground exit.
The replay continues past selected turns to distinguish 1041 from 1045
and 1189 from 1188. No speed, yaw or position is supplied.
"""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
S = runpy.run_path(str(HERE.parent / "air-1044/starts.py"))
E, ENTRY, N = (S[k] for k in ("E", "ENTRY", "N"))
FAST42 = runpy.run_path(str(HERE.parent / "into-1042/verify.py"))["PADS"]["fast42"]

# Path, stick edits, signed speed, yaw, expected turns starting at 1186.
ROUTES = {
    "25077": ("quick", {3607: (-97,103)}, -311.7839660644531, 24912,
              {3679:1186, 3683:1048}),
    "24242": ("fast44", {3626: (-37,-121)}, 294.88385009765625, -5484,
              {3694:1186, 3699:1050}),
    "39945": ("side", {3621: (-29,-76), 3626: (-37,-77)}, 265.88385009765625, -16745,
              {3723:1186, 3726:1045, 3729:1187, 3733:1041, 3737:1189, 3741:1041}),
    "11278": ("east", {3603: (-109,92), 3626: (-31,-76)}, 238.07220458984375, -18175,
              {3748:1186, 3752:1041, 3756:1188}),
    "16244": ("short", {3603: (79,-98), 3626: (-33,-79)}, 193.01559448242188, -18534,
              {3794:1186, 3799:1041, 3804:1188}),
    "camera": ("fast42", {3602: (61,-49), 3603: (37,85), 3626: (-26,-73)},
               237.21197509765625, -18212, {3748:1186, 3752:1041, 3756:1188}),
}


def compare(path):
    turns = []
    with path.open() as f:
        for line in f:
            cols = line.split()
            if int(cols[2]) == 1186:
                turns.append((int(cols[0]), float(cols[14]), int(cols[15])))
    west = [(i,s,a) for i,s,a in turns if s > 0 and -32768 < a < -16384]
    for group in (turns, west):
        print(len(group), "reflections from", len({r[0] for r in group}), "starts")
    # Compare magnitudes, then signed speeds. Break ties by heading error.
    assert max(abs(s) for _,s,_ in turns) == 311.783966
    assert max(s for _,s,_ in turns) == 294.88385
    assert max((s,-abs(a+20519)) for _,s,a in west) == (265.88385,-3774)
    assert min(abs(a+20519) for _,_,a in west) == 1985


def verify(movie, held):
    g, _ = S["start"](movie, held)
    base = g.save_state()
    paths = S["paths"]()
    paths["fast42"] = FAST42

    def read(k):
        return g.read("gMarioState." + k)

    for name,(path,edits,speed,yaw,turns) in ROUTES.items():
        pads = paths[path].copy()
        for n,stick in edits.items():
            pads[n-3585] = (pads[n-3585][0], *stick)
        if name == "camera":
            pads[3605-3585] = (2, *pads[3605-3585][1:])
        g.load_state(base)
        for n in range(3585, max(turns)+1):
            before = read("forwardVel")
            S["tick"](g, pads[n-3585] if n-3585 < len(pads) else N, held)
            if n < min(turns):
                continue
            assert read("action") == E["DECEL"] and not ENTRY["pair"](g)
            s, a = read("forwardVel"), read("faceAngle[1]")
            assert (before*s < 0) == (n in turns)
            if n in turns:
                wall = ENTRY["pushes"](g)[-1]["surface"] + 683
                assert wall == turns[n]
                print(name, held, n, wall, *read("pos"), s, a)
                if n == min(turns):
                    assert (s,a) == (speed,yaw)
                if wall == 1189:
                    assert (s,a) == (251.88385009765625, -10701)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--positions", type=Path)
    args = parser.parse_args()
    if args.positions:
        compare(args.positions)
    for held in (True, False):
        verify(args.movie, held)
