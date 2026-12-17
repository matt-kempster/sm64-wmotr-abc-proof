"""Controller comparisons with the sample-3679 position. Ordinary JP entry."""
import argparse
from math import hypot
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
C = runpy.run_path(str(HERE/"late-controls.py"))
A = runpy.run_path(str(HERE/"angled-downhill.py"))
S, P, N = (C[k] for k in ("S", "P", "N"))


def compare(movie,held):
    g,f = S["start"](movie,held)
    base = g.save_state()
    paths = S["paths"]()
    fork,quick = paths["fork"].copy(),paths["quick"].copy()
    fork[17] = (fork[17][0],80,98)
    fork[-2] = (8,13,-105)
    quick[-2] = (8,-24,-115)
    east = A["prefix"]("east",0,3626)+[(8,-43,-126),(0,0,-120)]
    short = A["prefix"]("short",1,3626)+[(8,-41,-116),(0,0,-120)]
    short[18] = (0,70,-108)

    def check(label,pads,first,end,expect):
        r = lambda k:g.read("gMarioState."+k)
        turns = []
        for n in range(first,end+1):
            old = r("forwardVel")
            S["tick"](g,pads[n-first] if n-first<len(pads) else N,held)
            if n<first+len(pads)-1:
                continue
            assert r("action")==S["E"]["DECEL"]
            walls = [p["surface"]+683 for p in S["ENTRY"]["pushes"](g)]
            if walls and old*r("forwardVel")<0:
                turns.append((n,walls[-1]))
            assert not any(a==903 and b in (1034,1038) for a,b in zip(walls,walls[1:]))
            if n==end or (label=="1191" and n>=3669):
                x,y,z = r("pos")
                d = hypot(x-1294.105224609375,z+5689.0205078125)
                print(label,held,n,x,z,r("forwardVel"),r("faceAngle[1]"),d)
        print(turns)
        assert all(abs(a-b)<0.001 for a,b in zip((x,z,r("forwardVel"),r("faceAngle[1]")),expect))
        if label!="1191":
            assert all(w!=1191 for n,w in turns)

    for item in [
        ("36195",fork,3585,3679,(1356.579,-5714.004,306.081665,14494)),
        ("25563",quick,3585,3674,(1228.347,-5668.332,316.783966,8508)),
        ("east",east,3585,3691,(1292.910,-5691.630,-296.529938,-20589)),
        ("short",short,3585,3706,(1318.361,-5713.831,281.135712,-8715)),
    ]:
        g.load_state(base)
        check(*item)
    g = P["early"](movie,held)
    base = g.save_state()
    check("1191",P["pads"](*C["CASES"][1191]),3583,3679,(1487.344,-5613.990,-306.556366,29856))
    g.load_state(base)
    check("44261",P["pads"](-30,-86,36,86,-2,26,56,49),3583,3675,
          (1240.909,-5854.439,310.982819,23410))


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    args = ap.parse_args()
    for held in (True,False):
        compare(args.movie,held)
