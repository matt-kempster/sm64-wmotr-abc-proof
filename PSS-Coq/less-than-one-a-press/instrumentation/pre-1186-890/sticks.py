"""Try all raw C-up stick samples on four controller prefixes.

Continue one representative per measured motion key, without editing
Mario state. The key does not claim equivalence of all hidden fields.
"""
import argparse
from collections import Counter
from math import hypot
from pathlib import Path
import runpy

V = runpy.run_path(str(Path(__file__).with_name("verify.py")))
E, A, ENTRY = V["E"], V["A"], V["ENTRY"]
X, LO, HI = 2050.531982421875, -4663.54296875, -4663.10888671875


def run(movie, labels):
    g = E["STAGE"]["enter_slide"](True)

    def read(key):
        return g.read("gMarioState."+key)

    def step(pad):
        b,x,y = pad
        assert not b & A
        E["advance"](g, True, (b|A,x,y))

    for n,pad in E["inputs"](E["pads"](movie)[:3584],True):
        E["advance"](g,True,pad)
    assert n == 3584 and read("forwardVel") == E["PEAK"]
    base = g.save_state()
    for name,path in V["controls"]().items():
        if name not in V["CHECK"] or (labels and name not in labels):
            continue
        g.load_state(base)
        sample = 3583+len(path)
        assert path[-2][0] == 8
        for pad in path[:-2]:
            step(pad)
        cp = g.save_state()
        reps = {}
        for x in range(-128,128):
            for y in range(-128,128):
                g.load_state(cp)
                step((8,x,y))
                key = (*read("pos"),*read("vel"),read("action"),read("floor"),
                       read("forwardVel"),read("faceAngle[1]"))
                reps.setdefault(key,(8,x,y))
        print(name,sample,len(reps),flush=True)
        best = {}
        totals = Counter()
        for candidate in reps.values():
            g.load_state(cp)
            step(candidate)
            for n in range(sample+1,3723):
                prev = read("forwardVel")
                step(path[-1] if n==sample+1 else (0,0,0))
                speed,yaw = read("forwardVel"),read("faceAngle[1]")
                x,_,z = read("pos")
                d = hypot(x-X,z-min(HI,max(LO,z)))
                if ENTRY["pair"](g):
                    print("pair",candidate,n,read("action"))
                    totals["pair"] += 1
                if read("action") != E["DECEL"]:
                    totals["exit"] += 1
                    break
                if speed == V["SPEED"]:
                    totals["exact"] += 1
                    assert d > 0
                turns = ENTRY["pushes"](g) if prev*speed < 0 else []
                for kind,ok,metric in (
                    ("negative",speed<0,d),
                    ("exact",speed==V["SPEED"],d),
                    ("decreasing_z",speed<0 and read("vel[2]")<0,d),
                    ("1186",turns and turns[-1]["surface"]+683==1186,-abs(speed)),
                ):
                    if ok and (kind not in best or best[kind][0]>metric):
                        best[kind]=(metric,candidate,n,x,z,speed,yaw)
            else:
                totals["end"] += 1
        print(name,totals,best,flush=True)
        assert totals == {
            "dash": {"exit":351, "end":21},
            "coast": {"exit":421, "exact":136},
            "wide": {"exit":255, "end":175},
            "near": {"exit":243, "end":187},
        }[name]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    parser.add_argument("routes",nargs="*",help="optional subset of dash, coast, wide and near")
    args = parser.parse_args()
    run(args.movie,args.routes)
