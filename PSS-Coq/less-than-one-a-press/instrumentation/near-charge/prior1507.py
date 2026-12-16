"""Reverse the final ordinary braking update into the supplied JP 1507 pickup.

Use the local static floor and wall-query assumptions of before-1190/reverse.py.
All four quarters would have the same post-acceleration velocity on this
single update. The check ends as soon as a drop exceeds 100.
"""
from pathlib import Path
from fractions import Fraction as F
import runpy

HERE = Path(__file__).resolve().parent
J = runpy.run_path(str(HERE.parent / "exit-1186/prior1630.py"))
R = J["R"]
TARGETS = [
    (1807.56884765625,-5764.3681640625,304.4825439453125,3),
    (1880.67236328125,-5777.86328125,304.305908203125,2),
]
YAW = -14480


def check(x,z,speed,count,slack):
    box = tuple(map(F,(x-slack,x+slack,z-slack,z+slack)))
    lo,hi = (304,305) if slack else (speed,speed)
    assert R["floor"]((x,z))[0] == 1507
    print("target",x,z,lo,hi,slack)

    def prior(rect):
        return list(J["probes"](rect,YAW,1,0,lo,hi))

    for q in range(count):
        # Stop at the first quarter's end or later. There is no
        # pre-movement query between these quarter-steps.
        for r,w,b in R["last_queries"](box):
            assert r==50 and w==(1189,1190)
            regions = [b[:4]]+[c[:4] for _,_,c in R["last_queries"](b[:4],(24,))]
            low,high = b[4]-60-F(1,10), b[5]-60+F(1,10)
            heights = {h for region in regions for _,h,_ in prior(region)}
            print("double push",q,"required Y",float(low),float(high),
                  "possible", (min(heights),max(heights)) if heights else None)
            assert all(h < low or h > high for h in heights)
        old = prior(box)
        xs,Xs,zs,Zs = zip(*(b for _,_,b in old))
        box = min(xs),max(Xs),min(zs),max(Zs)
        ids = {i for i,_,_ in old}
        low,high = min(h for _,h,_ in old),max(h for _,h,_ in old)
        print("back",q+1,ids,*map(float,box),low,high)
        if q==count-2:
            assert ids=={1507}
            deck = high
        if q==count-1:
            assert ids=={1177} and low > R["f32"](deck+100)
            print("minimum required drop",low-deck)


if __name__ == "__main__":
    for target in TARGETS:
        for slack in (0,1):
            check(*target,slack)
