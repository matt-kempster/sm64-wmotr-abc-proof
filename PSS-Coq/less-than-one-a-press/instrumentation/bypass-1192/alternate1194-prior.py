"""Static reverse check of the two updates before the new pre-1044 point.

Uses the exact assumptions in before-1190/reverse.py. Target a completed
ground update before the next pre-movement queries. No assertion about
other speeds, yaws, action transitions, air motion or overall reachability.
"""
from fractions import Fraction as F
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
P = runpy.run_path(str(HERE.parent/"exit-1186/prior1630.py"))
R, f32 = P["R"], P["f32"]
SPEED, YAW = 322.89599609375, -19890
Z = -4294.91552734375


def probes(box, q):
    return list(P["probes"](box,YAW,1,q,SPEED,SPEED))


def enclose(prev):
    xs, Xs, zs, Zs = zip(*(b for _,_,b in prev))
    return min(xs),max(Xs),min(zs),max(Zs)


def exclude(q, radius, walls, bounds):
    # q counts quarters after the putative last contact. Neither q=6
    # (second quarter) nor q=7 (first) can end a ground update or turn.
    assert (q,radius) in ((6,50),(7,24)) and walls==(1185,1186)
    if radius==50:
        assert not list(R["last_queries"](bounds[:4],(24,)))
    prev = probes(bounds[:4],q)
    assert prev
    if q==7:
        # A first-quarter move can itself follow pre-movement contact.
        assert not list(R["last_queries"](enclose(prev)))
    high = bounds[5]-(60 if radius==50 else 30)+F(1,10)
    low = min(h for _,h,_ in prev)
    print("contact",q,radius,walls,"needs base Y <=",float(high),"possible Y >=",low)
    assert low > high


def check(z0,z1):
    box = tuple(map(F,(1700,1700,z0,z1)))
    for q in range(8):
        for args in R["last_queries"](box):
            exclude(q,*args)
        prev = probes(box,q)
        box = enclose(prev)
        ids = {i for i,_,_ in prev}
        low,high = min(h for _,h,_ in prev),max(h for _,h,_ in prev)
        print("back",q+1,ids,tuple(map(float,box)),low,high)
        if q==6:
            assert ids=={1517}
            deck = high
        if q==7:
            # No pre-movement correction can place Mario on 1181 here.
            assert not list(R["last_queries"](box))
            assert ids=={1181} and low>f32(deck+100)
            print("minimum required drop",low-deck)


if __name__=="__main__":
    check(Z,Z)
    check(-4295.25,-4286.25)
