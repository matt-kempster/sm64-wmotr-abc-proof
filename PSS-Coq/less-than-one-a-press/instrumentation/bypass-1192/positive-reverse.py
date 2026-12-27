"""Conditional reverse calculation at the 3679, 3674, 3704 and direct-14485 joins.

From the workspace containing build/pss-tyler/corner-study/surfaces, run
python -B reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/bypass-1192/positive-reverse.py
with assertions enabled.

Reuse the static road, wall, rounding and query assumptions of
before-1190/reverse.py. Require full ordinary first-person deceleration
updates ending on a static floor, no air, unit magnitude loss per update,
and no change of direction except an ordinary final-quarter reflection.
X and Z name the end of a completed update before the next ground poll.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
R = runpy.run_path(str(HERE.parent/"exit-1186/prior1630.py"))
B, P = R["R"], R["P"]
f32 = B["f32"]


def exclude_corner(box):
    # At q=0 for the 3674 box the projected triangles can use either axis.
    # At least one of 1034/38 would require X <= 994. Each push moves
    # east by <= 1.2 times its northward displacement (-Z). The common
    # center then lies too far north to reach the requested output.
    x,X,z,Z = box
    p = ((x+X)/2,(z+Z)/2)
    slack = ((X-x)/2,(Z-z)/2)
    boxes = dict(B["candidates"](p,slack))
    assert set(boxes)=={1034,1037,1038,1042}
    for i,limits in boxes.items():
        (a,b,c,_),_ = B["WALLS"][i]
        assert b==0 and 0<a<=-F(6,5)*c
        if i in (1034,1038):
            assert limits[1]<=994 and limits[3]<-5556
            assert x-994-1 > F(6,5)*(-5556-z+1)
    for walls,radius in product(((1037,),(1042,),(1037,1042)), (24,50)):
        assert B["possible"](p,walls,boxes,radius,slack) is None


def check(label,center,s,yaws,count):
    x,z = map(F,center)
    box = (x-F(1,4),x+F(1,4),z-F(1,4),z+F(1,4))
    slow,fast = s-1/32,s+1/32
    assert len({P["dyaw"](a,1) for a in yaws})==1

    def prior(rect,yaw,sign,q):
        return list(R["probes"](rect,yaw,sign,q,slow,fast))

    def reject(q,r,walls,b):
        # Last hit. Check both the quarter and, at update boundaries,
        # the correction before movement. A quarter tests 24 then 50,
        # pre-movement tests 50 then 24.
        assert walls==(1189,1190)
        assert (q,r) in {(6,50),(7,50),(8,24),(8,50),(9,24)}
        if label=="direct-14485":
            # Match the rounded-out raw query rectangles and the full
            # set of reflected directions in Rail1177Contacts.v.
            x,X,z,Z = {(8,50):(1927,1929,-5865,-5863),
                       (9,24):(1919,1921,-5833,-5831)}[q,r]
            assert x<=b[0]<=b[1]<=X and z<=b[2]<=b[3]<=Z
            if r==50:
                assert {P["incoming"](wall,a) for wall,a in product(walls,yaws)} == set(range(-7633,-7617))
        h = 30 if r==24 else 60
        lo,hi = b[4]-h-F(1,10),b[5]-h+F(1,10)
        if r==50:
            assert not list(B["last_queries"](b[:4],(24,)))
        if q%4==0:
            if r==24:
                assert not list(B["last_queries"](b[:4],(50,)))
            x,X,z,Z = map(int,b[:4])
            pre = [B["floor"](p)[1] for p in product(range(x,X+1),range(z,Z+1))]
            assert all(y<lo or y>hi for y in pre)
            print("  pre-movement Y",min(pre),max(pre))
        # A sign-changing reflection is possible only at q=8 with
        # radius 50. Include both the reflected and unchanged motions.
        motions = {(yaws[0],1)}
        if q%4==0 and r==50:
            for wall,a in product(walls,yaws):
                motions.add((P["incoming"](wall,a),-1))
        prev = [p for yaw,sign in motions for p in prior(b[:4],yaw,sign,q)]
        if q%4==3:
            # First quarter. Cover a correction before that movement.
            for old in {p[2] for p in prev}:
                assert not list(B["last_queries"](old))
        heights = {p[1] for p in prev}
        assert all(y<lo or y>hi for y in heights)
        print(q,r,"needs",float(lo),float(hi),"quarter origins",min(heights),max(heights))

    print(label,center,slow,fast,yaws[0],yaws[-1])
    for q in range(count):
        if q==0 and count==10:
            exclude_corner(box)
        else:
            for r,w,b in B["last_queries"](box):
                reject(q,r,w,b)
        prev = prior(box,yaws[0],1,q)
        ids = {i for i,h,b in prev}
        low,high = min(h for _,h,_ in prev),max(h for _,h,_ in prev)
        xs,Xs,zs,Zs = zip(*(b for _,_,b in prev))
        box = min(xs),max(Xs),min(zs),max(Zs)
        print(q+1,ids,tuple(map(float,box)),low,high)
        if q==count-2:
            assert ids=={1507}
            deck = high
        if q==count-1:
            if count%4==0:
                # The drop starts with quarter one. Exclude an initial
                # wall correction onto the top with a different height.
                assert not list(B["last_queries"](box))
            assert ids=={1177} and low>f32(deck+100)
            print("minimum drop",low-deck)


if __name__=="__main__":
    check("1191", (1294.105224609375,-5689.0205078125),315.683746337890625,[-13952],9)
    check("1184", (1220.09,-5667.73),316.33,range(-14000,-13984),10)
    check("1189", (1326.428955078125,-5713.15625),346.05,[-13562],8)
    check("direct-14485", (1221.5218505859375,-5667.02587890625),
          316.58746337890625,range(-14032,-14016),10)
