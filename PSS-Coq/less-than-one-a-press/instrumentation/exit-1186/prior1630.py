"""Conditional reverse check of three regions one update before 1044.

Use before-1190/reverse.py's movement, floor and wall-query assumptions.
Target the end of a completed ground update, before the next update's
pre-movement queries. Shift the nearby 30480 speed interval up by nine.
This does not claim that every motion in that interval gives a pickup.
No Rocq result or claim about steering, air or other positions.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
R = runpy.run_path(str(HERE.parent / "before-1190/reverse.py"))
P, f32, contains = R["R"]["PRIOR"], R["f32"], R["contains"]
SLOW, FAST = 323.6961669921875, 323.835052490234375
# Boxes enclose the 33 assisted positions in shortcut.cpp, rounded outward.
# Record the number of quarters, preceding rail and following floor(s).
REGIONS = (
    ((1487.03,1487.044,-4239.431,-4239.213), 11, 888, {1583}),
    ((1739.71,1740.32,-4254,-4253.70), 8, 888, {1621}),
    ((1759.56,1761.69,-4255.21,-4254.96), 7, 1181, {1517,1518}),
)
YAW = -19971


def probes(rect, yaw, sign, q, slow=SLOW, fast=FAST):
    """Enclose all prior integer floor probes for the given travel only."""
    x, X, z, Z = rect
    dx, dz = P["dyaw"](yaw, sign)
    # At these coordinates 1/1024 covers the last rounded sum.
    err = F(1,1024)
    for i, ((a,h,c,k), vs) in R["GROUND"].items():
        def dist(d):
            return [F(f32(f32(d*(s+q//4))*h/4)) for s in (slow,fast)]
        vx, vz = dist(dx), dist(dz)
        old = (x-max(vx)-err, X-min(vx)+err, z-max(vz)-err, Z-min(vz)+err)
        u,U,v,V = map(int,old)
        assert 1024 < u <= U < 4096 and -8192 < v <= V < -2048
        if max(p[0] for p in vs)<u or min(p[0] for p in vs)>U:
            continue
        if max(p[2] for p in vs)<v or min(p[2] for p in vs)>V:
            continue
        for j,l in product(range(u,U+1),range(v,V+1)):
            if contains(vs,j,l):
                height = f32(-f32(f32(f32(a*j)+f32(c*l))+k)/h)
                yield i, height, old


def exclude(q, radius, walls, bounds):
    # All candidates occur during quarters (at q=0 we stop BEFORE
    # the next update). Only q=0 permits a direction change here.
    assert q in (0,1,5,6,9,10)
    yaw, sign = YAW, 1
    if q == 0 and radius == 50:
        # A last-quarter upper hit always turns for this outgoing
        # heading. Remaining still at YAW after a hit is impossible.
        for w in walls:
            diff = (P["angle"](w)-YAW+32768)%65536-32768
            assert abs(diff) > 0x5555 and P["incoming"](w,YAW) == -11597
        yaw, sign = -11597, -1
    centers = [bounds[:4]]
    if radius == 50:
        # The preceding lower query might itself have changed X,Z.
        centers += [b[:4] for _,_,b in R["last_queries"](bounds[:4], (24,))]
    offset = 60 if radius == 50 else 30
    y,Y = bounds[4]-offset-F(1,10), bounds[5]-offset+F(1,10)
    heights = {h for rect in centers for _,h,_ in probes(rect,yaw,sign,q)}
    print(q,radius,walls,"required base",float(y),float(Y),
          "possible floor range",(min(heights),max(heights)) if heights else None)
    assert all(h < y or h > Y for h in heights)


def check(region, count, rail, floors):
    box = tuple(map(F,region))
    for q in range(count):
        for r,w,b in R["last_queries"](box):
            exclude(q,r,w,b)
        prev = list(probes(box,YAW,1,q))
        xs,Xs,zs,Zs = zip(*(b for _,_,b in prev))
        box = min(xs),max(Xs),min(zs),max(Zs)
        ids = {i for i,_,_ in prev}
        low, high = min(h for _,h,_ in prev), max(h for _,h,_ in prev)
        print(q+1, ids, tuple(map(float,box)), low, high)
        if q==count-2:
            assert ids==floors
            deck = high
        if q==count-1:
            # If the drop would be on quarter one, rule out a
            # pre-movement displacement onto the rail before using Y.
            if count%4==0:
                assert not list(R["last_queries"](box))
            assert ids=={rail} and low > f32(deck+100)
            print("minimum required drop", low-deck)


if __name__ == "__main__":
    for args in REGIONS:
        check(*args)
