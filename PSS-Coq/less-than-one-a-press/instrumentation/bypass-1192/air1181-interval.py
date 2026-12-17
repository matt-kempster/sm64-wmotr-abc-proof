"""Conditional interval checks for freefall from the 1181 enclosure.

Assume JP static geometry, no dynamic objects, no wind, freefall with no
action changes and no extra displacement. Ground and wall assumptions
are the same as alternate1194-prior.py. Use the game's fixed yaw and allow
the forward and side stick components to vary independently on every poll.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
P = runpy.run_path(str(HERE/"alternate1194-prior.py"))
R, f32 = P["R"], P["f32"]
S, YAW = P["SPEED"], P["YAW"]
DX,DZ = P["P"]["P"]["dyaw"](YAW,1)
assert (DZ,-DX)==P["P"]["P"]["dyaw"](YAW+16384,1)
assert DX<0 and DZ<0


def rounding():
    # Also check the exact X coordinate without reversing the entire
    # trajectory. By the prior reverse check, the first five steps use
    # 1518 and have no intervening wall displacements.
    box = tuple(map(F,(1700,1700,P["Z"],P["Z"])))
    values = {1700}
    for q in range(5):
        assert not list(R["last_queries"](box))
        prev = P["probes"](box,q)
        assert {i for i,_,_ in prev}=={1518}
        box = P["enclose"](prev)
        h = R["GROUND"][1518][0][1]
        inc = f32(f32(DX*(S+q//4))*h/4)
        values = {a for x in values for a in R["undo"](x,inc)}
        if q==3:
            assert values=={2001.9443359375}
        print("reverse quarter",q+1,"X",values)
    assert not values


def walls(box,y,Y,offsets):
    for offset in offsets:
        assert not any(R["clip_box"](box,w,(y+offset,Y+offset)) for w in R["WALLS"])


def planes(box,y,Y):
    # Enclose triangle heights over each overlapping integer rectangle.
    # Allow 0.1 unit of height error. Floor probes are truncated to int.
    a,b,c,d = map(int,box)
    margin = F(1,10)
    choices = []
    for i,((nx,ny,nz,o),vs) in R["G"].items():
        if not ny:
            continue
        if max(v[0] for v in vs)<a or min(v[0] for v in vs)>b:
            continue
        if max(v[2] for v in vs)<c or min(v[2] for v in vs)>d:
            continue
        hs = [-(nx*x+nz*z+o)/ny for x,z in product((a,b),(c,d))]
        if ny<0:
            assert min(hs)-margin>Y+160
        elif min(hs)<=Y+80:
            choices.append((i,y-max(hs)-margin))
    assert choices
    return min(choices,key=lambda p:p[1])


def crossing():
    # The static reverse rectangle contains both the JP representative
    # and the 1181 interval from alternate1194-prior.py.
    box = tuple(map(F,("2305.12","2305.14","-4082.92","-4073.90")))
    y,Y = F("-2000.56"),F("-1999.49")
    walls(box,y,Y,(30,60))
    normal = R["GROUND"][1181][0][1]
    dx,dz = (F(f32(f32(v*(S+1))*normal/4)) for v in (DX,DZ))
    a,b,c,d = box
    eps = F(1,100)
    box = a+dx-eps,b+dx+eps,c+dz-eps,d+dz+eps
    walls(box,y,Y,(30,60))
    # The rail Y is retained after this quarter, conditional on the drop.
    i,clearance = planes(box,y,Y)
    print("drop",tuple(map(float,box)),i,float(clearance))
    assert clearance>100
    dx,dz = F(DX),F(DZ)
    for k in range(1,4):
        walls(box,y,Y,(30,60))
        # Nominal loss 1.35 per poll and up to 1.5 from the stick.
        # Widen by 0.01 on every speed, and by 0.01 per position sum.
        slow = F(S)+1-k*F("2.86")
        fast = F(S)+1+k*F("0.16")
        side = F("10.01")
        for q in range(1,5):
            a,b,c,d = box
            box = (a+(dx*fast-abs(dz)*side)/4-eps,b+(dx*slow+abs(dz)*side)/4+eps,
                   c+(dz*fast-abs(dx)*side)/4-eps,d+(dz*slow+abs(dx)*side)/4+eps)
            y -= k-1
            Y -= k-1
            walls(box,y,Y,(30,150))
            i,clearance = planes(box,y,Y)
            print("air",k,q,tuple(map(float,box)),i,float(clearance))
            assert clearance>0
    assert box[1]<1340


if __name__=="__main__":
    rounding()
    crossing()
