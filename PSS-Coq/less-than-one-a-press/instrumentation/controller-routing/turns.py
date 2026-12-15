"""Conditional reflection checks for the even 1189 and 1044 lines.

Run from the workspace root with JP Wafel and the local surface dump.
Reads the angle tables, never edits game state. Uses real projections
of the tabulated directions, with per-leg errors accounted for separately.
This finite check is outside Rocq. See README.md for the hypotheses.
"""
from collections import defaultdict
from ctypes import c_float
from fractions import Fraction as F
from itertools import product
from math import isqrt
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
S = runpy.run_path(str(HERE.parent/"air-1044/starts.py"))
G = S["E"]["STAGE"]["enter_slide"](True)
W = runpy.run_path(str(HERE.parent/"into-1044/reverse.py"))["normals"](
    Path("build/pss-tyler/corner-study/surfaces"))
T = [G.read(f"gArctanTable[{i}]") for i in range(1025)]


def f(x):
    return c_float(x).value


def wrap(v):
    return (v+32768)%65536-32768


def angle(i):
    (u,_,w,_),_ = W[i]
    x,z = abs(float(u)),abs(float(w))
    k = int(f(f(min(x,z)/max(x,z))*1024+.5))
    a = T[k]
    if x>z:
        a = 16384-a
    if w<0:
        a = 32768-a
    return wrap(a if u>=0 else -a)


A = {i:angle(i) for i in W}
# A pair of opposite normals can generate the same yaw. Check each
# signed normal separately against the glancing-angle exceptions.
by_angle = defaultdict(list)
for i,a in A.items():
    by_angle[a%32768].append(i)


def turn(start,seq):
    for i in seq:
        if 0x2aaa<=abs(wrap(A[i]-start))<=0x5555:
            return None
        start = wrap(2*A[i]-start)
    return start


def triples(start,end):
    assert (start-end)%2==0
    for a,b in product(by_angle,repeat=2):
        y = wrap(2*b-(2*a-start))
        c = ((y+end)//2)%32768
        for seq in product(by_angle[a],by_angle[b],by_angle.get(c,())):
            if turn(start,seq)==end:
                yield seq


def box(v):
    return tuple((min(p[k] for p in v)-400,max(p[k] for p in v)+400) for k in (0,2))


BOX = {i:box(v) for i,(_,v) in W.items()}


def gap(a,b):
    # Round each Euclidean rectangle gap down to a whole unit.
    return isqrt(sum(max(0,u-y,x-v)**2 for (x,y),(u,v) in zip(a,b)))


def ray(yaw,sign):
    j = (yaw&65535)>>4
    x,z = [sign*F(G.read(f"gSineTable[{k}]")) for k in (j,(j+1024)%4096)]
    # Scale down so the three test vectors have norm at most one.
    x,z = x*F(99999,100000),z*F(99999,100000)
    assert x*x+z*z<=1
    return x,z


def correction(a,b,x,z):
    # If displacement = t*(x,z) + error with t >= 0, then every
    # projection below is <= norm(error). Minimize each over the boxes.
    def low(p,q):
        return sum(min(c*(u-y),c*(v-x))
                   for c,(x,y),(u,v) in zip((p,q),a,b))
    return max(0,low(-x,-z),low(-z,x),low(z,-x))


def checks():
    assert len(A)==606 and len(by_angle)==128
    order = (1135,1008,1199,1194)
    assert [A[i] for i in order]==[7757,-24245,11548,-1297]
    assert turn(0,order)==-24158
    for y in (-7554,-7553):
        start = wrap(y+24158)
        assert turn(start,order)==y and ray(start,-1)[1]>0
    # Any one replacement among all 606 triangles.
    assert not any(turn(0,order[:k]+(i,)+order[k+1:])==-7554
                   for i in W for k in range(4))

    assert not any(turn(15514,[i])==-7554 for i in W)
    tests = []
    for seq in triples(15514,-7554):
        boxes = [((-5900,-5800),(-4400,-4300)),*(BOX[i] for i in seq),
                 ((1685,1941),(-5750,-5580))]
        err = 0
        for j in range(4):
            y = turn(15514,seq[:j])
            err += correction(boxes[j],boxes[j+1],*ray(y,(-1)**j))
        tests.append((err,seq))
    print("1135 to even approach",len(tests),float(min(tests)[0]),min(tests)[1])
    assert len(tests)==272 and min(tests)[0]>1129

    assert 5227 not in T
    assert not any(turn(9468,[i])==-19922 for i in W)
    distances = []
    for seq in triples(9468,-19922):
        boxes = [((-978,-977),(-3942,-3941)),*(BOX[i] for i in seq),
                 ((1619,1620),(-4269,-4268))]
        distances.append((sum(gap(a,b) for a,b in zip(boxes,boxes[1:])),seq))
    budget = sum(F(338.2113037109375)-i for i in range(1,16))
    print("1007 to pre-1044",len(distances),min(distances),float(budget))
    assert len(distances)==736 and min(distances)[0]-budget>3290


if __name__=="__main__":
    checks()
