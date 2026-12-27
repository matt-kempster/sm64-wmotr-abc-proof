"""Inverse test after the wall-758 merger. See last758.md for scope.

Use the Wafel Python from the workspace root with assertions enabled.
Inherit the static-road and contact bounds of before-1190/reverse.py.
Check the last upper-query reflection, with no contact or turn after it.
"""
import csv
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import runpy

P = Path(__file__).resolve().parents[1]
R = runpy.run_path(str(P/"exit-1186/prior1630.py"))
B = R["R"]
E = runpy.run_path(str(P/"even-1189/reverse.py"))
SPEED, DX, DZ = E["SPEED"], E["DX"], E["DZ"]
YAW = -7554
assert (DX, DZ) == R["P"]["dyaw"](YAW, -1)


def direct(targets):
    (a,b,c,d), vs = B["WALLS"][1194]
    assert B["WALLS"][1193][0] == (a,b,c,d) and b == 0 and c > 0
    rate = a*Q(DX) + c*Q(DZ)
    gap = min(a*Q(x) + c*Q(z) + d - 51 for x,z in targets.values())
    assert rate < Q("-0.82437") and gap > Q("815.297")
    print("1193/1194 gap at distance 51:", float(gap), "rate:", float(rate))


def prior(q, origins):
    # Invert one rounded unpushed quarter. The static floor may be any
    # projected local face of the allowed grade, even if another is higher.
    v = SPEED + q//4
    f = E["f32"]
    vx,vz = f(DX*v), f(DZ*v)
    floors = [(f(vx*g/4), f(vz*g/4), vs)
              for (_,g,_,_),vs in B["GROUND"].values()]
    old = {}
    for target,states in origins.items():
        prev = set()
        for x,z in states:
            for dx,dz,vs in floors:
                if min(p[0] for p in vs) > x-dx+2 or max(p[0] for p in vs) < x-dx-2:
                    continue
                for i,j in product(B["undo"](x,dx), B["undo"](z,dz)):
                    if B["contains"](vs,i,j):
                        prev.add((i,j))
        if prev:
            old[target] = prev
    return old


def center(box):
    x,X,z,Z = box[:4]
    return ((x+X)/2,(z+Z)/2), ((X-x)/2,(Z-z)/2)


def options(boxes, radius):
    # Clip against the union's bounding box once before testing each
    # individual output. Every subset uses one common query center.
    union = tuple((max if j%2 else min)(b[j] for b in boxes) for j in range(4))
    p,slack = center(union)
    raw = dict(B["candidates"](p,slack))
    return [(w,raw) for n in range(1,len(raw)+1) for w in combinations(raw,n)
            if B["possible"](p,w,raw,radius,slack)]


def refine(box, candidates, radius):
    p,slack = center(box)
    for walls,raw in candidates:
        result = B["possible"](p,walls,raw,radius,slack)
        if result:
            yield walls,result


def reflections(q, origins):
    boxes = [(i,tuple(map(Q,(x,x,z,z)))) for i,ps in origins.items() for x,z in ps]
    high = options([b for _,b in boxes],50)
    hits = [(i,w,b) for i,box in boxes for w,b in refine(box,high,50)]
    print("q",q,"targets",len(origins),"possible upper contacts",len(hits))
    if not hits:
        return set(), []
    low = options([b for _,_,b in hits],24)
    gaps = []
    for i,w,b in hits:
        angles = {R["P"]["incoming"](j,YAW) for j in w}
        assert len(angles) == 1
        yaw = angles.pop()
        lo,hi = b[4]-60-Q(1,10), b[5]-60+Q(1,10)
        # The lower query can have zero or several contacts. Its input
        # height and the upper height use the same foot Y.
        cases = [b]
        for _,a in refine(b,low,24):
            if a[4]-30-Q(1,10) <= hi and a[5]-30+Q(1,10) >= lo:
                cases.append(a)
        for a in cases:
            for floor,h,_ in R["probes"](a[:4],yaw,1,q,SPEED,SPEED):
                gaps.append((max(lo-Q(h),Q(h)-hi),i,w,yaw,floor))
    return {(i,w) for i,w,_ in hits}, gaps


def controls():
    # Check the same inverse motion and seam filters on the two prepared
    # fractional-X arrivals whose recorded last turn is 1041.
    for directory,route,trial,key,k in [
            ("incoming-1189","upper","prepared","step",21),
            ("feed-1041","approach","both","sample",3695)]:
        with (P/directory/"observations.csv").open() as f:
            rows = {int(r[key]): r for r in csv.DictReader(f)
                    if r["route"] == route and r["trial"] == trial}
        def point(j):
            return float(rows[j]["x"]),float(rows[j]["z"])
        states = {0:{point(k+2)}}
        for q in range(8):
            states = prior(q,states)
        assert point(k) in states[0]
        _,gaps = reflections(8,{0:{point(k)}})
        assert any(g <= 0 and w == (1041,) for g,_,w,_,_ in gaps)
        print(directory,point(k+2),"accepts recorded departure",point(k))


def main():
    with (P/"even-1189/finishes.csv").open() as f:
        targets = {int(r["start_x"]):(float(r["start_x"]),float(r["start_z"]))
                   for r in csv.DictReader(f) if r["A"] == "1" and r["pickup"]}
    assert set(targets) == set(range(1686,1941))
    direct(targets)
    origins = {i:{p} for i,p in targets.items()}
    for q in range(14):
        if q%4 == 0:
            hits,gaps = reflections(q,origins)
            if q in (4,12):
                assert not hits
            else:
                first,last,w,min_y = ((1854,1940,(1189,1190),135) if q==0 else
                                      (1769,1860,(1041,1045),47))
                expected = {(i,w) for i in range(first,last+1)}
                if q == 8:
                    expected.remove((1828,w))
                assert hits == expected
                gap,i,_,yaw,floor = min(gaps)
                assert gap > min_y
                print("  walls",w,"X",first,last,"incoming yaw",yaw,
                      "minimum height gap",float(gap),"at X",i,"floor",floor)
        origins = prior(q,origins)
    assert not origins
    print("No supported 14-quarter unpushed suffix.")
    controls()


if __name__ == "__main__":
    main()
