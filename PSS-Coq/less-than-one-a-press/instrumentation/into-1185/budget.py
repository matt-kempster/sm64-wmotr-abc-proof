"""Conditional distance checks, not a game engine proof. Run from workspace root."""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
import csv

def read(path):
    mesh = {}
    for line in path.read_text().splitlines():
        i, *cols = line.split()
        n = tuple(F(float(t)) for t in cols[:4])
        vs = [tuple(map(int, cols[j:j+3])) for j in (4,7,10)]
        mesh[int(i)] = n, vs
    assert len(mesh) == 1126
    return mesh

def top(mesh, cut):
    # Condition on a floor projection on the upper road, including
    # vertices in the height band or spanning that band.
    vals = []
    for (_,v,_,_), vs in mesh.values():
        if v <= F('.01') or max(p[1] for p in vs) < -2700 or min(p[1] for p in vs) > -1800:
            continue
        zs = []
        for (x,_,z),(xx,_,zz) in zip(vs,vs[1:]+vs[:1]):
            if x == cut:
                zs.append(F(z))
            if min(x,xx) < cut < max(x,xx):
                zs.append(z + F((cut-x)*(zz-z),xx-x))
        if zs and min(zs) <= -2810:
            vals.append(min(max(zs), F(-2810)))
    return max(vals)

def bound(v, first, cuts, axes, X=2180, Z=-4104, span=2):
    # first = supported distance to X=-2003. The first Z bound there
    # is a lower bound, all subsequent cut Z bounds are upper bounds.
    assert len(cuts)==len(axes)
    assert all(a*a+b*b<=100000**2 for a,b in axes)
    assert axes[0][1] <= 0
    assert all(b<=d for (_,b),(_,d) in zip(axes,axes[1:]))
    d = F(first)
    for (x,z),(xx,zz),(a,b) in zip(cuts,cuts[1:],axes):
        d += F(a*(xx-x)+b*(zz-z),100000)
    x,z = cuts[-1]
    a,b = axes[-1]
    # For span=2 the projected displacement of the omitted two updates
    # satisfies 0.4 dX + dZ <= 1 including one unit of error.
    if span==2:
        assert 5*a==2*b
    d += F(a*(X-x)+b*(Z-z-(span==2)),100000)
    s = F(10546107,32768) + 3 + span
    n = int(v-s)+1
    cap = n*(v-F(n-1,2))
    print('%.5f required, %d moves %.5f available, %.5f extra' % (d,n,cap,d-cap))
    return d-cap

def main(mesh):
    # 1135 signed plane distance <=50.1 and departure X<=-5700.
    (a,b,c,o),_ = mesh[1135]
    assert 0<a<c and b==0 and (o-F('50.1')+(c-a)*5700)/c >= 10187
    # Negative speed, yaw -12235. Last two incoming updates on this
    # heading allow positive multiples of the motion and push vectors.
    dx, dz = F('0.9221086502075195'), F('-0.38693100214004517')
    assert 2*dx+5*dz <= 0
    for j in (890,1183,1185,1186):
        (u,v,w,_),_ = mesh[j]
        assert 2*u+5*w<=0
    cuts = [(-2003,-4217),(-31,-5634),(620,-5702)]
    axes = [(81208,-58353),(100000,0)]
    print('After 3637, two final updates')
    assert bound(F('352.784'),5807-2003,cuts,axes+[(37136,92840)])>97
    print('After 3637, one update before joining, right rail region')
    assert bound(F('352.784'),5807-2003,cuts,axes+[(67500,73780)],2180,-4000,1)>17
    print('After 3608, arbitrary turn time, one additional cut')
    assert top(mesh,1184)==-5235 and top(mesh,919)==-5544
    cuts.insert(2,(308,-5717))
    cuts.append((1184,-5235))
    axes = [axes[0],(97131,-23781),(99884,4802),(77000,63800),(37136,92840)]
    assert bound(F('381.808'),6092+10187-2003,cuts,axes)>2
    print('After 3608, arbitrary turn time, two additional cuts')
    cuts.insert(-1,(919,-5544))
    axes[-2:-1] = [(88400,46700),(65095,75910)]
    assert bound(F('381.808'),6092+10187-2003,cuts,axes)>15
    print('After 3608, actual 1185 target area')
    assert bound(F('381.808'),6092+10187-2003,cuts,axes,2224,-4073)>60

if __name__=='__main__':
    import sys
    main(read(Path(sys.argv[1])))
