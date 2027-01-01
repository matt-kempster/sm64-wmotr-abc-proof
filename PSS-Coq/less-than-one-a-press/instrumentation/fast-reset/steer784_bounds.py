"""Check the BrushEntry and BrushSlow premises on recorded JP calculator rows.

The algebra below fits existential witnesses for HillFuel.turn. They do
not select any game input. The exact raw inputs are in the CSVs.
"""
import csv
from fractions import Fraction as F
from math import sqrt
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from steer784 import opening, NX, NZ, tick, observe
from brush_alt784 import history, origin

# Exact slope terms proved separately in Brush784.slopes.
gx,gz=F(11628556,33554432),F(8845569,8388608)


def turn(x,z,p,q):
    # Fit the length first. For t=1/f solve |(tp,tq)-gravity|^2=oldSpeed^2.
    # A float proposes candidates, then every inequality uses rational numbers.
    s=x*x+z*z
    t=p*p+q*q
    b=gx*p+gz*q
    f=F(float(t)/(float(b)+sqrt(float(b*b+t*(s-gx*gx-gz*gz)))))
    f=min(F(10000015,10000000),max(F(95,100),f))
    a,h=p/f-gx,q/f-gz
    # Match directions before the length correction.
    c=h*x-a*z
    b=h*z+a*x
    k=F(-2*float(c)/(float(b)+sqrt(float(b*b-4*a*z*c))))
    k=min(F(5001,100000),max(-F(5001,100000),k))
    u=x+z*k
    v=z-u*k
    r=F(sqrt(float(s/(u*u+v*v))))
    e,j=a-u*r,h-v*r
    assert -F(5001,100000)<=k<=F(5001,100000)
    assert F(998,1000)<=r<=F(1002,1000)
    assert F(95,100)<=f<=F(10000015,10000000)
    assert max(abs(e),abs(j))<=F(1,1000)
    assert a*a+h*h<=s+F(4,100)
    assert (u*r+e+gx)*f==p and (v*r+j+gz)*f==q
    return max(abs(e),abs(j))


def short(x):
    return (x+32768)%65536-32768


def check(name,arc,g,mesh):
    with Path(__file__).with_name(name+".csv").open() as src:
        rows=list(csv.DictReader(src))
    # Verify the recorded samples again, including the identity of each
    # quarter-step wall push. The projected displacement is measured below.
    for row in rows:
        tick(g,tuple(int(row[k]) for k in ("buttons","sx","sy")))
        p=observe(g,mesh)
        assert "child" in p["events"] and "pickup" not in p["events"]
        assert (p["x"],p["y"],p["z"])==tuple(float(row[k]) for k in ("x","y","z"))
        assert int(row["floor"])==p["floor"]
        if row["wall"]:
            assert p["pushes"]==[784]*4
        else:
            assert not p["pushes"]
    def vec(row):
        return tuple(F(float(row[k])) for k in ("vx","vz"))
    def face(row):
        return int(row.get("face",row.get("facing")))
    def pos(row):
        return F(float(row["x"]))
    first=next(i for i,row in enumerate(rows) if row["wall"]=="784")
    start=max(i for i in range(first) if vec(rows[i])[0]<=0)
    initial=rows[start]
    assert -5950<=pos(initial)<=-5870 and vec(initial)[1]>=0
    err=0
    t_error=0
    slow_steps=[]
    for i in range(start+1,len(rows)):
        a,row=rows[i-1:i+1]
        x,z=vec(a)
        p,q=vec(row)
        assert a["floor"]=="1404"
        assert p>0 and q>0
        err=max(err,turn(x,z,p,q))
        if i<first:
            assert not row["wall"] and pos(a)<=pos(row)<=-5870
            assert pos(row)-pos(a)>=F(99,100)*p-F(1,100)
            continue
        assert row["wall"]=="784" and int(row["pushes"])==4
        assert 10922<=abs(short(-16669-face(row)))<=21845
        if i==first:
            assert q>=F(59,100)*p+F(66,100)
            assert q>=F(18,10) and p<=F(52,100)*q
            assert -5500<=(face(row)+16384)%32768-16384<=5177
            continue
        assert z<=F(184,10)
        dx=pos(row)-pos(a)
        dz=F(float(row["z"]))-F(float(a["z"]))
        dt=F(NZ)*dx-F(NX)*dz
        velocity=F(NZ)*p-F(NX)*q
        # All these movements begin and stay on 1404 except the final
        # contact in the stomach slide. Allow different quarter slopes.
        assert velocity>0 and dt>=F(99,100)*velocity-F(1,100)
        t_error=max(t_error,F(99,100)*velocity-dt)
        if p>=24:
            slow_steps.append(float(dt))
            assert dt>F(1044,100)
        u,v=min(p,q),max(p,q)
        s=int(row["slide"])
        assert any(abs(1024*u-n*v)<=v and s==(y if p<=q else 16384-y)
                   for n,y in enumerate(arc))
        # The participating traces stay in this half-turn branch.
        d=short(face(a)-s+32768)
        assert -16384<d<16384 and short(face(a)-max(-512,min(512,d)))==face(row)
        assert q>=F(18,10) and p<=F(213419,100000)*q
    # Independently propagate an affine bound for the last six turns.
    # The proof's face index at the start of this block is at most 14.
    # If x <= m*z-b then A=x+k*z <= (m+K)*z-b. With A>=0,
    # m'*(z-k*A)-A >= (1+K*m')*b. The exact rational update below
    # accounts for the source velocity normalization, gravity and loss.
    start6=rows[-7]
    assert (face(start6)+16384)%32768-16384<=2105
    u,v=vec(start6)
    assert u<=F(139790,100000)*v
    # Independent test for a third qualifying update. To have a chance
    # on or before update 4, even an initial 1.348 ratio cannot suffice.
    m,b,K=F(1348,1000),F(0),F(5001,100000)
    for _ in range(4):
        assert 1-K*(m+K)>0
        m=(m+K)/(1-K*(m+K))
        b=F(95,100)*(m*F(1049,1000)-F(351,1000)+F(998,1000)*(1+K*m)*b)
        assert b>0 and (24+b)/m>14
    print("initial X/Z",float(u/v),"fourth Z floor from ratio <=1.348",float((24+b)/m))
    # The last six frames of the stomach-slide lines start with a
    # stronger ratio than is implied by the face alone.
    narrow=u<=F(133,100)*v
    m=F(133,100) if narrow else F(139790,100000)
    b=F(0)
    thresholds=[]
    good=[]
    for row in rows[-6:]:
        p,q=vec(row)
        assert q>=F(18,10) and p>F(56,100)*q
        # p/f >= 1.008/1.0000015 > 0.351 implies A>0.
        assert F(56,100)*F(18,10)>F(351,1000)*F(10000015,10000000)
        assert 1-K*(m+K)>0
        m=(m+K)/(1-K*(m+K))
        b=F(95,100)*(m*F(1049,1000)-F(351,1000)+F(998,1000)*(1+K*m)*b)
        assert b>0 and p<=m*q-b
        thresholds.append((24+b)/m)
        if p>=24 and q<=14:good.append(int(row["sample"]))
    if narrow:
        # For an arbitrary suffix, count only consecutive p>0.56q turns
        # ending at the tested velocity. A lower-ratio turn resets the
        # 1.33 start bound. Hence a success on turn j<=4 would need one
        # of thresholds[:j] <=14, which the exact inequalities exclude.
        assert all(x>14 for x in thresholds[:4])
        assert all(x>F(12595,1000) for x in thresholds)
        assert len(good)<=2
        print("Z floors at X=24 by suffix length",[round(float(t),6) for t in thresholds],
              "samples with X>=24 and Z<=14",good)
    if name=="brush784_pair":
        assert narrow and good==[6683,6684]
    assert (24+b)/m>F(12027,1000)
    assert F(999,1000)/m>F(28,1000)
    dt_min=F(99,100)*(F(999,1000)*(24+b)/m-F(28,1000)*24)-F(1,100)
    assert dt_min>F(1121,100)
    print("last six, Z floor at actual X",float((p+b)/m),
          "Z floor at X=24",float((24+b)/m),"projection floor",float(dt_min))
    print(name,initial["sample"],rows[first]["sample"],rows[-1]["sample"],
          "fitted turns",len(rows)-1-start,"largest error",float(err),
          "min X",float(pos(initial)),"last direct entry lower bound",float(F(59,100)*p+F(66,100)),
          "max projection shortfall",float(t_error),"projected steps at X speed >=24",slow_steps)


if __name__=="__main__":
    if not __debug__:raise SystemExit("Assertions required")
    g,mesh,_=opening([6640])
    arc=[g.read(f"gArctanTable[{k}]") for k in range(1025)]
    assert -F(NX)>=F(999,1000) and F(NZ)>=-F(28,1000)
    assert (F(99,100)*(F(999,1000)-F(28,1000)*F(213419,100000))*F(11245,1000)
            -F(1,100)>F(1044,100))
    check("steer784_charged",arc,g,mesh)
    h,mesh,roots=origin(history("belly"),[6636])
    check("brush_alt784_least",arc,h,mesh)
    h.load_state(roots[6636])
    check("brush784_trim",arc,h,mesh)
    h.load_state(roots[6636])
    check("brush784_pair",arc,h,mesh)
    h.load_state(roots[6636])
    check("brush784_early",arc,h,mesh)
