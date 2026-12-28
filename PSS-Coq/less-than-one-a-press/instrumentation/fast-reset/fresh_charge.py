"""Nearby stationary-quarter calculator for first-slide braking access.

Float64 polygon screen, independent of Rocq and JP. Use the initial lower
query (x,z) as coordinates. Shift by lower walls, then upper walls,
with each query evaluated at a common point. For vertical walls the
corrected point is affine. Clip it against the support and projected wall
triangles. The length of the correction is convex so its maximum is at
a vertex. Omitted contacts and missing ceilings can give false positives.
See fresh_charge.md for scope, tolerances and the JP comparison.
"""
import sys
from pathlib import Path
from math import hypot,sin,cos,pi
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'docs'))
from charge_sites import MESH,EXTENTS,FLOORS,WALLS,nearby,gain

def clip(poly,func):
    if not poly:return []
    out=[]
    prev=poly[-1]
    a=func(*prev)
    for pt in poly:
        b=func(*pt)
        if (a<0)!=(b<0):
            t=a/(a-b)
            out.append(tuple(x+t*(y-x) for x,y in zip(prev,pt)))
        if b>=0:out.append(pt)
        prev,a=pt,b
    return out

def shift(x,z,group,r):
    u,v=x,z
    for w in group:
        a,b,c,d,_=MESH[w]
        assert b==0
        t=r-(a*x+c*z+d)
        u+=t*a
        v+=t*c
    return u,v

def query(poly,w,r,prior):
    a,b,c,d,t=MESH[w]
    assert b==0
    j=2 if abs(a)>.707 else 0
    lo,hi=EXTENTS[w][j]
    for sign in (-1,1):
        def bound(x,z):
            u,v=shift(x,z,prior,24)
            return r+.1-sign*(a*u+c*v+d)
        poly=clip(poly,bound)
    poly=clip(poly,lambda x,z:shift(x,z,prior,24)[j//2]-lo+.1)
    return clip(poly,lambda x,z:hi+.1-shift(x,z,prior,24)[j//2])

def groups(poly,prior,options,r,chosen=()):
    yield poly,chosen
    for j,w in enumerate(options):
        q=query(poly,w,r,prior)
        if q:yield from groups(q,prior,options[j+1:],r,chosen+(w,))

def end(x,z,lo,hi):
    return shift(*shift(x,z,lo,24),hi,50)

def on_floor(p,i,l,u):
    t=MESH[i][4]
    for a,b in zip(t,t[1:]+t[:1]):
        dx,dz=b[0]-a[0],b[2]-a[2]
        def holds(x,z):
            X,Z=end(x,z,l,u)
            return (X-a[0])*dz-(Z-a[2])*dx+2.1*(abs(dx)+abs(dz))
        p=clip(p,holds)
    return p

def heights(p,i,l,u):
    a,b,c,d,_=MESH[i]
    for group,h in [(l,30),(u,60)]:
        for w in group:
            n,_,_,_,t=MESH[w]
            axis=2 if abs(n)>.707 else 0
            r,s,v=t
            det=(s[axis]-r[axis])*(v[1]-r[1])-(s[1]-r[1])*(v[axis]-r[axis])
            assert det
            sign=1 if det>0 else -1
            for m,q in zip(t,t[1:]+t[:1]):
                dx,dy=q[axis]-m[axis],q[1]-m[1]
                def edge(x,z):
                    X,Z=end(x,z,l,u)
                    y=-(a*X+c*Z+d)/b+h
                    k=(x,z) if h==30 else shift(x,z,l,24)
                    return sign*(dx*(y-m[1])-dy*(k[axis//2]-m[axis]))+3*abs(dx)+.1*abs(dy)
                p=clip(p,edge)
                if not p:return []
    return p

def viable(i,p,l,u):
    a,b,c,_,_=MESH[i]
    def downhill(x,z):
        X,Z=end(x,z,l,u)
        return a*(x-X)+c*(z-Z)+2*hypot(a,c)
    p=clip(p,downhill)
    if not u:return p
    # The upper last wall must be glancing, i.e. the absolute normal
    # component is at most 1/sqrt(3) times the tangential component.
    # Accept any possible last upper wall and allow angular slack.
    out=[]
    for w in u:
        e,_,f,_,_=MESH[w]
        for s in (-1,1):
            q=p
            for t in (-1,1):
                def gl(x,z):
                    X,Z=end(x,z,l,u)
                    dx,dz=x-X,z-Z
                    return .59*s*(e*dz-f*dx)+2-t*(dx*e+dz*f)
                q=clip(q,gl)
            out.extend(q)
    return out

def scan(i,cone=None):
    (x0,x1),(y0,y1),(z0,z1)=EXTENTS[i]
    p=[(x0-132,z0-132),(x1+132,z0-132),(x1+132,z1+132),(x0-132,z1+132)]
    lo=[j for j in WALLS if nearby(i,j,180,65)]
    hi=[j for j in WALLS if nearby(i,j,520,65)]
    for q,l in groups(p,(),lo,24):
        assert len(l)<=6
        for t,u in groups(q,l,hi,50):
            # One lower contact can cancel <=48 units. This is far less
            # than a +304 quarter on the local grades.
            if not (u or len(l)>1):continue
            count['groups']+=1
            t=on_floor(t,i,l,u)
            if not t: continue
            count['floor']+=1
            t=heights(t,i,l,u)
            if not t: continue
            count['height']+=1
            if cone:
                # Accept either speed sign, constrain the direction of travel.
                for sign,a in ((1,cone[0]),(-1,cone[1])):
                    dx,dz=sin(a*pi/32768),cos(a*pi/32768)
                    def inside(x,z):
                        X,Z=end(x,z,l,u)
                        return sign*((x-X)*dz-(z-Z)*dx)+2
                    t=clip(t,inside)
            t=viable(i,t,l,u)
            if not t: continue
            count['direction']+=1
            for x,z in t:
                X,Z=end(x,z,l,u)
                yield (hypot(X-x,Z-z)+1.6)*4/MESH[i][1],i,l,u,X,Z

def run(cone=None):
    pool=[i for i in FLOORS if nearby(i,1510,500,450)]
    print('supports',len(pool),'gaining',sum(gain(i)>0 for i in pool))
    hits=[]
    for i in pool:
        if gain(i)<=0:continue
        r=list(scan(i,cone))
        if r: print(i,max(r))
        hits+=r
    print(count)
    winners={(i,l,u) for v,i,l,u,x,z in hits if v>=304}
    print('high',len(winners),sorted(winners))
    return winners

count=Counter()
if __name__=='__main__':
    bend=max(p for p in scan(1466) if p[2]==(1155,1195) and not p[3])
    assert bend[0]>378.825
    print("bend control",bend)
    count.clear()
    assert len(run())==8
    count.clear()
    assert run((-17040,-11760))=={(1514,(1044,1045),()),(1516,(1041,1045),())}
