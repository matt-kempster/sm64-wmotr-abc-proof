"""Integer interval screen for repeated two-height contact at either upper arch post.

Coordinates are thousandths relative to the road-side/uphill vertex,
positive toward the middle of the road and uphill. The screen uses
brake_hold's JP/US mesh and direction coefficients. It allows either
one triangle per rectangular face or an optional second one near seams.
"""
from itertools import product
import math
from pathlib import Path
import sys
from functools import lru_cache
from collections import Counter

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "docs"))
from brake_hold import (MESH, EXTENTS, SIN, params, f, floorheight, yaw, wrap,
                        Corner, TABLES, start, braking)

S = 1000
POSTS = [(51, 1, (1689,1692,1699,1700,1687,1688,1690,1694)),
         (52,-1, (1661,1662,1675,1676,1667,1671,1663,1670))]
DOMAIN = (-S,128*S,-128*S,128*S)
NY = MESH[1220][1]
assert NY == MESH[1541][1]


def validate():
    for width, sign, ids in POSTS:
        for k, i in enumerate(ids):
            a,b,c,d,triangle = MESH[i]
            assert (a,b,c) == [(sign,0,0),(-sign,0,0),(0,0,1),(0,0,-1)][k//2]
            x = 1456 if sign == 1 else 2275
            z = -1668
            assert a*x + c*z + d == [0,-width,0,-51][k//2]
            assert EXTENTS[i][1][0] <= -1850 and EXTENTS[i][1][1] >= -1740
            assert EXTENTS[i][2 if k<4 else 0] == ((z-51,z) if k<4 else
                    tuple(sorted((x,x-sign*width))))
    for road in (1220,1541):
        assert MESH[road][:4]==MESH[1220][:4]
        drag,gain=params(road,-24568)
        assert .126 < gain-drag < .127


def example():
    """An alternative mechanism that survives only three quarters."""
    for sign,x,h,side in [(1,1456,-16385,1689),(-1,2275,16385,1662)]:
        site=Corner('side',x,-1828,-1668,(),(1220,1541))
        TABLES[site]=site.tables()
        initial=start(site,x+sign*50,-1693.25,273.2)
        log=[]
        _,n,_,stop=braking(site,initial,h,history=log)
        assert not n and len(log)==3 and stop=='upper '+str(side)
        assert all(row[2]==(side,) and row[3]==(side,) and row[4]==initial[0]
                   for row in log)
        print('side-only',side,'start',initial,'last quarter',log[-1],stop)


@lru_cache(None)
def zones(width,r,seams):
    # radius thresholds on the two faces and the tangent limits.
    cutpoints = {-400*S,-width-r,-width,-width+r,-r,0,r,400*S}
    if seams:
        cutpoints.update({-34*S,-29*S,-22*S,-17*S})
    cuts=sorted(cutpoints)
    return [(a,b, -2*width<=a+b<=0, abs(a+b)<=2*r,
             abs(a+b+2*width)<=2*r) for a,b in zip(cuts,cuts[1:])]


def parts(lo,hi,width,r,seams):
    for a,b,inside,near,far in zones(width,r,seams):
        if a<=hi and b>=lo:
            yield max(a,lo),min(b,hi),inside,near,far


@lru_cache(None)
def unusual(i,j,r):
    # Find the two adjacent triangles' shared-edge tests. For fixed Y
    # each determinant varies monotonically with the tangent coordinate.
    # Evaluate binary32 around the crossing and check opposite exterior
    # signs. The remaining two edges are the rectangle's outer boundaries.
    triangles = [MESH[k][4] for k in (i,j)]
    a,b = set(map(tuple,triangles[0])) & set(map(tuple,triangles[1]))
    k = 2 if MESH[i][0] else 0
    side = 1 if i>=1687 else -1
    base = -1668 if k else (1456 if side==1 else 2275)
    sign = 1 if k else side
    def det(u,v,w):
        return f(f(f(u[1]-y)*(v[k]-u[k]))-f(f(u[k]-w)*(v[1]-u[1])))
    ans=[]
    for z in range(-1796,-1539):
        y=f(floorheight(1220,1700,z)+(30 if r==24*S else 60))
        t=f(a[k]+(b[k]-a[k])*(y-a[1])/(b[1]-a[1]))
        eps=2**(-13) if abs(t)<2048 else 2**(-12)
        for u,v in ((a,b),(b,a)):
            assert det(u,v,t-2*eps)*det(u,v,t+2*eps)<0
        for w in (t-eps,t,t+eps):
            contacts=0
            for tri in triangles:
                values=[det(tri[l-1],tri[l],w) for l in range(3)]
                contacts+=int(min(values)>=0 or max(values)<=0)
            if contacts!=1:
                ans.append(((z+1668)*S,sign*(w-base)*S,contacts))
    return tuple(ans)


def choices(active,tangent,ids,r,old):
    if not active:
        return (0,)
    if ids:
        extra={count for z,w,count in unusual(*ids,r)
               if old[0] <= z and z-S <= old[1] and tangent[0] <= w <= tangent[1]}
        if extra: return (1,*sorted(extra))
    return (1,)


def move(part,other,width,r,ids,old):
    p,q,_,near,far = part
    if not other[2] or not(near or far):
        yield p,q,0
        return
    # The game computes offsets from the same proposal for every wall.
    # Applying both opposing pushes thus reflects across the midline.
    for a,b in product(choices(near,other,ids[:2],r,old),choices(far,other,ids[2:],r,old)):
        constant=a*r-b*(width+r)
        coefficient=1-a-b
        x,y=constant+coefficient*p,constant+coefficient*q
        yield min(x,y)-4,max(x,y)+4,(int(a>0) | 2*int(b>0))


def probe(window,width,r,seams,allow=15):
    lo,hi,b,t,*old=window
    for x in parts(lo,hi,width,r,seams):
        for z in parts(b,t,51*S,r,seams):
            for xp,zp in product(move(x,z,width,r,seams[:4],old),move(z,x,51*S,r,seams[4:],old)):
                hits=xp[2] | (zp[2]<<2)
                if not hits or hits & allow:
                    yield (*xp[:2],*zp[:2],*old)


def both(windows, width, pre,seams,allow=15):
    # At the start of an update the order is reversed.
    a,b=(50*S,24*S) if pre else (24*S,50*S)
    mid={m for box in windows for m in probe(box,width,a,seams)}
    result={}
    for initial in mid:
        for x,y,z,t,_,_ in probe(initial,width,b,seams,allow):
            x=max(x,DOMAIN[0]); y=min(y,DOMAIN[1])
            z=max(z,DOMAIN[2]); t=min(t,DOMAIN[3])
            if x>y or z>t:
                continue
            # Hull a few windows together. This can only add possibilities.
            key=((x+y)//(8*S),(z+t)//(8*S))
            if key in result:
                i,j,k,l=result[key]
                x,y,z,t=min(x,i),max(y,j),min(z,k),max(t,l)
            result[key]=(x,y,z,t)
    return set(result.values())


def sweep(post,first,last,low,high,limit=24,seam=False,glance=True):
    width,sign,ids=post
    def interval(index,mult):
        vals=[mult*SIN[(i+index)%4096]*NY*v*S/4
              for i in range(first,last) for v in (low,high)]
        return math.floor(min(vals))-2,math.ceil(max(vals))+2
    dx,ex=interval(0,sign)
    dz,ez=interval(1024,1)
    mode=tuple(ids) if seam else ()
    allow = 0
    for axis, i in enumerate(ids[::2]):
        x,_,z,_,_=MESH[i]
        normal=yaw(x,z)
        if any(10922<=abs(wrap(normal-a))<=21845 for a in range(16*first,16*last)):
            allow |= 1<<axis
    boxes={DOMAIN}
    for q in range(limit):
        if q and q%4==0:
            boxes=both({(*h,h[2],h[3]) for h in boxes},width*S,True,mode)
        proposals={(x+dx,y+ex,z+dz,t+ez,*(DOMAIN[2:] if q%4==0 else (z,t))) for x,y,z,t in boxes}
        boxes=both(proposals,width*S,False,mode,allow if glance and q%4==3 else 15)
        if not boxes:
            return q
    return limit


def test(low,high,step=16,limit=24,seam=True,glance=True):
    results=[]
    for post in POSTS:
        bins = Counter()
        unresolved=[]
        for start in range(1024,3073,step):
            last=min(start+step,3073)
            n=sweep(post,start,last,low,high,limit,seam,glance)
            if n==limit:
                for i in range(start,last):
                    k=sweep(post,i,i+1,low,high,limit,seam,glance)
                    if k==limit: unresolved.append(i)
                    bins[k]+=1
            else:
                bins[n]+=last-start
        assert sum(bins.values())==2049
        print('width',post[0],'band',low,high,'glance',glance,
              'quarter budgets',sorted(bins.items()),'still open',unresolved,flush=True)
        results.append((max(bins),unresolved))
    return results


if __name__=='__main__':
    validate()
    example()
    controls=test(272,273)
    assert 2560 in controls[0][1] and 1536 in controls[1][1]
    relaxed=test(273,274,glance=False)
    assert [u for _,u in relaxed]==[[3071,3072],[1024,1025]]
    main=test(273,274)
    assert all(n<=5 and not u for n,u in main)
    high=test(298,303,glance=False)
    assert all(n<=5 and not u for n,u in high)
