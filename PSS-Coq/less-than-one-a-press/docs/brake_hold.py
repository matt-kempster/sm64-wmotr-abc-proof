"""Forward calculator for the two-probe braking hypothesis.

This is a local, conditional movement model. A recorded arch charge can
check the arithmetic. All other starting positions here are calculated.
No input history reaching them is assumed.
"""
from dataclasses import dataclass
from functools import lru_cache
from math import sqrt
import argparse
from struct import Struct

from charge_sites import (
    EXTENTS, FLOORS, MESH, SIN, WALLS, contains, wrap, yaw
)

F32 = Struct('<f')


def f(a):
    return F32.unpack(F32.pack(a))[0]


def in_area(i, x, y, z, margin):
    (x0, x1), (y0,y1), (z0,z1) = EXTENTS[i]
    return (x0-margin<=x<=x1+margin and z0-margin<=z<=z1+margin and
            y0-margin<=y<=y1+margin)


def floorheight(i,x,z):
    a,b,c,d,t=MESH[i]
    return f(-f(f(f(a*int(x))+f(c*int(z)))+d)/b)


def floor_tol(i,x,z):
    a,b,c,d,t=MESH[i]
    if not contains(int(x),int(z),t,0,2):
        return None
    return floorheight(i,x,z)


def probe(walls,x,y,z,r):
    # Preserve x and z separately from the position receiving all corrections.
    xx,zz=x,z
    out=[]
    for i in walls:
        a,b,c,d,t=MESH[i]
        (x0,x1),(y0,y1),(z0,z1)=EXTENTS[i]
        if not y0<=y<=y1:
            continue
        if abs(a)>.707:
            if z<z0 or z>z1:
                continue
        elif x<x0 or x>x1:
            continue
        dist=f(f(f(f(a*x)+f(b*y))+f(c*z))+d)
        if abs(dist)>r:
            continue
        if abs(a)>.707:
            if not contains(z,y,t,2,1):
                continue
        elif not contains(x,y,t,0,1):
            continue
        xx=f(xx+f(a*f(r-dist)))
        zz=f(zz+f(c*f(r-dist)))
        out.append(i)
    return xx,zz,tuple(out)


@lru_cache(None)
def params(i,h):
    a,b,c,_,_=MESH[i]
    grade=f(sqrt(f(f(a*a)+f(c*c))))
    factor,drag=(f(2.7),f(1.4)) if i>=1782 else (f(5.3),f(.4))
    acc=f(factor*grade) if b < f(.9998477) else 0.
    if abs(wrap(yaw(a,c)-h))>=16384:
        acc=-acc
    return drag,acc


@dataclass(frozen=True)
class Corner:
    name: str
    x: int
    y: int
    z: int
    pair: tuple[int,int]
    road: tuple[int,...]

    def tables(self):
        walls=tuple(i for i in WALLS if in_area(i,self.x,self.y,self.z,240))
        floors=tuple(sorted((i for i in FLOORS if in_area(i,self.x,self.y,self.z,240)),
                            key=lambda j:-EXTENTS[j][1][1]))
        return walls,floors


CORNERS=(
    Corner("arch",1456,-1828,-1668,(1688,1689),(1220,1541)),
    Corner("1155",-1940,-3096,-4136,(1155,1195),(1458,1466,1467)),
    Corner("828",-5233,3297,1164,(828,829),(826,830)),
    Corner("840",-5097,4301,-4685,(840,852),(851,855)),
    Corner("894",1456,-1945,-2810,(894,1050),(1541,1220)),
)
TABLES={k:k.tables() for k in CORNERS}


def floor(floors,x,y,z):
    for i in floors:
        h=floor_tol(i,x,z)
        if h is not None and int(y)>=f(h-78):
            return i,h
    return None,None


def start(site,x,z,v):
    i,y=floor(TABLES[site][1],x,site.y,z)
    if i not in site.road:
        return None
    return f(x),y,f(z),f(v),i


def braking(site,state,h,limit=1600,history=None,reverse=False):
    """Stop on leaving the local road, on an upper contact that would
    terminate a fast forward braking update or on losing positive speed.
    Return only the completed clean updates as a measurement of the hold.
    """
    x,y,z,v,i=state
    walls,floors=TABLES[site]
    if reverse:
        walls=walls[::-1]
    sn,cs=SIN[(h//16)%4096],SIN[(h//16+1024)%4096]
    paired=0
    for j in range(limit):
        drag,acc=params(i,h)
        speed=f(f(v-drag)+acc)
        if speed<=0:
            return state,j,paired,"stop"
        vx,vz=f(speed*sn),f(speed*cs)
        for q in range(4):
            ny=MESH[i][1]
            xx,zz=f(x+f(ny*(vx/4))),f(z+f(ny*(vz/4)))
            xx,zz,lo=probe(walls,xx,f(y+30),zz,24)
            xx,zz,hi=probe(walls,xx,f(y+60),zz,50)
            if len(lo)>=2:
                paired+=1
            if abs(xx-site.x)>128 or abs(zz-site.z)>128:
                return state,j,paired,"outside"
            contact,yy=floor(floors,xx,y,zz)
            if contact not in site.road:
                return state,j,paired,("left modeled floors" if contact is None else "floor "+str(contact))
            if yy<y-100:
                return state,j,paired,"air"
            if q==3 and hi:
                a,_,c,_,_=MESH[hi[-1]]
                if not 10922<=abs(wrap(yaw(a,c)-h))<=21845:
                    return state,j,paired,"upper "+str(hi[-1])
            x,y,z,i=xx,yy,zz,contact
            if history is not None:
                history.append((j+1,q+1,lo,hi,x,y,z,speed,i))
        v=speed
        state=(x,y,z,v,i)
    return state,limit,paired,"limit"


def bias(site):
    a,b=site.pair
    u,v=MESH[a],MESH[b]
    return yaw(-u[0]-v[0],-u[2]-v[2])


def seed(site,h,v,margin=1,shift=0):
    """Back up from a lower probe just behind the shared vertex."""
    sn,cs=SIN[(h//16)%4096],SIN[(h//16+1024)%4096]
    ny=MESH[site.road[0]][1]
    x=site.x-sn*(v*ny/4-margin)+cs*shift
    z=site.z-cs*(v*ny/4-margin)-sn*shift
    return start(site,x,z,v)


def quick():
    s=CORNERS[0]
    init=start(s,1480,-1644,74.919)
    print("arch reference",init,braking(s,init,-24568,2000))
    for site in CORNERS:
        print(site.name,"bisector",bias(site))
        for v in [36,75,100,120,140,180,200,220,240,260,280,320,360]:
            trials=[]
            for k in range(bias(site)//16-3,bias(site)//16+4):
                h=wrap(16*k)
                for m in (1,5,10,16,20):
                    init=seed(site,h,v,m)
                    if init is None:
                        continue
                    end,n,p,reason=braking(site,init,h)
                    trials.append((end[3],n,h,m,p,reason))
            if trials:
                print(v,max(trials))


def transfer_test():
    """Reproduce the near-threshold search separately from the coarse scan."""
    arch,site=CORNERS[:2]
    reference=start(arch,1480,-1644,74.919)
    end,n,paired,exit_reason=braking(arch,reference,-24568,2000)
    assert n==1568 and abs(end[3]-272.800262)<.001
    print("arch scale check",end,n,paired,exit_reason)
    h=-25552
    for v in (118,191,192,220):
        # These phases differ from the two-axis search below.
        state=seed(site,h,v,2 if v in (118,220) else .002)
        print("first-probe family",state,braking(site,state,h))
    for k in range(1905,1926):
        v=k/10
        rx=site.x-v*MESH[1466][1]*SIN[h//16]/4
        rz=site.z-v*MESH[1466][1]*SIN[(h//16+1024)%4096]/4
        good=[]
        for a in range(16):
            for b in range(16):
                state=start(site,rx-.0006-.02*a,rz-.0006-.02*b,v-.741586)
                if state is None:
                    continue
                end,n,paired,_=braking(site,state,h,10)
                if n==10 and paired==40:
                    good.append((a,b,state))
        print(f"{v:.1f} first speed, {len(good)}/256 survive ten paired updates")
        if good:
            a,b,state=good[0]
            print("first",a,b,state)
            for reverse in (False,True):
                history=[]
                end,n,paired,why=braking(site,state,h,history=history,reverse=reverse)
                assert n==254 and abs(end[3]-378.825409)<.001
                assert all(set(r[2])=={1155,1195} and not r[3] and r[8]==1466
                           for r in history[:4*n])
                print("reverse",reverse,end,n,paired,why)
                print("first and last recorded quarters",history[0],history[-1])
            return
    raise AssertionError("Near-threshold case missing")


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--coarse",action="store_true",help="compare all five bends")
    if parser.parse_args().coarse:
        quick()
    else:
        transfer_test()
