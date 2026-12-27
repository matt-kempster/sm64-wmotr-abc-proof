"""Local phase search for the PSS bend. Run via python -B docs/bend_entry.py.

Positive braking with first-person retained, no action changes supplied.
Every start including the successful control is constructed, not replayed.
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from collections import Counter
from brake_hold import (FLOORS as ALL_FLOORS, WALLS as ALL_WALLS, in_area,
                        floor_tol,CORNERS, TABLES, MESH, SIN, f, floor, params,
                        probe, seed, start, wrap, yaw, braking)

SITE = CORNERS[1]
A, B = SITE.pair
WALLS, FLOORS = TABLES[SITE]
X, Z = SITE.x, SITE.z
H = -25552


def direction(h):
    return SIN[h//16], SIN[h//16+1024]


def projection():
    """Enclose the pre-pair point along both normals, errors as in report."""
    n = [(MESH[i][0], MESH[i][2]) for i in (A,B)]
    rho = sum(a*b for a,b in zip(*n))
    grades = [MESH[i][1] for i in SITE.road]
    ds=[]
    for h in range(-25856,-25168):
        u,w=direction(h)
        for a,c in n:
            for g in grades:
                ds.append(-g*(a*u+c*w)/4)
    print('dot',rho,'projected travel per speed',min(ds),max(ds))
    # Round out. d is speed times the projected quarter travel coefficient.
    assert .88<=rho<=.89 and min(ds)>.226 and max(ds)<.24
    # A.Q1 = 24+rho*(24-B.Q0)-d1A + error <= 0.
    # Bound -B.Q0, then B.P = B.Q0+d0B+error. Swap A and B too.
    depth = (202*.24+.2-24*(1+.88))/.88
    lo,hi=189*.226-depth-.1,200*.24+.1
    print('pre-pair projection',lo,hi,'before one empty',lo+187*.226-.1)
    assert lo>38 and hi<49 and lo+187*.226-.1>80


def simulate(st,h,limit=15,reverse=False,wide=False):
    """Same local surfaces as brake_hold, but retain fatal contacts too."""
    walls=WALLS[::-1] if reverse else WALLS
    sn,cs=direction(h)
    x,y,z,v,i=st
    hist=[]
    for j in range(1,limit+1):
        drag,acc=params(i,h)
        if v<=drag:
            return hist,'stop'
        v=f(f(v-drag)+acc)
        vx,vz=f(v*sn),f(v*cs)
        for q in range(1,5):
            ny=MESH[i][1]
            xx,zz=f(x+f(ny*(vx/4))),f(z+f(ny*(vz/4)))
            if wide:
                walls=[k for k in ALL_WALLS if in_area(k,xx,y,zz,200)]
                if reverse: walls.reverse()
            xx,zz,lo=probe(walls,xx,f(y+30),zz,24)
            xx,zz,hi=probe(walls,xx,f(y+60),zz,50)
            candidates=FLOORS
            if wide:
                candidates=sorted((j0 for j0 in ALL_FLOORS if in_area(j0,xx,y,zz,1600)),
                                  key=lambda j0:-max(p[1] for p in MESH[j0][-1]))
            k,yy=floor(candidates,xx,y,zz)
            hist.append((j,q,lo,hi,v,k,xx,zz))
            if k is None or (not wide and (abs(xx-X)>128 or abs(zz-Z)>128 or k not in SITE.road)):
                return hist,'outside'
            if yy<y-100:
                return hist,'air'
            # Earlier HIT_WALL_CONTINUE_QSTEPS is overwritten on the next
            # quarter. A blocked floor/ceiling would stop earlier, not modeled.
            if q==4 and hi:
                a,_,c,_,_=MESH[hi[-1]]
                if not 10922<=abs(wrap(yaw(a,c)-h))<=21845:
                    return hist,'bonk'
            x,y,z,i=xx,yy,zz,k
    return hist,'limit'


def pair(row):
    return row[2] in ((A,B),(B,A)) and not row[3]


def phase(h,v,q,dx,dz):
    # Aim q at a chosen lower-probe offset before any intervening pushes.
    u,w=direction(h)
    g=MESH[1466][1]
    return start(SITE,X+dx-u*q*v*g/4,Z+dz-w*q*v*g/4,v-params(1466,h)[1]+f(.4))


def earlier():
    # Focused refinement: first sustained Q4 specimen on the .02 grid.
    s=phase(H,190.44,4,-.1206,-.0006)
    u,w=direction(H)
    x,y,z,v,i=s
    for k in range(80):
        cand=[]
        for t in ALL_FLOORS:
            if not in_area(t,x,y,z,140):continue
            xx=f(x-f(MESH[t][1]*(f(v*u)/4)))
            zz=f(z-f(MESH[t][1]*(f(v*w)/4)))
            yy=floor_tol(t,xx,zz)
            if yy is not None and abs(yy-y)<80:
                cand.append((xx,yy,zz,t))
        if not cand:
            print('no predecessor in screen',k+1)
            break
        x,y,z,i=cand[0]
        if k==14:
            near=(997,1001,1008,1009)
            a,_,c,d,_=MESH[1009]
            print('15th predecessor',i,x,y,z,'offset',a*x+c*z+d,
                  'isolated lower',probe(near,x,f(y+30),z,24),
                  'isolated upper',probe(near,x,f(y+60),z,50))
        if k%4==3:
            drag,acc=params(i,H)
            v=f(f(v-acc)+drag)
            st=(x,y,z,v,i)
            a,r=simulate(st,H,k//4+1,wide=True)
            print('back',k+1,st,r,'contacts',[(j,q,lo,hi) for j,q,lo,hi,*_ in a if lo or hi])
            if not any(row[2] or row[3] for row in a) and r=='limit' and a[-1][-2:]==(s[0],s[2]) and a[-1][5]==s[4] and a[-1][4]==s[3]:
                print('forward match',k+1)
    a,r=simulate(s,H,2)
    print('direct',s,*a,sep='\n')
    for rev in (False,True):
        print('end',rev,braking(SITE,s,H,reverse=rev))


def series():
    s=seed(SITE,H,118,2)
    hist,reason=simulate(s,H,110)
    assert reason=='bonk' and len(hist)==392
    print('slow',s,reason)
    print(*hist[-5:],sep='\n')
    control=phase(H,191.2,1,-.0606,-.0006)
    print('control',control,braking(SITE,control,H))
    # Sweep actual starts from +180 to +190 on approaches 1 to 3
    # quarters before impact. Vary position around the double-contact edge.
    for name in ('interleaved','upper','direct'):
        stats=Counter()
        event=Counter()
        winners={}
        for h in range(-25856,-25168,16):
            u,w=direction(h)
            g=MESH[1466][1]
            for v in ((185,188,189.5,190) if name!='direct' else
                      (190,190.5,191,191.5,192,194,196,198,200)):
                if name=='interleaved':
                    offsets=[(-u*r+w*t,-w*r-u*t) for r in (-24.8,-24,-23,-21)
                             for t in (-1,-.25,0,.25,1)]
                elif name=='upper':
                    offsets=[(u*v*g/4+dx,w*v*g/4+dz)
                             for dx in (.01,.25,1,2,4) for dz in (.01,.25,1,2,4)]
                else:
                    offsets=[(-dx,-dz) for dx in (.002,.1,.3,.7) for dz in (.002,.1,.3,.7)]
                for q in (1,2,3,4):
                    for dx,dz in offsets:
                        st=phase(h,v,q,dx,dz)
                        if st is None: continue
                        hist,reason=simulate(st,h)
                        stats['trials']+=1
                        stats[reason]+=1
                        if any(len(r[2])==1 or len(r[3])==1 for r in hist):
                            stats['single']+=1
                        if any(len(r[3])>=2 for r in hist):stats['upper pair']+=1
                        if any(r[3] and r[1]<4 for r in hist):stats['early upper']+=1
                        idx=next((j for j in range(len(hist)-1)
                                  if pair(hist[j]) and pair(hist[j+1])),None)
                        if idx is None:continue
                        stats['consecutive']+=1
                        last=next(((j,r) for j,r in reversed(list(enumerate(hist[:idx])))
                                   if r[2] or r[3]),None)
                        tag='clean' if not last else ('pair' if pair(last[1]) else 'other')
                        event[tag]+=1
                        if reason!='limit' or idx>len(hist)-40 or not all(map(pair,hist[idx:])):
                            continue
                        stats['hold']+=1
                        key=(tag,hist[idx][1])
                        rec=(st[3],h,st,hist[idx][:5],idx)
                        if key not in winners or rec<winners[key]:
                            winners[key]=rec
        print(name,stats,event,flush=True)
        for key,r in sorted(winners.items()):
            print('best',key,r,braking(SITE,r[2],r[1]),flush=True)


if __name__=='__main__':
    projection()
    earlier()
    if '--quick' not in sys.argv:series()
