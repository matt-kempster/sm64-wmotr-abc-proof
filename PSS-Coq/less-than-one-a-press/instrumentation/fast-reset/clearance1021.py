"""Refine the 1021 landing quarter. Uses raw sticks only, from the 561 replay.

Each pass fixes all but one poll, then keeps a strict improvement. These
are finite searches. Compare speed-first adjustments from both seeds.
"""
from pathlib import Path
import sys
from collections import Counter
from math import sin,cos,pi
sys.path.insert(0,str(Path(__file__).resolve().parent))
from height1021 import BASE, replay, AIR, SLIDE, tick, step
from early_skip_family import limit

# Best clearance from the 12,000 variable-aim schedules in height1021.py.
SEED=[(-99,74),(-99,74),(-99,73),(-99,74),(-121,-10),(-121,-12),(-121,0),(-121,0),
      (-121,13),(-121,13),(-121,13),(-121,13),(-121,13),(-121,14),(-117,36),(-115,42)]


def choices(x,y):
    # Full circles at several magnitudes plus fine adjustments near the seed.
    menu=[(0,0)]
    for v,n in [(119,128),(68,64),(42,32),(20,16)]:
        menu.extend((round(v*cos(2*pi*i/n)),round(v*sin(2*pi*i/n))) for i in range(n))
    for k in (1,3,8):
        menu.extend((x+k*i,y+k*j) for i in range(-2,3) for j in range(-2,3))
    return [(0,i,j) for i,j in dict.fromkeys(menu) if -128<=i<128 and -128<=j<128]


def search(movie,passes):
    g,s,root=replay(movie,True)
    totals=Counter()
    def trial(state,j,pads,metric):
        totals['trials']+=1
        g.load_state(state)
        for k in range(j,16):
            tick(g,pads[k],True)
            act=g.read('gMarioState.action')
            if k<3:
                if act!=SLIDE:return ()
                if k==2 and s.get(g.read('gMarioState.floor'))!=1021:return ()
            elif k<15:
                if act!=AIR or g.read('gMarioState.vel[1]')>0:return ()
                if k>=4:
                    vx,_,vz=g.read('gMarioState.vel')
                    if not vx<0<vz:return ()
        if act==AIR:
            totals['still airborne']+=1
            return (5,0.,0.)
        if act!=SLIDE:return ()
        q=max(e['stepNum'] for e in g.frame_log() if e['type']=='FLT_BEGIN_MOVEMENT_STEP')
        # Vertical velocity is zero at takeoff. The 12th update starts at -44.
        y=g.read('gMarioState.pos[1]')
        speed=g.read('gMarioState.forwardVel')
        # Use the actual launch Y even when the first four inputs change.
        y0=takeoff[0]
        if j<4:
            g.load_state(state)
            for pad in pads[j:4]:tick(g,pad,True)
            y0=g.read('gMarioState.pos[1]')
        depth=y0-220-11*q-y
        totals[q]+=1
        return (q,depth,speed) if metric=='clear' else (q,speed,depth)
    takeoff=[None]
    results=[]
    for metric in ('clear','speed','late'):
        pads=[(0,x,y) for x,y in SEED] if metric!='speed' else BASE[:]
        current=trial(root,0,pads,metric)
        for iteration in range(passes):
            before=current
            for j in (range(16) if iteration%2==0 else reversed(range(16))):
                g.load_state(root)
                for k,pad in enumerate(pads[:j]):
                    tick(g,pad,True)
                    if k==3:takeoff[0]=g.read('gMarioState.pos[1]')
                state=g.save_state()
                old=pads[j]
                for cmd in choices(*old[1:]):
                    pads[j]=cmd
                    score=trial(state,j,pads,metric)
                    if score>current:
                        current,old=score,cmd
                pads[j]=old
            assert current==trial(root,0,pads,metric)
            print('pass',metric,iteration,current,flush=True)
            if current==before:break
        results.append((metric,pads,current))
    print('raw trials',totals)
    for metric,pads,score in results:
        print('pads',metric,pads)
        control=None
        for held in (True,False):
            game,labels,start=replay(movie,held)
            game.load_state(start)
            rows=[]
            for n,pad in enumerate(pads,562):
                p=step(game,labels,pad,held)
                rows.append((n,p['act'],p['floor'],p['x'],p['y'],p['z'],p['speed'],p['yaw'],p['vy']))
                if n==565:
                    assert p['act']==AIR and p['vy']==0
                    y0=p['y']
                    print('bound',metric,held,float(limit((n,p['x'],y0,p['z'],p['yaw'],p['speed'],0))))
                if 566<=n<=576:assert p['act']==AIR and p['vx']<0<p['vz']
                if n in (565,576,577):
                    print('verified',metric,held,rows[-1],p['vx'],p['vz'],p['y']-p['floorHeight'])
            if held:control=rows
            else:assert control==rows
            if p['act']==SLIDE:
                q=max(e['stepNum'] for e in game.frame_log() if e['type']=='FLT_BEGIN_MOVEMENT_STEP')
                assert score[0]==q and score[1 if metric=='clear' else 2]==y0-220-11*q-p['y']
            if p['act']==AIR:
                for n in range(578,590):
                    p=step(game,labels,(0,0,0),held)
                    print('extra',metric,held,n,p['action'],p['floor'])
                    if p['act']!=AIR:break


if __name__=='__main__':
    search(Path(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 4)
