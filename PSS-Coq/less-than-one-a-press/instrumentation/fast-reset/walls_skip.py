"""JP guardrail bypass. Separate a push, a linked query, an update and an air leg.

The 30-unit test uses max(abs(x),abs(z)), never Euclidean distance. Signed
corrections can cancel. The net query shift relative to piecewise velocity
is checked independently at actual landings, including the final partial update.
Run from the workspace with the local Wafel interpreter and fast44.m64.
"""
from pathlib import Path
import sys
from collections import defaultdict
from fractions import Fraction as Q
sys.path.insert(0, str(Path(__file__).resolve().parent))
from launch1028 import TURN, LATE, REFINED, FLY, SLIDE, line, aim, step, tick
from approach1494 import SEEDS
from flight1494 import ROAD, RIM
from turn1502 import BEST
from skip_pin import bounds

BASE = [8192]*5 + [0]*16
LINES = {'western': TURN, 'fast': LATE['fast'], 'lift': LATE['lift'],
         'close': REFINED['close'][:35], 'launch': LATE['launch'],
         'outside': SEEDS['high903'][:26], 'over': SEEDS['near'][:27],
         'road': BASE + ROAD, 'rim': BASE + RIM, 'corner': BASE + BEST}
ADD = lambda q,p:(q[0]+p[0],q[1]+p[1])
SIZE = lambda p:max(abs(p[0]),abs(p[1]))
ZERO = (0.,0.)


def checks(p):
    if p['act']!=FLY or p['vy']!=0:return False
    inside,slack=bounds(*[Q(p[k]) for k in ('x','y','z','yaw','speed')])
    return inside and min(slack.values())>0


def parse(g,wall):
    """In one movement quarter, combine pushes with matching end and start.

    The upper and lower tests use different Y offsets and therefore cannot
    form the same chain. Exclude pushes outside movement quarters.
    """
    kind=q=0
    current=None
    active=False
    groups=[]
    for ev in g.frame_log():
        k=ev['type']
        if k=='FLT_BEGIN_MOVEMENT_STEP':
            active=True
            kind,q=ev['stepType'],ev['stepNum']
            current=None
        elif k=='FLT_END_MOVEMENT_STEP':
            active=False
            current=None
        elif k=='FLT_WALL_PUSH' and active:
            a,b=ev['from'],ev['to']
            if current!=a:groups.append([q,[]])
            groups[-1][1].append((wall[ev['surface']],(b[0]-a[0],b[2]-a[2])))
            current=b
    return kind,q,groups


def summary(v):
    return tuple(round(i,3) for i in v)


def run(movie,held,replay=None):
    g,s=line(movie,held)
    wall={i:s.get(g.address(f'sSurfacePool[{i}]')) for i in range(1126)}
    root=g.save_state()
    recorded={}
    maxima={}
    def offer(label,shift,key):
        if label not in maxima or SIZE(shift)>SIZE(maxima[label][0]):
            maxima[label]=shift,(name,n,key)
    for name,plan in LINES.items():
        g.load_state(root)
        pads=recorded[name]=[]
        net=ZERO
        first=525
        tags=set()
        x,_,z=g.read("gMarioState.pos")
        bywall=defaultdict(lambda: ZERO)
        total=ZERO
        old,prev_vy=g.read('gMarioState.action'),g.read('gMarioState.vel[1]')
        for n in range(525,625):
            if replay is not None:
                if n-525>=len(replay[name]):break
                cmd=replay[name][n-525]
            else:
                d=plan[n-525] if n-525<len(plan) else 0
                cmd=aim(g,d) if type(d)==int else (0,*d)
            pads.append(cmd)
            p=step(g,s,cmd,held)
            if not p:break
            tags.update(set(p['events'])&{'pair','box','child','pickup'})
            kind,q,groups=parse(g,wall)
            air=kind==1 and old==FLY
            update=ZERO
            ct=[]
            part='air' if air else 'other'
            for quarter,chain in groups:
                query=ZERO
                for j,v in chain:
                    ct.append(j)
                    update=ADD(update,v)
                    query=ADD(query,v)
                    offer((part,'single',j),v,quarter)
                    if air:
                        bywall[j]=ADD(bywall[j],v)
                        offer((part,'wall',j),bywall[j],first)
                offer((part,'query'),query,[j for j,_ in chain])
            if groups:offer((part,'update'),update,ct)
            if air:
                net=ADD(net,update)
                total=ADD(total,(q*p['vx']/4,q*p['vz']/4))
                offer((part,'cumulative'),net,first)
            if groups and (air or SIZE(update)>30):
                print('push',name,held,n,part,p['action'],ct,summary(update),summary(net),summary((p['speed'],p['vy'])))
            if old!=FLY and p['act']==FLY:
                first=n+1
                x,z=p['x'],p['z']
                net=total=ZERO
                bywall.clear()
                print('launch',name,held,n,p['floor'],checks(p),summary((x,z,p['speed'])))
            elif air and (p['act']!=FLY or (p['vy']>0 and prev_vy<=0)):
                shift=(p['x']-x-total[0],p['z']-z-total[1])
                if p['act'] in (SLIDE,FLY):
                    assert SIZE((net[0]-shift[0],net[1]-shift[1]))<.1,(name,n,net,shift)
                print('end',name,held,first,n,p['action'],p['floor'],summary(net),summary(shift),summary((p['speed'],p['vy'])),{j:summary(v) for j,v in bywall.items()})
                first=n+1
                x,z=p['x'],p['z']
                net=total=ZERO
                bywall.clear()
            old,prev_vy=p['act'],p['vy']
        print('events',name,held,tags)
    for k,(v,info) in sorted(maxima.items()):
        print('max',held,k,summary(v),info)
    return recorded


if __name__=='__main__':
    movie=Path(sys.argv[1])
    run(movie,False,run(movie,True))
