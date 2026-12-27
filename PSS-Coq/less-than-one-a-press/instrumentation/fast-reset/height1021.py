"""Test vertical velocity and time aloft on the JP 1024 -> 1021 line.

Run height1021.py fast44.m64 menu, flight or optimize. Both A histories
use the same raw input suffix in menu. Flight and optimize search with
inherited A. Optimize replays selected inputs with both A histories.
No new A presses. All checkpoints are
snapshots reached by the indicated controller schedule in this replay.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import sys
import random
sys.path.insert(0,str(Path(__file__).resolve().parent))
from return1021 import replay, step, tick, aim, AIR, SLIDE, STICKS
from controller_transitions import alternatives
from controller_starts import B, Z, UP

BASE = [(0,x,y) for x,y in STICKS[562-525:]]


def menu(movie):
    for held in (True, False):
        g,s,root = replay(movie,held)
        g.load_state(root)
        roots=[]
        for pad in BASE+[(0,0,0)]*5:
            roots.append(g.save_state())
            tick(g,pad,held)
        stats, starts, ends, counts = Counter(), Counter(), Counter(), Counter()
        best={}
        for start,state in enumerate(roots,562):
            original=BASE[start-562] if start<=577 else (0,0,0)
            # Vary a menu of short transitions, plus two polls of all
            # B/Z/C-up subsets with the baseline sticks.
            masks=(0,B,Z,UP,B|Z,B|UP,Z|UP,B|Z|UP)
            seqs=[seq for _,_,seq in alternatives(original)]
            for a,b in product(masks,repeat=2):
                seqs.append([(mask,*BASE[n-562][1:]) if n<=577 else
                             (mask,0,0) for n,mask in enumerate((a,b),start)])
            for seq in seqs:
                g.load_state(state)
                stats['trials']+=1
                takeoff=565 if start>565 else None
                contact=577 if start>577 else None
                seen=set()
                def offer(key,metric):
                    if key not in best or metric>best[key][0]:
                        best[key]=(metric,start,seq,n,floor,v,y,vx,vy,vz)
                for n in range(start,597):
                    pad=seq[n-start] if n-start<len(seq) else (
                        BASE[n-562] if n<=577 else (0,0,0))
                    tick(g,pad,held)
                    act=g.read("gMarioState.action")
                    floor=s.get(g.read("gMarioState.floor"))
                    y=g.read("gMarioState.pos[1]")
                    v=g.read("gMarioState.forwardVel")
                    vx,vy,vz=g.read("gMarioState.vel")
                    if vy>0:
                        seen.add('positive vy')
                        offer('upward',vy)
                    if act==AIR and takeoff is None:
                        takeoff=n
                        starts[n]+=1
                        offer('height',y)
                    elif act==AIR and contact is not None:
                        seen.add('relaunched')
                    if act==SLIDE and contact is None and takeoff is not None:
                        contact=n
                        ends[floor]+=1
                        counts[takeoff,contact]+=1
                        offer('air time',contact-takeoff)
                    if act not in (AIR,SLIDE):
                        seen.add(hex(act))
                        break
                stats.update(seen)
        print('menu',held,dict(stats),'departures',dict(starts),
              'landings',dict(ends),'timing',dict(counts),best,flush=True)


def flight(movie):
    g,s,root=replay(movie,True)
    trial=Counter()
    launch=Counter()
    best={}
    for a in range(-32768,32768,512):
        g.load_state(root)
        floor=1024
        for start in range(562,571):
            old=floor
            tick(g,aim(g,a),True)
            floor=s.get(g.read('gMarioState.floor'))
            if g.read('gMarioState.action')!=SLIDE:break
        assert g.read('gMarioState.action')==AIR
        assert g.read('gMarioState.vel[1]')==0
        launch[old,start]+=1
        cp=g.save_state()
        lift=g.read('gMarioState.pos')
        for b in range(-32768,32768,512):
            g.load_state(cp)
            directed=0
            def offer(key,metric):
                if key not in best or metric>best[key][0]:
                    best[key]=(metric,a,b,old,start,lift,n,floor,x,y,z,v,vx,vy,vz)
            for n in range(start+1,start+30):
                tick(g,aim(g,b),True)
                act=g.read('gMarioState.action')
                x,y,z=g.read('gMarioState.pos')
                vx,vy,vz=g.read('gMarioState.vel')
                floor=s.get(g.read('gMarioState.floor'))
                v=g.read('gMarioState.forwardVel')
                if act!=AIR or vy>0:
                    trial[old,n-start,hex(act)]+=1
                    offer('time',n-start)
                    offer('Z at landing',z)
                    if vy>0:offer('rebound',vy)
                    if vx<0<vz:offer('landing velocity',vz)
                    break
                if vx<0<vz:
                    directed+=1
                    offer('directed',directed)
                    offer('downhill',vz)
                if n-start==11:
                    offer('clearance at +11',y-g.read('gMarioState.floorHeight'))
                if n-start==12:
                    offer('clearance at +12',y-g.read('gMarioState.floorHeight'))
            else:
                trial['open']+=1
    print('launch',dict(launch),'flights',dict(trial),flush=True)
    for k,v in best.items():print(k,v)


def optimize(movie):
    # Favor time with positive clearance, then progress toward the next
    # landing quarter. Retain separate departure times and launch floors.
    g,s,root=replay(movie,True)
    rng=random.Random(1021)
    best={}
    counts=Counter()
    for i in range(12000):
        if i<256:
            line=[4096+(i%16)*512]*4+[8192+(i//16)*512]*16
        else:
            line=rng.choice(list(best.values()))[1][:]
            for _ in range(rng.randint(1,4)):
                j=rng.randrange(16)
                end=min(j+rng.randint(1,7),16)
                delta=rng.choice([64,256,512,1024,2048,4096,8192])*rng.choice([-1,1])
                for k in range(j,end):
                    line[k]+=delta
        g.load_state(root)
        floor=1024
        pads=[]
        start=None
        directed=0
        for n,angle in enumerate(line,562):
            cmd=aim(g,angle)
            pads.append(cmd)
            tick(g,cmd,True)
            act=g.read('gMarioState.action')
            prev,floor=floor,s.get(g.read('gMarioState.floor'))
            if start is None:
                if act==SLIDE:continue
                assert act==AIR and g.read('gMarioState.vel[1]')==0
                start=n
                old=prev
                lift=g.read('gMarioState.pos')
                speed=g.read('gMarioState.forwardVel')
                continue
            vx,vy,vz=g.read('gMarioState.vel')
            if act==AIR and vy<=0:
                if vx<0<vz:directed+=1
                continue
            t=n-start
            x,y,z=g.read('gMarioState.pos')
            q=max(e['stepNum'] for e in g.frame_log() if e['type']=='FLT_BEGIN_MOVEMENT_STEP')
            # Ordinary gravity through the quarter touching this floor.
            depth=lift[1]-2*(t-1)*(t-2)-q*(t-1)-y
            counts[t,q,act]+=1
            def update(tag,metric):
                if tag not in best or metric>best[tag][0]:
                    best[tag]=(metric,line,pads,old,start,lift,speed,t,q,depth,floor,x,y,z,directed)
            update((start,old,'clear'),(t,q,depth))
            update((start,old,'z'),(t,z))
            update((start,old,'height'),(lift[1],t,directed))
            break
        else:raise AssertionError('extend horizon')
    print('contacts',dict(counts),flush=True)
    for key,r in sorted(best.items()):
        print(key,r[0],r[3:])
    winner=max((r for k,r in best.items() if k[2]=='clear'),key=lambda row:row[0])
    highest=max((r for k,r in best.items() if k[2]=='height'),key=lambda row:row[0])
    print('best pads',winner[2],'highest pads',highest[2])
    for held in (True,False):
        if not held:g,s,root=replay(movie,False)
        for label,pads,depart,record in [('baseline',BASE,565,None),
                                        ('clear',winner[2],winner[4],winner),
                                        ('highest',highest[2],highest[4],highest)]:
            g.load_state(root)
            for n,pad in enumerate(pads,562):
                p=step(g,s,pad,held)
                if n in (depart,560+len(pads),561+len(pads)):
                    q=max(e['stepNum'] for e in g.frame_log() if e['type']=='FLT_BEGIN_MOVEMENT_STEP')
                    print('confirm',label,held,n,q,p['floor'],p['action'],p['x'],p['y'],p['z'],
                          p['speed'],p['vy'],p['y']-p['floorHeight'])
                if n==depart:
                    assert p['act']==AIR and p['vy']==0
            assert p['act']==SLIDE
            if record:
                assert (p['x'],p['y'],p['z'])==record[11:14] and q==record[8]


if __name__=='__main__':
    {'menu':menu,'flight':flight,'optimize':optimize}[sys.argv[2]](Path(sys.argv[1]))
