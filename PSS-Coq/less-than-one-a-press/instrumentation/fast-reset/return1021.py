"""Reproduce the 1024 landing and 1021 takeoff with raw JP inputs.
Compare both A histories. Pass grid to branch only from the 561 landing.
"""
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from early_skip import AIR, SLIDE, prefix, step, tick, aim, LINE, summary

# Samples 525..577. Fixed controller inputs selected by early_skip_returns.
STICKS = [
    (77,96), (79,95), (79,95), (80,94), (81,93), (-120,21), (-121,16),
    (-111,54), (-121,7), (-121,16), (-121,14), (-121,12), (-121,10), (-121,8),
    (-121,0), (-121,8), (-121,0), (-121,-8), (-121,-9), (-121,-9), (-121,-12),
    (-121,-12), (-121,-14), (-121,-17), (-120,-17), (-120,-17), (-120,-18), (-120,-18),
    (-120,-18), (-120,-18), (-120,-19), (-120,-19), (-121,-17), (-120,-17), (-120,-18),
    (-120,-18), (-120,-18), (-109,57), (-109,57), (-109,57), (-109,57), (-110,54),
    (-110,56), (-109,57), (-108,59), (-108,60), (-107,61), (-107,62), (-106,63),
    (-106,64), (-105,64), (-105,65), (-104,66),
]


def replay(movie,held):
    g,s=prefix(movie,held,-18,-6)
    directed=[]
    for n,pad in enumerate(LINE+[(0,x,y) for x,y in STICKS],521):
        p=step(g,s,pad,held)
        assert p and 894 not in p['pushes']
        if n in (524,561,564,565,566,576,577):
            print('check',held,n,p['floor'],p['action'],summary(g),p['vx'],p['vz'],p['pushes'])
        if n==561:
            assert (p['floor'],p['act'])==(1024,SLIDE)
            root=g.save_state()
        if n==564:assert (p['floor'],p['act'])==(1021,SLIDE)
        if n==565:assert p['act']==AIR and p['speed']==88.82971954345703
        if n>=565 and p['act']==AIR and p['vx']<0<p['vz']:
            directed.append(n)
    assert directed==list(range(566,577))
    assert (p['floor'],p['act'],p['speed'])==(1481,SLIDE,85.37064361572266)
    return g,s,root


def grid(g,s,root):
    # Relative aims in the ground action, then in the air. Count each
    # first landing at most once even when there is an earlier wall hit.
    stats=Counter()
    launches=Counter()
    targets=Counter()
    best={}
    def offer(key,score):
        if key not in best or score>best[key][0]:
            best[key]=(score,a,b,old,start,n,floor,summary(g),vx,vz)
    for a in range(-32768,32768,1024):
        g.load_state(root)
        floor=1024
        for n in range(562,580):
            old=floor
            tick(g,aim(g,a),True)
            act=g.read('gMarioState.action')
            floor=s.get(g.read('gMarioState.floor'))
            if act!=SLIDE:break
        launches[old,act]+=1
        if act!=AIR:continue
        start=n
        air=g.save_state()
        for b in range(-32768,32768,1024):
            g.load_state(air)
            count=0
            stats['tried']+=1
            for n in range(start+1,start+29):
                tick(g,aim(g,b),True)
                act=g.read('gMarioState.action')
                floor=s.get(g.read('gMarioState.floor'))
                vx,vy,vz=g.read('gMarioState.vel')
                if act!=AIR or vy>0:
                    targets[old,floor]+=1
                    if act==AIR:stats['bounce']+=1
                    if act==SLIDE and vx<0<vz:stats['turn at contact']+=1
                    offer('Z at contact',g.read('gMarioState.pos[2]'))
                    break
                if vx<0<vz:
                    count+=1
                    offer('airborne Z velocity',vz)
                    offer('directed polls',count)
                    if g.read('gMarioState.forwardVel')>=85:
                        offer('Z velocity at 85+',vz)
            else:stats['unfinished']+=1
    print('ground',dict(launches),'flight',dict(stats),'landings',dict(targets))
    for key,value in best.items():
        print(key,value)


if __name__=='__main__':
    movie=Path(sys.argv[1])
    g,s,root=replay(movie,True)
    replay(movie,False)
    if 'grid' in sys.argv:
        grid(g,s,root)
