"""Validate clean early_skip.py winners and compare two-stage post-bounce steering."""
import json
import sys
from pathlib import Path
from collections import Counter
sys.path.insert(0, str(Path(__file__).resolve().parent))
from early_skip import AIR, SLIDE, LINE, prefix, step, tick, aim, summary
from controller_transitions import alternatives

def transitions(g,s,key,state):
    """30 short action alternatives on each of the first four post-bounce polls."""
    actions = Counter()
    events = Counter()
    for lag in range(4):
        g.load_state(state)
        for _ in range(lag):
            tick(g,aim(g,16384),True)
        branch = g.save_state()
        for _,_,seq in alternatives(aim(g,16384)):
            g.load_state(branch)
            seen = set()
            for j in range(25):
                p = step(g,s,seq[j] if j<len(seq) else aim(g,16384),True)
                if p is None:
                    seen.add('exit')
                    break
                seen.update(set(p['events'])&{'pair','box','child','pickup'})
                if p['vx']<0 and p['vz']>0:
                    seen.add('west+Z')
                if p['act']!=AIR:
                    actions[p['action']]+=1
                    break
            events.update(seen)
    print('actions',key,dict(actions),dict(events))

def sample(p):
    return (p['floor'],p['action'],*[round(p[k],3) for k in ('x','y','z','yaw','speed','vx','vy','vz')])

def verify(movie, plans, output):
    g,s = prefix(movie,True,-18,-6)
    r,t = prefix(movie,False,-18,-6)
    root = g.save_state()
    released = r.save_state()
    witnesses = {}
    for key,row in plans.items():
        if not (key.startswith('bounce') or key in ('high','westland','cross')):
            continue
        g.load_state(root)
        r.load_state(released)
        pads = []
        for n,d in enumerate(row['plan'][:row['n']-520],521):
            cmd = LINE[n-521] if n<=524 else aim(g,d)
            pads.append(cmd)
            p = step(g,s,cmd,True)
            q = step(r,t,cmd,False)
            assert 894 not in p['pushes']
            assert summary(g)==summary(r) and p['act']==q['act']
            if n==524:
                assert p['floor']==1584 and abs(p['speed']-118.478394)<1e-5
            if n==row['launch'][0]-1:
                assert (p['act'],p['floor'])==(SLIDE,row['origin'])
            if n==row['launch'][0]:
                assert [n,*summary(g)]==row['launch'] and p['act']==AIR
        assert row['event']==[p['floor'],p['act'],*summary(g)]
        print(key,row['trial'],row['origin'],row['launch'],n,sample(p),
              'floor type',g.read('gMarioState.floor.type'),flush=True)
        witnesses[key]=pads
        if not key.startswith('bounce'):
            continue
        assert p['vy']>0 and p['act']==AIR
        held_bounce = g.save_state()
        up_bounce = r.save_state()
        transitions(g,s,key,held_bounce)
        best = {}
        outcomes = Counter()
        floors = Counter()
        for a in range(-32768,32768,4096):
            for b in range(-32768,32768,4096):
                g.load_state(held_bounce)
                turn = False
                for j in range(1,43):
                    tick(g,aim(g,a if j<=8 else b),True)
                    act = g.read('gMarioState.action')
                    x,y,z,yaw,v,vy = summary(g)
                    vx,_,vz = g.read('gMarioState.vel')
                    floor = s.get(g.read('gMarioState.floor'))
                    def offer(tag,score):
                        if tag not in best or score>best[tag][0]:
                            best[tag]=(score,a,b,j,floor,*summary(g),vx,vz)
                    if act!=AIR:
                        if act==SLIDE:
                            floors[floor]+=1
                            outcomes['land']+=1
                            offer('landing',-x)
                            offer('vz',vz)
                            if vx<0 and vz>0:
                                outcomes['useful']+=1
                        else:
                            outcomes[hex(act)]+=1
                            offer('exit',-x)
                        break
                    if vx<0 and vz>0:
                        turn=True
                        offer('turn',y)
                    if y<-3500:
                        break
                if turn:outcomes['turn']+=1
        print('result',key,dict(outcomes),dict(floors),best,flush=True)
        for tag,(_,a,b,j,*_) in best.items():
            g.load_state(held_bounce)
            r.load_state(up_bounce)
            suffix=[]
            diff=None
            for k in range(1,j+1):
                cmd = aim(g,a if k<=8 else b)
                suffix.append(cmd)
                p = step(g,s,cmd,True)
                q = step(r,t,cmd,False)
                assert 894 not in p['pushes']
                if diff is None and (summary(g)!=summary(r) or p['act']!=q['act']):
                    diff=(k+n,sample(p),sample(q))
            if diff:
                print('split',key,tag,diff,'last',n+j,sample(p),sample(q))
            witnesses[key+'_'+tag]=pads+suffix
    output.write_text(json.dumps(witnesses))

if __name__=='__main__':
    verify(Path(sys.argv[1]),json.loads(Path(sys.argv[2]).read_text()),Path(sys.argv[3]))
