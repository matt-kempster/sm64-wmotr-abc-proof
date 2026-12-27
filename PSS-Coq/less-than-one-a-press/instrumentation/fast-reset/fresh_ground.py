"""JP controller search for a fresh airborne action after a grounded road return.

Run fresh_ground.py MOVIE RESULTS.json [menu]. No Mario state is supplied.
Run fresh_ground.py MOVIE verify to repeat three lines under both A histories.
Run fresh_ground.py MOVIE contacts to vary inputs around the 1202 pushes.
The landing grid branches from the new sample 560 return to 1028 and
uses the same relative inputs as launch1028.py. Controller states are
restored at fixed histories, never combined across different trials.
"""
from collections import Counter
from fractions import Fraction
import json
import math
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from launch1028 import line, TURN, aim, step, tick, SLIDE, FLY, fields
from controller_transitions import alternatives
from air_landing import air_sticks
from skip_pin import bounds

DIAG = set(('pair','box','child','pickup'))


def initial(g,s):
    for d in TURN[:36]:
        p=step(g,s,aim(g,d),True)
    assert p['act']==SLIDE and p['floor']==1028
    root=g.save_state()
    landing=Counter()
    status=Counter()
    reps={}
    for a in range(-32768,32768,1024):
        g.load_state(root)
        for n in range(561,573):
            p=step(g,s,aim(g,a),True)
            if p['act']!=SLIDE:break
        assert p['act']==FLY and p['vy']==0
        applicable,delta=bounds(*(Fraction(p[k]) for k in ('x','y','z','yaw','speed')))
        status['inside' if applicable and min(delta.values())>0 else 'outside']+=1
        lift=g.save_state()
        for b in range(-32768,32768,1024):
            g.load_state(lift)
            for m in range(n+1,n+23):
                p=step(g,s,aim(g,b),True)
                if p['act']!=FLY:break
            assert p['act']==SLIDE
            f=p['floor']
            landing[f]+=1
            for k,metric in enumerate((-p['x'],p['x'],p['z'],-p['z'],p['speed'],p['vz'])):
                key=(f,k)
                if key not in reps or reps[key][0]<metric:
                    reps[key]=(metric,(a,b,n,m,f))
    print('initial launches',status,'first contacts',landing,flush=True)
    assert sum(landing.values())==4096
    return list(dict.fromkeys(row[1] for row in reps.values()))


def start(g,s,root,trial):
    g.load_state(root)
    a,b,n,m,f=trial
    for i in range(561,m+1):
        p=step(g,s,aim(g,a if i<=n else b),True)
    assert p['floor']==f and p['act']==SLIDE
    return g.save_state()


def survey(movie,path,menu=False):
    g,s=line(movie,True)
    opening=g.save_state()
    reps=initial(g,s)
    g.load_state(opening)
    for d in TURN[:36]:tick(g,aim(g,d),True)
    root=g.save_state()
    summary={}
    wins={}
    def retain(tag,score):
        if tag not in wins or wins[tag]['score']<score:
            wins[tag]=dict(score=score,trial=trial,aim=d,switch=e,prefix=pads,
                           sample=i,state=fields(p))
    print('representatives',len(reps),Counter(t[-1] for t in reps),flush=True)
    for trial in reps:
        a,b,n,m,f=trial
        base=start(g,s,root,trial)
        q=summary.setdefault(f,Counter())
        commands=[[]]
        if menu:
            commands=[seq for _,_,seq in alternatives(aim(g,0))]
            commands.extend([[(bit,x,y)] for bit in (0,0x4000) for _,x,y in air_sticks()])
            assert len(commands)==160
        angles=[(8192,None)] if menu else [(d,e) for d in range(-32768,32768,1024)
                                           for e in (None,-8192,8192)]
        for pads in commands:
            for d,e in angles:
                g.load_state(base)
                tags=set()
                for i in range(m+1,m+55):
                    j=i-m-1
                    pad=pads[j] if j<len(pads) else aim(g,e if j>=8 and e is not None else d)
                    p=step(g,s,pad,True)
                    if p is None:
                        tags.add('exit')
                        break
                    tags.update(DIAG.intersection(p['events']))
                    f1=p['floor']
                    vx,vz=p['vx'],p['vz']
                    wanted=vx<0 and vz>0
                    if p['act']==SLIDE:
                        if f1==1476:tags.add('1476')
                        if 1202 in p['pushes']:tags.add('1202')
                        if wanted:
                            tags.add('west+z')
                            retain('west+z',math.hypot(vx,vz))
                            if f1==1476:retain('1476',math.hypot(vx,vz))
                            if 1202 in p['pushes']:retain('1202',math.hypot(vx,vz))
                    if p['act']!=SLIDE:
                        tags.add(p['action'])
                        if p['act']&0x800:
                            tags.add('air')
                            retain('air',math.hypot(vx,vz))
                            if wanted:
                                tags.add('launch')
                                retain('launch',math.hypot(vx,vz))
                        break
                q.update(tags)
                q['tested']+=1
        print(f,trial,q,flush=True)
        path.write_text(json.dumps(dict(wins=wins,summary=summary),indent=2))
    for k,v in wins.items():print(k,v,flush=True)


def continuations():
    return {
        'west':TURN[:36]+[-12288]*3+[-13312]*9+[30720]*140,
        'wall':TURN[:36]+[10240]*4+[13312]*12+[5120]*140,
        'chain':TURN[:52]+[8192]*140,
    }


def contacts(movie):
    """Delay the intervention until directly before, during or after 1202."""
    g,s=line(movie,True)
    opening=g.save_state()
    for name,plan in continuations().items():
        if name=='west':continue
        g.load_state(opening)
        for n in range(525,594):
            if n>=586:
                q=Counter()
                base=g.save_state()
                inputs=[seq for _,_,seq in alternatives(aim(g,plan[n-525]))]
                inputs.extend([[(b,x,y)] for b in (0,0x4000) for _,x,y in air_sticks()])
                assert len(inputs)==160
                for pads in inputs:
                    g.load_state(base)
                    tags=set()
                    for j in range(16):
                        pad=pads[j] if j<len(pads) else aim(g,plan[n+j-525])
                        p=step(g,s,pad,True)
                        tags.update(DIAG.intersection(p['events']))
                        if p['floor']==1476:tags.add('1476')
                        if 1202 in p['pushes']:tags.add('1202')
                        if p['act']!=SLIDE:
                            print('changed',name,n,j,pads,fields(p))
                            tags.add(p['action'])
                            break
                    q.update(tags)
                    q['tested']+=1
                print(name,n,q,flush=True)
                g.load_state(base)
            step(g,s,aim(g,plan[n-525]),True)


def verify(movie):
    """Replay the fastest west/+Z returns and the 1202 chain on both A histories."""
    plans=continuations()
    for held in (True,False):
        g,s=line(movie,held)
        base=g.save_state()
        if held:traces={}
        for name,plan in plans.items():
            g.load_state(base)
            if held:traces[name]=[]
            launch=[]
            contacts=[]
            landing=572 if name=='west' else 576
            for n,a in enumerate(plan,525):
                pad=aim(g,a) if held else traces[name][n-525][0]
                p=step(g,s,pad,held)
                row=pad,fields(p),p['yaw']
                if held:traces[name].append(row)
                else:assert row==traces[name][n-525],(name,n)
                assert not DIAG.intersection(p['events'])
                if n==landing:assert p['floor']==(1482 if name=='west' else 1478)
                if n>=landing:
                    if p['act']!=SLIDE:launch.append((n,p['action']))
                    for w in p['pushes']:
                        if not contacts or w!=contacts[-1][1]:
                            contacts.append((n,w))
                    if held and n in {landing,590,591,600,620,640,660,680,700,landing+140}:
                        print(name,n,fields(p))
                if name=='west' and n==620:
                    assert p['floor']==1461 and p['speed']==-103.18132781982422
                if name=='wall' and n==591:
                    assert p['floor']==1474 and p['speed']==92.98181915283203
                    assert p['pushes']==[1202,1202,1202,1203]
            print('verify',held,name,landing,n,contacts,'changed',launch[:4],flush=True)
            assert not launch

if __name__=='__main__':
    if sys.argv[2]=='contacts':
        contacts(Path(sys.argv[1]))
    elif sys.argv[2]=='verify':
        verify(Path(sys.argv[1]))
    else:
        survey(Path(sys.argv[1]),Path(sys.argv[2]),'menu' in sys.argv)
