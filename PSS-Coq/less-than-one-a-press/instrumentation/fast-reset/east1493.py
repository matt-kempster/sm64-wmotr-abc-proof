"""Try the west side of T11. Input offsets are relative to facing until
the turn on 1184, then relative to slide yaw. JP, controller inputs only."""
from collections import Counter
from pathlib import Path
import math
import random
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from airRail1509 import line, step, tick, aim, observe, AIR
from exit1040 import along, miss
from air_landing import air_sticks
from controller_transitions import alternatives

BASE = [4096]*21 + [16384]*6
FIRST = [-5120]*14 + [12500]*17


def row(q):
    return [q[k] for k in ('action','floor','x','y','z','speed','yaw','vx','vy','vz','pushes')]


def start(movie,held,raw=None,lead=BASE):
    g,s=line(movie,held)
    inputs=[]
    for n,d in enumerate(lead,525):
        cmd=aim(g,d) if raw is None else raw[n]
        inputs.append(cmd)
        p=step(g,s,cmd,held)
        if n in (547,549,550,551):
            print('start',n,row(p))
        if n in (549,550):
            assert p['floor']==1033 and p['action']=='butt slide'
        if n==551:
            assert p['action']==AIR and p['floor']==1511
    return g,s,inputs


NEAR=[-3072,-960,-3648,-4800,-5184,-5504,-5504,-5376,-9984,-10368,-10752,-15424,-13440,-15296,17172,13844,13716,15700,14228,14740,14740,13524,13524,13588,13652,12500,12756,14548,18388,15060,14484]


def search(movie,trials,early=False):
    g,s,_=start(movie,True,lead=BASE[:21] if early else BASE)
    cp=g.save_state()
    rng=random.Random(1493)
    keep={}
    stats=Counter()
    first=546 if early else 552
    for i in range(trials):
        if i==0:
            plan=BASE[21:]+NEAR if early else FIRST[:]
        elif i%10==0:
            plan=(BASE[21:] if early else [])+[rng.randint(-16000,4096) for _ in range(16)]+[16384]*15
        else:
            plan=rng.choice(list(keep.values()))[1][:]
            for _ in range(1+(i%3==0)):
                k=rng.randrange(rng.choice([6,20,37]) if early else rng.choice([15,15,31]))
                delta=rng.choice([-1,1])*rng.choice([64,128,256,512,1024,2048,4096,8192,16384])
                for j in range(k,min(len(plan),k+rng.randint(1,10))):
                    plan[j]+=delta
        g.load_state(cp)
        land=turn=None
        def offer(key,v,n,q):
            if key not in keep or keep[key][0]<v:
                keep[key]=v,plan[:],n,row(q),land,turn
        for n,d in enumerate(plan,first):
            cmd=along(g,d) if turn else aim(g,d)
            if n<560:
                tick(g,cmd,True)
                if early and n==550:
                    q=observe(g,s)
                    if q['floor']!=1033 or q['action']!='butt slide':break
                if early and n==551 and observe(g,s)['action']!=AIR:break
                continue
            q=step(g,s,cmd,True)
            if not q:break
            if land is None and q['action']=='butt slide':
                land=(n,row(q))
            if not turn:
                if 1184 in q['pushes'] and q['vz']>0:
                    turn=(n,row(q))
                    stats['1184']+=1
                    offer('east',q['vx'],n,q)
                    offer('slope',q['vx']+.10*q['x'],n,q)
                    offer('turn',q['vx']-.13*q['x'],n,q)
                if n>=569 and not turn: break
                continue
            if n<572:continue
            offer('miss',-miss(q),n,q)
            offer('carry',q['x']-abs(q['z']+5830),n,q)
            if q['pushes']:
                stats.update(set(q['pushes']))
                if 'pair' in q['events']:stats['pair']+=1
                if 1038 in q['pushes']:offer('1038',-miss(q),n,q)
                if 903 in q['pushes']:offer('903',-miss(q),n,q)
                break
    print('search',trials,stats)
    for k,v in keep.items():
        print(k,v,flush=True)

EAST=[16768,18048,13248,12032,16576,7552,-3008,-896,-3392,-4928,-5376,-6272,-6208,-6144,-10624,-11072,-11328,-15744,-13760,-15616,16596,16852,16596,22292,16724,17172,16660,16468,13524,14100,13908,12756,13012,13780,11732,15828,15252]


def replay(movie,held,plan,raw=None,menu=False):
    g,s,pre=start(movie,held,raw,BASE[:21])
    pads=dict(enumerate(pre,525))
    trace={}
    turn=False
    tags=set()
    for n in range(546,625):
        d=plan[n-546] if n<546+len(plan) else 0
        cmd=raw[n] if raw else along(g,d) if turn else aim(g,d)
        pads[n]=cmd
        p=step(g,s,cmd,held)
        assert p
        tags.update(set(p['events']) & {'box','child','pickup','pair'})
        tags.update(set(p['pushes']) & {903,1034,1038})
        if n==550:assert p['floor']==1033 and p['action']=='butt slide'
        if n==551:assert p['action']==AIR
        if 1184 in p['pushes'] and p['vz']>0:turn=True
        trace[n]=row(p)
        if held and (n in (547,549,550,551,560,561,562,563,564,565,566,578,579,580,624) or p['pushes']):
            print('trace',n,cmd,row(p),miss(p))
    print('replay',held,tags)
    assert turn and trace[561][1]==1493
    if plan==EAST:
        assert trace[565][-1]==[1194,1194,1194,1184]
        assert trace[580][-1]==[1034]*4
        assert trace[583][-1]==[1034,1038,1038,1038]
        assert abs(trace[586][2]-960.1126098632812)<1e-5 and tags=={1034,1038}
    else:
        assert trace[565][-1]==[1194,1194,1194,1184]
        assert trace[577][-1]==[1035,1035] and not tags
    if menu:
        g,s,_=start(movie,held,pads,BASE[:21])
        count=Counter()
        best=(1e9,None)
        for n in range(546,581):
            if n in (548,550,551,561,563,564,565,566,576,577,578,579):
                cp=g.save_state()
                opts=[seq for _,_,seq in alternatives(pads[n])]
                opts.extend([[(b,x,y)] for b in (0,0x4000) for _,x,y in air_sticks()])
                for seq in opts:
                    count['trials']+=1
                    g.load_state(cp)
                    seen=set()
                    for i in range(16):
                        p=step(g,s,seq[i] if i<len(seq) else pads[n+i],held)
                        if not p:break
                        if i==0: count[p['action']]+=1
                        seen.update(set(p['events']) & {'box','child','pickup','pair'})
                        if n+i>=570:
                            seen.update(set(p['pushes']) & {903,1030,1034,1035,1038})
                            if miss(p)<best[0]: best=(miss(p),(n,seq,n+i,row(p)))
                    count.update(seen)
                g.load_state(cp)
            step(g,s,pads[n],held)
        print('menu',held,count,best)
        assert count['trials']==1920 and count[1038]==72
        assert not any(count[e] for e in (903,'pair','box','child','pickup'))
    return pads,trace,tags


if __name__=="__main__":
    movie=Path(sys.argv[1])
    if 'replay' in sys.argv:
        for plan in (BASE[21:]+FIRST,EAST):
            a=replay(movie,True,plan,menu='menu' in sys.argv and plan==EAST)
            b=replay(movie,False,plan,a[0],menu='menu' in sys.argv and plan==EAST)
            assert a==b
    else:
        search(movie,int(sys.argv[2]),'early' in sys.argv)
