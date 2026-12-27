"""JP controller continuations of the 1494 landing after 1040."""
from pathlib import Path
from collections import Counter
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from exit1040 import start, along, PADS, step, miss, AIR, alternatives
from air_landing import air_sticks

def row(q):
    return [q[k] for k in ('action','floor','x','y','z','speed','yaw','vx','vy','vz','pushes','events')]

def land(m,held):
    g,s=start(m,held)
    for n,(x,y) in enumerate(PADS["west"],546):
        q=step(g,s,(0,x,y),held)
        if n==557:assert q["action"]==AIR
        if n==558:
            assert q["action"]=="butt slide" and q["floor"]==1494
            print(558,held,row(q))
    assert q['floor']==1494 and abs(q['speed']-115.92334)<.00001
    stored=(g.read("gMarioState.slideVelX"),g.read("gMarioState.slideVelZ"))
    assert abs(stored[0]+55.132519)<.00001 and abs(stored[1]+83.429039)<.00001
    print(559,held,row(q),stored)
    return g,s

def sweep(m,held):
    g,s=land(m,held)
    base=g.save_state()
    count=Counter()
    best={}
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(base)
            q=step(g,s,(0,x,y),held)
            k=q['action'],q['floor'],tuple(q['pushes'])
            count[k]+=1
            for tag in ['speed','vx','vz','x','z','yaw']:
                for sign in [-1,1]:
                    j=sign,tag
                    if j not in best or q[tag]*sign>best[j][0]:
                        best[j]=(q[tag]*sign,(x,y),row(q))
    assert count=={('butt slide',1493,()):65536}
    assert abs(best[1,'speed'][0]-99.863968)<.00001
    print('sweep',held,count,flush=True)
    for k,v in best.items():print(k,*v)
    return count,best

def bends(m):
    """Take stick angles relative to slide yaw on either side of the wall."""
    g,s=land(m,True)
    base=g.save_state()
    top={}
    c=Counter()
    contacts=Counter()
    for approach in range(-32768,32768,2048):
        for turn in range(-32768,32768,1024):
            g.load_state(base)
            seen=set()
            history=[]
            for n in range(560,595):
                cmd=along(g,turn if n>=563 else approach)
                q=step(g,s,cmd,True)
                if not q:break
                history.append(cmd)
                seen.update(q['pushes'])
                seen.update(q['events'])
                if n==562:contacts[tuple(q['pushes'])]+=1
                for tag,score in [('close',-miss(q) if n>=565 else None),
                                  ('late',-miss(q) if n>=575 else None),
                                  ('east',q['vx'] if n==562 else None),
                                  ('north',q['vz'] if n==562 else None),
                                  ('return',q['x'] if q['z']>=-5800 else None),
                                  ('air',-miss(q) if 'air' in q['events'] else None)]:
                    if score is not None and (tag not in top or score>top[tag][0]):
                        top[tag]=(score,approach,turn,n,row(q),history[:])
            c.update(seen)
        if approach%8192==0:print('partial',approach,top.get('late'),c,flush=True)
    print('bends',contacts,c)
    for k,v in top.items():print(k,*v)

def east(m):
    """Change steering again on the update following the next wall."""
    g,s=land(m,True)
    root=g.save_state()
    turns=Counter()
    stats=Counter()
    top={}
    for first in (-20480,0,16384):
        for second in range(-32768,32768,1024):
            g.load_state(root)
            for i in range(560,603):
                q=step(g,s,along(g,first if i<=562 else second),True)
                if i>562 and q["pushes"]:
                    turns[q["pushes"][0]]+=1
                    break
            if not set(q['pushes'])&{1197,1198,1199,1200,1201}:continue
            base=g.save_state()
            for third in range(-32768,32768,4096):
                g.load_state(base)
                seen=set()
                for n in range(i+1,646):
                    p=step(g,s,along(g,third),True)
                    if not p:break
                    seen.update(p["pushes"])
                    seen.update(p["events"])
                    if p["x"]<-2400 or p["y"]<-3050:break
                    for tag,score in [('close',-miss(p)),('east',p['vx']),('eastbound',p['x']),('high',p['y'])]:
                        if tag not in top or score>top[tag][0]:
                            top[tag]=(score,first,second,i,third,n,row(q),row(p))
                stats.update(seen)
        print('east',first,turns,stats,flush=True)
        for k,v in top.items():print(k,*v)

def vary(m,count):
    """Mutate raw sticks around the closest two-angle run."""
    from random import Random
    rng=Random(1494562)
    g,s=land(m,True)
    root=g.save_state()
    line=[]
    for i in range(560,580):
        cmd=along(g,-18432 if i<=562 else 17408)
        line.append(cmd)
        q=step(g,s,cmd,True)
    best=10**6
    stats=Counter()
    for trial in range(count):
        g.load_state(root)
        test=line[:]
        if trial:
            for _ in range(rng.randint(1,3)):
                j=rng.randrange(16)
                scale=rng.choice([1,2,3,4,8,16,32,64])
                dx=rng.randint(-scale,scale)
                dy=rng.randint(-scale,scale)
                for k in range(j,min(16,j+rng.randint(1,4))):
                    _,x,y=test[k]
                    test[k]=(0,min(127,max(-128,x+dx)),min(127,max(-128,y+dy)))
        tags=set()
        val=10**6
        for n,cmd in enumerate(test,560):
            q=step(g,s,cmd,True)
            tags.update(q["pushes"])
            tags.update(q["events"])
            if n<563:continue
            if miss(q)<val:
                val=miss(q)
                point=n,row(q)
        stats.update(tags)
        if val<best:
            best=val
            line=test
            pick=point
    print('vary',stats,best,pick,line,flush=True)

DIRECT=[(123,-20),(119,-22),(121,-30),(42,-112),(35,-112),(30,-115),
        (25,-121),(16,-109),(10,-114),(-10,-116),(-18,-126),(-26,-124),
        (-34,-128),(-43,-128),(-49,-124),(14,-128),(-71,101),(-86,88),
        (-98,75),(-107,61)]

def play(m,held,name,recorded=None,menu=False):
    g,s=land(m,held)
    history=[]
    inputs=[]
    seen=set()
    plans=Counter()
    heads=Counter()
    windows={'direct':{560,561,562,563,569,570,573,574,575,576},
             'east':{560,561,562,563,579,580,581,582,592,593}}
    closest=float("inf")
    for n in range(560,646):
        if recorded is not None:
            cmd=recorded[n-560]
        elif name=='direct' and n<=579:
            cmd=(0,*DIRECT[n-560])
        elif name=='east' and n<=593:
            cmd=along(g,0 if n<=562 else -10240 if n<=581 else 16384)
        else:
            cmd=along(g,0)
        if menu and n in windows[name]:
            base=g.save_state()
            opts=[seq for _,_,seq in alternatives(cmd)]
            opts.extend([[(b,x,y)] for b in (0,0x4000) for _,x,y in air_sticks()])
            for plan in opts:
                g.load_state(base)
                tags=set()
                for j in range(14):
                    pad=plan[j] if j<len(plan) else along(g,0)
                    q=step(g,s,pad,held)
                    assert q
                    tags.update(q["events"])
                    tags.update(q["pushes"])
                    tags.add(q["action"])
                    if not j:heads[q["action"]]+=1
                    closest=min(closest,miss(q))
                plans.update(tags)
            g.load_state(base)
        q=step(g,s,cmd,held)
        assert q
        history.append(row(q))
        inputs.append(cmd)
        seen.update(q["pushes"])
        seen.update(q["events"])
        if held and (n in (560,562,574,575,581,593) or q["pushes"] or q["action"]!="butt slide"):
            print(name,n,cmd,row(q),miss(q),flush=True)
        if name=="direct" and n==574:assert abs(miss(q)-813.67235347)<.0001
        if name=="east" and n==581:assert q["pushes"]==[1198,1198,1199] and q["vx"]>44
        if name=="east" and n==593:assert abs(miss(q)-1429.045987)<.0001
    print("replay",held,name,seen,"menu",heads,closest,plans,flush=True)
    assert not seen.intersection({903, 1038, "air", "pair", "box", "child", "pickup"})
    if menu:
        assert heads=={"butt slide":1600}
        assert not set(plans).intersection({903, 1038, "air", "pair", "box", "child", "pickup"})
    return inputs,history

if __name__=="__main__":
    movie=Path(sys.argv[1])
    mode=sys.argv[2]
    if mode=="sweep":
        results=sweep(movie,True)
        assert sweep(movie,False)==results
    elif mode=="bends":bends(movie)
    elif mode=="east":east(movie)
    elif mode=="vary":vary(movie,1801)
    elif mode in ("replay","menu"):
        for name in ("direct","east"):
            pads,path=play(movie,True,name,menu=mode=="menu")
            assert (pads,path)==play(movie,False,name,pads,mode=="menu")
    else:raise ValueError(mode)
