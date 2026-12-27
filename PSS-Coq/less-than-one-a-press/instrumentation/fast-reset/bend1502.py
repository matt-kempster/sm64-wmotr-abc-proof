"""Move the approach from 524 to the second bounce. Controller-only JP."""
import sys, random, math
from pathlib import Path
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parent))
from airRail1509 import AIR, line, step, tick, aim, observe, show
from exit1040 import PADS, along

def attempt(g,s,root,plan):
    """Integer entries aim relative to facing, then to the slide after 557.

    Tuple entries are raw controller commands. Each branch starts at 524.
    """
    g.load_state(root)
    pads=[]
    for n,d in enumerate(plan[:32],525):
        cmd=aim(g,d) if isinstance(d,int) else d
        pads.append(cmd)
        tick(g,cmd,True)
        if n==545:
            a=observe(g,s)
            if a['action']!='butt slide':return
        if n==546:
            z=observe(g,s)
            if z['action']!=AIR:return
    b=observe(g,s)
    if b['floor']!=1502 or b['vy']<=0 or b['action']!=AIR:return
    hit=None
    pushes=[]
    nearest=None
    for n,d in enumerate(plan[32:],557):
        cmd=(aim(g,d) if n==557 else along(g,d)) if isinstance(d,int) else d
        pads.append(cmd)
        p=step(g,s,cmd,True)
        if p is None:break
        if n==557 and p['action']!='butt slide':return
        if not hit and 1191 in p['pushes'] and p['vx']<0<p['vz']:
            hit=p
        if n==560 and not hit:return
        if not hit:continue
        if 'pair' in p['events']:pushes.append("pair")
        pushes+=p['pushes']
        dist=math.hypot(p['x']-919,p['z']+5600)
        if not nearest or nearest[0]>dist:
            nearest=dist,n,p
        if n>=560 and p['pushes']:break
    if not nearest:return
    return plan,pads,a,z,b,hit,pushes,*nearest

def brief(r):
    c,raw,a,z,b,t,w,d,n,p=r
    return tuple(round(k,3) for k in [d,p['x'],p['z'],b['x'],b['z'],t['x'],t['z'],t['vx'],t['vz']]),n,w

def search(movie,count):
    g,s=line(movie,True)
    root=g.save_state()
    rng=random.Random(903)
    wins={}
    stats=Counter()
    def offer(k,score,r):
        if k not in wins or score<wins[k][0]:wins[k]=(score,r)
    for j in range(count):
        if j<6:
            plan=[8192]*5+[0]*16+[(0,*v) for v in PADS['return' if j%2 else 'close'][:13]]+[16384]*15
            if j>=2:plan[-15:]=[14000 if j<4 else 12000]*15
        else:
            _,base=rng.choice(list(wins.values()))
            plan=base[0][:] if j%3 else base[1][:]+[16384]*(49-len(base[1]))
            i=rng.randrange(rng.choice([21,21,21,34,34,49]))
            if j%6==0:i=0
            d=rng.choice([32,64,128,256,512,1024,2048,4096])*rng.choice([-1,1])
            m=rng.choice([-1,1])*rng.choice([1,2,3,6,12,24])
            axis=rng.choice([1,2])
            for k in range(i,min(len(plan),i+rng.randint(1,5))):
                if isinstance(plan[k],int):plan[k]+=d
                else:
                    cmd=list(plan[k])
                    cmd[axis]=max(-128,min(127,cmd[axis]+m))
                    plan[k]=tuple(cmd)
        r=attempt(g,s,root,plan)
        if not r:continue
        c,raw,a,z,b,t,w,d,n,p=r
        stats['turn']+=1
        stats.update(set(w))
        if 903 in w or 'pair' in w:print('T11',j,brief(r),raw,flush=True);break
        if n<563:continue
        offer('dist',d,r)
        offer('tip',math.hypot(p['x']-993,p['z']+5614),r)
        offer('height',-p['y']+d*.18,r)
        offer('z',-p['z']+.15*abs(p['x']-1000),r)
        offer('turn',-t['vx']+d*.005,r)
        offer('side',abs(b['x']-1510)+d*.1,r)
        offer('far',-b['x'],r)
        if j%500<4:print(j,stats,brief(wins['dist'][1]),brief(wins['z'][1]),flush=True)
    print('done',stats,flush=True)
    for k,(_,r) in wins.items():print(k,brief(r),r[1],flush=True)

# Raw X and Y from the closest reference and corner trials of search(4100).
# The first 34 stick pairs determine the full replay through 1191.
SEEDS = [
    [
        (-84, 84), (-88, 88), (-89, 85), (-92, 83), (-94, 75),
        (-19, 116), (-18, 119), (-17, 118), (-16, 119), (-14, 121),
        (-12, 127), (-8, 127), (-9, 127), (1, 121), (1, 120),
        (0, 120), (0, 120), (-1, 121), (-1, 127), (-1, 123),
        (16, 123), (24, 81), (119, 22), (114, 21), (118, 17),
        (111, 11), (97, 15), (97, 19), (103, -21), (100, 32),
        (126, 32), (126, 13), (126, -89), (89, 100), (109, -69),
        (96, -69), (96, -34), (97, -36), (98, -39), (96, -54),
        (93, -88), (88, -93), (83, -93), (76, -98), (75, -99),
    ],
    [
        (-84, 83), (-88, 88), (-89, 85), (-92, 83), (-94, 75),
        (-19, 113), (-18, 116), (-17, 121), (-16, 127), (-14, 126),
        (-12, 120), (-8, 120), (-11, 120), (1, 126), (1, 126),
        (0, 121), (0, 115), (-1, 121), (-1, 121), (-1, 121),
        (16, 118), (24, 81), (119, 20), (114, 21), (121, 17),
        (120, 11), (97, 15), (109, 31), (104, -9), (101, 44),
        (127, 32), (127, 11), (127, -91), (94, 98), (109, -81),
        (96, -81), (95, -46), (96, -48), (96, -51), (94, -54),
        (92, -88), (88, -116), (83, -116), (76, -122), (75, -99),
    ],
]

def refine(movie):
    """Steer only after 1191. Report both targets separately."""
    g,s=line(movie,True)
    root=g.save_state()
    rng=random.Random(1502)
    for seed in SEEDS:
        g.load_state(root)
        for x,y in seed[:34]:
            tick(g,(0,x,y),True)
        start=g.save_state()
        best=1e9
        dmin=1e9
        for j in range(3500):
            trial=seed[34:][:] if j%7==0 else win[:]
            if j:
                i=rng.randrange(11)
                dx,dy=(rng.choice([-1,1])*rng.choice([1,2,4,6,12,32,64,96,160]) for _ in range(2))
                for k in range(i,min(i+rng.randint(1,5),11)):
                    x,y=trial[k]
                    trial[k]=max(-128,min(127,x+dx)),max(-128,min(127,y+dy))
            g.load_state(start)
            for x,y in trial[:9]:
                tick(g,(0,x,y),True)
            for n,(x,y) in enumerate(trial[9:],568):
                p=step(g,s,(0,x,y),True)
                if not p:break
                score=math.hypot(p['x']-993,p['z']+5614)
                distance=math.hypot(p['x']-919,p['z']+5600)
                if score<best:
                    best,win=score,trial
                    print("seam",j,n,score,show(p),trial,flush=True)
                if distance<dmin:
                    dmin=distance
                    print("near",j,n,distance,show(p),trial,flush=True)
                if 903 in p['pushes']:
                    print("903",n,show(p),trial,flush=True)
        print('done',win,flush=True)

# Best reference-point result from refine, second seed, trial 2937.
TAIL=[(127,-92),(126,-94),(76,-59),(113,-92),(127,-118),(127,-128),
      (115,-128),(76,-100),(42,-102),(18,-85),(-22,-96)]
REPLAY=SEEDS[1][:34]+TAIL

def verify(movie):
    """Reuse the same raw pads across both continuous JP replays."""
    from controller_transitions import alternatives
    from air_landing import air_sticks
    from controller_starts import B,CENTER
    menu=[seq for _,_,seq in alternatives(CENTER)]
    menu+=[[(b,x,y)] for b in (0,B) for _,x,y in air_sticks()]
    main=[]
    for held in (True,False):
        g,s=line(movie,held)
        states={}
        events=set()
        for n in range(525,625):
            if n in (557,558,565,566,567,568,569,570):
                states[n]=g.save_state()
            if held:
                main.append((0,*REPLAY[n-525]) if n<=569 else along(g,0))
            p=step(g,s,main[n-525],held)
            assert p
            if n in (545,546,556,557,558,567,568,569,570,571,572,624):
                print('replay',held,n,show(p),p['vx'],p['vz'])
            if held and n in (569,570):
                for ev in g.frame_log():
                    if ev['type']=='FLT_WALL_PUSH':
                        print(n,s[g.address('sSurfacePool['+str(ev['surface'])+']')],ev['from'],ev['to'])
            if n==569:
                assert p['floor']==1511 and abs(p['x']-993.027283)<.00001
            events.update(set(p['events'])&{'pair','box','child','pickup'})
            if 903 in p['pushes']:events.add(903)
        print('path events',held,events)
        assert not events
        for n,st in states.items():
            stats=Counter()
            best=1e9
            for cmd in menu:
                g.load_state(st)
                seen=set()
                for j in range(18):
                    p=step(g,s,cmd[j] if j<len(cmd) else CENTER,held)
                    if not p:break
                    if j==0:stats[p['action']]+=1
                    seen.update(set(p['events'])&{'pair','box','child','pickup'})
                    seen.update(set(p['pushes'])&{903,1037,1038,1034})
                    dist=math.hypot(p['x']-919,p['z']+5600)
                    if dist<best:best=dist
                stats.update(seen)
            print('branch',held,n,len(menu),stats,best,flush=True)

def sticks(movie):
    """All first sticks at 570 with fixed button history."""
    for held in (True,False):
        g,s=line(movie,held)
        for x,y in REPLAY:
            p=step(g,s,(0,x,y),held)
        assert p['floor']==1511 and abs(p['x']-993.027283)<.00001
        st=g.save_state()
        stats=Counter()
        nearest=1e9
        for x in range(-128,128):
            for y in range(-128,128):
                g.load_state(st)
                p=step(g,s,(0,x,y),held)
                stats[p['action'],tuple(p['pushes'])]+=1
                distance=math.hypot(p['x']-919,p['z']+5600)
                if distance<nearest:
                    nearest=distance
                    best=x,y,show(p)
        print('sticks',held,stats,nearest,best,flush=True)

if __name__=='__main__':
    movie=Path(sys.argv[1])
    if sys.argv[2]=='refine':refine(movie)
    elif sys.argv[2]=='verify':verify(movie)
    elif sys.argv[2]=='sticks':sticks(movie)
    else:search(movie,int(sys.argv[2]))
