"""JP controller-only search across multiple rail departures and road returns.

Kieran's opening and the 544 bypass through 524. Plans are relative stick
aims from 525, never Mario yaw writes. Run with a local fast44 movie:
  launch1028.py MOVIE                     # two witnesses, both A histories
  launch1028.py MOVIE menu                # also vary the movement transitions
  launch1028.py MOVIE sweep               # 64 x 64 fixed relative headings
  launch1028.py MOVIE 14000 BEST.json LAUNCHES.csv

The optional CSV records the first flight after observing grounded 1028
since sample 550. Trial numbers start at zero. Histories can repeat.
"""
from pathlib import Path
from collections import Counter
import sys
import math
import random
import json
import csv
from contextlib import nullcontext
sys.path.insert(0,str(Path(__file__).resolve().parent))
from approach1494 import LATE, REFINED, line, step, tick, aim
from controller_observe import observe
from controller_transitions import alternatives
from air_landing import air_sticks

RAIL = (1020,1021,1024,1025,1028,1029,1032,1033)
SLIDE = 0x840452
FLY = 0x300088e

def fields(p):
    return [p[k] for k in ('action','floor','x','y','z','vx','vy','vz','speed','pushes')]

def search(movie, count, output, logfile=None):
    columns=('x','y','z','yaw','speed','vy','vx','vz')
    if logfile:
        writer=csv.writer(logfile)
        writer.writerow(('trial','sample',*columns))
    g,s=line(movie, True)
    cp=g.save_state()
    best={}
    counts=Counter()
    bounds={}
    rng=random.Random(14761028)
    seeds=[q[:34]+[a]*5+[b]*19 for q in (LATE['fast'], LATE['lift'], LATE['box'], REFINED['adjacent']) for a in (6144,9216,12288,16384) for b in (12288,16384)]
    def offer(tag, score):
        if tag not in best or score>best[tag][0]:
            best[tag]=(score,plan,n,fields(observe(g,s)))
    for trial in range(count):
        if trial<len(seeds):
            plan=seeds[trial]
        else:
            plan=rng.choice(list(best.values()))[1][:]
            for _ in range(1+rng.randrange(3)):
                i=rng.randrange(rng.choice((9,20,34,39,52)))
                delta=rng.choice((16,32,64,128,256,512,1024,2048,4096,8192))*rng.choice((-1,1))
                for j in range(i,min(i+rng.randint(1,8),len(plan))):
                    plan[j]+=delta
        g.load_state(cp)
        origin=None
        launched=False
        saw1028=False
        for n,d in enumerate(plan,525):
            tick(g,aim(g,d),True)
            if n<550:continue
            act=g.read("gMarioState.action")
            if act not in (SLIDE,FLY):break
            floor=s.get(g.read("gMarioState.floor"))
            if act==SLIDE and floor in RAIL and not launched:
                if not origin:
                    counts['rail']+=1
                    origin=floor
                if floor==1028 and not saw1028:
                    counts['1028']+=1
                    saw1028=True
                x,y,z=g.read("gMarioState.pos")
                vx,vy,vz=g.read("gMarioState.vel")
                offer('west',-x)
                offer('east_z',vz)
                offer('carry',vz-vx)
                offer('on'+str(floor),vz*10-x)
                offer('edge'+str(floor),z-x)
            elif act==FLY and origin:
                x,y,z=g.read("gMarioState.pos")
                vx,vy,vz=g.read("gMarioState.vel")
                prefix='via1028_' if saw1028 else 'other_'
                if not launched:
                    launched=True
                    counts['launch']+=1
                    if saw1028:
                        st=observe(g,s)
                        if logfile:writer.writerow((trial,n,*(st[k] for k in columns)))
                        for key in columns:
                            a=st[key]
                            l,h=bounds.get(key,(a,a))
                            bounds[key]=min(l,a),max(h,a)
                    offer(prefix+'turn',vz)
                    offer(prefix+'carry',vz-vx)
                    offer(prefix+'west',-x)
                if vy>0:offer(prefix+'bounce',vy)
                if z<-6450 or y<-3200:break
            elif act==SLIDE and not origin and floor and floor>1100:break
            if launched and (act==SLIDE or g.read("gMarioState.vel[1]")>0):
                counts[prefix+'land'+str(floor)]+=1
                x,y,z=g.read("gMarioState.pos")
                vx,vy,vz=g.read("gMarioState.vel")
                offer(prefix+'far',-x)
                offer(prefix+'turn_end',vz)
                offer(prefix+'close',-math.hypot(x+1108,z+5295))
                offer(prefix+'steer',z-x)
                offer(prefix+'speed',-vx)
                offer(prefix+'land'+str(floor),vz-vx)
                if vy>0:counts['bounce']+=1
                break
        if (trial+1)%1000==0 or trial+1==count:
            print(trial+1, counts,bounds,flush=True)
            for k in ('west','via1028_close','other_close'):
                if k in best:print(k,best[k][2:],flush=True)
            output.write_text(json.dumps(best))
    return best


# Best pilot return by distance to the eastern vertex of floor 1476.
TURN = [
    3120,1808,17536,112,-7472,-928,-1280,8992,-12864,21072,32240,22128,
    19600,24224,17728,19520,15264,16608,21328,15680,10208,15024,11664,15328,
    17776,17856,12096,18272,19520,15984,15552,11760,14736,20048,11520,11776,
    10496,9472,5888,8960,6976,11072,11584,11072,12288,8192,7936,7680,
    15808,16320,15824,15824,
] + [9216]*24

def sweep(movie):
    """Grid from the new 560 landing, from grounded aim through one flight."""
    g,s=line(movie,True)
    for d in TURN[:36]:
        p=step(g,s,aim(g,d),True)
    assert p['act']==SLIDE and p['floor']==1028
    root=g.save_state()
    land=Counter()
    touch=Counter()
    best={}
    for first in range(-32768,32768,1024):
        g.load_state(root)
        for n in range(561,573):
            p=step(g,s,aim(g,first),True)
            if p['act']!=SLIDE:break
            assert p['floor'] in RAIL
        assert p['act']==FLY and p['vy']==0,(first,n,p)
        flight=g.save_state()
        for second in range(-32768,32768,1024):
            g.load_state(flight)
            turns=0
            for m in range(n+1,n+23):
                t=step(g,s,aim(g,second),True)
                assert t and t['act'] in (SLIDE,FLY)
                if t['act']==SLIDE or t['vy']>0:
                    land[t['floor']]+=1
                    touch['bounce' if t['vy']>0 else 'slide']+=1
                    touch['flight',m-n]+=1
                    if turns:touch['turned']+=1
                    for key,score in [('west',-t['x']),('south',t['z']),('turns',turns),
                                      ('vertex',-math.hypot(t['x']+1108,t['z']+5295))]:
                        if key not in best or score>best[key][0]:
                            best[key]=score,first,second,n,m,fields(t)
                    break
                if t['vx']<0 and t['vz']>0:turns+=1
            else:raise AssertionError((first,second))
    assert sum(land.values())==4096
    print('sweep',land,touch)
    for k,v in best.items():print(k,*v)

def eight(movie):
    """A sweep trial turns west with increasing Z for eight air updates."""
    plan=TURN[:36]+[7168]*4+[15360]*12
    saved=[]
    for held in (True,False):
        g,s=line(movie,held)
        turns=[]
        for n,d in enumerate(plan,525):
            cmd=aim(g,d) if held else saved[n-525][0]
            p=step(g,s,cmd,held)
            row=cmd,fields(p),p['yaw']
            if held:saved.append(row)
            else:assert saved[n-525]==row
            if n==560:assert p['act']==SLIDE and p['floor']==1028
            if n==563:assert p['act']==SLIDE and p['floor']==1025
            if 564<=n<=575:
                assert p['act']==FLY and p['vy']==-4*(n-564)
                if p['vx']<0 and p['vz']>0:turns.append(n)
            if n==576:assert p['act']==SLIDE and p['floor']==1477
        assert turns==list(range(568,576))
        print('eight',held,turns,row)

def verify(movie,menu):
    records={}
    for held in (True,False):
        g,s=line(movie,held)
        first=Counter()
        outcomes=Counter()
        for n,d in enumerate(TURN,525):
            cmd=aim(g,d) if held else records[n][0]
            if menu and 559<=n<=590:
                root=g.save_state()
                moves=[seq for _,_,seq in alternatives(cmd)]
                moves.extend([[(b,x,y)] for b in (0,0x4000) for _,x,y in air_sticks()])
                assert len(moves)==160
                for seq in moves:
                    g.load_state(root)
                    tags=set()
                    air=n in range(565,577)
                    rail=561<=n<=564
                    landed=False
                    for i in range(21):
                        u=seq[i] if i<len(seq) else aim(g,TURN[n+i-525] if n+i<=600 else 9216)
                        t=step(g,s,u,held)
                        assert t is not None
                        tags.update(set(t['events'])&{'pair','box','child','pickup'})
                        f=t['floor']
                        if f==1476 and t['act']==SLIDE:tags.add('grounded1476')
                        if t['act']==FLY and t['vy']>0:tags.add('bounce')
                        if t['act']==SLIDE and f in RAIL:rail=True
                        if rail and t['act']==FLY:air=True
                        if air and t['act']==SLIDE and not landed:
                            first[f]+=1
                            landed=True
                            air=rail=False
                        if t['act'] not in (SLIDE,FLY):tags.add(t['action'])
                    outcomes.update(tags)
                    outcomes['trials']+=1
                    assert landed==(n<=576)
                g.load_state(root)
            p=step(g,s,cmd,held)
            row=(cmd,fields(p),p['yaw'])
            if held:records[n]=row
            else:assert records[n]==row,(n,records[n],row)
            assert not set(p['events'])&{'pair','box','child','pickup'}
            if n in (560,561):assert p['floor']==1028 and p['act']==SLIDE
            if n in (562,563):assert p['floor']==1025 and p['act']==SLIDE
            if 564<=n<=575:assert p['act']==FLY and p['vy']==-4*(n-564)
            if n==576:assert p['floor']==1478
            if n>=576:assert p['act']==SLIDE
            if 584<=n<=590:assert p['floor']==1476
            if held and 558<=n<=591:print(n,*row)
            if held and n==564:print('departure yaw',p['yaw'])
        print('verified',held,len(TURN),'transitions',outcomes,'returns',first,flush=True)

if __name__=='__main__':
    movie=Path(sys.argv[1])
    if len(sys.argv)==2 or sys.argv[2]=='menu':
        eight(movie)
        verify(movie,'menu' in sys.argv)
    elif sys.argv[2]=='sweep':
        sweep(movie)
    else:
        with (Path(sys.argv[4]).open('w',newline='') if len(sys.argv)>4 else nullcontext()) as log:
            search(movie,int(sys.argv[2]),Path(sys.argv[3]),log)
