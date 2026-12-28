"""Change the launch before the 524 bypass to alter the first grounded poll.

Each plan includes its own launch history and keeps A down throughout.
"""
import sys
from pathlib import Path
import random
import math
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parent))
from early_fresh import WIN,CLOSE,GOAL,aim,tick,check_a,step,AIR,GROUND,wrap
from early544 import prefix
from rory_arch import enter,B

# Dive axes 462-470,471-479; rollout axis, B poll; B stick X, first three air aims
LINES=((-18,-18,-6,521,80,-5500,-5500,-5500),
       (-17,-17,0,521,0,-16384,-16384,0),
       (-24,-10,0,522,84,-7168,0,0),
       (-24,-9,0,522,12,-14336,0,0))

def start(g,root,key):
    g.load_state(root)
    early,late,roll,release=LINES[key][:4]
    for n in range(462,release):
        p=prefix(n,early,late)
        if 480<=n<502:p=(p[0],roll,p[2])
        tick(g,p,True)
        check_a(g,True)
    return g.save_state()

def fly(g,s,roots,key,bx,plan):
    g.load_state(roots[key])
    n=LINES[key][3]
    for i in range(n,n+1+len(plan)):
        pad=(B,bx,127) if i==n else aim(g,plan[i-n-1])
        tick(g,pad,True)
        check_a(g,True)
        a=g.read("gMarioState.action")
        if i==n and a!=AIR:return
        if a!=AIR:break
    if a!=GROUND:return
    x,y,z=g.read("gMarioState.pos")
    return (i,s.get(g.read("gMarioState.floor")),x,y,z,g.read("gMarioState.forwardVel"),
            g.read("gMarioState.faceAngle[1]"),g.read("gMarioState.slideYaw"))

def search(movie,n):
    g,s=enter(movie,True)
    root=g.save_state()
    roots=[start(g,root,k) for k in range(4)]
    rng=random.Random(5211510)
    pools={}
    best={}
    floors=Counter()
    seen=set()
    for j in range(n):
        if j<750 or rng.random()<.12:
            key=j%4
            bx=LINES[key][4] if j<20 else rng.randrange(-120,128)
            intro=list(LINES[key][5:])
            tail=list(rng.choice((WIN,CLOSE)))+[0]*3
            if j>=20:
                intro[0]+=rng.randrange(-4096,4097,512)
                off=rng.randrange(-4096,4097,512)
                for i in range(5):tail[i]+=off
            plan=intro+tail
        else:
            key,bx,row=rng.choice(rng.choice(list(pools.values())))[1]
            plan=list(row)
            if rng.random()<.2:
                bx=max(-128,min(127,bx+rng.randint(-25,25)))
            else:
                i=rng.randrange(28)
                stop=min(i+rng.randrange(1,12),len(plan))
                off=rng.choice((64,128,256,512,1024,2048,4096,8192))*rng.choice((-1,1))
                for k in range(i,stop):
                    plan[k]=wrap(plan[k]+off)
        spec=key,bx,tuple(plan)
        if spec in seen:continue
        seen.add(spec)
        row=fly(g,s,roots,*spec)
        if not row:continue
        t,f,x,y,z,v,yaw,stored=row
        floors[f]+=1
        d=math.hypot(x-GOAL[0],z-GOAL[1])
        err=abs(wrap(yaw+14216))
        if d>550:continue
        for tag,score in (("speed",-v),("close",d),("facing",err),
                          ("balance",d+.004*err-2*v),("strafe",d-6*v)):
            score+=0 if f==1510 else 50000+d
            pool=pools.setdefault(tag,[])
            pool.append((score,spec))
            pool.sort()
            del pool[20:]
            if f==1510 and (tag not in best or score<best[tag][0]):
                best[tag]=score,row,spec
                if tag in ("speed","close"):
                    print(j,tag,row,spec,flush=True)
    print("unique",len(seen),"floors",floors)
    for tag,rec in best.items():
        print(tag,rec,flush=True)

# Kieran's input through 461, dive (-17,127), rollout (0,127), turn
# and brake, B with (13,127) on 521 and these angles on 522 through 549.
NEAREST=(1,13,(-12288,-16384,0,8440,8440,8504,8504,8440,-314,-186,-186,
              -186,-506,-570,-314,70,-186,-186,262,390,902,14010,18106,
              16570,15162,15290,16826,16826))

def verify(movie):
    g,s=enter(movie,True)
    key=NEAREST[0]
    roots={key:start(g,g.save_state(),key)}
    row=fly(g,s,roots,*NEAREST)
    assert row[:2]==(549,1510) and row[5]==108.12252044677734
    assert g.read("gMarioState.actionTimer")==0
    print("nearest",row,"distance",math.hypot(row[2]-GOAL[0],row[4]-GOAL[1]))
    root=g.save_state()
    for offset in (None,0,16384,-16384):
        g.load_state(root)
        p=step(g,s,(0,0,0) if offset is None else aim(g,offset),True)
        print(offset,p["action"],p["floor"],p["speed"],p["events"])

if __name__=="__main__":
    if len(sys.argv)==2:verify(Path(sys.argv[1]))
    else:search(Path(sys.argv[1]),int(sys.argv[2]))
