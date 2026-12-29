"""JP Wafel, controller only. Check for a late turn above the upper road.

Replay from the ordinary PSS entry with A held. No in-level pose assignments.
"""
from pathlib import Path
from collections import Counter
from math import hypot
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from controller_starts import _driver,CENTER,MOVE,UP,B,Z,tick
from controller_observe import observe
from controller_transitions import alternatives,MOTION
from rory_arch import check_a
from turn_before_drop import OUT
from rory_bounces import aim
from pin_launch_jp import OPEN
from rory_approach import rows

def cases():
    # Four fastest headings, the highest downhill drop and a slow 1663 control.
    for line in (HERE/"pinReturn.pads").read_text().splitlines():
        tag,_,_,_,t,*expected=line.split("|")[0].split()
        if not (tag.startswith("fastDrop") or tag in ("downPossible","special5-1428-38736")):
            continue
        it=iter(map(int,line.split("|")[1].split()))
        yield tag,dict(enumerate(zip(it,it,it),3585)),int(t)
    lines=(OUT/"paths").read_text().splitlines()
    for tag,i,changes,t,end in (
        ("1188",1896,{3589:(0,-45,-79),3600:(0,-2,101)},3607,(8,-46)),
        ("890",1865,{},3608,(8,-46)),
        ("890-1050",1865,{3598:(0,-122,-45),3608:(0,39,80)},3609,(11,-59))):
        it=iter(map(int,lines[i-1].split()[1:]))
        pads=dict(enumerate(zip(it,it,it),3585))
        pads.update(changes)
        pads[t]=(UP,*end)
        pads[t+1]=MOVE
        yield tag,pads,None
    for tag,_,pads,t,_ in rows():
        if tag in ("via11363686","fast443711"):
            yield tag,pads,t

def state(p):
    return (p['action'],p['floor'],*(round(p[k],4) for k in ('x','y','z','speed','yaw','vx','vz')),p['request'],p['first'],p['pushes'])

def step(g,s,pad):
    tick(g,pad,True)
    check_a(g,True)
    return observe(g,s)

def survey(g,s,tag,base,mark,turn,drop):
    assert turn>=3662 and drop in mark
    count=Counter()
    best={}
    def visit(n,seq,label):
        g.load_state(mark[n])
        found=set()
        for j in range(n,drop+21):
            i=j-n
            pad=seq[i] if i<len(seq) else CENTER
            p=step(g,s,pad)
            score=abs(p['speed'])
            if j<=drop:
                r=base[j]
                if any(p[k]!=r[k] for k in (*MOTION,'act')):found.add('pre_change')
                if not p['first'] or not p['request']:found.add('pre_clear')
                if p['floor'] in (1220,1541):found.add('road')
                continue
            if j==drop+1:
                found.add(p['action'])
                if not p['first']:found.add('first_off')
                if not p['request']:found.add('request_off')
            if p['y']< -2024 or score<200:break
            if p['yaw']!=base[drop]['yaw']:found.add('yaw_change')
            if p['vx']<0 and p['vz']<0:found.add('SW')
            if p['pushes']:found.add('push')
            if p['floor'] in (1541,1220):found.add('over')
            if p['action'] in ('freefall land','butt slide','butt slide air','jump kick'):
                found.add('action '+p['action'])
            if p['action']=='freefall':
                d=hypot(p['x']-2172.887207,p['z']+2103.712646)
                r=hypot(p['x']-1462.250122,p['z']+2784.938477)
                for k,val in (('approach',d),('end',r),('fast',-p['speed'])):
                    if k not in best or val<best[k][0]:
                        best[k]=(val,n,j,label,state(p))
        count['tests']+=1
        count.update(found)
    for n in range(turn-2,drop+2):
        for family,name,seq in alternatives(CENTER):
            visit(n,seq,(family,name))
    print('menu',tag,dict(count),flush=True)
    count.clear()
    # All subsets of B, Z, L, R and four C buttons, continuing through takeoff.
    # A is inherited. No Start or D-pad.
    for mask in range(256):
        b=(mask&63)|((mask>>6)<<13)
        for n in (turn-2,drop-1):
            seq=[(b,-128,-8)]*(drop-n+1)+[(0,-127,-60)]
            visit(n,seq,('hold',b))
    print('hold',tag,dict(count),flush=True)
    count.clear()
    # Re-aim full stick relative to current Mario facing on each poll.
    # Try the action buttons at four timings relative to the actual fall.
    for button in (0,B,Z,B|UP,Z|UP,UP):
        for n in range(drop-1,drop+3):
            for d in range(0,65536,2048):
                g.load_state(mark[drop-1])
                seq=[]
                for j in range(drop-1,drop+21):
                    _,x,y=aim(g,d)
                    pad=(button if j==n else 0,x,y)
                    seq.append(pad)
                    tick(g,pad,True)
                    check_a(g,True)
                    if j>drop and (g.read('gMarioState.pos[1]')< -2024 or
                                   abs(g.read('gMarioState.forwardVel'))<200):break
                visit(drop-1,seq,('aim',button,n,d))
    print('aim',tag,dict(count),best,flush=True)

def sticks(g,s,tag,base,mark,drop):
    """Does any stick turn this first freefall toward either target?"""
    p=base[drop]
    px,pz=p['x'],p['z']
    def metrics(x,z):
        return hypot(x-2172.887207,z+2103.712646),hypot(x-1462.250122,z+2784.938477)
    d,r=metrics(px,pz)
    for b in (0,B):
        result=Counter()
        bounds={}
        for x in range(-128,128):
            for y in range(-128,128):
                g.load_state(mark[drop+1])
                tick(g,(b,x,y),True)
                check_a(g,True)
                f=lambda k:g.read("gMarioState."+k)
                vx,_,vz=f('vel')
                u,_,v=f('pos')
                speed=f('forwardVel')
                yaw=f('faceAngle[1]')
                a,c=metrics(u,v)
                result[(f('action'),yaw)]+=1
                for key,val in (('approach delta',a-d),('end delta',c-r),('vx',vx),('vz',vz),('speed',speed)):
                    for k,value in [(key,val),('max '+key,-val)]:
                        if k not in bounds or value<bounds[k][0]:
                            bounds[k]=value,(x,y)
        print('all sticks',tag,drop+1,b,result,bounds,flush=True)

def arch():
    """Reach the east side of the arch without touching the controller history in PSS."""
    from upperfast import E,A,pad
    g=E["STAGE"]["enter_slide"](True)
    s={g.address(f"sSurfacePool[{i}]"):683+i+sum(i>=c for c in (968,970,972,974,1094)) for i in range(1126)}
    for n,(b,x,y) in E["inputs"](E["pads"](OPEN)[:476],True):
        tick(g,(b&~A,x,y),True)
        check_a(g,True)
    assert n==476
    for n in range(477,518):
        if n<=490:cmd=pad(n,'fast')
        elif n<506:cmd=(0,-117,124)
        else:cmd=(B if n==506 else 0,83,-9)
        p=step(g,s,cmd)
    print('beam',n,state(p))
    assert p['floor']==1698 and p['action']=='freefall land stop'
    return g,s

def up():
    """Replay the slow arch turn, then compare 65 relative stick angles."""
    g,s=arch()
    # Walk east on the arch. Wait for the turn, face the desired direction,
    # then use Z to slide off. Each tuple explicitly omits inherited A.
    seq=[CENTER,(0,68,-44),(0,90,-56),(0,77,-47),(0,85,-50),(0,64,-37)]
    seq+=[CENTER]*11
    seq+=[(0,-126,99),(0,-124,100),(0,-118,98),(0,-124,106),(0,-124,109),(0,-121,110),
          (Z,-117,110),(Z,-117,114),(Z,-125,126)]
    for n,cmd in enumerate(seq,518):
        p=step(g,s,cmd)
        print('walk',n,cmd,state(p))
    assert n==543 and p['floor']==1541 and p['action']=='freefall' and p['yaw']==-24368
    take=g.save_state()
    for d in range(-16384,16385,512):
        g.load_state(take)
        pads=[]
        for n in range(544,564):
            cmd=aim(g,d)
            pads.append(cmd)
            p=step(g,s,cmd)
            if p['action']!='freefall':break
        if p['action']=='freefall land' and p['floor']==1541:
            print('land',n,d,state(p))
        if d==-2560:
            assert n==560 and p['floor']==1541 and p['action']=='freefall land'
            assert p['yaw']==-24368 and abs(p['speed']-25.0103)<.0001
            print('landing pads',pads)

def run():
    if "--upper" in sys.argv:return up()
    g,s=_driver()["S"]["start"](OPEN,True)
    root=g.save_state()
    for tag,pads,expected in cases():
        g.load_state(root)
        base,mark={},{}
        drop=None
        turn=0
        for n in range(3585,3791):
            if n>=3660:
                mark[n]=g.save_state()
            p=step(g,s,pads.get(n,CENTER))
            base[n]=p
            if n>=3660 and (base[n-1]['speed']*p['speed']<0 or p['action']=='freefall' and not drop):
                if p['action']=='freefall':
                    drop=n
                    print('drop',tag,n,state(p))
                else:
                    turn=n
                    print('turn',tag,n,state(p))
            if n>=3660 and (p['floor'] in (1220,1541) or drop):
                print('step',tag,n,state(p))
            if drop and (n>=drop+18 or p['y']< -2024 or abs(p['speed'])<200):break
            if n>3700 and not drop and abs(p['speed'])<200:break
        if expected:assert drop==expected,(tag,expected,drop)
        print("path",tag,turn,drop,flush=True)
        if '--menu' in sys.argv:survey(g,s,tag,base,mark,turn,drop)
        if '--sticks' in sys.argv and tag in ('890','fastDrop-4196'):
            sticks(g,s,tag,base,mark,drop)

if __name__=="__main__":
    run()
