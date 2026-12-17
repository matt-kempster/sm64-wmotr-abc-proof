"""Flat west-side kick and a steering update before C-up deceleration in JP."""
from pathlib import Path
from math import tau, sin, cos
from collections import Counter
import csv
from bisect import bisect
import runpy,sys
D=Path(__file__).resolve().parent
A=runpy.run_path(str(D/"aim-control.py"))
S,wrap,WALK,W,N,E = (A[k] for k in ("S","wrap","WALK","W","N","E"))
movie=Path(sys.argv[1])
held=True
g,floors=S["start"](movie,held)
tick=lambda p=N:S["tick"](g,p,held)
r=lambda k:g.read("gMarioState."+k)
for p in A["FAST"]: tick(p)
sticks=W["sticks"](g)
angles=sorted(sticks)
root=g.save_state()
def steer(d,b=0):
    a=wrap(r("faceAngle[1]")+d-r("area.camera.yaw"))
    i=bisect(angles,a)
    nearest=min(angles[i-1],angles[i%len(angles)],key=lambda t:abs(wrap(t-a)))
    return b,*sticks[nearest]
def aim(h,b=0):
    a=tau*(h-r("area.camera.yaw"))/65536
    return b,round(112*sin(a)),round(-112*cos(a))
def obs():
    return (*r("pos"),r("forwardVel"),r("faceAngle[1]"),floors.get(r("floor")),hex(r("action")),r("actionState"),r("input")&16)
def fly(h,off=0):
    pads=[]
    for i in range(13):
        pad=aim(h+32768+off,0x4008 if not i else 0)
        tick(pad)
        pads.append(pad)
        if r("action")!=0x18008ac:break
    return pads

DECEL=E["DECEL"]
LAND=E["LAND"]
def setup():
    pre=[]
    for _ in range(16):
        pre.append(steer(-8192))
        tick(pre[-1])
    return pre

def search(out):
    assert held
    pre=setup()
    cp=g.save_state()
    land=Counter()
    seen=set()
    sums=Counter()
    with out.open("w") as f:
        # Backward component for speed. Offset the stick to shift the landing.
        for offset in (0,-2048,2048,-4096,4096,-8192,8192):
            used=set()
            for h in range(-560,-1741,-8):
                g.load_state(cp)
                last=steer(h)
                if last in used:continue
                used.add(last)
                tick(last)
                if r("action")!=WALK:continue
                yaw=r("faceAngle[1]")
                pads=fly(yaw,offset)
                if r("action")!=LAND:continue
                end=obs()
                land[end[5]]+=1
                for _ in range(3):tick()
                if r("action")!=LAND or r("pos[2]")<4067 or r("forwardVel")>=-340:continue
                sums["flat"]+=1
                if r("pos[0]") < -7095: continue
                ready=g.save_state()
                sums["try"]+=1
                # Include both limit turns, and intermediate angles.
                choices=dict.fromkeys(steer(i,8) for i in [-8192,8192]+list(range(-2016,2048,64)))
                for final in choices:
                    g.load_state(ready)
                    tick(final)
                    sums["walk attempts"]+=1
                    if r("action")!=WALK:continue
                    w=obs()
                    sums["walk"]+=1
                    tick(A["MOVE"])
                    if r("action")!=DECEL or not r("input")&16 or r("forwardVel")>=-340:continue
                    m=obs()
                    if m[4]!=w[4]:continue
                    sums["keep"]+=1
                    if not (-6869<=m[0]<=-5845 and m[2]<=4067):continue
                    sums["mouth"]+=1
                    if m[:6] in seen:continue
                    seen.add(m[:6])
                    print(len(seen), h, offset, final[1],final[2], 3606+len(pre)+1+len(pads)+5,*m[:6],*w[:6],*end[:6],file=f)
            f.flush()
            print(offset,len(seen),sums,land,flush=True)

def refine(out):
    assert held
    setup()
    cp=g.save_state()
    # Vary the left/right component near the end of the kick.
    used=set()
    stats=Counter()
    with out.open("w") as f:
        for h in [-1056,-1048,-1040,-1032,-1064,-1072,-1024,-1080]:
            g.load_state(cp)
            tick(steer(h))
            heading=r("faceAngle[1]")
            for j in range(10):
                tick(aim(heading+32768,0x4008 if not j else 0))
            before=g.save_state()
            for x in range(-43,4):
                for y in range(72,128,2):
                    g.load_state(before)
                    tick((0,x,y))
                    stats["flights"]+=1
                    if r("action")!=LAND:continue
                    for _ in range(3):tick()
                    if r("action")!=LAND:continue
                    launch=g.save_state()
                    ang=wrap(-1637-r("area.camera.yaw"))
                    opts=[(14,-31),(16,-37),(17,-40)]
                    if ang in sticks:opts.append(sticks[ang])
                    for a,b in opts:
                        g.load_state(launch)
                        tick((8,a,b))
                        if r("action")!=WALK:continue
                        w=obs()
                        tick(A["MOVE"])
                        m=obs()
                        if r("action")!=DECEL or m[4]!=w[4] or not m[8] or m[2]>=4067:continue
                        key=m[:6]
                        if key in used:continue
                        used.add(key)
                        print(len(used),h,0,a,b,3639,*key,*w[:6],x,y,file=f)
                        stats["exact" if m[4]==-1637 else "other"]+=1
            f.flush()
            print(h,stats,flush=True)

def tune(out):
    """Sample camera taps and target the two neighboring chute headings."""
    from random import Random
    rng=Random(1726)
    seen=set()
    with out.open("w") as log:
        for i in range(75):
            g.load_state(root)
            n,b=divmod(i,5)
            b=(2,1,4,16,0)[b]
            for j in range(16):tick(steer(-8192,b if j==n else 0))
            if r('faceAngle[1]')!=0:continue
            before=g.save_state()
            for j in range(85):
                g.load_state(before)
                h=rng.randint(-1115,-1045)
                button=rng.choice([0,1,2,4])
                tick(steer(h,button))
                H=r('faceAngle[1]')
                t=rng.randrange(-440,441,8)
                for q in range(11):tick(aim(H+32768+t,0x4008 if q==0 else 0))
                if r("action")!=E["LAND"]:continue
                for _ in range(3):tick()
                if r("action")!=E["LAND"]:continue
                for h2 in (-1726,-1725):
                    req=wrap(h2-r("area.camera.yaw"))
                    if req not in sticks:continue
                    a,c=sticks[req]
                    tick((8,a,c));w=obs()
                    tick(A["MOVE"]);m=obs()
                    if w[6]!=hex(WALK) or m[4]!=h2 or m[2]>4067 or m[6]!=hex(E['DECEL']):break
                    if m[:6] in seen:break
                    seen.add(m[:6])
                    print(len(seen),h,t,a,c,3639,*m[:6],*w[:6],button,n,b,file=log)
                    break
            if i%10==0:
                log.flush()
                print(i,len(seen),flush=True)
    print("camera",len(seen))

def nearby(out):
    """Vary one raw kick stick on the close camera route."""
    with out.open("w") as log:
        for i in range(16):tick(steer(-8192,16 if i==7 else 0))
        tick(steer(-1053,4))
        H=r("faceAngle[1]")
        cp=g.save_state()
        seen=set()
        for j in range(11):
            g.load_state(cp)
            for k in range(j):tick(aim(H+32768+216,0x4008 if not k else 0))
            prev=g.save_state()
            b,x,y=aim(H+32768+216,0x4008 if not j else 0)
            for dx in range(-6,7):
                for dy in range(-6,7):
                    g.load_state(prev)
                    tick((b,x+dx,y+dy))
                    for _ in range(j+1,11):tick(aim(H+32768+216))
                    if r("action")!=E["LAND"]:continue
                    for _ in range(3):tick()
                    tick((8,83,-64))
                    w=obs()
                    tick(A["MOVE"]);m=obs()
                    if w[6]!=hex(WALK) or m[4]!=-1725 or m[2]>4067 or m[6]!=hex(E['DECEL']):continue
                    if m[:6] in seen:continue
                    seen.add(m[:6])
                    print(len(seen),j,b,x+dx,y+dy,3639,*m[:6],*w[:6],file=log)
            log.flush()
            print(j,len(seen),flush=True)

def paired(out):
    """Offset two kick sticks in opposite directions on the camera route."""
    with out.open("w") as log:
        for i in range(16):tick(steer(-8192,16 if i==7 else 0))
        tick(steer(-1053,4))
        H=r("faceAngle[1]")
        cp=g.save_state()
        seen=set()
        from random import Random
        rng=Random(6249)
        for trial in range(5600):
            g.load_state(cp)
            change=sorted(rng.sample(range(2,10),2))
            dx,dy=rng.randint(-5,5),rng.randint(-6,6)
            for j in range(11):
                b,x,y=aim(H+32768+216,0x4008 if not j else 0)
                if j==change[0]:x+=dx;y+=dy
                if j==change[1]:x-=dx;y-=dy
                tick((b,x,y))
            if r('action')!=E['LAND']:continue
            for _ in range(3):tick()
            tick((8,83,-64));w=obs()
            tick(A["MOVE"]);m=obs()
            if w[6]!=hex(WALK) or m[4]!=-1725 or m[2]>4067 or m[6]!=hex(E['DECEL']):continue
            if m[:6] in seen:continue
            seen.add(m[:6])
            print(len(seen),*change,dx,dy,3639,*m[:6],*w[:6],file=log)
        print(len(seen))

# From the fixed fast44 prefix. Each last stick is the second C-up tap.
# h, air offset, last stick, final air override, additional button, sample,
# expected wall and (X, Z, speed, yaw) at that sample.
CASES = {
    "exact": (-1053,216,(83,-64),None,4,3707,1189,(1889.306640625,-5819.15185546875,286.725433349609375,-10503)),
    "camera": (-1053,216,(83,-64),None,4,3707,1189,(1889.306763,-5819.151855,286.724792,-10503)),
    "lip": (-1016,0,(-61,-128),None,0,3692,1193,(732.85333,-6705.75439,301.71698,4668)),
    "fast": (-1080,0,(26,-55),None,0,3704,1189,(1955.12439,-5707.65478,289.71878,-4189)),
    "place": (-1056,0,(14,-31),(-23,120),0,3707,1189,(1889.25684,-5819.23682,286.715607,-10503)),
    "angle": (-1072,0,(23,-56),(-31,124),0,3713,1190,(1740.34229,-6071.50293,280.720184,-14033)),
}

def replay(name, verbose=True):
    h,t,last,replace,button,at,wall,expected=CASES[name]
    g.load_state(root)
    path=[]
    for i in range(16):
        path.append(steer(-8192,16 if i==7 and name in ("camera","exact") else 0))
        tick(path[-1])
    path.append(steer(h,button))
    tick(path[-1])
    assert r("action")==WALK
    yaw=r("faceAngle[1]")
    for i in range(11):
        p=replace if replace and i==10 else None
        path.append((0,*p) if p else aim(yaw+32768+t,0x4008 if i==0 else 0))
        if name=="exact" and i in (3,9):
            b,x,y=path[-1]
            d=-1 if i==3 else 1
            path[-1]=b,x+2*d,y+d
        tick(path[-1])
        if i<10:assert r("action")==0x18008ac
    assert r("action")==LAND and r("pos[1]")==-4587 and r("faceAngle[1]")==yaw
    if verbose:print(name,"3634",obs())
    for _ in range(3):
        tick()
        path.append(N)
        assert r("action")==LAND
    path.append((8,*last))
    tick(path[-1])
    assert r("action")==WALK and not r("actionState") and r("pos[1]")==-4587
    facing=r("faceAngle[1]")
    if verbose:print(name,"3638",obs())
    path.append(A["MOVE"])
    tick(path[-1])
    if verbose:print(name,"3639",obs())
    assert r("action")==DECEL and r("input")&16 and r("faceAngle[1]")==facing
    assert floors[r("floor")]==778
    for k in range(3640,at+1):
        prev=r("forwardVel")
        tick()
        assert not S["ENTRY"]["pair"](g)
        assert r("action")==DECEL
        if prev*r("forwardVel")<0:
            walls=[q["surface"]+683 for q in S["ENTRY"]["pushes"](g)]
            if verbose:print(name,k,walls,obs())
            if k==at:assert walls[-1]==wall
        elif k==at:
            raise AssertionError("no turn")
    px,_,pz,s,a=obs()[:5]
    assert all(abs(u-v)<.001 for u,v in zip((px,pz,s,a),expected))
    if name=="exact":
        assert (px,pz,s,a)==expected
        assert floors[r("floor")]==1507 and r("pos[1]")==-2253.903564453125
    return path

def input_rows(path):
    full = A["FAST"]+list(path)+[N]*(3707-3639)
    assert len(full)==3707-3584
    for k,(buttons,x,y) in enumerate(full,3585):
        assert not buttons&0x8000
        yield str(k),f"0x{buttons|0x8000:04X}",str(x),str(y)

def input_check(path, write=False):
    labels=("sample","buttons_with_inherited_A","stick_x","stick_y")
    output=D/"lip-1189.csv"
    if write:
        with output.open("w",newline="") as f:
            csv.writer(f,lineterminator="\n").writerows([labels,*input_rows(path)])
    else:
        with output.open(newline="") as f:
            assert list(map(tuple,csv.reader(f)))==[labels,*input_rows(path)]

def controls():
    assert held
    paths={}
    for name in CASES:
        paths[name]=replay(name)
        print(name,"3607-3639",paths[name])
        for k in range(CASES[name][5]+1,3795):
            tick()
            assert not S["ENTRY"]["pair"](g)
            if r("action")!=DECEL or abs(r("forwardVel"))<220:break
        print(name,"end of ground check",k,obs())
    input_check(paths["exact"])
    off,_=S["start"](movie,False)
    for p in A["FAST"]:S["tick"](off,p,False)
    cp=off.save_state()
    for name,path in paths.items():
        off.load_state(cp)
        for j,pad in enumerate(path+[N]*2,3607):
            S["tick"](off,pad,False)
            if j in (3624,3638,3639,3641):
                action=off.read("gMarioState.action")
                print(name,"A up",j,hex(action),off.read("gMarioState.forwardVel"))
                if j==3624:assert action==0x00800457

def final_sticks():
    """All raw final sticks on the exact landing with inherited A."""
    path=replay("exact",False)
    g.load_state(root)
    for p in path[:-2]:tick(p)
    assert r("action")==LAND and r("faceAngle[1]")==-1058
    print("at 3637",obs(),flush=True)
    cp=g.save_state()
    count=Counter()
    survived={}
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(cp)
            tick((8,x,y))
            face=r("faceAngle[1]")
            walking=r("action")==WALK
            tick(A["MOVE"])
            if not walking:
                count["no walk"]+=1
            elif r("action")!=DECEL or r("forwardVel")>=-350 or not r("input")&16:
                count["no fast lock"]+=1
            elif r("faceAngle[1]")!=face:
                count["reset"]+=1
            else:
                count["kept"]+=1
                survived.setdefault(obs()[:6],(8,x,y))
    print(count,len(survived),len(set(m[4] for m in survived)),flush=True)
    assert sum(count.values())==65536
    print("kept range",min(m[4] for m in survived),max(m[4] for m in survived))
    turns=[]
    pairs=0
    for m,pad in survived.items():
        g.load_state(cp)
        tick(pad)
        tick(A["MOVE"])
        assert obs()[:6]==m
        for k in range(3640,3795):
            prev=r("forwardVel")
            tick()
            if S["ENTRY"]["pair"](g):pairs+=1
            if r("action")!=DECEL or abs(r("forwardVel"))<220:break
            if prev*r("forwardVel")<0:
                w=[t["surface"]+683 for t in S["ENTRY"]["pushes"](g)]
                if w and w[-1]==1189:turns.append((r("forwardVel"),r("faceAngle[1]"),k,m[4],pad))
    positive=[t for t in turns if t[0]>0]
    print("pairs",pairs,"1189",len(turns),"positive",len(positive),"fastest",max(positive))
    print("closest yaw",min(positive,key=lambda t:abs(wrap(t[1]+14033))))

if __name__=="__main__":
    mode=sys.argv[2] if len(sys.argv)>2 else "replay"
    if mode=="replay":
        controls()
    elif mode=="export":
        input_check(replay("exact",False),True)
    elif mode=="sticks":
        final_sticks()
    else:
        cases={"search":search, "refine":refine, "camera":tune, "nearby":nearby, "paired":paired}
        cases[mode](Path(sys.argv[3]))
