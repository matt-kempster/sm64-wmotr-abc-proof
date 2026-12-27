"""Controller departures from the original 1040 landing, JP. Angles aim the stick only."""
import random
import sys
from collections import Counter
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from exit1040 import start, step, aim, along, miss, PADS, AIR, alternatives
from air_landing import air_sticks
from carry544 import tick

def pack(p):
    return [p[k] for k in ("action","floor","pushes")]+[round(p[k],4) for k in ("x","y","z","speed","vx","vy","vz","yaw")]

def pad(g,d,ground):
    if type(d) is tuple:return (0,*d)
    return along(g,d) if ground else aim(g,d)

def run(g,s,root,plan,held=True,quick=True):
    g.load_state(root)
    land=hit=bounce=near=tip=late=again=None
    tags=set()
    pads=[]
    ground=False
    for n,d in enumerate(plan,546):
        cmd=pad(g,d,ground)
        pads.append(cmd[1:])
        if n<=554 and quick:
            tick(g,cmd,held)
            continue
        p=step(g,s,cmd,held)
        if p is None:break
        tags.update(p["pushes"])
        tags.update(p["events"])
        ground=p["action"]=="butt slide"
        if p["action"]==AIR:
            if p["vy"]>0 and not bounce:bounce=n,p
            if n>=557:late=n,p
            if land and not again:again=n,p
        if ground and not land:land=n,p
        if not hit and set(p["pushes"])&set(range(1189,1197)):hit=n,p
        if n>=557 and (not near or miss(p)<near[0]):near=miss(p),n,p
        if n>=555 and (not tip or p["x"]<tip[0]):tip=p["x"],n,p
        if p["action"] not in (AIR,"butt slide") and quick:break
        if hit and n>hit[0]+2 and p["pushes"] and quick:break
        if n>=570 and p["x"]<0 and quick:break
    return dict(plan=plan,pads=pads,land=land,hit=hit,bounce=bounce,near=near,tip=tip,late=late,again=again,tags=tags)

def describe(r):
    return {k:[*v[:-1],pack(v[-1])] for k,v in r.items() if k in ("land","bounce","hit","near","late","again") and v}

def survey(movie,trials):
    g,s=start(movie,True)
    root=g.save_state()
    rng=random.Random(14940546)
    best={}
    stat=Counter()
    history=Counter()
    def offer(tag,v):
        if tag not in best or best[tag][0]<v:best[tag]=v,r
    seeds=[]
    for a in range(-16384,32769,1024):
        for b in (-16384,0,12288,16384,24576):
            for delta in (-12000,0,12000):
                seeds.append([(-12,119)]+[a]*8+[b]*6+[delta]*18)
    for j in range(trials):
        if j<len(seeds):plan=seeds[j]
        elif j%6==0:
            plan=[(rng.randint(-128,127),rng.randint(-128,127))]
            for length in (6,4,3,4,6,9):plan+=[rng.randint(-32768,32767)]*length
        else:
            base=rng.choice(list(best.values()))[1]
            plan=base['plan'][:]
            if j%4==0:plan[:len(base["pads"])]=base["pads"]
            for t in range(1+j%3):
                i=rng.randrange(rng.choice((1,10,12,17,33)))
                delta=rng.choice((64,256,1024,2048,4096,8192,16384))*rng.choice((-1,1))
                dx,dy=rng.randint(-24,24),rng.randint(-24,24)
                for h in range(i,min(len(plan),i+rng.randint(1,7))):
                    if type(plan[h]) is tuple:
                        x,y=plan[h];plan[h]=(max(-128,min(127,x+dx)),max(-128,min(127,y+dy)))
                    else:plan[h]+=delta
        r=run(g,s,root,plan)
        b,l,t,near=r["bounce"],r["land"],r["hit"],r["near"]
        stat.update(r["tags"])
        if b:
            stat["bounce"]+=1
            offer('westbounce',-b[1]["x"])
        if r["late"]:
            n,p=r["late"]
            offer('long',n+p["speed"]/200)
            offer("high",p["y"]-p["floorHeight"])
            if b:offer("longbounce",n+p["speed"]/200)
        if r["again"]:offer("again",r["again"][1]["speed"])
        if l:
            n,p=l
            f=p["floor"]
            history[(b[1]["floor"] if b else None,f,t[1]["pushes"][0] if t else None)]+=1
            if f in (1494,1493,1495,1500,1501,1502):
                offer(("land",f),n+p["speed"]/200)
                if t and near:
                    offer(("near",f),-near[0])
                    offer(("east",f),t[1]["x"])
                    if f==1494:offer("eastward",t[1]["vx"])
                if b:offer(("bounced",f),p["speed"])
            if 903 in r["tags"] or "pair" in r["tags"]:
                print("CONTACT",describe(r),r["pads"],flush=True);break
        if j in (len(seeds)-1,2500,5000) or j==trials-1:
            print("survey",j+1,stat,history,flush=True)
            for k,(v,m) in best.items():
                print("best",k,round(v,4),describe(m),m["plan"],flush=True)


# Raw X,Y at 546 onwards. No buttons in addition to the A history.
ROAD=[(-31,114),(-107,80),(-119,45),(-119,67),(-101,95),(-110,106),(-68,127),
      (-77,114),(-56,127),(106,-39),(107,-21),(122,35),(126,-23),(127,-26),
      (122,-20),(96,-117),(127,-121),(112,-128),(97,-128),(121,-92),(82,-98),
      (69,-97),(62,-102),(65,-112),(56,-128),(-8,-128)]
RIM=[(-60,-60),(-86,-108),(-100,-128),(-114,-128),(-124,-128),(-124,-74),
     (-108,16),(-96,109),(-84,109),(-66,109),(-52,127),(-41,126),(-38,127),
     (-48,90),(-110,34),(-122,30),(-115,7),(-112,-20),(116,-14),(105,-20),
     (84,30),(105,0)]
def replay(movie,pads,held,copy=None,menu=False):
    g,s=start(movie,held)
    hist=[]
    last=None
    events=set()
    rec=[]
    for n in range(546,625):
        if copy is not None and n-546==len(copy):break
        if copy is not None:cmd=copy[n-546]
        elif n-546<len(pads):cmd=(0,*pads[n-546])
        else:cmd=along(g,0) if p["action"]=="butt slide" else aim(g,0)
        if menu and n in ((546,555,556,557,558,559,560,568,569,570,571) if pads==ROAD else (546,556,557,558,559,561,562,563,564,565,566,567,568,570)):
            before=g.save_state()
            stats=Counter()
            choices=[a for _,_,a in alternatives(cmd)]
            choices.extend([[(b,x,y)] for b in (0,0x4000) for _,x,y in air_sticks()])
            for seq in choices:
                g.load_state(before)
                tags=set()
                for j in range(22):
                    a=seq[j] if j<len(seq) else copy[n+j-546]
                    z=step(g,s,a,held)
                    if z is None:break
                    if j==0:stats[z["action"]]+=1
                    tags.update(z["events"])
                    tags.update(z["pushes"])
                    if z["floor"] in (1033,1173,1174,1172) and z["action"]=="butt slide":tags.add(z["floor"])
                stats.update(tags)
            g.load_state(before)
            print("menu",n,len(choices),stats)
        p=step(g,s,cmd,held)
        if not p:break
        events.update(set(p["events"])&{"pair","box","child","pickup"})
        rec.append(cmd)
        hist.append([p[k] for k in ("action","floor","pushes","x","y","z","speed","vx","vy","vz","yaw")])
        if (copy is None or not held) and (555<=n<=573 or len(hist)==1 or p["action"]!=last or n%6==0 or p["pushes"]):
            print(n,pack(p),p["events"])
        last=p["action"]
        if p["y"]<-5000 and copy is None:break
    print("replay",held,len(hist),events)
    assert len(hist)==(79 if pads==ROAD else 69)
    assert not events
    return hist,rec
def verify(movie,menu):
    for path in [ROAD,RIM]:
        hist,rec=replay(movie,path,True)
        if path==ROAD:
            assert hist[557-546][:2]==["butt slide",1494]
            assert 1193 in hist[560-546][2] and 1035 in hist[571-546][2]
        else:
            assert hist[558-546][1]==1502 and hist[558-546][8]==24
            assert hist[565-546][:2]==["butt slide",1173]
            assert hist[567-546][0]==AIR
        for held in (False,True):
            if held and not menu:continue
            other,pads=replay(movie,path,held,rec,menu)
            assert rec==pads and len(hist)==len(other)
            if held or path==ROAD:assert hist==other
            else:
                assert hist[:13]==other[:13] and hist[13][8]==20 and other[13][8]==6
                assert other[565-546][0]=="backward air kb" and 1194 in other[565-546][2]

def ridge(movie):
    """From the western bounce. Track rail landings and where flight resumes."""
    g,s=start(movie,True)
    for x,y in RIM[:13]:p=step(g,s,(0,x,y),True)
    assert p['floor']==1502 and p['vy']==24
    root=g.save_state()
    stats=Counter()
    best={}
    def save(key,score):
        if key not in best or score>best[key][0]:
            best[key]=(score,plan[:],n,pack(p),pads[:])
    for first in range(-32768,32768,1024):
        for change in (3,5,7):
            for second in range(-32768,32768,2048):
                plan=[first]*change+[second]*(11-change)+[16384]*29
                g.load_state(root)
                tags=set()
                pads=[]
                ground=False
                landed=False
                left=False
                for n,d in enumerate(plan,559):
                    cmd=pad(g,d,ground)
                    p=step(g,s,cmd,True)
                    if not p:break
                    pads.append(cmd[1:])
                    ground=p["action"]=="butt slide"
                    tags.update(p["events"]);tags.update(p["pushes"])
                    if ground:
                        if not landed:
                            tags.add(('land',p['floor']))
                            landed=True
                        if left:
                            tags.add(('returned',p['floor']))
                            save('returned',p['speed'])
                        if p["floor"] in range(1170,1177):save("ride",n+p["speed"]/200)
                    elif p["action"]==AIR:
                        if landed and not left:
                            tags.add('relaunch')
                            left=True
                            save('speed',p["speed"])
                            save('west',-p["vx"])
                            save('toward road',p["vz"])
                        if left and p["vz"]>0:
                            tags.add('turn')
                            save('north',p['z'])
                    else:
                        tags.add(('stop',p['action']))
                        break
                stats.update(tags)
    print('ridge',stats)
    for k,v in best.items():print(k,v,flush=True)

def release(movie):
    """Compare release of inherited A at 559 vs 560. Never press it again."""
    g,s=start(movie,True)
    for x,y in RIM[:13]:p=step(g,s,(0,x,y),True)
    assert p['vy']==24
    assert g.read('gMarioState.flags') & 0x100 and p['act']==0x0300088e
    print('558',pack(p),hex(g.read('gMarioState.flags')),hex(p['act']))
    root=g.save_state()
    for cutoff in (559,560,999):
        g.load_state(root)
        for n,(x,y) in enumerate(RIM[13:],559):
            q=step(g,s,(0,x,y),n<cutoff)
            print(cutoff,n,hex(q['input']),pack(q))
            if n==559:
                assert bool(q['input']&128)==(cutoff>559)
                assert q['vy']==(6 if cutoff==559 else 20)
            if n==565:assert q['action']==('backward air kb' if cutoff==559 else 'butt slide')
            if n==567 and cutoff>=560:assert q['action']==AIR and abs(q["speed"]-95.0095)<.0001
    for tag,first,second,delay in (('speed',12288,-2048,5),('north',16384,14336,7)):
        g.load_state(root)
        rec=[]
        plan=[first]*delay+[second]*(11-delay)+[16384]*29+[0]*24
        ground=False
        for n,d in enumerate(plan,559):
            cmd=pad(g,d,ground)
            q=step(g,s,cmd,True)
            rec.append(cmd)
            if q is None:break
            ground=q["action"]=="butt slide"
            assert not set(q["events"])&{"pair","box","child","pickup"}
            if 565<=n<=569 or n in (579,588,598,599,600,610,620) or q["action"]=="freefall" and prev!=q["action"]:
                print(tag,n,pack(q))
            prev=q["action"]
            if tag=="speed" and n==568:assert q['action']==AIR and abs(q['speed']-100.94525146)<.00001
            if tag=="north" and n==598:assert q['action']==AIR and abs(q['z']+6665.35302734)<.0001
        other,t=start(movie,False)
        for n,(x,y) in enumerate(RIM[:13],546):step(other,t,(0,x,y),False)
        for n,cmd in enumerate(rec,559):
            q=step(other,t,cmd,False)
            if q is None:break
            if n in (565,568,598):print(tag,'A up',n,pack(q))
            assert not set(q["events"])&{"pair","box","child","pickup"}

if __name__=="__main__":
    movie=Path(sys.argv[1])
    if sys.argv[2]=="verify":verify(movie,"menu" in sys.argv)
    elif sys.argv[2]=="ridge":ridge(movie)
    elif sys.argv[2]=="release":release(movie)
    else:survey(movie,int(sys.argv[2]))
