"""Test the 1502 rebound from the original 1040 landing, with no state edits."""
from pathlib import Path
from collections import Counter
from random import Random
import math
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from exit1040 import PADS, start, along, aim, AIR, step, miss, alternatives
from carry544 import tick
from controller_observe import observe

def packet(q):
    return [q["action"],q["floor"],q["x"],q["y"],q["z"],q["speed"],q["yaw"],q["vx"],q["vy"],q["vz"],q["pushes"]]
def mutate(rng,test,limit):
    i=rng.randrange(limit)
    d=rng.choice((1,2,4,8,16,32,64,128))
    dx,dy=rng.randint(-d,d),rng.randint(-d,d)
    j=min(limit,i+rng.randint(1,4))
    for k in range(i,j):
        x,y=test[k]
        test[k]=(max(-128,min(127,x+dx)),max(-128,min(127,y+dy)))
def first(movie,num):
    g,s=start(movie,True)
    cp=g.save_state()
    rng=Random(9031038)
    pool={}
    cnt=Counter()
    def keep(tag,value,pads,qs):
        if tag not in pool or value>pool[tag][0]:
            pool[tag]=(value,pads[:],list(map(packet,qs)))
    for j in range(num):
        g.load_state(cp)
        if j<2:test=PADS[("close","return")[j]][:13]
        else:
            test=rng.choice(list(pool.values()))[1][:]
            mutate(rng,test,13)
            if j%5==0:mutate(rng,test,13)
        for x,y in test[:11]:tick(g,(0,x,y),True)
        if g.read("gMarioState.vel[1]")!=20:continue
        p=observe(g,s)
        if p["floor"]!=1502 or p["action"]!=AIR:continue
        cnt["bounce"]+=1
        q=step(g,s,(0,*test[11]),True)
        if q["action"]!="butt slide":continue
        cnt["land"]+=1
        u=step(g,s,(0,*test[12]),True)
        cnt[tuple(sorted(set(u["pushes"])))]+=1
        if 1191 not in u["pushes"] or u["vz"]<=0:continue
        err=u["x"]+13*u["vx"] + .6*(u["z"]+13*u["vz"])
        for tag,score in (("angle",u["vx"]/u["vz"]),("pos",u["x"]+.5*u["z"]),("extrap",err),
                          ("north",u["vz"]),("right",p["x"]),("left",-p["x"]),("back",p["z"]),
                          ("front",-p["z"]),("slow",-p["speed"]),("fast",p["speed"])):
            keep(tag,score,test,(p,q,u))
        if j%500==0:
            print(j,cnt, "best",pool["angle"],flush=True)
    print("final",num,cnt,flush=True)
    for k,v in pool.items():print("final",k,v,flush=True)

EXTRAP=[[50,70],[127,29],[117,42],[126,39],[120,19],[82,-4],[82,11],[82,-9],[82,5],[127,20],[126,-10],[95,-38],[85,28]]
def after(movie,num):
    g,s=start(movie,True)
    for x,y in EXTRAP:p=step(g,s,(0,x,y),True)
    assert p["pushes"][-1]==1191
    base=g.save_state()
    rng=Random(10381502)
    pool={}
    stats=Counter()
    def keep(tag,val,row):
        if tag not in pool or val>pool[tag][0]:
            pool[tag]=(val,row)
    for j in range(num):
        g.load_state(base)
        test=[10240]*20
        if j<=256:test=[8192+64*j]*20
        elif j%10==0:test=[rng.randrange(-32768,32768)]*20
        else:
            test=rng.choice(list(pool.values()))[1][0][:]
            for _ in range(1+(j%3==0)):
                k=rng.randrange(15)
                d=rng.choice((-1,1))*rng.choice((16,32,64,128,256,512,1024,2048,4096,8192,16384))
                for i in range(k,min(20,k+rng.randint(1,6))):test[i]+=d
        path=[]
        tags=set()
        for n,d in enumerate(test,559):
            cmd=along(g,d)
            path.append(cmd[1:])
            tick(g,cmd,True)
            if n<566:continue
            q=observe(g,s)
            if q["action"]!="butt slide":tags.add(q["action"])
            tags.update(q["events"])
            tags.update(q["pushes"])
            dis=miss(q)
            row=(test,n,path[:],packet(q))
            keep("near",-dis,row)
            if 1038 in tags:keep("post",-dis,row)
            if q["vz"]>0 and q["vx"]<0:
                keep("inward",-dis,row)
                keep("speed",abs(q["speed"])-dis,row)
                keep("north",q["z"]-.85*q["x"],row)
            prev=None
            for ev in g.frame_log():
                if ev["type"]!="FLT_WALL_PUSH":continue
                w=s.get(g.address(f"sSurfacePool[{ev['surface']}]"))
                if prev is not None and ev["from"]==prev[1]:
                    tags.add((prev[0],w))
                prev=w,ev["to"]
                x,y,z=ev["from"]
                # Heuristic only. Compare against the 903 edge and lower plane
                # boundary using the more permissive 50-unit radius for all probes.
                plane=-.467208266*x+.884147286*z+5331.07666
                if abs(plane)<=50 and x<=919:tags.add("strip")
                qx=min(x,919)
                qz=(-50+.467208266*qx-5331.07666)/.884147286
                dist=math.hypot(qx-x,max(0,qz-z))
                keep("probe",-dist,(*row,w,ev["from"],plane))
                if w==1038 and x<=919:
                    keep("plane903",plane,(*row,w,ev["from"]))
            if 903 in tags:
                print("CONTACT",j,n,row,tags,flush=True)
                return
            if n>=569 and (dis>350 or q["z"]>-5100):break
        stats.update(tags)
        if j%2000==0:print("after",j,stats,{k:round(v[0],3) for k,v in pool.items()},flush=True)
    print("after",num,stats,flush=True)
    for k,v in pool.items():print(k,v,flush=True)

NEAR=EXTRAP+[(68,-103),(70,-102),(68,-103),(65,-105),(62,-106),(55,-110),(50,-112),(43,-115),(35,-117),(-30,-118)]
def joint(movie,num):
    g,s=start(movie,True)
    cp=g.save_state()
    rng=Random(1511903)
    cnt=Counter()
    pool={}
    def keep(k,d,xy,q,n):
        if k not in pool or d>pool[k][0]:
            pool[k]=(d,xy[:],packet(q),n)
    for j in range(num):
        g.load_state(cp)
        test=NEAR+[(0,-119)]*7
        if j:
            test=rng.choice(list(pool.values()))[1][:]
            for _ in range(1+(j%4==0)):mutate(rng,test,rng.choice((13,26)))
        for x,y in test[:11]:tick(g,(0,x,y),True)
        if g.read("gMarioState.vel[1]")!=20:continue
        p=observe(g,s)
        if p["floor"]!=1502 or p["action"]!=AIR:continue
        cnt["bounce"]+=1
        tags=set()
        for n,(x,y) in enumerate(test[11:],557):
            tick(g,(0,x,y),True)
            if n<=565:
                if n<=559:
                    q=observe(g,s)
                    tags.update(q["pushes"])
                    if n==559 and 1191 not in tags and 1192 not in tags:break
                continue
            q=observe(g,s)
            tags.update(q["pushes"])
            if q["vz"]>0 and q["vx"]<0:
                keep("in",-miss(q),test,q,n)
                keep("speed",abs(q["speed"])-miss(q),test,q,n)
                keep("angle",q["vx"]/q["vz"]*20-miss(q),test,q,n)
            keep("near",-miss(q),test,q,n)
            if 1037 not in tags and 1038 not in tags:keep("clean",-miss(q),test,q,n)
            for ev in g.frame_log():
                if ev["type"]!="FLT_WALL_PUSH":continue
                w=s.get(g.address(f"sSurfacePool[{ev['surface']}]"))
                x,y,z=ev["from"]
                d=math.hypot(x-919,z+5600)
                if w in (1037,1038):keep(w,-d,test,q,n)
                keep("probe",-d,test,q,n)
            if 903 in tags:
                print("CONTACT",j,n,test,tags,packet(q),flush=True)
                return
            if n>=569 and miss(q)>320:break
        cnt.update(tags)
        if j%2000==0:print("joint",j,cnt,{k:round(v[0],3) for k,v in pool.items()},flush=True)
    print("joint",num,cnt,flush=True)
    for k,v in pool.items():print(k,v,flush=True)

def replay(movie,pads,held,recorded=None):
    g,s=start(movie,held)
    rec=[]
    history=[]
    tags=set()
    for n in range(546,625):
        if recorded is not None:cmd=recorded[n-546]
        elif n-546<len(pads):cmd=(0,*pads[n-546])
        else:cmd=along(g,0) if q["action"]=="butt slide" else aim(g,0)
        q=step(g,s,cmd,held)
        assert q
        rec.append(cmd)
        history.append(packet(q))
        tags.update(set(q["events"])&{"pair","box","child","pickup"})
        if held and (556<=n<=559 or 566<=n<=573):
            print(n,cmd,packet(q),miss(q))
        if n==556:assert q["floor"]==1502 and q["vy"]==20
        if n==558:assert 1191 in q["pushes"]
    print("replay",held,len(rec),tags)
    return rec,history,tags

def actions(movie,rec,held):
    from air_landing import air_sticks
    g,s=start(movie,held)
    cnt=Counter()
    best=float("inf")
    for n in range(546,574):
        if n>=555:
            cp=g.save_state()
            opts=[plan for _,_,plan in alternatives(rec[n-546])]
            opts.extend([[(b,x,y)] for b in (0,0x4000) for _,x,y in air_sticks()])
            for plan in opts:
                cnt["trials"]+=1
                g.load_state(cp)
                tags=set()
                for i in range(16):
                    cmd=plan[i] if i<len(plan) else rec[n+i-546]
                    q=step(g,s,cmd,held)
                    if not q:break
                    tags.update(q["events"])
                    tags.update(q["pushes"])
                    if n+i>=558:tags.add(q["action"])
                    if miss(q)<best:
                        best=miss(q)
                        witness=(n,plan,n+i,packet(q))
                cnt.update(tags)
            g.load_state(cp)
        step(g,s,rec[n-546],held)
    print("actions",held,cnt,best,witness,flush=True)

def compare(movie,pads,menu):
    rec,hist,tags=replay(movie,pads,True)
    released=replay(movie,pads,False,rec)
    assert released==(rec,hist,tags) and not tags
    assert hist[568-546][2]==993.0042724609375 and hist[568-546][-1]==[]
    assert hist[569-546][-1]==[1037,1038,1037]
    if menu:
        for held in (True,False):actions(movie,rec,held)

BEST=[(50,71),(127,29),(117,42),(123,36),(121,20),(84,-3),(92,23),(98,8),(89,13),(125,26),
      (110,35),(109,12),(96,25),(68,-128),(113,-44),(123,-38),(124,-70),(123,-69),
      (60,-128),(52,-128),(27,-88),(20,-87),(-60,-101),(-25,-76),(-8,-99),(93,-73)]+[(0,-119)]*4

def corner(movie):
    g,s=start(movie,True)
    for x,y in BEST[:23]:
        q=step(g,s,(0,x,y),True)
    assert q["x"]==993.0042724609375 and q["z"]==-5614.02978515625
    cp=g.save_state()
    counts=Counter()
    lo=float("inf")
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(cp)
            q=step(g,s,(0,x,y),True)
            counts[(q["action"],tuple(q["pushes"]))]+=1
            if miss(q)<lo:
                lo=miss(q)
                row=(x,y,packet(q))
            if x==-25 and y==-76:
                for ev in g.frame_log():
                    if ev["type"]=="FLT_WALL_PUSH":
                        w=s.get(g.address(f"sSurfacePool[{ev['surface']}]"))
                        print("push",w,ev["from"],ev["to"])
    print("corner",counts,lo,row,flush=True)
    assert counts=={("butt slide",(1037,1038,1037)):65536}
    assert abs(lo-102.20232345118097)<1e-6

if __name__=="__main__":
    m=Path(sys.argv[1])
    if "corner" in sys.argv:corner(m)
    elif "replay" in sys.argv:compare(m,BEST,"menu" in sys.argv)
    elif "joint" in sys.argv:joint(m,int(sys.argv[2]))
    elif 'after' in sys.argv:after(m,int(sys.argv[2]))
    else:first(m,int(sys.argv[2]))
