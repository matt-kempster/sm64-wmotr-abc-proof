"""Vary the first missed collision(s), amount of stick and timing of the turn.
Every branch starts in a replay of the stomach slide from the window.
Check whether a different facing buys more time during the charge.
"""
from random import Random
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from brush_alt784 import history, origin, sticks, tick, replay, normals


def search(count):
    raw=history("belly")
    branches=[*range(6550,6562),*range(6600,6681,4)]
    g,surf,saved=origin(raw,branches)
    table=sticks(g)
    nx,nz=normals()[784]
    rng=Random(54321)
    r=lambda k:g.read("gMarioState."+k)
    pool={}
    done=set()
    faces=set()
    def test(t,seq):
        key=(t,seq)
        if key in done:return
        done.add(key)
        g.load_state(saved[t])
        pads=[]
        local={}
        def offer(k,v):
            if k not in local or local[k][0]<v:
                local[k]=(v,key,tuple(pads),(x,y,z,vx,vz),h,streak)
        streak=0
        for offset,power in seq:
            a,b,c=table[(r("slideYaw")+offset-r("area.camera.yaw"))%65536]
            if power!=100:
                b,c=round(b*power/100),round(c*power/100)
            pad=(a,b,c)
            tick(g,pad)
            pads.append(pad)
            x,y,z=r("pos")
            if z> -1778:break
            if surf.get(r("wall"))!=784:
                streak=0
                continue
            vx,vz=r("slideVelX"),r("slideVelZ")
            w=-nx*vx-nz*vz
            if w<=1:
                streak=0
                continue
            streak+=1
            tangent=nz*vx-nx*vz
            h=(r("faceAngle[1]")+16384)%32768-16384
            if w>=20:
                faces.add(h)
                offer("least", -tangent)
                offer("depth",w-.5*tangent-.015*(z+2500))
                if h<4666:
                    offer("spare", -tangent)
            if w>=24.55:offer("matched",-tangent)
            offer("delay", -tangent-3*max(0,21-w)-max(0,h-4050)/550)
            offer("long",streak-.85*tangent-2*max(0,21-w))
            offer("future",w-.55*tangent-h/1000)
            offer("earliest",-tangent-.015*(z+2500)-2*max(0,21-w))
        for k,entry in local.items():
            bucket=pool.setdefault(k,[])
            bucket.append(entry)
            bucket.sort(reverse=True)
            del bucket[15:]
    for t in branches:
        for n in (10,12,14,16,18,20):
            for d in (-16384,-8192,0,8192,16384,24576,32768):
                for mag in (0,100):
                    test(t,((d,mag),)*3+((-16384,100),)*(n-3)+((17800,100),)*(60-n))
    print("initial",len(done),flush=True)
    for k in range(count):
        t,seq=rng.choice(rng.choice(list(pool.values())))[1]
        p=list(seq)
        if rng.randrange(6)==0:t=rng.choice(branches)
        i=rng.randrange(rng.choice([10,30,60]))
        delta=rng.choice((96,256,512,1024,4096,8192))*rng.choice((-1,1))*rng.randint(1,4)
        mag=rng.choice([0,30,50,67,80,100]) if rng.randrange(3)==0 else None
        for j in range(i,min(i+rng.randint(1,10),60)):
            d,m=p[j]
            p[j]=(d+delta,m if mag is None else mag)
        test(t,tuple(p))
    print("programs",len(done),"faces at w>=20",len(faces),min(faces),max(faces))
    for k,bucket in sorted(pool.items()):
        f,(t,_),pads,state,h,n=bucket[0]
        print(k,round(f,6),t,t+len(pads),state,h,n,flush=True)
        assert tuple(replay("belly",raw,t,pads,"face-"+k))==state

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Python assertions required.")
    search(int(sys.argv[1]))
