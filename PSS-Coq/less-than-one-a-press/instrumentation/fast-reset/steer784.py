"""Controller-only search for glances on PSS wall 784, with a moving camera.

The only checkpoints used here are captured while replaying the inputs
from the window. A vector score never supplies Mario's velocity.
"""
import csv
from math import hypot
from pathlib import Path
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from climb_continuous import start, tick, observe, read_csv, verify_stream
from climb_retreat import sticks
from hill_brush import normals

BASE = Path("build")
START = [6704, 6700, 6692, 6670, 6640]
WALL = 784
NX, NZ = normals()[WALL]
FIELDS = "sample buttons sx sy x y z vx vz face slide floor wall pushes inward tangent".split()


def opening(frames):
    g, mesh = start()
    raw = read_csv(BASE/"climb-continuous.csv")
    verify_stream(raw)
    saved = {}
    for i in range(34,max(frames)+1):
        tick(g,raw[i])
        if i in (4245,4254) or i in frames:
            p = observe(g,mesh)
            assert ("box" if i==4245 else "child") in p["events"]
            if i in frames:
                assert p["action"] == "butt slide"
                saved[i] = g.save_state()
    return g,mesh,saved


def components(u,v):
    return -NX*u-NZ*v, NZ*u-NX*v


def replay(g,mesh,state,first,pads,action="butt slide"):
    g.load_state(state)
    rows=[]
    for i,pad in enumerate(pads,first+1):
        tick(g,pad)
        p=observe(g,mesh)
        assert "child" in p["events"] and "pickup" not in p["events"]
        assert p["action"]==action
        u,v=(g.read("gMarioState.slideVel"+a) for a in "XZ")
        a=g.read("gMarioState.slideYaw")
        rows.append((i,*pad,p["x"],p["y"],p["z"],u,v,p["yaw"],a,p["floor"],p["wall"],
                     len(p["pushes"]),*components(u,v)))
    return rows


def write(path,rows):
    with path.open("w",newline="") as f:
        out=csv.writer(f)
        out.writerow(FIELDS)
        out.writerows(rows)


def search(count,seed):
    g,mesh,saved=opening(START)
    tab=sticks(g)
    rng=Random(seed)
    r=lambda k:g.read("gMarioState."+k)
    act=r("action")
    pools,top={},{}
    seen=set()
    touched=0
    def trial(start,seq):
        nonlocal touched
        code=start,seq
        if code in seen:return
        seen.add(code)
        g.load_state(saved[start])
        local={}
        pads=[]
        streak=[]
        def offer(key,score):
            if key in local and score<=local[key]:return
            local[key]=score
            if key not in top or score>top[key][0]:
                top[key]=(score,code,tuple(pads),row)
        for length,offset in seq:
            for _ in range(length):
                pad=tab[(r("slideYaw")+offset-r("area.camera.yaw"))%65536]
                pads.append(pad)
                tick(g,pad)
                if r("action")!=act or r("pos[2]")> -1776 or len(pads)>101:break
                if mesh.get(r("wall"))!=WALL:
                    streak.clear()
                    continue
                u,v=r("slideVelX"),r("slideVelZ")
                w,t=components(u,v)
                if w<=1:
                    streak.clear()
                    continue
                x,y,z=r("pos")
                row=(start+len(pads),x,y,z,u,v,w,t)
                streak.append((w,t,x,y,z,u,v))
                offer("inward",w)
                offer("highX",u)
                offer("streak",len(streak)+min(w,100)/101)
                offer("ratio",w-.82*t)
                offer("slow20",-t-5*max(0.,20.4-u))
                if u>=20.4:
                    offer("qualified",-t)
                if w>=21.225:
                    offer("same",-t)
                if u>=21.999:
                    offer("charged",-t)
                if v<1 and u>10:
                    offer("flat",w)
                if len(streak)>=6:
                    q=streak[-6]
                    if w>q[0] and u>q[5]:
                        offer("drift",(q[4]-z)/5-4*max(0.,18-w))
                if len(streak)>=13:
                    q=streak[-13]
                    if w>q[0] and u>q[5]:
                        offer("slow13",(q[4]-z)/12-4*max(0.,21.225-w))
                        if w>=21.225:
                            offer("equal13",(q[4]-z)/12)
                        offer("efficiency",(w-q[0])/(z-q[4]+1))
            if r("action")!=act or r("pos[2]")> -1776 or len(pads)>101:break
        touched+=bool(local)
        for name,score in local.items():
            pool=pools.setdefault(name,[])
            pool.append((score,code))
            pool.sort(reverse=True)
            del pool[16:]
    def summary(n):
        print(n,len(seen),touched,[(k,round(a,3)) for k,(a,*_) in sorted(top.items())],flush=True)
    # Include competing early brakes and turns before the peak.
    for origin in START:
        for n in (6,14,20,27,34):
            for a in (-24576,-16384,-8192,0,4096,8192,16384,24576,32768):
                for b in (0,4096,8192,12288,16384,20480,24576):
                    trial(origin,((n,a),(102,b)))
    summary(0)
    for m in range(count):
        key=rng.choice(sorted(pools))
        root,code=rng.choice(pools[key])[1]
        code=list(code)
        for j in range(rng.choice([1,1,1,2,3])):
            i=rng.randrange(len(code))
            n,a=code[i]
            if n>1 and len(code)<14 and rng.randrange(4)==0:
                k=rng.randint(1,min(48,n-1))
                code[i:i+1]=[(k,a),(n-k,a)]
                i+=rng.randrange(2)
                n,a=code[i]
            if i<len(code)-1 and rng.randrange(4)==0:
                n=min(48,max(1,n+rng.randint(-6,6)))
            else:
                a+=rng.choice((64,256,1024,4096))*rng.choice((-5,-3,-2,-1,1,2,3,5))
            code[i]=(n,a)
        if rng.randrange(25)==0:root=rng.choice(START)
        trial(root,tuple(code))
        if (m+1)%3000==0:summary(m+1)
    summary(count)
    # A new instance of the JP calculator now consumes only raw pad bytes.
    h,faces,roots=opening(START)
    for name,(score,code,pads,last) in sorted(top.items()):
        root=code[0]
        rows=replay(h,faces,roots[root],root,pads)
        i,x,y,z,u,v,w,t=last
        assert rows[-1][0]==i and rows[-1][4:9]==(x,y,z,u,v)
        assert rows[-1][12]==784 and rows[-1][13]>0
        print(name,score,root,last,flush=True)
        write(BASE/("steer784-"+str(seed)+"-"+name+".csv"),rows)

if __name__=="__main__":
    if not __debug__:raise SystemExit("Assertions required")
    search(*map(int,sys.argv[1:]))
