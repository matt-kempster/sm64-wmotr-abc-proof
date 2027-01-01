"""Can the steering change seen on trial 160 actually reverse the slide?"""
from pathlib import Path
from random import Random
import csv
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from steer784 import opening, tick, sticks, replay, write
from brush_alt784 import history, origin


def run(count,case):
    start,cut={"charged":(6640,6688),"highX":(6670,6718),
               "least":(6636,6684),"trim":(6636,6684)}[case]
    exact=case in ("least","trim")
    def load():
        return origin(history("belly"),[start]) if exact else opening([start])
    filename={"least":"brush_alt784_least","trim":"brush784_trim"}.get(case,"steer784_"+case)
    with Path(__file__).with_name(filename+".csv").open() as f:
        prefix=[tuple(int(q[k]) for k in ("buttons","sx","sy")) for q in csv.DictReader(f)]
    g,mesh,root=load()
    tab=sticks(g)
    r=lambda k:g.read("gMarioState."+k)
    act=r("action")
    states={}
    g.load_state(root[start])
    for n,pad in enumerate(prefix,start+1):
        tick(g,pad)
        if n>=(cut if exact else cut-11):
            assert mesh.get(r("wall"))==784
            states[n]=g.save_state()
    pool={}
    done=set()
    counts=[0,0,0]
    def test(n,seq):
        code=n,seq
        if code in done:return
        done.add(code)
        g.load_state(states[n])
        y0=r("pos[1]")
        low=y0
        raw=[]
        local={}
        def offer(k,s):
            if k not in local or local[k][0]<s:
                local[k]=(s,code,tuple(raw),(*r("pos"),vx,vz),mesh.get(r("wall")))
        for length,offset in seq:
            for _ in range(min(115-len(raw),length)):
                pad=tab[(r("slideYaw")+offset-r("area.camera.yaw"))%65536]
                tick(g,pad)
                raw.append(pad)
                if r("action")!=act:break
                x,y,z=r("pos")
                vx,vz=r("slideVelX"),r("slideVelZ")
                low=min(low,y)
                if y< -4400:break
                offer("z",-vz)
                offer("lowest",-vz+.18*abs(vx))
                if vz<0:
                    offer("early",y-.05*vz)
                    offer("D",vx*vx+vz*vz+20*y+77588)
                    offer("net",y-y0)
                    if mesh.get(r("wall")) in (783,784,770):offer("rail",-vz)
                if y>low:offer("gain",y-low)
            if len(raw)>=115 or r("action")!=act or y< -4400:break
        counts[0]+=int("early" in local)
        counts[1]+=int("gain" in local)
        counts[2]+=int("net" in local and local["net"][0]>0)
        for key,entry in local.items():
            bucket=pool.setdefault(key,[])
            bucket.append(entry)
            bucket.sort(reverse=True)
            del bucket[12:]
    for n in states:
        for c in range(30,47,2):
            for a in (-10240,-13056,-16384):
                for b in (13056,15661,16384,18432):
                    test(n,((cut+1-n,0),(20,a),(c-20,-13506),(115,b)))
    test(cut if exact else cut-7,((8,0),(20,-10374),(10,-13506),(115,15661)))
    rng=Random(160)
    for i in range(count):
        n,seq=rng.choice(rng.choice(list(pool.values())))[1]
        stages=list(seq)
        if rng.randrange(7)==0:n=rng.choice(list(states))
        k=rng.randrange(len(stages))
        l,a=stages[k]
        if l>2 and len(stages)<10 and rng.randrange(6)==0:
            t=rng.randint(1,min(30,l-1))
            stages[k:k+1]=[(t,a),(l-t,a)]
            k+=rng.randrange(2)
            l,a=stages[k]
        if k<len(stages)-1 and rng.randrange(2):
            l=max(1,min(65,l+rng.randint(-6,6)))
        else:
            a+=rng.choice([128,512,2048,4096])*rng.choice([-3,-2,-1,1,2,3])
        stages[k]=(l,a)
        test(n,tuple(stages))
    print("tested, negative Z, gain, net gain",len(done),*counts,flush=True)
    h,faces,roots=load()
    for key,bucket in sorted(pool.items()):
        score,(n,seq),raw,point,wall=bucket[0]
        print(key,score,n,n+len(raw),point,wall,seq,flush=True)
        rows=replay(h,faces,roots[start],start,prefix[:n-start]+list(raw),
                    "stomach slide" if exact else "butt slide")
        assert rows[-1][4:9]==point
        write(Path("build")/("turn784-"+case+"-"+key+".csv"),rows)

if __name__=="__main__":
    if not __debug__:raise SystemExit("Assertions required")
    run(int(sys.argv[1]),sys.argv[2])
