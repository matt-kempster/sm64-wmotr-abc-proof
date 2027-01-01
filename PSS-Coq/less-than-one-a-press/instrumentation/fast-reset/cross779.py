"""Window-only JP searches for a high west-side turn after the 784 charge.

Poses are observations, never inputs to the simulation. All search branches
are controller prefixes reconstructed by tick(). A means A was already held
on entry. 772 and 779 share a plane but have different vertical tests.
"""
from collections import Counter
from pathlib import Path
from random import Random
import csv
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from steer784 import opening, tick, sticks, replay, write
from brush_alt784 import origin, history

WEST=(779,772,785,1130)
EARLY=((1,11520),(1,12928),(22,-13184),(10,-13506),(39,14509),(28,11949),(66,12205))
NET=((1,12032),(1,12928),(22,-13184),(10,-13250),(44,15149),(30,34989),(8,39341),(50,41901))


def read(name):
    with (HERE/(name+".csv")).open() as f:
        return [tuple(int(q[k]) for k in ("buttons","sx","sy")) for q in csv.DictReader(f)]


def run(count,seed,style="late"):
    fast=style=="late"
    belly=style=="belly"
    t,name={"late":(6670,"steer784_highX"),"front":(6670,"steer784_highX"),
            "belly":(6636,"brush784_trim"),"short":(6640,"steer784_charged")}[style]
    def reset():
        return origin(history("belly"),[t]) if belly else opening([t])
    g,mesh,roots=reset()
    prefix=read(name)
    assert len(prefix)==48
    tab=sticks(g)
    r=lambda k:g.read("gMarioState."+k)
    act=r("action")
    save={t:roots[t]}
    for i,pad in enumerate(prefix,t+1):
        tick(g,pad)
        if not fast or i>=6699:save[i]=g.save_state()
    rng=Random(seed)
    totals=Counter()
    pool={}
    seen=set()
    def test(n,seq):
        code=n,seq
        if code in seen:return
        seen.add(code)
        g.load_state(save[n])
        raw=[]
        west=None
        first_reversal=None
        limit=105 if fast else t+148-n
        low=0
        prior=None
        scores={}
        def offer(name,score):
            if name not in scores or score>scores[name][0]:
                scores[name]=(score,(n+len(raw),x,y,z,vx,vz,wall))
        for length,angle in seq:
            for _ in range(min(limit-len(raw),length)):
                pad=tab[(r("slideYaw")+angle-r("area.camera.yaw"))%65536]
                tick(g,pad)
                raw.append(pad)
                if r("action")!=act:break
                x,y,z=r("pos")
                if y< -4210 or z>100:break
                wall=mesh.get(r("wall"))
                vx,vz=r("slideVelX"),r("slideVelZ")
                low=min(y,low)
                if not fast and west is None and wall==784 and vx>12:
                    offer("charge",y+2.2*vx-2*vz)
                    offer("chargeX",vx-.64*vz)
                if west is None and wall in WEST:
                    west=wall,n+len(raw),x,y,z,vx,vz
                    totals[wall]+=1
                    tag=str(wall)
                    offer(tag+"touch",y)
                    offer(tag+"near",y-1.5*max(vz,0))
                    offer(tag+"speed",y+.8*abs(vx)-1.5*vz)
                if west is None:
                    if x< -6410:
                        offer("approach",y-.08*(x+6819)-1.5*max(vz,0))
                    continue
                if vz<0:
                    if first_reversal is None:
                        first_reversal=n+len(raw)
                        totals[tag+"reverse"]+=1
                    if not fast:
                        offer(tag+"z",-vz)
                        offer(tag+"power",y+(vx*vx+vz*vz)*.05)
                        if y>low:
                            offer(tag+"gain",y-low)
                            offer(tag+"rise",y+.025*(y-low))
                            if x> -6500:offer(tag+"cross",y-.3*vz)
                            if prior is not None and y>prior:
                                offer(tag+"climb",y)
                    offer(tag+"high",y)
                    offer(tag+"turn",west[3]+.0001*y)
                    offer(tag+"steep",y-2*vz)
                    offer(tag+"travel",west[4]-z+0.4*(west[3]+4050))
                    if x< -6719:offer(tag+"edge",y-vz)
                    if x> -5900:offer(tag+"back",y-vz)
                prior=y
            if r("action")!=act or y< -4210 or z>100 or len(raw)>=limit:break
        for key,(value,point) in scores.items():
            bucket=pool.setdefault(key,[])
            # Keep one representative for each contact location and velocity bin.
            loc=tuple(round(a,2) for a in (west[4:7] if west else point[3:6]))
            if len(bucket)>=12 and bucket[-1][0]>=value:continue
            rival=next((i for i,p in enumerate(bucket) if p[2]==loc),None)
            if rival is not None:
                if value<=bucket[rival][0]:continue
                del bucket[rival]
            bucket.append((value,code,loc,west,point,tuple(raw[:point[0]-n])))
            bucket.sort(reverse=True,key=lambda s:(s[0],s[1]))
            del bucket[12:]
    def update(j):
        print("tried",j,len(seen),sorted(totals.items(),key=lambda p:str(p[0])),
              [(k,round(v[0][0],5)) for k,v in sorted(pool.items()) if k.endswith(("high","turn","touch"))],flush=True)
    if fast:
        test(6718,EARLY)
        assert pool["772high"][0][4][2]==-4057.059814453125
        print("original contact, highest uphill",pool["772high"][0][3:5],flush=True)
        test(6718,NET)
        for n in range(6702,6719,2):
            for a in (0,7168,11264,13568,16384):
                for b in (-9216,-11520,-13056,-14592,-16384):
                    for l in (26,30,32,34,36,38):
                        test(n,((6720-n,a),(l,b),(66,14509)))
    else:
        for n in range(t+13,t+49,2):
            for a in (9216,12032,13440,15264,16384):
                for b in (-10880,-12160,-13440,-14528,-15968):
                    for l in (30,38,46):
                        test(n,((t+49-n,a),(l,b),(80,14336)))
        if style=="front":
            test(6714,((2,7552),(3,8608),(1,9088),(25,-11008),(5,-11904),(7,13069),(59,13869)))
            test(6703,((8,15968),(8,15264),(6,-14528),(13,-14176),(10,-15200),
                       (1,-15712),(4,-14720),(11,-15808),(80,14432)))
    update(0)
    for j in range(count):
        keys=sorted(pool)
        keys2=[k for k in keys if k.endswith(("high","turn","edge","steep"))]
        key=rng.choice(keys if rng.randrange(2) else (keys2 or keys))
        _,(n,seq),*_=rng.choice(pool[key])
        stages=list(seq)
        if rng.randrange(8)==0:
            start=rng.choice(sorted(save)[1:])
            if not fast:
                l,a=stages[0]
                stages[0]=(max(1,l+n-start),a)
            n=start
        for _ in range(rng.choice([1,1,1,2,3])):
            k=rng.randrange(len(stages))
            l,a=stages[k]
            if l>2 and len(stages)<(12 if fast else 20) and rng.randrange(5)==0:
                t0=rng.randint(1,min(l-1,35))
                stages[k:k+1]=[(t0,a),(l-t0,a)]
                k+=rng.randrange(2)
                l,a=stages[k]
            if k<len(stages)-1 and rng.randrange(3)==0:
                l=max(1,min(65,l+rng.randint(-5,5)))
            else:
                a+=rng.choice((32,128,512,2048,4096))*rng.choice((-3,-2,-1,1,2,3))
            stages[k]=(l,a)
        test(n,tuple(stages))
        if (j+1)%2500==0:update(j+1)
    update(count)
    h,faces,check=reset()
    for key,bucket in sorted(pool.items()):
        if key in ("approach","charge","chargeX") or (fast and not key.endswith(("turn","high","edge","steep","back","touch","travel"))):continue
        value,(n,seq),_,west,point,raw=bucket[0]
        rows=replay(h,faces,check[t],t,prefix[:n-t]+list(raw),"stomach slide" if belly else "butt slide")
        assert rows[-1][4:9]==point[1:6]
        ws=rows[west[1]-t-1]
        assert ws[12]==west[0] and ws[4:9]==west[2:] and ws[13]>0
        if key.endswith(("turn","high","edge","steep","back","travel")):
            assert rows[-1][8]<0
        print(key,west,point,(n,seq),flush=True)
        write(Path("build")/("west-cross-"+str(seed)+"-"+key+".csv"),rows)

if __name__=="__main__":
    if not __debug__:raise SystemExit("Assertions required")
    run(int(sys.argv[1]),int(sys.argv[2]),*sys.argv[3:])
