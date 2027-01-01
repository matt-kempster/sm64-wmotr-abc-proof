"""Optimize the normal to tangential speed tradeoff at the 784 contact."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from brush_alt784 import history, origin, sticks, tick, replay, normals
from random import Random

def run():
    raw=history("belly")
    branches=list(range(6620,6690,2))
    g,surf,saved=origin(raw,branches)
    table=sticks(g)
    nx,nz=normals()[784]
    rng=Random(4903)
    r=lambda k:g.read("gMarioState."+k)
    pool=[[] for _ in range(4)]
    done=set()
    def test(t,phase):
        code=t,tuple(phase)
        if code in done:return
        done.add(code)
        g.load_state(saved[t])
        pads=[]
        local=[(-1e6,) for _ in pool]
        for j,d in enumerate(phase):
            pad=table[(r("slideYaw")+d-r("area.camera.yaw"))%65536]
            tick(g,pad)
            pads.append(pad)
            if j<25:continue
            x,y,z=r("pos")
            if z> -1777:break
            if surf.get(r("wall"))!=784:continue
            vx,vz=r("slideVelX"),r("slideVelZ")
            if vx<12:continue
            normal=-nx*vx-nz*vz
            tangent=nz*vx-nx*vz
            for i,f in enumerate((-abs(vz-.24)-max(0,22-vx)*2, normal/max(1,tangent),
                                  -abs(vz-.24)-max(0,20.4-vx)*2-.007*(z+2500),
                                  -abs(vz-.24)-max(0,20.4-vx)*2)):
                if f>local[i][0]:
                    local[i]=(f,code,tuple(pads),(x,y,z,vx,vz))
        for entry,bucket in zip(local,pool):
            if entry[0]<=-1e6:continue
            bucket.append(entry)
            bucket.sort(reverse=True)
            del bucket[12:]
    for t in branches:
        for n in range(11,18):
            for start in (-16384,-15600,0,16000):
                for end in (15872,17000,18300,20000):
                    test(t,[start]+[-16384]*(n-1)+[end]*(50-n))
    print("initial",len(done),flush=True)
    for k in range(5000):
        t,phase=rng.choice(rng.choice(pool))[1]
        p=list(phase)
        if rng.randrange(7)==0:t=max(6620,min(6688,t+2*rng.randint(-4,4)))
        i=rng.randrange(50)
        delta=rng.choice((32,128,512,1024,3072))*rng.choice((-1,1))*rng.randint(1,4)
        for j in range(i,min(i+rng.randint(1,12),50)):
            p[j]+=delta
        test(t,p)
    for i,bucket in enumerate(pool):
        f,(t,_),pads,state=bucket[0]
        print(i,len(done),f,t,t+len(pads),state,flush=True)
        assert tuple(replay("belly",raw,t,pads,"opt"+str(i)))==state

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Python assertions required.")
    run()
