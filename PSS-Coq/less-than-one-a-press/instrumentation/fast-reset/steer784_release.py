"""Follow the slowdown with changing stick angles across the reflection.
Also check that each trajectory has the claimed physical wall contacts.
"""
import csv
from pathlib import Path
from collections import Counter
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from steer784 import opening, tick, components, sticks, observe
from brush_alt784 import history, origin

base=Path(__file__).resolve().parent


def run(name):
    with (base/(name+".csv")).open() as f:
        rows=list(csv.DictReader(f))
    t=int(rows[0]["sample"])-1
    if name.startswith("brush"):
        g,mesh,_=origin(history("belly"),[t])
    else:
        g,mesh,_=opening([t])
    tab=sticks(g)
    r=lambda k:g.read("gMarioState."+k)
    act=r("action")
    contacts={}
    for i,row in enumerate(rows,t+1):
        assert i==int(row["sample"]) and int(row["buttons"])==32768
        tick(g,tuple(int(row[k]) for k in ("buttons","sx","sy")))
        state=(*r("pos"),r("slideVelX"),r("slideVelZ"))
        assert state==tuple(float(row[k]) for k in ("x","y","z","vx","vz"))
        p=observe(g,mesh)
        assert r("action")==act and "child" in p["events"] and "pickup" not in p["events"]
        if row["wall"]!="784":continue
        assert p["wall"]==784 and len(p["pushes"])==int(row["pushes"])
        x,y,z,vx,vz=state
        w,tangent=components(vx,vz)
        if w>1:
            contacts[i]=(g.save_state(),w,tangent,state,p["yaw"],len(p["pushes"]))
    start=min(contacts)
    end=max(contacts)
    assert len(contacts)==end-start+1
    first,last=contacts[start],contacts[end]
    print(name,start,end,"pushes",sorted(Counter(v[5] for v in contacts.values()).items()),
          "first",first[1:5],"last",last[1:5],flush=True)
    print("last 13 mean delta Z",(last[3][2]-contacts[end-12][3][2])/12,
          "max Z speed",max(v[3][4] for v in contacts.values()),flush=True)
    results={}
    trials=0
    samples=0
    other=0
    def offer(k,v,info):
        if k not in results or v>results[k][0]:results[k]=(v,info)
    rng=Random(1784)
    # At each of the last eight contacts, switch angles before, on or
    # after the reflection. Allow further switches on the open road.
    for n in range(end-7,end+1):
        saved,_,_,xyz,_,_=contacts[n]
        for j in range(384):
            trials+=1
            g.load_state(saved)
            a=(j%16)*4096
            b=((j//16)%8)*8192 if j<128 else rng.randrange(65536)
            if j<128:
                plan=[(end-n+1,a),(64,b)]
            else:
                plan=[(rng.randint(1,9),a),(rng.randint(1,20),b),
                      (rng.randint(1,18),rng.randrange(65536)),(64,rng.randrange(65536))]
            k=0
            for length,offset in plan:
                for _ in range(min(64-k,length)):
                    tick(g,tab[(r("slideYaw")+offset-r("area.camera.yaw"))%65536])
                    if r("action")!=act:
                        other+=1
                        break
                    k+=1
                    samples+=1
                    x,y,z=r("pos")
                    vx,vz=r("slideVelX"),r("slideVelZ")
                    info=(n,j,k,x,y,z,vx,vz,mesh.get(r("wall")))
                    offer("height regain",y-xyz[1],info)
                    offer("negative Z",-vz,info)
                    offer("D",vx*vx+vz*vz+20*y+77588,info)
                    if z>4200 or y< -4484:break
                if r("action")!=act or k>=64 or z>4200 or y< -4484:break
    print("trials",trials,"slide updates",samples,"action changes",other)
    for k,x in results.items():print(k,*x,flush=True)


if __name__=="__main__":
    if not __debug__:raise SystemExit("Assertions required")
    for case in ("brush_alt784_least","steer784_charged","steer784_highX"):
        run(case)
