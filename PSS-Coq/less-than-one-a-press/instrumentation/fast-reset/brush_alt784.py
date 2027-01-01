"""Search dynamic stick choices on early downhill returns to 784.
Replay each selected result from the normal PSS window warp, held A throughout.
"""
import csv
from collections import Counter
from random import Random
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from hill_brush import A, read_csv, verify_stream, start, tick, observe, sticks, normals, PEAK, DIGEST, sha256, pack


def history(side):
    if side == "belly":
        stream = read_csv(Path("build/climb-continuous.csv"))
        verify_stream(stream)
        raw = {n:stream[n] for n in range(34,4447)}
        with Path(__file__).with_name("rail783_pads.csv").open(newline="") as fh:
            for row in csv.DictReader(fh):
                low,high,b,x,y=map(int,row.values())
                raw.update({n:(A|b,x,y) for n in range(low,high+1)})
        raw.update({n+5:stream[n] for n in range(4616,6705)})
        raw[6281]=(A,-30,65)
        raw.update({n:(A,45,127) for n in range(6282,6301)})
    else:
        raw=read_csv(Path(f"build/west-verified/west-{side}.csv"))
        assert sha256(b"".join(pack(">Hbb",*p) for p in raw.values())).hexdigest()==DIGEST[int(side)]
    return raw


def origin(raw,branches):
    g,surf=start()
    saved={}
    for i in range(34,max(branches)+1):
        tick(g,raw[i])
        if i in (4245,4254) or i in branches:
            p=observe(g,surf)
            assert ("box" if i==4245 else "child") in p["events"]
            assert "pickup" not in p["events"]
            if i in branches:
                assert p["action"]=="stomach slide"
                saved[i]=g.save_state()
    return g,surf,saved


def replay(side,raw,t,pads,label):
    g,surf,_=origin(raw,[t])
    rows=[]
    for i,pad in enumerate(pads,t+1):
        tick(g,pad)
        p=observe(g,surf)
        assert "child" in p["events"] and "pickup" not in p["events"]
        assert p["action"]=="stomach slide"
        vx,vz=[g.read("gMarioState.slideVel"+d) for d in ("X","Z")]
        rows.append([i,*pad,p["x"],p["y"],p["z"],vx,vz,p["wall"],p["floor"],p["yaw"],
                     g.read("gMarioState.slideYaw"),len(p["pushes"])])
    if label!="dist":
        assert rows[-1][9]==784
    with Path(f"build/brush_alt784-{side}-{label}.csv").open("w",newline="") as fh:
        out=csv.writer(fh)
        out.writerow("sample buttons sx sy x y z vx vz wall floor facing slide pushes".split())
        out.writerows(rows)
    return rows[-1][4:9]


def search(side,loops):
    raw=history(side)
    peak=max(raw)
    branches=[peak-i for i in ([0,2,3,4,5,6,7,8,10,13,17,23,40,55,80,140,175] if side=="belly" else [0,2,3,5,7,10,18,28])]
    g,surf,saved=origin(raw,branches)
    table=sticks(g)
    nx,nz=normals()[784]
    r=lambda k:g.read("gMarioState."+k)
    best={}
    pool={}
    visited=set()
    tallies=Counter()
    rng=Random(784)
    def trial(key):
        if key in visited:return
        visited.add(key)
        t,stages=key
        g.load_state(saved[t])
        streak=0
        pads=[]
        score={}
        def note(label,v):
            if v>score.get(label,-1e9):
                score[label]=v
                if label not in best or v>best[label][0]:
                    state=(*r("pos"),r("slideVelX"),r("slideVelZ"))
                    best[label]=(v,t,tuple(pads),state)
        first=False
        for size,d in stages:
            for _ in range(size):
                pad=table[(r("slideYaw")+d-r("area.camera.yaw"))%65536]
                tick(g,pad)
                pads.append(pad)
                x,y,z=r("pos")
                if z> -1777 or len(pads)>88:break
                if side!="belly":note("dist",x+.02765*z)
                if x < -5900 or surf.get(r("wall"))!=784:
                    streak=0
                    continue
                vx,vz=r("slideVelX"),r("slideVelZ")
                across=-(vx*nx+vz*nz)
                along=vx*nz-vz*nx
                if across<1:
                    streak=0
                    continue
                if not first:tallies["hits"]+=1;first=True
                tallies["updates"]+=1
                if streak==0:start_z=z
                streak+=1
                if across>18:tallies["fast"]+=1
                note("normal",across)
                note("streak",streak+across*.005)
                note("stay",streak*.65+across-.7*abs(along))
                note("ratio",across/max(10,along))
                note("park",-max(0,21.8-vx)*1.75-abs(vz-.24))
                if vx>=20.4:
                    note("twenty",-abs(vz-.24))
                    note("early",-z)
                if across>=12:
                    note("slow",-along)
                    note("pulse",across-.4*abs(along)+.02*(-1778-z))
            if z> -1777 or len(pads)>88:break
        for label,v in score.items():
            bucket=pool.setdefault(label,[])
            bucket.append((v,key))
            bucket.sort(reverse=True)
            del bucket[16:]
    for t in branches:
        for a in range(-32768,32768,4096):
            for b in (10240,16384,20480):
                for n in (4,12,23):
                    trial((t,((n,a),(90,b))))
    for _ in range(loops):
        t,seq=rng.choice(pool[rng.choice(sorted(pool))])[1]
        stages=list(seq)
        i=rng.randrange(len(stages))
        if rng.randrange(9)==0:t=rng.choice(branches)
        n,d=stages[i]
        if n>1 and len(stages)<12 and rng.randrange(4)==0:
            size=rng.randint(1,n-1)
            stages[i:i+1]=[(size,d),(n-size,d)]
            i+=1;n-=size
        if i<len(stages)-1 and rng.randrange(3)==0:
            n=max(1,min(72,n+rng.randint(-8,8)))
        else:d+=rng.choice((64,512,2048,4096))*rng.choice((-3,-2,-1,1,2,3))
        stages[i]=n,d
        trial((t,tuple(stages)))
    print(side,len(visited),tallies,flush=True)
    for label,(v,t,pads,state) in sorted(best.items()):
        print(label,round(v,5),t,t+len(pads),*map(lambda a:round(a,5),state),flush=True)
    for label in ("normal","park","streak","twenty","early","slow","dist"):
        if label in best:
            _,t,pads,state=best[label]
            assert tuple(replay(side,raw,t,pads,label))==state
    print("replayed",side,flush=True)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Python assertions required.")
    search(sys.argv[1],int(sys.argv[2]))
