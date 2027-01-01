"""Search changes in controller steering during a retreat. JP calculator only.

Scores use the stored slide velocity. All branches share a replayed prefix
from the window and all winning pads are replayed independently from there.
"""
from pathlib import Path
from hashlib import sha256
from struct import pack
from math import hypot
from random import Random
from collections import Counter
import csv
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from climb_continuous import A, CREST, observe, read_csv, start, tick, verify_stream
from climb_retreat import sticks
from west_rhythm import DIGEST, PEAK

def origin(side):
    if side == "east":
        pads = read_csv(Path("build/climb-continuous.csv"))
        verify_stream(pads)
        last, height = 6704, CREST
    else:
        pads = read_csv(Path("build/west-verified/west-183.csv"))
        assert sha256(b"".join(pack(">Hbb",*p) for p in pads.values())).hexdigest() == DIGEST[183]
        last, height = 7111, PEAK
    g, faces = start()
    for n in range(34,last+1):
        tick(g,pads[n])
        if n in (4245,4254,last):
            p=observe(g,faces)
            assert ("box" if n==4245 else "child") in p["events"]
    assert p["y"]==height and "pickup" not in p["events"]
    return g, faces, last

def normals():
    with open("build/t11-static/surfaces") as f:
        return {int(a[0]):(float(a[1]),float(a[3])) for a in map(str.split,f)}

def search(side, rounds):
    g, faces, last = origin(side)
    save = g.save_state()
    tab = sticks(g)
    wall = normals()
    rng = Random(1493)
    r = lambda k:g.read("gMarioState."+k)
    act = r("action")
    wins, pool, seen = {}, {}, set()
    counts = Counter()
    # Each schedule holds a series of offsets from the current slide
    # direction. The camera and the controller table choose the raw pair.
    def test(code):
        if code in seen:
            return
        seen.add(code)
        g.load_state(save)
        streak = 0
        best = {}
        pads = []
        y0 = r("pos[1]")
        for length,offset in code:
            for _ in range(length):
                pad=tab[(r("slideYaw")+offset-r("area.camera.yaw"))%65536]
                tick(g,pad)
                pads.append(pad)
                if r("action")!=act:
                    break
                counts["slide"]+=1
                x,y,z=r("pos")
                vx,vz=r("slideVelX"),r("slideVelZ")
                w=faces.get(r("wall"))
                d=vx*vx+vz*vz+20*y+77588
                if d>0: counts["positive"]+=1
                if d>16 and vx*vx+vz*vz>256: counts["outside"]+=1
                if y>y0: counts["higher"]+=1
                # A reported wall plus an inward velocity after response.
                # Avoid classifying near-tangencies as sustained pressure.
                nx,nz=wall.get(w,(0,0))
                into=-(vx*nx+vz*nz)
                values={"height":y,"D":d}
                if into>1:
                    if not streak:
                        startD=d
                        startY=y
                    streak+=1
                    counts["inward"]+=1
                    values.update(inward=into,streak=streak,contactD=d,
                                  pressure=min(streak,12)*into)
                    if streak>=5:
                        values.update(gain=d-startD,climb=y-startY)
                    if w in (783,784):
                        values.update(east=into,park=into-.7*abs(vz))
                else:
                    streak=0
                for name,v in values.items():
                    if v>best.get(name,-1e9):
                        best[name]=v
                        if name not in wins or v>wins[name][0]:
                            wins[name]=(v,tuple(pads),(x,y,z,vx,vz,w,d,streak))
                if z>4300 or y< -4460 or len(pads)>=122:
                    break
            if r("action")!=act or z>4300 or y< -4460 or len(pads)>=122:
                break
        for name,v in best.items():
            if name in ("height","D"):continue
            items=pool.setdefault(name,[])
            items.append((v,code))
            items.sort(reverse=True)
            del items[15:]
    for a in range(-16384,16385,2048):
        for n in (12,24,36,48):
            for b in range(-16384,16385,2048):
                test(((n,a),(122,b)))
    for _ in range(rounds):
        key=rng.choice(sorted(pool))
        code=list(rng.choice(pool[key])[1])
        j=rng.randrange(len(code))
        n,a=code[j]
        if len(code)<9 and n>1 and rng.randrange(3)==0:
            k=rng.randint(1,n-1)
            code[j:j+1]=[(k,a),(n-k,a)]
            j+=1
            n-=k
        if j<len(code)-1 and rng.randrange(3)==0:
            n=max(1,min(80,n+rng.randint(-12,12)))
        else:
            a+=rng.choice([32,256,1024,4096])*rng.choice([-4,-3,-2,-1,1,2,3,4])
        code[j]=n,a
        test(tuple(code))
    print(side,len(seen),sorted(counts.items()),flush=True)
    for key,(score,pads,state) in sorted(wins.items()):
        print(key,round(score,6),last+len(pads),tuple(round(x,4) if x!=None else "-" for x in state),flush=True)
    # Recheck distinct winning branches starting from the window.
    for i,pads in enumerate(dict.fromkeys(item[1] for item in wins.values())):
        h,mesh,_=origin(side)
        names=[key for key,v in wins.items() if v[1]==pads]
        rows=[]
        for n,pad in enumerate(pads,last+1):
            tick(h,pad)
            p=observe(h,mesh)
            assert p["act"]==act and "child" in p["events"] and "pickup" not in p["events"]
            vx,vz=(h.read("gMarioState.slideVel"+a) for a in ("X","Z"))
            x,y,z=p["x"],p["y"],p["z"]
            w=p["wall"]
            nx,nz=wall.get(w,(0,0))
            inward=-(vx*nx+vz*nz)
            rows.append([n,*pad,x,y,z,vx,vz,p["floor"],w,inward,vx*vx+vz*vz+20*y+77588,
                         p["yaw"],h.read("gMarioState.slideYaw"),len(p["pushes"])])
        for key in names:
            assert (x,y,z,vx,vz,w)==wins[key][2][:6]
        with open("build/brush-"+side+"-"+"-".join(names)+".csv","w",newline="") as f:
            writer=csv.writer(f)
            writer.writerow("sample buttons sx sy x y z vx vz floor wall inward D face slide pushes".split())
            writer.writerows(rows)
    print(side,"independent repeats",i+1,flush=True)

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Python assertions required")
    for s in ("west","east"):
        search(s, int(sys.argv[1]) if len(sys.argv)>1 else 1500)
