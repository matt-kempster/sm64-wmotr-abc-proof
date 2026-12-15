"""Replay every retained rear walk in JP, with neutral returns after C-up."""
import argparse
from collections import Counter
from pathlib import Path
import runpy

R = runpy.run_path(str(Path(__file__).with_name("walk.py")))
S, E, ENTRY, N = (R[k] for k in ("S","E","ENTRY","N"))


def run(movie,walks,held):
    g,floors = S["start"](movie,held)
    fast = S["paths"]()["fast44"]
    read = lambda k:g.read("gMarioState."+k)
    tick = lambda p=N:S["tick"](g,p,held)
    cp = {}
    for j,pad in enumerate(fast,3585):
        cp[j] = g.save_state()
        tick(pad)
    records = Counter()
    best = {}
    straight = []
    for line in walks.read_text().splitlines():
        c = line.split()
        assert c[0]=="west"
        n,x,y,h,sidle,a,t = map(int,c[1:8])
        g.load_state(cp[n])
        tick((8,x,y))
        assert read("faceAngle[1]")==h and read("actionState")==sidle
        tick((0,0,-120))
        assert read("faceAngle[1]")==a
        for _ in range(n+1,t):
            tick()
        assert read("pos")==list(map(float,c[8:11]))
        assert read("forwardVel")==float(c[11]) and read("faceAngle[1]")==int(c[12])
        assert floors[read("floor")]==int(c[13])
        records[n,"mouth"]+=1
        seen = set()
        for j in range(t+1,3801):
            before = read("forwardVel")
            tick()
            v = read("forwardVel")
            if ENTRY["pair"](g):
                print("Pair",held,n,x,y,j,read("pos"),v,flush=True)
                records[n,"pair"]+=1
            if read("action")!=E["DECEL"]:
                records[n,"leave"]+=1
                break
            if v*before>=0:
                continue
            w = ENTRY["pushes"](g)[-1]["surface"]+683
            if (n,x,y)==(3607,-128,-128) and j<=3683:
                straight.append(w)
            if w not in (1007,1008,1044,1186,1041,1189,1190,1192,1135):
                continue
            if w not in seen:
                records[n,w]+=1
                seen.add(w)
            px,_,pz = read("pos")
            yaw = read("faceAngle[1]")
            scores = [(str(w),-abs(v))]
            if w==1186 and v>0 and -32768<yaw<-16384:
                scores.append(("1186_SW",-v))
            if w in (1189,1190) and v>0 and -16384<yaw<0:
                scores.append((f"{w}_decreasing_X_increasing_Z",-v))
            for name,score in scores:
                key = (n,name)
                item = (score,x,y,j,v,yaw,px,pz)
                best[key] = min(best.get(key,item),item)
    print("straight",straight)
    assert straight==[1135,1007,1204,1015,1201,1026,1184,1186,1048]
    print("held",held,"counts",sorted(records.items(),key=str))
    assert [records[n,"mouth"] for n in (3607,3608,3611,3626)]==[327,163,363,354]
    assert not any(m=="pair" for n,m in records)
    for k in sorted(best):
        print(*k,*best[k][1:])


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("walks",type=Path)
    ap.add_argument("--released",action="store_true")
    args = ap.parse_args()
    run(args.movie,args.walks,not args.released)
