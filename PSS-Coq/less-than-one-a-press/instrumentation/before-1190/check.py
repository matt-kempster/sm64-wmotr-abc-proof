"""Compare the static screen with JP from the controller prefixes."""
import argparse
from collections import Counter
from math import hypot
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
D = runpy.run_path(str(HERE/"drop.py"))
S,E,ENTRY,N = (D[k] for k in ("S","E","ENTRY","N"))
X,_,Z = D["TARGET"]


def summary(starts,events):
    cap = max(abs(float(w[11]))-(3695-int(w[7])) for w in starts)
    last = near = 0
    best = (5000,)
    for line in events.open():
        i,n,w,c,d,x,y,z,s,a,f = map(float,line.split())
        if n==3695:
            last += 1
            near += d<=100
        if s<=D["SPEED"]:
            best = min(best,(d,int(i),int(n),s,int(a)))
    print("Departures, maximum scheduled magnitude, reached 3695, within 100",len(starts),cap,last,near)
    print("Closest while negative with enough speed",best)


def verify(movie,folder):
    original = [l.split() for l in (folder/"starts").read_text().splitlines()]
    variants = [l.split() for l in (folder/"variants").read_text().splitlines()]
    assert len(original)==40854 and len(variants)==522
    summary(original,folder/"turn.out")
    summary(variants,folder/"variations.out")
    rows = {int(w[0]):w for w in original+variants}
    g,floors = S["start"](movie,True)
    root = g.save_state()
    paths = S["paths"]()
    paths["30480"] = D["A"]["pads_for"](30480)
    read = lambda k:g.read("gMarioState."+k)

    def tick(p=N):
        S["tick"](g,p)

    def start(i,n):
        _,name,j,x,y,u,v,*_ = rows[i]
        pads = paths[name].copy()
        j = int(j)-3585
        pads[j] = (pads[j][0],int(x),int(y))
        pads[-2] = (8,int(u),int(v))
        g.load_state(root)
        for t in range(3585,n+1):
            tick(pads[t-3585] if t-3585<len(pads) else N)
        return (*read("pos"),read("forwardVel"),read("faceAngle[1]"),floors[read("floor")])

    for i,n in [(3,3675),(30480,3695),(39565,3695),(50283,3695)]:
        x,y,z,s,a,f = start(i,n)
        print("JP",i,n,x,y,z,s,a,f,"horizontal gap",hypot(x-X,z-Z))
        assert read("action")==E["DECEL"]
        if i in (50283,30480):
            assert (x,y,z)==D["TARGET"] and s==-293.6604919433594 and a==-11479
        if i==3:
            assert s<=D["SPEED"] and 224<hypot(x-X,z-Z)<225
    counts = Counter()
    for line in (folder/"connect.out").read_text().splitlines():
        r = list(map(float,line.split()))
        i,n,k = map(int,r[:3])
        actual = start(i,n)
        assert max(abs(a-b) for a,b in zip(actual,r[3:9]))<.001
        assert read("action")==E["DECEL"]
        state = g.save_state()
        for assist in (False,True):
            g.load_state(state)
            if assist:
                g.write("gMarioState.forwardVel",r[12])
                g.write("gMarioState.faceAngle[1]",int(r[13]))
            for step in range(k+1,27):
                tick()
                if step==21 and assist:
                    assert read("forwardVel")==D["SPEED"] and read("faceAngle[1]")==-7505
                    assert max(abs(a-b) for a,b in zip(read("pos"),r[15:18]))<.001
                if ENTRY["pair"](g) and read("action")==E["AIR"]:
                    assert assist and step==26
                    counts[n,k]+=1
    print("JP launch counts with only speed and facing supplied",counts)
    assert sum(counts.values())==90


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("folder",type=Path)
    args = ap.parse_args()
    verify(args.movie,args.folder)
