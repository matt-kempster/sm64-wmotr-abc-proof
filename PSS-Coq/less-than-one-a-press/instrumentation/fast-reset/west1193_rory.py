"""Controller-only JP comparison around the 1193 to 1188 return."""
import argparse
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rory_approach import _driver, rows, CENTER, advance, compact, alternatives
from controller_starts import tick
from air_landing import air_sticks


def approach(movie, held):
    g,s = _driver()["S"]["start"](movie,held)
    name,walk,pads,t,_=next(rows())
    assert name=="via11363686" and walk==3611
    cp={}
    baseline={}
    for n in range(3585,3687):
        if n>=3602:cp[n]=g.save_state()
        p=advance(g,s,pads.get(n,CENTER),held)
        if n>=3602:baseline[n]=physical(p)
    return g,s,pads,cp,baseline


def physical(p):
    return tuple(p[k] for k in ("act","x","y","z","speed","yaw","floor","vx","vy","vz","pushes"))


def pilot(movie,held,out):
    g,s,pads,cp,base=approach(movie,held)
    first=Counter()
    diff=Counter()
    def variants():
        for t in range(3602,3668):
            for i,(_,_,seq) in enumerate(alternatives(pads.get(t,CENTER))):
                yield t,i,seq
        for t in range(3602,3612):
            for i,(_,x,y) in enumerate(air_sticks()):
                yield t,30+i,[(pads.get(t,CENTER)[0],x,y)]
    done=set()
    read=lambda key: g.read("gMarioState."+key)
    with (out/("held" if held else "up")).open("w") as dst:
        for t,k,seq in variants():
            g.load_state(cp[t])
            first[t]+=1
            changed=False
            end=max(3613,t+len(seq)-1)
            for n in range(t,end+1):
                p=advance(g,s,seq[n-t] if n-t<len(seq) else pads.get(n,CENTER),held)
                if physical(p)!=base[n]:changed=True
            if changed:diff[t]+=1
            if t<=3611 and p["act"]==0x0400044a and p["first"] and p["request"]:
                key=(end, *read("pos"), read("forwardVel"),read("faceAngle[1]"),p["floor"])
                if key not in done:
                    done.add(key)
                    print(t,k,*key,file=dst)
    assert sum(first.values())==2630 and sum(diff.values())==833 and len(done)==161
    assert sum(diff[t] for t in range(3612,3668))==1 and diff[3612]==1
    for t,k,end in [(3602,80,3686),(3604,1,3689),(3603,69,3685),(3604,15,3674),(3612,0,3613)]:
        seq=next(seq for n,j,seq in variants() if (n,j)==(t,k))
        g.load_state(cp[t])
        print("choice",t,k,seq)
        turns=[]
        for n in range(t,end+1):
            v=g.read("gMarioState.forwardVel")
            p=advance(g,s,seq[n-t] if n-t<len(seq) else pads.get(n,CENTER),held)
            if p["speed"]*v<0: turns.append((n,p["wall"]))
        print("result",end,compact(p),turns)
        if (t,k)==(3602,80):
            assert p["action"]=="freefall" and abs(p["speed"]-304.363586)<.001 and p["yaw"]==-4196
        if (t,k)==(3604,1):
            assert p["floor"]==1541 and abs(p["speed"]-286.072784)<.001
    print(held,'cases',sum(first.values()),'changes',sum(diff.values()),diff,'ground',len(done),flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    a=ap.parse_args()
    Path("build/pss-tyler/west1193").mkdir(parents=True,exist_ok=True)
    for held in (True,False):
        pilot(a.movie,held,Path('build/pss-tyler/west1193'))
