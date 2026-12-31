"""JP controller variants after the one-action rail comparison.

Use the unchanged charge pads through a chosen edge departure. Then compare
timing and movement actions near the finish-room turn. Never reposition
Mario or supply angles. This whole scan depends on the one freefall at 6569.
"""
import argparse
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from t11_rail import approach,controls,FREE,LAND,CENTER,tick,check_a,advance
from math import dist
from controller_transitions import alternatives
import csv

OUT=HERE.parents[1]/"build/t11-checks"
targets=[(1596.4561767578125,-2270.000244140625,-5740.78564453125),(993.0001220703125,-2369.000244140625,-5614.00048828125),(691.2091064453125,-2347.314453125,-5777.87744140625)]
def simulate(g,s,seq,limit=160):
    paths=[]
    for i in range(1,limit+1):
        p=advance(g,s,seq[i-1] if i<=len(seq) else CENTER,True)
        if not p:break
        check_a(g,True)
        p["t"]=i
        paths.append(p)
        if 'pickup' in p['events']:break
    return paths

def statrow(i,v,kind,path):
    p=next((p for p in path if p["act"]==LAND),None)
    m=next((p for p in path if p["t"]>18 and p["z"]>6474),None)
    a=next((p for p in path if p["t"]>=19 and p["z"]<0 and p["speed"]<=-190),None)
    rev=[p for p in path if p['t']>25 and p['z']<0]
    line=[i,v,kind,len(path),p["t"] if p else 0,p["floor"] if p else 0,m["t"] if m else 0,a["t"] if a else 0]
    for f in [1510,1033]:
        line.extend((sum(p["floor"]==f for p in rev),max([abs(p['speed']) for p in rev if p["floor"]==f]+[0])))
    line.extend((sum("pair" in p["events"] for p in rev),sum("pickup" in p["events"] for p in path)))
    for target in targets:
        p=min(path,key=lambda p:dist((p["x"],p["y"],p["z"]),target))
        line.extend((dist((p["x"],p["y"],p["z"]),target),p["t"],p["x"],p["y"],p["z"],p["speed"],p["yaw"],p["action"],p["floor"]))
    return line

def header():
    return ["offset","initial","kind","length","landing","place","rear","return","on1510","best1510","on1033","best1033","pair","pickup"]+[k+t for k in ("incoming","edge","second") for t in ("Distance","t","x","y","z","speed","yaw","action","floor")]

def branches(old):
    for n in range(17,28):
        for family,choice,seq in alternatives(old[n-1]):
            yield f"poll {n} {family} {choice}",old[:n-1]+seq+old[n-1+len(seq):]
    # Change the length of the initial sideways steering, then the duration
    # of the neutral pause before the C-up turnaround.
    for turns in range(16,21):
        for pause in range(1,6):
            for x in (-86,-52,-31,-17,-9,0,9,17,31,52,86):
                yield f"{turns} steering {pause} neutral X{x}",[old[0]]+[(0,x,-117)]*turns+[CENTER]*pause+old[22:]


def report(dest,grid):
    with dest.open("w",newline="") as f:
        w=csv.writer(f,lineterminator="\n")
        w.writerow(header())
        w.writerows(grid)
    counts={header()[i]:sum(int(p[i]>0) for p in grid) for i in (6,7,8,10,12,13)}
    print(dest.name,len(grid),counts)
    for i in (14,23,32):
        r=min(grid,key=lambda p:p[i])
        print(r[:3],header()[i],r[i:i+9],flush=True)


def liftoff(g,s,landing,old):
    # Vary the last grounded poll and test the old first airborne input.
    # Retain every actual Z crossing for the rest of the recorded suffix.
    stays=blocked=0
    eligible=[]
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(landing)
            tick(g,(0,x,y),True)
            check_a(g,True)
            if g.read("gMarioState.action")!=FREE:
                stays+=1
                continue
            v=g.read("gMarioState.forwardVel")
            tick(g,old[0],True)
            check_a(g,True)
            if g.read("gMarioState.pos[2]")>=-1428:
                eligible.append((x,y,v))
            else:
                blocked+=1
    assert (stays,blocked,len(eligible))==(34984,29242,1310)
    runs=[]
    for x,y,v in eligible:
        g.load_state(landing)
        tick(g,(0,x,y),True)
        check_a(g,True)
        runs.append(statrow(2855,v,f"{x} {y}",simulate(g,s,old)))
    report(OUT/"return1310.csv",runs)


def main(movie,full):
    OUT.mkdir(parents=True,exist_ok=True)
    g,s,root=approach(movie)
    g.write("gMarioState.action",FREE)
    charges=controls()
    old=charges[2856:]
    runs=[]
    for i,pad in enumerate(charges[:2856]):
        tick(g,pad,True)
        check_a(g,True)
        if i==2854:
            landing=g.save_state()
        if i<2105 or i%2==0:
            continue
        assert g.read("gMarioState.action")==FREE
        cp=g.save_state()
        v=g.read("gMarioState.forwardVel")
        assert v< -300
        path=simulate(g,s,old)
        runs.append(statrow(i,v,"recorded",path))
        g.load_state(cp)
    report(OUT/"releases.csv",runs)
    assert len(runs)==376
    variants=[]
    for kind,seq in branches(old):
        g.load_state(cp)
        variants.append(statrow(i,v,kind,simulate(g,s,seq)))
    report(OUT/"turns.csv",variants)
    if full:
        liftoff(g,s,landing,old)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--all-sticks",action="store_true")
    args=ap.parse_args()
    main(args.movie,args.all_sticks)
