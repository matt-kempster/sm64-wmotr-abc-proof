"""Replay the approach across 1193 and 1188 with local input variations."""
import argparse
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from rory_approach import rows, advance, _driver, CENTER, alternatives, fields


def compare(p):
    return (p["action"],*fields(p),p["vx"],p["vy"],p["vz"],tuple(p["pushes"]))


def run(movie,held):
    g,s=_driver()["S"]["start"](movie,held)
    name,_,pads,t,_=next(rows())
    assert name=="via11363686" and t==3686
    cp={}
    ref={}
    for n in range(3585,t+1):
        if 3668<=n<=3686:cp[n]=g.save_state()
        p=advance(g,s,pads.get(n,CENTER),held)
        if n>=3668:
            ref[n]=compare(p)
            if n in (3670,3676,3681,3685,3686):print(n,ref[n],p["request"],p["first"])
    count=0
    changed=[]
    for k,state in cp.items():
        for family,kind,seq in alternatives(CENTER):
            g.load_state(state)
            count+=1
            for n in range(k,3687):
                p=advance(g,s,seq[n-k] if n-k<len(seq) else CENTER,held)
                if compare(p)!=ref[n]:
                    changed.append((family,kind,k,n,compare(p)))
                    break
    print(held,count,len(changed),changed[:2])
    assert count==570 and not changed


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    movie=ap.parse_args().movie
    for held in (True,False):
        run(movie,held)
