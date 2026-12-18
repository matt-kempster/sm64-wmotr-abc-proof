"""Vary air steering and the first two post-kick walks. Filter ground turns separately."""
from collections import Counter
from pathlib import Path
import argparse
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from movement1512 import paths, _driver, observe
from kick1512 import steer
from controller_starts import B, CENTER, MOVE, UP, tick

def kicks(path):
    # Original 3607 with C-up removed, or one west step from the 1512 approach.
    first=(0,*path[22][1:])
    return [None,first,(0,-78,-124)]

def exits():
    return [
        [(UP,-34,-128),MOVE],
        [(UP,120,0), MOVE],
        [(0,120,0),(UP,120,0),MOVE],
        [(0,-120,0),(UP,120,0),MOVE],
        [(0,120,0),(UP,-120,0),MOVE],
        [(0,-120,0),(UP,-120,0),MOVE],
    ]

def branch(g,s,walk,offset,ending,held=True):
    # Start after 3606. Aim back relative to the current camera for eleven polls.
    seq=[] if walk is None else [walk]
    for u in seq:tick(g,u,held)
    for i in range(11):
        p=observe(g,s)
        u=steer(p,offset,(B|UP) if not i else 0)
        seq.append(u)
        tick(g,u,held)
    for u in [CENTER]*3+ending:
        seq.append(u)
        tick(g,u,held)
    return seq

def generate(movie,row,dest):
    g,s=_driver()["S"]["start"](movie,True)
    path=paths()[row]
    for u in path[:22]:tick(g,u,True)
    root=g.save_state()
    stats=Counter()
    seen=set()
    with dest.open("w") as out:
        for w,walk in enumerate(kicks(path)):
            for off in range(-12288,12289,32):
                g.load_state(root)
                seq=branch(g,s,walk,off,[])
                p=observe(g,s)
                stats["kicks"]+=1
                if p["action"]!="freefall land" or p["speed"]>=-330 or p["z"]<=4067:continue
                stats["ready"]+=1
                land=g.save_state()
                for c,end in enumerate(exits()):
                    g.load_state(land)
                    for u in end:tick(g,u,True)
                    v=observe(g,s)
                    stats["exits"]+=1
                    if v["action"]!="decelerating" or not v["first"] or not v["request"] or v["speed"]>=-320:continue
                    tup=tuple(v[k] for k in ("x","y","z","speed","yaw","floor"))
                    if tup in seen:continue
                    seen.add(tup)
                    print(row,w,off,c,3606+len(seq)+len(end),*tup,file=out)
    print(row,stats,"saved",len(seen))


def coast(movie,row,dest):
    """Vary the cost of a mostly neutral kick to test slower turns on 1184."""
    g,s=_driver()["S"]["start"](movie,True)
    path=paths()[row]
    for u in path[:17]:tick(g,u,True)
    root=g.save_state()
    stats=Counter()
    seen=set()
    with dest.open("w") as out:
        for x in range(-128,128,4):
            g.load_state(root)
            for u in [(0,x,path[17][2]),*path[18:22],(B|UP,0,0),*([CENTER]*9)]:
                tick(g,u,True)
            if observe(g,s)["action"]!="jump kick":continue
            before=g.save_state()
            for y in range(-120,121,4):
                g.load_state(before)
                for u in [(0,0,y),CENTER,CENTER,CENTER]:tick(g,u,True)
                stats["landing"]+=1
                if observe(g,s)["action"]!="freefall land":continue
                land=g.save_state()
                for j,end in enumerate(exits()):
                    g.load_state(land)
                    for u in end:tick(g,u,True)
                    v=observe(g,s)
                    stats["exits"]+=1
                    if v["action"]!="decelerating" or not v["first"] or not v["request"] or v["speed"]>=-320:continue
                    tup=tuple(v[k] for k in ("x","y","z","speed","yaw","floor"))
                    if tup in seen:continue
                    seen.add(tup)
                    print(row,x,y,j,3620+len(end),*tup,file=out)
    print(row,stats,"saved",len(seen))

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("movie",type=Path)
    p.add_argument("row",type=int)
    p.add_argument("--coast",action="store_true")
    a=p.parse_args()
    name="coast" if a.coast else "starts"
    out=Path("build/pss-tyler/movement1512")
    out.mkdir(exist_ok=True,parents=True)
    (coast if a.coast else generate)(a.movie,a.row,out/f"{name}{a.row}")
