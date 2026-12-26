"""JP pad-only changes to the westward 1509 approach. See steer1026.md."""
from collections import Counter
from pathlib import Path
from math import sin, cos, pi, hypot
import sys, argparse

sys.path.insert(0, str(Path(__file__).resolve().parent))
from steer1026 import start, advance, CENTER, cases, brief
from controller_starts import B, Z, UP, MOVE

def options():
    yield CENTER
    for r in (34,64,88,120):
        for i in range(64):
            a=i*pi/32
            yield (0,round(sin(a)*r),round(cos(a)*r))

def prefixes():
    yield "walk",[(0,-57,-114),MOVE],0
    yield "delay",[(0,-57,-114),(UP,0,-120)],0
    yield "kick",[(B|UP,-57,-114),MOVE,CENTER,CENTER],0
    for delay in range(2,6):
        yield "brake"+str(delay),[(Z|UP,-57,-114)]+[CENTER]*(delay-1),B

def run(movie,held):
    g,s=start(movie,held,False)
    route=dict(cases(False))["west"]
    for t in range(3585,3626):
        advance(g,s,route[t],held)
    root=g.save_state()
    for name,prefix,buttons in prefixes():
        g.load_state(root)
        for pad in prefix:p=advance(g,s,pad,held)
        print("start",held,name,3625+len(prefix),brief(p),flush=True)
        cp=g.save_state()
        actions=Counter()
        vec=[]
        for _,x,y in options():
            g.load_state(cp)
            line=[advance(g,s,pad,held) for pad in [(buttons,x,y),CENTER,CENTER]]
            actions[tuple(q["action"] for q in line)]+=1
            if line[0]["action"]=="butt slide air":print("air",name,x,y,*map(brief,line))
            if line[0]["action"]=="butt slide":
                vec.append((x,y,line[0]["yaw"],line[0]["speed"],line[0]["vx"],*(hypot(q["vx"],q["vz"]) for q in line)))
        if vec:
            print("range",held,name,len(vec),[(round(min(q),6),round(max(q),6)) for q in list(zip(*vec))[2:]])
        print("outcomes",held,name,actions,flush=True)

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("movie",type=Path)
    movie=ap.parse_args().movie
    for held in (True,False):run(movie,held)
