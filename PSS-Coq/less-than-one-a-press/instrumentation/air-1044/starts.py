"""Sample departures from the floor 982 charge using controller input in JP."""
import argparse
from pathlib import Path
from random import Random
import runpy

HERE = Path(__file__).resolve().parent
B = runpy.run_path(str(HERE.parent/"bend-1802/verify.py"))
E,ENTRY,A = (B[k] for k in ("E","ENTRY","A"))
N = (0,0,0)


def paths():
    routes = B["controls"]()
    routes.update(ENTRY["controls"](HERE.parent/"into-1044/inputs.csv",3585))
    routes.update(ENTRY["controls"](HERE.parent/"early-east/inputs.csv",3585))
    routes.update(runpy.run_path(str(HERE.parent/"into-1185/verify.py"))["sequences"]())
    return routes


def start(movie,held):
    g = E["STAGE"]["enter_slide"](held)
    for n,pad in E["inputs"](E["pads"](movie)[:3584],held):
        E["advance"](g,held,pad)
    assert n==3584 and g.read("gMarioState.forwardVel")==E["PEAK"]
    floors = {g.address(f"sSurfacePool[{i}]"):683+i+sum(i>=c for c in (968,970,972,974,1094))
              for i in range(1126)}
    return g,floors


def tick(g,pad=N,held=True):
    b,x,y=pad
    assert not b&A
    E["advance"](g,held,(b|(A if held else 0),x,y))


def generate(movie,out,reps):
    g,floors=start(movie,True)
    base = g.save_state()
    rng = Random(8881044)
    read = lambda k:g.read("gMarioState."+k)
    seen=set()
    with out.open('w') as f:
        for name,pads in paths().items():
            assert pads[-2][0]==8
            g.load_state(base)
            branches = {}
            for j,pad in enumerate(pads):
                if j in (17,18,len(pads)-2,len(pads)-3,len(pads)-4,len(pads)-7):
                    branches[j] = g.save_state()
                tick(g,pad)
            first=len(seen)
            for i in range(reps):
                j = rng.choice(list(branches))
                g.load_state(branches[j])
                def stick():
                    return rng.randrange(-128,128),rng.randrange(-128,128)
                x,y=stick()
                u,v=stick() if i%3 else pads[-2][1:]
                if j==len(pads)-2:
                    u,v=x,y
                for t in range(j,len(pads)):
                    b,a,c=pads[t]
                    if t==j:
                        a,c=x,y
                    if t==len(pads)-2:
                        a,c=u,v
                    tick(g,(b,a,c))
                if read("action")!=E["DECEL"] or abs(read("forwardVel"))<330:
                    continue
                key = (*read('pos'),read('forwardVel'),read('faceAngle[1]'),floors[read('floor')])
                if key in seen:
                    continue
                seen.add(key)
                print(len(seen),name,j+3585,x,y,u,v,3584+len(pads),*key,file=f)
            f.flush()
            print(name,len(seen)-first,len(seen),flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    parser.add_argument("out",type=Path)
    parser.add_argument("--reps",type=int,default=6500)
    args=parser.parse_args()
    generate(args.movie,args.out,args.reps)
