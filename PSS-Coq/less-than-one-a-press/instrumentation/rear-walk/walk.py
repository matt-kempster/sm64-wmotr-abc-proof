"""JP controller-only screen of the last walk and C-up timing after floor 982."""
import argparse
from collections import Counter
from ctypes import c_float
from math import sqrt
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
S = runpy.run_path(str(HERE.parent/"air-1044/starts.py"))
E, ENTRY, N = (S[k] for k in ("E","ENTRY","N"))
WALK = 0x4000440


def wrap(a):
    return (a+32768)%65536-32768


def f(x):
    return c_float(x).value


def sticks(g):
    # One stick per intended angle. Retain the lower four table bits.
    table = [g.read(f"gArctanTable[{i}]") for i in range(1025)]
    def axis(x):
        return x-6 if x>=8 else x+6 if x<=-8 else 0
    result = {}
    for x in range(-128,128):
        for y in range(-128,128):
            u,v = axis(x),-axis(y)
            length = f(sqrt(u*u+v*v))
            if not length:
                continue
            if length>64:
                k = f(64/length)
                u,v = f(u*k),f(v*k)
            a,b = abs(u),abs(v)
            val = table[int(f(f(min(a,b)/max(a,b))*1024+.5))]
            if a>b:
                val = 16384-val
            if v<0:
                val = 32768-val
            result.setdefault(wrap(val if u>=0 else -val),(x,y))
    return result


def run(movie,out):
    g,floors = S["start"](movie,True)
    stick = sticks(g)
    print("distinct nonzero intended angles",len(stick),flush=True)
    def read(k):
        return g.read("gMarioState."+k)
    def tick(p=N):
        S["tick"](g,p,True)

    first = g.save_state()
    fast = S["paths"]()["fast44"]
    dest = out.open("w")
    for label,path in [("west",fast[:41]),("east",fast[:22]+[(0,74,-82),(0,86,-69),(0,99,-48),(0,53,-104)])]:
        g.load_state(first)
        for p in path[:22]:
            tick(p)
        for j in range(22,len(path)+1):
            n = 3585+j
            if read("action") not in (E["LAND"],WALK):
                break
            if label=="east" and j==22:
                tick(path[j])
                continue
            save = g.save_state()
            cam,face = read("area.camera.yaw"),read("faceAngle[1]")
            trials = {}
            for a,xy in stick.items():
                delta = wrap(a+cam-face)
                h = wrap(face+min(2048,max(-2048,delta)))
                trials.setdefault(h,xy)
            status = Counter()
            reached = []
            for h,(x,y) in trials.items():
                g.load_state(save)
                tick((8,x,y))
                if read("action")!=WALK or read("faceAngle[1]")!=h:
                    status["other"] += 1
                    continue
                sidle = read("actionState")
                tick((0,0,-120))
                a = read("faceAngle[1]")
                if read("action")!=E["DECEL"] or abs(read("forwardVel"))<310:
                    status["early"] += 1
                    continue
                status["exit"] += 1
                if a:
                    status["angle"] += 1
                for t in range(n+1,n+27):
                    if read("action")!=E["DECEL"] or abs(read("forwardVel"))<310:
                        break
                    px,py,pz = read("pos")
                    if pz<=4067:
                        if -6869<=px<=-5845 and py>-4600:
                            final = read("faceAngle[1]")
                            v = read("forwardVel")
                            reached.append((abs(v),final,x,y))
                            print(label,n,x,y,h,sidle,a,t,px,py,pz,v,final,floors[read("floor")],file=dest)
                        break
                    tick()
            dest.flush()
            print(label,n,len(trials),dict(status),len(reached),
                  sum(r[1]!=0 for r in reached),max(reached,default=None),flush=True)
            g.load_state(save)
            if j<len(path):
                tick(path[j])
    dest.close()


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("out",type=Path)
    args = ap.parse_args()
    run(args.movie,args.out)
