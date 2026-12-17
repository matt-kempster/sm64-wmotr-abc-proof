"""JP controller tests aiming at 1041/1045 while avoiding 1014."""
from pathlib import Path
import argparse
from random import Random
import runpy

D=Path(__file__).resolve().parent
A=runpy.run_path(str(D.parent/"bypass-1192/angled-downhill.py"))
S=A["S"]
MOVE=(0,0,-120)
TRIALS=(
    ("side",0,3621,-29,-76,-37,-77),
    ("inner",0,3621,-66,-60,-48,-107),
    ("positive",2,3603,0,0,-43,-125),
    ("east",0,3602,-80,127,-31,-78),
    ("outer",0,3602,72,-31,-36,-118),
    ("side",0,3603,46,113,-26,-54),
)

def generate(movie, out):
    g,floors=S["start"](movie,True)
    base=g.save_state()
    rng=Random(10451041)
    seen=set()
    def read(k):
        return g.read("gMarioState."+k)
    with out.open("w") as f:
        for t,(name,camera,j,x,y,u,v) in enumerate(TRIALS):
            path=A["prefix"](name,camera,3626)
            if t==2:
                x,y=path[j-3585][1:]
            g.load_state(base)
            for p in path[:j-3585]: S["tick"](g,p)
            cp=g.save_state()
            def change(a,d):
                return max(-128,min(127,a+rng.randint(-d,d)))
            for i in range(210):
                g.load_state(cp)
                d=(6,17,50)[i%3]
                q=(change(x,d),change(y,d))
                S["tick"](g,(path[j-3585][0],*q))
                for p in path[j-3584:]: S["tick"](g,p)
                wp=g.save_state()
                for du,dv in [(0,k) for k in range(-7,8)]+[(k,0) for k in (-2,-1,1,2)]:
                    g.load_state(wp)
                    a,b=u+du,max(-128,min(127,v+dv))
                    S["tick"](g,(8,a,b))
                    S["tick"](g,MOVE)
                    if read("action")!=S["E"]["DECEL"] or read("forwardVel")>-340: continue
                    k=(*read("pos"),read("forwardVel"),read("faceAngle[1]"),floors[read("floor")])
                    if k in seen:continue
                    seen.add(k)
                    print(len(seen),name+str(camera),j,*q,a,b,3627,*k,file=f)
            print(t,len(seen),flush=True)

# Label, template, camera button at 3604, changed stick sample, stick,
# C-up stick on 3626, completed sample just before/at the requested turn.
CASES=(
    ("close","side",0,3603,(90,112),(-26,-54),3721,1041),
    ("fast","positive",2,3603,(-30,-128),(-43,-125),3693,1045),
    ("angle","positive",2,3603,(-17,-128),(-43,-125),3772,1045),
    ("four","side",0,3621,(-29,-76),(-37,-77),3733,1041),
    ("inner","inner",0,3621,(-66,-60),(-48,-107),3721,1041),
    ("in-fast","fast44",0,3621,(-112,-78),(-27,-69),3694,1187),
    ("in-near","side",0,3602,(-56,25),(-37,-77),3729,1187),
    ("in-angle","short",0,3625,(-54,-107),(-77,-36),3730,1187),
    ("in-both","east",0,3621,(-21,-51),(-31,-76),3696,1187),
    ("nearby","near44",0,3603,(80,95),(-32,-66),3702,None),
    ("vector","east",1,3626,(-31,-57),(-31,-57),3717,None),
    ("magnitude","quick",0,3607,(-24,-115),(-24,-115),3675,None),
    ("negative","west",0,3611,(-46,-118),(-46,-118),3675,None),
)


def replay(movie, held):
    g,floors=S["start"](movie,held)
    base=g.save_state()
    result={}
    def r(k):
        return g.read("gMarioState."+k)
    def tick(p):
        S["tick"](g,p,held)
    for label,name,cam,j,stick,up,k,w in CASES:
        if name=="west":
            pads=S["paths"]()["fast44"][:22]+[(0,x,y) for x,y in (
                (-114,-120),(-123,-107),(-128,-92),(-124,-73))]
        elif name=="quick":
            pads=S["paths"]()["quick"][:-2]
        else:
            pads=A["prefix"](name,cam,3626)
        pads.extend([(8,*up),MOVE])
        pads[j-3585]=(pads[j-3585][0],*stick)
        g.load_state(base)
        trial=[]
        turns=[]
        for n in range(3585,k+6):
            v=r("forwardVel")
            tick(pads[n-3585] if n-3585<len(pads) else S["N"])
            walls=tuple(p["surface"]+683 for p in S["ENTRY"]["pushes"](g))
            if n<=k+int(w==1187):
                assert 1014 not in walls, (label,n)
            sample=(n,*r("pos"),r("forwardVel"),r("faceAngle[1]"),r("action"),floors.get(r("floor")),walls)
            trial.append(sample)
            if n>3627 and v*r("forwardVel")<0:
                turns.append((n,walls[-1]))
            if w and n==k+int(w==1187):
                assert walls[-1]==w and v*r("forwardVel")<0, (label,sample)
            if n==k:
                assert (r("forwardVel")>0)==(label=='magnitude')
            if n==k or n==k+1 and w==1187 or (w!=1187 and n>k and v*r("forwardVel")<0):
                print(label,held,sample,flush=True)
        result[label]=trial
        if held:
            print("turns",label,turns)
    return result


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--generate",type=Path)
    args=ap.parse_args()
    if args.generate:
        generate(args.movie,args.generate)
    else:
        on=replay(args.movie,True)
        off=replay(args.movie,False)
        assert on==off
        print("matched histories",len(on))
