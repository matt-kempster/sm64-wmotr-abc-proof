"""JP controller-only replays for turns after 1190 or 1191."""
import argparse
from pathlib import Path
from random import Random
import runpy

HERE = Path(__file__).resolve().parent
C = runpy.run_path(str(HERE/"charge-downhill.py"))
A = runpy.run_path(str(HERE/"angled-downhill.py"))
S, N = A["S"], A["N"]


def refine(movie,out):
    """Sample the approach to the close 1038 push on air-1044 start 18064."""
    g,ids = S["start"](movie,True)
    r = lambda k:g.read("gMarioState."+k)
    rng = Random(180641038)
    pads = A["prefix"]("short",0,3626)
    for p in pads[:17]:
        S["tick"](g,p)
    cp = g.save_state()
    seen = set()
    with out.open("w") as f:
        for trial in range(350):
            g.load_state(cp)
            x,y = (rng.randrange(10,70) for _ in range(2))
            S["tick"](g,pads[17])
            S["tick"](g,(0,x,y))
            for p in pads[19:]:
                S["tick"](g,p)
            before = g.save_state()
            for dy in range(-4,5):
                u,v = -23,-77+dy
                g.load_state(before)
                S["tick"](g,(8,u,v))
                S["tick"](g,A["MOVE"])
                if r("action")!=S["E"]["DECEL"] or abs(r("forwardVel"))<310:
                    continue
                key=(*r("pos"),r("forwardVel"),r("faceAngle[1]"),ids[r("floor")])
                if key not in seen:
                    seen.add(key)
                    print(len(seen),"short",3603,x,y,u,v,3627,*key,file=f)
    print(len(seen),"refined starts")


def replay(movie,held,early):
    if early:
        g=C["early"](movie,held)
        start=3583
        cases=[
            ("early1190",C["pads"](-20,-128,83,62,-78,27,85,110),
             3677,-308.9853210449219,20476,[(3677,1190),(3689,1201),(3693,1014)]),
            ("early1191",C["pads"](-25,92,42,-97,111,26,99,-45),
             3677,-308.5563659667969,29856,[(3677,1191)]),
        ]
    else:
        g,_=S["start"](movie,held)
        start=3585
        def short(k,x,y,u,v,cam):
            path=A["prefix"]("short",cam,3626)
            path[k-3585]=(0,x,y)
            return path+[(8,u,v),A["MOVE"]]
        cases=[
            ("close",short(3603,40,27,-23,-77,0),3690,295.64654541015625,-6678,
             [(3690,1190),(3693,1042),(3696,1189),(3699,1042),(3702,1189),(3706,1038)]),
            ("fall",short(3602,3,-22,-41,-113,1),3704,282.6943664550781,-8670,
             [(3704,1190),(3707,1037),(3710,1190)]),
            ("turn",short(3603,127,-40,-41,-114,1),3691,-295.16180419921875,30008,
             [(3691,1191),(3695,1042),(3698,1188),(3701,1041)]),
        ]
    base=g.save_state()
    r=lambda k:g.read("gMarioState."+k)
    rows=[]
    for name,pads,t0,speed,yaw,expected in cases:
        print(name,"inherited A",held)
        g.load_state(base)
        turns=[]
        for k in range(start,t0+25):
            prev=r("forwardVel")
            S["tick"](g,pads[k-start] if k-start<len(pads) else N,held)
            assert not S["ENTRY"]["pair"](g)
            if k<t0:
                continue
            pushes=S["ENTRY"]["pushes"](g)
            walls=[w["surface"]+683 for w in pushes]
            s,a=r("forwardVel"),r("faceAngle[1]")
            pos=r("pos")
            rows.append((name,k,pos,s,a,r("action"),walls))
            if k==t0:
                assert (s,a)==(speed,yaw)
            if prev*s<0 and walls:
                turns.append((k,walls[-1]))
                print("turn",k,walls[-1],pos,s,a)
            if k==3681 and early:
                print("first later pushes",k,walls,s,pos)
                assert walls[-1]==(1035 if name=="early1190" else 1041)
            if name=="early1191" and k==3690:
                assert r("action")==S["E"]["AIR"] and s==-295.5563659667969
                print("freefall",k,pos,s,a)
            if name=="close" and k==3706:
                assert walls==[1038]*5
                assert pushes[0]["from"][::2]==[928.904052734375,-5603.14599609375]
                assert pushes[0]["to"][::2]==[972.14990234375,-5682.3515625]
                q=0
                for event in g.frame_log():
                    if event["type"]=="FLT_BEGIN_MOVEMENT_STEP":
                        q+=1
                    if event["type"]=="FLT_WALL_PUSH":
                        break
                assert q==2
                print("quarter",q,pushes[0])
            if name=="fall" and k==3714:
                assert r("action")==S["E"]["AIR"] and not walls
                assert pos[::2]==[933.925048828125,-5589.24365234375]
                print("freefall",k,pos,s,a)
            if name=="fall" and k==3715:
                assert walls==[903]
        assert turns[:len(expected)]==expected
    return rows


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--refine",type=Path)
    args=ap.parse_args()
    if args.refine:
        refine(args.movie,args.refine)
    else:
        observed=[replay(args.movie,True,e) for e in (True,False)]
        assert observed==[replay(args.movie,False,e) for e in (True,False)]
