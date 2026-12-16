"""Controller-only 1507 arrivals selected by road.cpp. Center after the template."""
import argparse
from pathlib import Path
import runpy

S = runpy.run_path(str(Path(__file__).resolve().parents[1]/"air-1044/starts.py"))
CASES = [
    # Start ID, template, changed sample, stick, C-up stick, observation, speed and yaw
    (17,"via1136",3602,86,95,-10,-51,3677,-307.7069396972656,-24158),
    (40,"via1136",3603,100,41,62,-78,3679,-308.9427185058594,20476),
    (2151,"via1136",3603,-12,-127,62,-78,3674,-316.2137145996094,-24158),
    (9886,"east",3626,-26,-80,-26,-80,3724,-263.5299377441406,-12087),
    (29163,"bypass",3603,124,-34,-1,20,3729,-258.2450256347656,-17246),
]


def replay(movie,held):
    g,floors = S["start"](movie,held)
    base = g.save_state()

    def r(k):
        return g.read("gMarioState."+k)

    for i,name,n,x,y,u,v,target,speed,yaw in CASES:
        g.load_state(base)
        pads = list(S["paths"]()[name])
        pads[n-3585] = (pads[n-3585][0],x,y)
        pads[-2] = (8,u,v)
        turns=[]
        for k in range(3585,target+25):
            s = r("forwardVel")
            S["tick"](g,pads[k-3585] if k-3585<len(pads) else S["N"],held)
            assert not S["ENTRY"]["pair"](g)
            if k>=target-14 and r("forwardVel")*s<0:
                turns.append((k,[p["surface"]+683 for p in S["ENTRY"]["pushes"](g)][-1]))
            if i==40 and 3672<=k<=3683:
                print("late",k,*r("pos"),r("forwardVel"),r("faceAngle[1]"),*r("vel"),
                      [p["surface"]+683 for p in S["ENTRY"]["pushes"](g)])
            if k==target:
                print(held,i,k,*r("pos"),r("forwardVel"),r("faceAngle[1]"),*r("vel"))
                assert r("action")==S["E"]["DECEL"] and floors[r("floor")]==1507
                assert r("forwardVel")==speed and r("faceAngle[1]")==yaw
        print(i,turns)


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    args = ap.parse_args()
    for held in (True,False):
        replay(args.movie,held)
