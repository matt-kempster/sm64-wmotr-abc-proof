"""JP controller-only takeoffs outside 1190/1191, with no ground pound.

Run from the workspace root with the guide's Wafel Python and movie.
The separate static direction check is conditional and outside Rocq.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import runpy

HERE=Path(__file__).resolve().parent
S=runpy.run_path(str(HERE.parent/"air-1044/starts.py"))
R=runpy.run_path(str(HERE.parent/"bend-1802/reverse.py"))
B=0x4000
AIR,DIVE,KB=0x0100088C,0x0188088A,0x010208B0
LIMIT=Q("-6268.01")
OUTER={973,974,975,976}
ROUTES={
    "fast":(3699,2,288.17291259765625,19405,[1687.5523681640625,-2281.908935546875,-6269.68115234375]),
    "reverse":(3700,4,-279.95135498046875,-9205,[1692.4041748046875,-2279.989013671875,-6271.50634765625]),
    "seam":(3712,2,273.32135009765625,23351,[1698.703125,-2278.97607421875,-6268.02880859375]),
}


def controls():
    fast=S["ENTRY"]["controls"](HERE.parent/"into-1042/inputs.csv",3585)["fast42"]
    seam=fast.copy()
    fast[17:19]=[(0,-15,-84),(0,-27,29)]
    fast[3623-3585]=(16,*fast[3623-3585][1:])
    fast[41]=(8,-8,-94)
    seam[17:19]=[(0,80,-41),(0,-13,61)]
    seam[41]=(8,-21,-73)
    reverse=S["paths"]()["close"]
    reverse[3621-3585]=(0,-85,34)
    reverse[41]=(8,-38,-87)
    return dict(fast=fast,reverse=reverse,seam=seam)


def direction():
    # Within this quadrant, every candidate wall pushes away from 1033.
    # Same projection/plane tolerances as bend-1802. Both air query heights
    # and both pre-movement heights fit the tested Y interval.
    quadrant=(1685,8192,-8192,LIMIT)
    ids={i for i in R["WALLS"] if R["contact_box"](quadrant,i,(-8191,-2080))}
    assert ids==OUTER
    for i in ids:
        (a,b,c,d),_=R["WALLS"][i]
        assert a>0 and c<0 and b==0
    mesh=runpy.run_path(str(HERE.parent/"into-1185/budget.py"))["read"](R["PRIOR"]["dump"])
    candidates={i for i,((a,b,c,d),vs) in mesh.items() if b and max(v[0] for v in vs)>=1685
                and min(v[2] for v in vs)<=-6268}
    assert candidates=={683,692,1165,1176,1177,1652,1653,1797,1798}
    assert max(v[0] for v in mesh[1033][1])==993
    assert min(v[1] for v in mesh[1033][1])==-2357
    # For every projected candidate floor above the death plane, Y on
    # the part with X>=1685 is above -2190 (including integer queries).
    for i in candidates-{1652,1653,683,692}:
        (a,b,c,d),vs=mesh[i]
        assert b>0
        lo=min(-(a*x+c*z+d)/b for x,z in product(
            (1685,max(v[0] for v in vs)), (min(v[2] for v in vs),-6268)))
        assert lo>-2190, (i,float(lo))

    # In freefall at the original facing, including a backwards dive
    # before any knockback, allow 3.86 speed loss per update, 15 once
    # on a backwards dive, 10 sideways and 0.01 error per quarter.
    # Require ordinary gravity starting at 0 and costing 4 per update,
    # no other state transition, displacement, dynamic collider or wind.
    # A boundary stop, knockback or positive-speed dive ends this check.
    for name,(_,_,speed,yaw,(x,y,z)) in ROUTES.items():
        assert x>=1685 and z<=LIMIT and y<=-2278
        assert y-2*10*9 < -2357-78-1
        dx,dz=R["PRIOR"]["dyaw"](yaw,1 if speed>0 else -1)
        s=Q(abs(speed))-10*Q("3.86")-15
        assert s*Q(dx)-10>150 and s*Q(dz)+10 < -50
        print(name,"minimum X velocity",float(s*Q(dx)-10),"maximum Z velocity",float(s*Q(dz)+10))


def verify(movie,held):
    g,floors=S["start"](movie,held)
    cp=g.save_state()
    read=lambda k:g.read("gMarioState."+k)
    def step(pad=S["N"]):
        S["tick"](g,pad,held)
        assert not S["ENTRY"]["pair"](g)
        return tuple(w["surface"]+683 for w in S["ENTRY"]["pushes"](g))
    trace=[]
    for name,pads in controls().items():
        last,q,v,a,pt=ROUTES[name]
        g.load_state(cp)
        for n in range(3585,last+1):
            walls=step(pads[n-3585] if n<3585+len(pads) else S["N"])
            if 3627<=n<last:
                assert read("action")==S["E"]["DECEL"]
        assert sum(e["type"]=="FLT_BEGIN_MOVEMENT_STEP" for e in g.frame_log())==q
        assert set(walls)==({1191} if name=="fast" else {1190,1191})
        assert read("action")==AIR and floors[read("floor")]==1653
        assert read("pos")==pt and read("forwardVel")==v and read("faceAngle[1]")==a
        print(name,last,pt,v,a,walls,read("vel"))
        start=g.save_state()
        counts=Counter()
        for delay,x,z in product(range(11),(-128,-96,-64,-32,0,32,64,96,127),
                                (-128,-96,-64,-32,0,32,64,96,127)):
            g.load_state(start)
            for j in range(1,11):
                w=step((B if j==delay else 0,x,z))
                action=read("action")
                p=read("pos")
                assert p[0]>=pt[0] and floors.get(read("floor"))!=1033
                assert set(w)<=OUTER
                if j==1:
                    counts[action]+=1
                if name=="reverse" and delay==1 and j in (1,2):
                    assert action==KB
                    if j==2:
                        assert read("forwardVel")==-16 and read("vel[0]")>0
                    if not x and not z:
                        print("Immediate B",j,p,read("vel"),read("forwardVel"))
                trace.append((action,*p,*read("vel"),read("forwardVel"),w))
        print(name,"first actions",counts)
    return trace


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    args=ap.parse_args()
    direction()
    up=verify(args.movie,False)
    assert up==verify(args.movie,True)
    print("Matching ten-update observations per A history",len(up))
