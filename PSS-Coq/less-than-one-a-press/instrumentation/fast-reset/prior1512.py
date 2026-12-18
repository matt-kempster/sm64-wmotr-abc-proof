"""Check a local obstruction for the exact assisted state on floor 1512.

Use the assumptions of before-1190/reverse.py. This is a finite calculation
outside Rocq. It concerns six ordinary deceleration quarters only.
"""
from fractions import Fraction as F
from pathlib import Path
import runpy

PRE = runpy.run_path(str(Path(__file__).resolve().parent.parent / "exit-1186/prior1630.py"))
R, P = PRE["R"], PRE["P"]
SPEED, YAW = 320.6427001953125, -20696


def probes(box,q,yaw=YAW,sign=1):
    return list(PRE["probes"](box,yaw,sign,q,SPEED,SPEED))


def reject(q,r,w,b):
    # q counts quarters still to go. Test the LAST contact of any kind.
    assert (q,r) in ((4,50),(5,24),(5,50)) and w==(1185,1186)
    offset=60 if r==50 else 30
    lo,hi=b[4]-offset-F(1,10),b[5]-offset+F(1,10)
    if q==4:
        # A pre-movement upper query is first. Its input probes one
        # integer column on the preceding grounded quarter.
        x,X,z,Z=map(int,b[:4])
        assert x==X and z==Z
        fid,y=R["floor"]((x,z))
        assert fid==1180 and y>hi
        print("pre-movement",fid,y,"required",float(lo),float(hi))
    centers=[b[:4]]
    if r==50:
        # The last upper hit might follow a lower hit in that quarter.
        centers.extend(p[:4] for _,_,p in R["last_queries"](b[:4],(24,)))
    # Quarter three cannot turn. On quarter four allow both a turn on
    # either triangle (same normal) and the unchanged motion.
    options=[(YAW,1)]
    if q==4:
        assert all(P["incoming"](wall,YAW)==-11420 for wall in w)
        options.append((-11420,-1))
    heights={height for center in centers for yaw,sign in options
             for _,height,_ in probes(center,q,yaw,sign)}
    assert heights and all(h<lo or h>hi for h in heights)
    print("quarter",q,r,w,"required",float(lo),float(hi),"tested",sorted(heights))


def check():
    x,z=map(F,(1828.857177734375,-4838.2724609375))
    box=x,x,z,z
    # The target is an end-of-update position, before any next-frame push.
    for q in range(6):
        hits=list(R["last_queries"](box))
        assert [r for r,_,_ in hits]=={4:[50],5:[24,50]}.get(q,[])
        for r,w,b in hits:reject(q,r,w,b)
        prior=probes(box,q)
        xs,Xs,zs,Zs=zip(*(b for _,_,b in prior))
        box=min(xs),max(Xs),min(zs),max(Zs)
        ids={i for i,_,_ in prior}
        lo,hi=min(h for _,h,_ in prior),max(h for _,h,_ in prior)
        print(q+1,ids,tuple(map(float,box)),lo,hi)
        if q==4:
            assert ids=={1621}
            deck=hi
        if q==5:
            assert ids=={1180} and lo>R["f32"](deck+100)
            print("minimum drop",lo-deck)


if __name__=="__main__":
    check()
