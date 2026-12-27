"""JP stick sweep from the 1040 landing. See departure1040.md."""
from pathlib import Path
import sys,struct
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parent))
from carry544 import step,aim,prefix,LINE,tick,check_a,show
from rory_arch_sticks import AIR

PASS=[[-78,97],[-62,74],[-77,99],[-70,90],[-89,109],[-76,92],[-20,116],[-22,120],[-21,126],[-17,127],[-12,127],[-10,113],[-11,123],[-3,125],[-2,120],[0,121],[0,119],[8,114],[7,127],[7,121],[7,121],[16,117],[-7,121],[12,126],[19,119]]
def bits(v):
    return struct.unpack(">I",struct.pack(">f",v))[0]

def setup(movie,held,route):
    g,s=prefix(movie,held,-18,-6)
    for n in range(521,546):
        cmd=(LINE[n-521] if n<=524 else
             aim(g,8192 if n<=529 else 0) if route is None else (0,*route[n-525]))
        p=step(g,s,cmd,held)
        if n==524:
            assert abs(p["speed"]-118.478394)<.00001 and p["floor"]==1584
    assert p["floor"]==1040 and p["action"]=="butt slide"
    keys="slideVelX slideVelZ forwardVel slideYaw faceAngle[1] area.camera.yaw".split()
    vals=[g.read("gMarioState."+k) for k in keys]
    print("fixed",held,show(p),vals,[bits(v) for v in vals[:3]],flush=True)
    return g,s,vals

def sweep(movie,held,route):
    g,s,vals=setup(movie,held,route)
    root=g.save_state()
    results={}
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(root)
            tick(g,(0,x,y),held)
            check_a(g,held)
            assert g.read("gMarioState.action")==AIR
            v=g.read("gMarioState.forwardVel")
            yaw=g.read("gMarioState.faceAngle[1]")
            b=((g.read("gMarioState.intendedYaw")-vals[3])%65536)//16
            results[x,y]=(v,yaw,b)
    best=max(v for v,yaw,b in results.values())
    tops=[(k,q) for k,q in results.items() if q[0]==best]
    print("max",held,best,bits(best),len(tops),tops[:14],flush=True)
    for sign in (1,-1):
        v,yaw,b=max(results.values(),key=lambda p:(p[1]*sign,p[0]))
        print("turn",yaw,v,bits(v),b,next(k for k,r in results.items() if r==(v,yaw,b)),flush=True)
    return results

FAST=[[-70,101],[-65,105],[-60,108],[-46,114],[-43,115],[-48,113],[-41,116],[-36,117],[-31,118],[-25,119],[-21,120],[-15,121],[-10,121],[-38,116],[-16,121],[-14,121],[-16,121],[7,121],[7,121],[7,121],[7,121],[20,120]]
def replay(movie,route,stick,expected):
    for held in (True,False):
        g,s,_=setup(movie,held,route)
        line=[]
        for i in range(546,550):
            cmd=(0,*stick) if i==546 else (0,0,121)
            p=step(g,s,cmd,held)
            assert p["action"]=="butt slide air" and not p["pushes"]
            if i==546:assert bits(p["speed"])==expected
            if i==549:assert p["floor"]==1509
            line.append((show(p),p["vx"],p["vz"]))
            if held:print("direct",i,cmd,bits(p["speed"]),line[-1])
        if held:saved=line
        else:assert saved==line

def steering(movie,held):
    g,s,_=setup(movie,held,FAST)
    q=step(g,s,(0,15,80),held)
    root=g.save_state()
    results=[]
    best={}
    counts=Counter()
    for d in range(-16384,16385,512):
        for length in range(1,13):
            g.load_state(root)
            path=[]
            tags=set()
            for i in range(547,581):
                cmd=aim(g,d if i<547+length else 0)
                path.append(cmd)
                q=step(g,s,cmd,held)
                if not q:break
                tags.update(set(q["events"])&{"pair","box","child","pickup"})
                if q["action"]=="freefall":tags.add("freefall")
                if i==549 and q["floor"]==1509:tags.add("1509")
                if i==549 and length==3 and d in (-16384,0,16384):
                    print("angle",d,path,show(q),q["vx"],q["vz"])
                if i in (549,558,559) and q["speed"]>best.get(i,(-1,))[0]:
                    best[i]=(q["speed"],d,length,show(q),path[:])
                if q["y"] < -3600:break
            counts.update(tags)
    print("steering",held,counts,flush=True)
    for i,t in best.items():print(i,t[:4])
    return counts,best

if __name__=="__main__":
    movie=Path(sys.argv[1])
    if "replay" in sys.argv:
        replay(movie,FAST,(15,80),1123304912)
        replay(movie,PASS,(13,70),1123212401)
        replay(movie,None,(18,121),1123152458)
        sys.exit(0)
    if "steering" in sys.argv:
        a=steering(movie,True)
        assert a==steering(movie,False)
        sys.exit(0)
    for route in (FAST,PASS,None):
        a=sweep(movie,True,route)
        assert a==sweep(movie,False,route)
