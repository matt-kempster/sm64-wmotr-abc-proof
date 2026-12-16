"""Generate nonzero-yaw starts after C-up and replay selected JP controller routes."""
import argparse
from ctypes import c_float
from pathlib import Path
from random import Random
import runpy

HERE = Path(__file__).resolve().parent
S = runpy.run_path(str(HERE.parent/"air-1044/starts.py"))
EAST = runpy.run_path(str(HERE.parent/"rear-walk/alternatives.py"))["EAST"]
N = S["N"]
MOVE = (0,0,-120)
PATHS = S["paths"]()
PATHS["mirror"] = PATHS["fast44"][:25] + [(0,*a) for a in EAST]


def prefix(name, camera, t):
    pads = PATHS[name][:t-3585]
    if camera:
        pads[19] = (camera,*pads[19][1:])
    return pads


def generate(movie,out):
    g,floors=S["start"](movie,True)
    base = g.save_state()
    rng = Random(11921038)
    seen = set()
    r = lambda k:g.read("gMarioState."+k)
    with out.open("w") as f:
        for name in ("fast44","east","short","positive","mirror"):
            for camera in (0,1,2):
                t = 3633 if name=="mirror" else 3626
                g.load_state(base)
                for pad in prefix(name,camera,t):
                    S["tick"](g,pad)
                before = g.save_state()
                first = len(seen)
                for i in range(480):
                    if name=="mirror":
                        x,y=rng.randrange(8,104),rng.randrange(-128,-12)
                    else:
                        y=rng.randrange(-128,-40)
                        x=round((y+6)*rng.uniform(.13,.64))-6
                    g.load_state(before)
                    S["tick"](g,(8,x,y))
                    S["tick"](g,MOVE)
                    pos,s,a = r("pos"),r("forwardVel"),r("faceAngle[1]")
                    if r("action")!=S["E"]["DECEL"] or s>-330 or not a or pos[2]>4067:
                        continue
                    key = (*pos,s,a,floors[r("floor")])
                    if key in seen:continue
                    seen.add(key)
                    print(len(seen),name,t,x,y,camera,0,t+1,*key,file=f)
                print(name,camera,len(seen)-first,flush=True)


def refine(movie,out):
    # Vary the sticks at 3602 or 3603 and C-up near the two approaches.
    # Emit the same columns as starts.py. The name ends in the camera bit.
    g,floors = S["start"](movie,True)
    base = g.save_state()
    seen = set()
    r = lambda k:g.read("gMarioState."+k)
    groups = (
        (11921038,(("short",1,(-41,-114)),("east",2,(-20,-81)),("east",0,(-33,-125)))),
        (10381192,(("east",0,(-50,-100)),("short",0,(-57,-112)),("fast44",0,(-60,-120)))),
        (10381191,(("east",0,(-50,-98)),)),
    )
    with out.open("w") as f:
        for seed,cases in groups:
            rng = Random(seed)
            tight = seed==10381191
            shifts = ((0,0),(-1,-2),(1,2)) if tight else (
                (0,0),(0,1),(0,-1),(0,-2),(0,2),(-1,0),(1,0))
            for name,camera,stick in cases:
                g.load_state(base)
                pads = prefix(name,camera,3626)
                for pad in pads[:17]:
                    S["tick"](g,pad)
                cp = g.save_state()
                for trial in range(580 if tight else 180):
                    g.load_state(cp)
                    new = pads[17:].copy()
                    n = 1 if tight else trial%2
                    x,y = (79,-32) if tight else new[n][1:]
                    d = ((4,12,27) if tight else (5,36,120))[trial%3]
                    def shift(a):
                        return max(-128,min(127,a+rng.randrange(-d,d+1)))
                    u,v = shift(x),shift(y)
                    new[n] = (0,u,v)
                    for pad in new:
                        S["tick"](g,pad)
                    before = g.save_state()
                    for dx,dy in shifts:
                        g.load_state(before)
                        x,y = stick[0]+dx,stick[1]+dy
                        S["tick"](g,(8,x,y))
                        S["tick"](g,MOVE)
                        pos,s,a = r("pos"),r("forwardVel"),r("faceAngle[1]")
                        if r("action")!=S["E"]["DECEL"] or s>-330 or not a or pos[2]>4067:
                            continue
                        key = (*pos,s,a,floors[r("floor")])
                        if key in seen:
                            continue
                        seen.add(key)
                        print(len(seen),name+str(camera),3602+n,x,y,u,v,3627,*key,file=f)
                print(name,camera,len(seen),flush=True)


# Path, camera button at 3604, earlier stick, C-up stick, observation, expected
# entering motion, last turns and XZ at the end of that update.
CASES = (
    ("short",1,3603,90,-75,-41,-113,3714,273.75372314453125,-12112,
     [1018,1198,1027,1194,1038,1190,1037,1190],(934.1474609375,-5588.46728515625)),
    ("east",0,3603,77,-31,-50,-98,3710,-278.00469970703125,26760,
     [1035,1192,1038,1191],(965.02197265625,-5558.43798828125)),
    ("positive",0,3621,-33,-97,-66,58,3721,-268.6604919433594,19889,
     [1192,1038,1191,1037,1190,1042,1190],(897.15478515625,-5723.29833984375)),
    ("fast44",0,3624,-70,-6,-51,-101,3721,-268.88385009765625,19870,
     [1192,1038,1191,1037,1190,1042,1190],(874.893798828125,-5735.4521484375)),
)


def replay(movie,held):
    g,ids = S["start"](movie,held)
    base = g.save_state()
    r = lambda k:g.read("gMarioState."+k)
    f = lambda v:c_float(v).value
    for name,camera,k0,u,v,x,y,last,speed,yaw,tail,end in CASES:
        g.load_state(base)
        fall = name in ("east","short")
        pads = prefix(name,camera,3626)+[(8,x,y),MOVE if fall else PATHS[name][-1]]
        pads[k0-3585] = (0,u,v)
        turns = []
        seen1192 = False
        for k in range(3585,last+17):
            prev = r("forwardVel")
            if k==last:
                assert (prev,r("faceAngle[1]"))==(speed,yaw)
                assert [w for _,w in turns[-len(tail):]]==tail
                assert seen1192==(name!="short")
                h = r("floor.normal.y")
                a,_,b = r("pos")
                print("prior",a,b,ids[r("floor")],prev,yaw,turns)
            S["tick"](g,pads[k-3585] if k-3585<len(pads) else N,held)
            walls = [e["surface"]+683 for e in S["ENTRY"]["pushes"](g)]
            assert not S["ENTRY"]["pair"](g)
            if k==3627:
                print(name,"held",held,"mouth",r("forwardVel"),r("faceAngle[1]"))
                assert r("action")==S["E"]["DECEL"] and r("faceAngle[1]")!=0
            if 3627<=k<last:
                seen1192 |= 1192 in walls
                if name == "east" and 3705 <= k <= 3709:
                    print("1191 return",k,*r("pos"),r("forwardVel"),r("faceAngle[1]"),walls)
                if prev*r("forwardVel")<0:
                    turns.append((k,walls[-1]))
                    if walls[-1]==1192:
                        print("1192",k,r("forwardVel"),r("faceAngle[1]"))
            if k==last:
                xx,_,zz = r("pos")
                assert (xx,zz)==end
                print("crossing",k,xx,zz,r("forwardVel"),walls)
                if fall:
                    assert r("action")==S["E"]["AIR"] and not walls
                    assert sum(e["type"]=="FLT_BEGIN_MOVEMENT_STEP" for e in g.frame_log())==2
                    vx,_,vz = r("vel")
                    # Reconstruct the first quarter with its starting floor.
                    qx,qz = f(a+f(h*vx/4)),f(b+f(h*vz/4))
                    assert qx>993>xx
                    # Does the 1510 coefficient reproduce the unpushed
                    # second endpoint, even if the update began on 1511?
                    grade = 0.9835166335105896
                    assert (f(qx+f(grade*vx/4)),f(qz+f(grade*vz/4))) == (xx,zz)
                    print("fall XYZ",r("pos"),"velocity",r("vel"))
                    print("quarter 1",qx,qz,"Z at X=993",qz+(993-qx)*(zz-qz)/(xx-qx))
                else:
                    assert r("action")==S["E"]["DECEL"] and 1038 in walls
            if fall and k==last+1:
                assert walls==([903] if name=="short" else [900])


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--starts",type=Path)
    ap.add_argument("--refine",type=Path)
    args=ap.parse_args()
    if args.starts:
        generate(args.movie,args.starts)
    if args.refine:
        refine(args.movie,args.refine)
    if not args.starts and not args.refine:
        for held in (True,False):
            replay(args.movie,held)
