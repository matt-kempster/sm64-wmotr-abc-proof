"""JP inverse heading lookup at the rear wall. See aim-control.md for scope."""
import argparse
from bisect import bisect
from collections import Counter
from math import hypot
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
W = runpy.run_path(str(HERE.parent/"rear-walk/walk.py"))
S,wrap,WALK,E,N = (W[k] for k in ("S","wrap","WALK","E","N"))
FAST = S["paths"]()["fast44"][:22]
MOVE = (0,0,-120)
TARGETS = {18735,-14033,-14352,-14336,-6858,-6650,-6641,-7617,-20070,-14064,-7610,
           -11687,-7554,-6944,-6514,-13232,-7020,-20470}


def generate(movie,held,targets):
    """Yield checked walks for all 4096 bins and extra exact integer facings."""
    g,floors = S["start"](movie,held)
    tick = lambda pad=N:S["tick"](g,pad,held)
    r = lambda k:g.read("gMarioState."+k)
    for p in FAST:
        tick(p)
    assert r("action")==E["LAND"] and r("faceAngle[1]")==-32768
    assert r("forwardVel")==-384.88397216796875
    sticks = W["sticks"](g)
    angles = sorted(sticks)
    root = g.save_state()

    def steer(delta):
        a = wrap(r("faceAngle[1]")+delta-r("area.camera.yaw"))
        i = bisect(angles,a)
        nearest = min(angles[i-1],angles[i%len(angles)],key=lambda t:abs(wrap(t-a)))
        return (0,*sticks[nearest])

    def observation():
        return (r("action"),r("forwardVel"),r("faceAngle[1]"),*r("pos"),
                r("actionState"),wrap(r("actionArg")),floors.get(r("floor")),r("input")&16)

    def test(cp,key,path,h,x,y):
        g.load_state(cp)
        before = r("pos")
        tick((8,x,y))
        walk = observation()
        if walk[0]!=WALK or walk[2]!=h:
            return None
        assert walk[1]<-350
        displacement = hypot(before[0]-walk[3],before[2]-walk[5])
        tail = [(8,x,y)]
        tick(MOVE)
        tail.append(MOVE)
        lock = observation()
        mouth = None
        if lock[0]==E["DECEL"] and lock[1]<-310 and lock[9]:
            for i in range(26):
                if r("action")!=E["DECEL"] or r("forwardVel")> -310:
                    break
                px,py,pz = r("pos")
                if pz<=4067:
                    if -6869<=px<=-5845 and py>-4600:
                        mouth = observation()
                    break
                if i<25:
                    tick()
                    tail.append(N)
        return key,tuple(path+tail),walk,lock,mouth,displacement

    seen = set()
    for n in range(21):
        for west in (20,0,2,3,4,5,6):
            if west!=20 and n<=west and west!=0:
                continue
            g.load_state(root)
            path = []
            for j in range(n):
                pad = steer(-8192 if j<west else 8192)
                tick(pad)
                path.append(pad)
                if r("action")!=WALK:
                    break
            if n and r("action")!=WALK:
                continue
            cp = g.save_state()
            face,cam = r("faceAngle[1]"),r("area.camera.yaw")
            cand = {}
            for a,xy in sticks.items():
                delta = max(-2048,min(2048,wrap(a+cam-face)))
                h = wrap(face+delta)
                cand.setdefault(h>>4,(h,*xy))
                if h in targets:
                    cand[("exact",h)] = (h,*xy)
            for b,(h,x,y) in cand.items():
                if b in seen:
                    continue
                row = test(cp,b,path,h,x,y)
                if row:
                    seen.add(b)
                    yield row

    # Further aiming from the west lip. These are additional witnesses,
    # separate from the one-per-bin test, and useful specifically at the mouth.
    extra = set(targets)
    for v in (-2035,-1749,-1554):
        g.load_state(root)
        path = []
        for n in range(19):
            pad = steer(v if n==0 else -8192)
            tick(pad)
            path.append(pad)
        cp = g.save_state()
        face,cam = r("faceAngle[1]"),r("area.camera.yaw")
        for h in sorted(extra):
            if abs(wrap(h-face))>2048 or wrap(h-cam) not in sticks:
                continue
            row = test(cp,("lip",h),path,h,*sticks[wrap(h-cam)])
            if row and row[4] and row[4][2]==h:
                extra.remove(h)
                yield row

    # Vary the first walking stick to fill gaps around the west corner.
    needed = {i*16+8:i for i in set(range(-2048,2048))-seen}
    for h in targets:
        if ("exact",h) not in seen:
            needed.setdefault(h,("exact",h))
    for v in [0,-256,-512,-768,-1024,-1280,-1536,-1792,256,512,768,1024,1280,1536,1792,2048]+list(range(-2000,2048,65)):
        for west in (4,5,6,18):
            g.load_state(root)
            path = []
            for n in range(26):
                face,cam = r("faceAngle[1]"),r("area.camera.yaw")
                for h in sorted(needed):
                    if abs(wrap(h-face))>2048 or wrap(h-cam) not in sticks:
                        continue
                    cp = g.save_state()
                    row = test(cp,needed[h],path,h,*sticks[wrap(h-cam)])
                    g.load_state(cp)
                    if row:
                        del needed[h]
                        yield row
                if not needed:
                    return
                pad = steer(v if n==0 else (-8192 if n<west else 8192))
                tick(pad)
                path.append(pad)
                if r("action")!=WALK:
                    break


def summarize(rows):
    samples = [r for r in rows if isinstance(r[0],int)]
    assert {r[2][2]>>4 for r in samples}==set(range(-2048,2048))
    print("walks",len(samples),"speed range",min(r[2][1] for r in samples),max(r[2][1] for r in samples),
          "zero XZ displacement",sum(r[5]==0 for r in samples))
    for name,col in (("lock",3),("mouth",4)):
        usable = [r for r in samples if r[col] and r[col][0]==E["DECEL"] and r[col][1]<-310 and r[col][9]]
        same = [r for r in usable if r[col][2]==r[2][2]]
        print(name,len(usable),"bins",len({r[col][2]>>4 for r in usable}),
              "same yaw",len(same),"same bin",sum(r[col][2]>>4==r[2][2]>>4 for r in usable))
        print("speeds",min((r[col][1] for r in usable),default=0),max((r[col][1] for r in usable),default=0))
    print("lock outcomes",Counter((hex(r[3][0]),r[3][1]<-310) for r in samples))
    print("resets",Counter(r[3][2] for r in samples if r[2][2]!=r[3][2] and r[3][1]<-310 and r[3][0]==E["DECEL"]))
    assert {r[2][2] for r in rows if isinstance(r[0],tuple) and r[0][0]=="exact"}==TARGETS
    for key,path,walk,lock,mouth,d in rows:
        if isinstance(key,tuple):
            print(key,walk[1],walk[3],walk[5],lock[1],lock[2],hex(lock[0]),mouth and mouth[2])



def lookup(movie,args):
    held = not args.a_up
    sign = args.sign if args.sign is not None else (1 if args.stage=="turn" else -1)
    target = wrap(args.facing if args.facing is not None else args.travel-(32768 if sign<0 else 0))
    rows = list(generate(movie,held,TARGETS|{target}))
    if args.stage=="turn":
        g,_ = S["start"](movie,held)
        tick = lambda pad=N:S["tick"](g,pad,held)
        read = lambda k:g.read("gMarioState."+k)
        for p in FAST:
            tick(p)
        root = g.save_state()
    best = None
    def consider(path,speed,angle,xyz):
        nonlocal best
        if speed*sign<=310:
            return
        score = (abs(wrap(angle-target)),-abs(speed),len(path))
        if not best or score<best[0]:
            best = score,path,speed,angle,xyz
    for key,path,walk,lock,mouth,d in rows:
        t = next(i+1 for i,p in enumerate(path) if p[0]==8)
        if args.stage=="walk":
            consider(path[:t],walk[1],walk[2],walk[3:6])
        if args.stage=="lock" and lock[0]==E["DECEL"] and lock[9]:
            consider(path[:t+1],lock[1],lock[2],lock[3:6])
        if mouth is None:
            continue
        if args.stage=="mouth":
            consider(path,mouth[1],mouth[2],mouth[3:6])
        if args.stage=="turn":
            g.load_state(root)
            for p in path:
                tick(p)
            assert read("forwardVel")==mouth[1] and read("faceAngle[1]")==mouth[2]
            for j in range(1,101):
                before = read("forwardVel")
                tick()
                speed = read("forwardVel")
                if abs(speed)<=310 or read("action")!=E["DECEL"]:
                    break
                if before*speed<0:
                    consider(path+(N,)*j,speed,read("faceAngle[1]"),tuple(read("pos")))
    if best is None:
        print("No sampled result at this stage and speed sign")
        return
    (delta,_,_),path,speed,yaw,xyz = best
    print("stage",args.stage,"signed speed",speed,"sample",3606+len(path),"position",xyz)
    print("requested facing",target,"achieved",yaw,"difference",delta,
          "nominal travel yaw",wrap(yaw+(32768 if sign<0 else 0)))
    print("Use fast44 through sample 3606. Extra button mask excludes inherited A.")
    print("sample,buttons,x,y")
    for i,(b,x,y) in enumerate(path,3607):
        print(i,b,x,y,sep=",")


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("movie",type=Path)
    group = p.add_mutually_exclusive_group()
    group.add_argument("--facing",type=int,help="desired Mario face yaw")
    group.add_argument("--travel",type=int,help="desired yaw of signed forward motion")
    p.add_argument("--stage",choices=("walk","lock","mouth","turn"),default="walk")
    p.add_argument("--sign",type=int,choices=(-1,1),help="defaults to +1 at turn, -1 elsewhere")
    p.add_argument("--a-up",action="store_true",help="A up throughout lookup")
    args = p.parse_args()
    if args.facing is not None or args.travel is not None:
        lookup(args.movie,args)
    else:
        on = list(generate(args.movie,True,TARGETS))
        summarize(on)
        print("validating A up",flush=True)
        off = list(generate(args.movie,False,TARGETS))
        assert on==off
        print("identical without A")
