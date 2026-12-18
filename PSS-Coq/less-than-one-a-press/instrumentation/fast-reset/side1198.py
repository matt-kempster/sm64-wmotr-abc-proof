"""Controller variations upstream of the 997, 1198 and 1191 sequence."""
import argparse
from bisect import bisect_left
from pathlib import Path
from random import Random
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_starts import tick, _driver, _suffix, CENTER
from controller_observe import observe

W=runpy.run_path(str(HERE.parent/"rear-walk/walk.py"))
S=_driver()["S"]
SIDE=S["paths"]()["side"][:40]
MOVE=(0,0,-120)


def departures(movie, output, delayed):
    g,s=S["start"](movie,True)
    read=lambda k:g.read("gMarioState."+k)
    sticks=W["sticks"](g)
    wrap=W["wrap"]
    angles=sorted(sticks)
    def aim(target,b=0):
        h=wrap(target-read("area.camera.yaw"))
        j=bisect_left(angles,h)
        a=min(angles[j-1],angles[j%len(angles)],key=lambda a:abs(wrap(h-a)))
        return (b,*sticks[a])
    for p in SIDE[:17]:
        tick(g,p,True)
    root=g.save_state()
    rng=Random(9971198)
    seen=set()
    with output.open("w") as out:
        for i in range(80 if delayed else 240):
            g.load_state(root)
            def raw():
                return (0,rng.randint(-127,127),rng.randint(-127,127))
            q1=raw() if i%3 else SIDE[17]
            q2=raw() if i%4 else SIDE[18]
            for p in [q1,q2]+SIDE[19:38]:
                tick(g,p,True)
            start=g.save_state()
            for j in range(14 if delayed else 5):
                g.load_state(start)
                a=aim(rng.randrange(-2050,-950)) if j%2 else SIDE[38]
                tick(g,a,True)
                b=aim(rng.randrange(-4096,-3030)) if j>=2 else SIDE[39]
                tick(g,b,True)
                c=aim(rng.randrange(-4400,-2400) if delayed else rng.randrange(-6200,-4650))
                tick(g,c,True)
                if read("action")!=0x4000440:
                    continue
                extra=[]
                if delayed:
                    pad=aim(rng.randrange(-5750,-3620))
                    tick(g,pad,True)
                    if read("action")!=0x4000440:continue
                    extra.append(pad)
                before=g.save_state()
                for h in range(-5930,-5450,13):
                    g.load_state(before)
                    d=aim(h,8)
                    tick(g,d,True)
                    if read("action")!=0x4000440:continue
                    tick(g,MOVE,True)
                    if read("action")!=0x400044a:continue
                    point=(*read("pos"),read("forwardVel"),read("faceAngle[1]"),s[read("floor")])
                    if point[-1] not in (778,782) or point in seen:continue
                    seen.add(point)
                    print(*point,*[v for p in [q1,q2,a,b,c,*extra,d] for v in p[1:]],file=out)
            if not i%40:print(i,len(seen),flush=True);out.flush()
        print("kept",len(seen),flush=True)


# Sticks for 3602, 3603, 3623 through C-up. All other inputs follow
# side through 3622, then one MOVE and centered pads thereafter.
CHECKS = {
    "early": (-17,-118,67,66,-115,19,-44,81,-64,-127,-58,-126),
    "near": (-70,-5,-28,-117,-115,19,-44,81,-53,-99,-55,-118),
    "early-a": (-38,121,38,31,-115,19,-75,-128,-73,-116,-62,-113),
    "early-b": (-97,-23,-5,-123,-63,-126,-44,81,-74,-126,-57,-122),
    "later-a": (104,67,-108,55,-115,19,-53,-102,-57,-113,-58,-121,-54,-125),
    "later-b": (-17,-118,-35,105,-54,-120,-65,-127,-41,-123,-52,-118,-59,-126),
    "gap": (-104,-19,2,-4,-57,-120,-44,81,-52,-127,-55,-126,-47,-124),
    "cost": (2,24,-95,-49,-50,-118,-66,-128,-41,-124,-56,-123,-60,-128),
    "later": (-17,-118,-28,-117,-115,19,-44,81,-45,-128,-28,-113,-46,-127),
}

# Supplied speed and heading only, after the second movement past 1191.
PREPARED = {
    "early-a": (-315.57659912109375,-7408), "early-b": (-315.78070068359375,-7408),
    "later-a": (-315.57659912109375,-7408), "later-b": (-315.78070068359375,-7408),
    "gap": (-315.84375,-7376), "cost": (-314.8125,-7488),
}


def finish(g,s,held,name,start):
    pads=_suffix("fast-5057")
    speed,yaw=PREPARED[name]
    g.write("gMarioState.faceAngle[1]",yaw)
    g.write("gMarioState.forwardVel",speed)
    initial=g.save_state()
    for tuned in (False,True):
        g.load_state(initial)
        events={}
        for j in range(1,179):
            t=3675+j
            pad=pads[t-3585] if t<=3739 else CENTER
            if tuned:
                pad={3683:(0,72,80),3688:(0,69,83)}.get(t,pad)
            tick(g,pad,held)
            if g.read("gCurrLevelNum")!=27 or g.read("gCurrentArea").is_null(): break
            p=observe(g,s)
            if j==1:
                assert p["wall"] in (1189,1190)
                print("joint",name,held,start+j,p["wall"],p["x"],p["z"],p["speed"],p["yaw"])
            if j==7:assert p["floor"]==1033
            if j==8:assert p["action"]==("butt slide air" if tuned else "butt slide")
            for tag in ("pair","box","child","pickup"):
                if tag in p["events"]:events.setdefault(tag,start+j)
        expected={"pair":start+5}
        if held and tuned:
            expected.update(box=start+66,child=start+75,pickup=start+178)
        print(name,held,tuned,events)
        assert events==expected


def verify(movie,held):
    g,s=S["start"](movie,held)
    root=g.save_state()
    results={}
    for name,axes in CHECKS.items():
        g.load_state(root)
        actions=[(0,x,y) for x,y in zip(axes[::2],axes[1::2])]
        pads=SIDE[:17]+actions[:2]+SIDE[19:38]+actions[2:-1]+[(8,*actions[-1][1:]),MOVE]
        for pad in pads: tick(g,pad,held)
        step=3584+len(pads)
        def fields(p):
            return tuple(p[k] for k in ("x","y","z","speed","yaw","floor","wall","action","first","request","pushes"))
        history=[]
        turns=[]
        p=observe(g,s)
        history.append(fields(p))
        print(name,held,step,fields(p)[:8])
        late=None
        for n in range(1,81):
            last=p["speed"]
            tick(g,CENTER,held)
            p=observe(g,s)
            history.append(fields(p))
            assert "pair" not in p["events"]
            if p["speed"]*last<0:
                turns.append(p["wall"])
                if p["wall"] in (997,1198,1191):
                    print(n,step+n,fields(p)[:8])
                if turns[-3:]==[997,1198,1191]:
                    late=n+2
            if n==late:
                assert p["floor"]==1508 and p["action"]=="decelerating"
                arrival=g.save_state()
                print(n,step+n,fields(p)[:8])
            if p["action"]!="decelerating": break
        assert late is not None
        print("order",turns)
        # Separate diagnostic. The state on 1508 above uses pads alone.
        g.load_state(arrival)
        g.write("gMarioState.faceAngle[1]",-7408)
        for j in range(1,11):
            tick(g,CENTER,held)
            p=observe(g,s)
            assert "pair" not in p["events"]
            if j==1:
                print("supplied",fields(p)[:8])
                assert p["wall"] in (1189,1190) and p["yaw"]==-14242
            history.append(fields(p))
        if name in PREPARED:
            g.load_state(arrival)
            finish(g,s,held,name,step+late)
        results[name]=history
    return results


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--generate",type=Path)
    ap.add_argument("--delayed", action="store_true")
    args=ap.parse_args()
    if args.generate:
        departures(args.movie,args.generate,args.delayed)
    else:
        assert verify(args.movie,True)==verify(args.movie,False)
        print("Histories match.")
