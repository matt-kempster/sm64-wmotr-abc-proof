"""JP window-to-right-post replay. See right-inside.md for the inputs."""
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from rory_arch import B, UP, advance, check_a, enter, tick
from arch544 import show

WALK = [(-10,121),(-8,121)] + [(-7,121)]*5 + [
    (95,79),(93,81),(91,84),(88,87),(17,18)]


FAST = [(16,121),(14,121),(12,121),(10,121),(8,121),(0,121),(0,121),
        (88,87),(86,89),(83,91),(80,94),(48,61)]


def rightpad(n,fast=False):
    if n < 462:
        raise ValueError("use Kieran's opening through 461")
    if n < 480:
        return 0,(-23 if fast else -20),127
    if n < 502:
        return B if n==480 else 0,0,127
    if n < 514:
        return 0,*(FAST if fast else WALK)[n-502]
    return UP,0,0


def hold(movie,held,end=None,report=False,fast=False):
    """Return the JP game and surfaces before the requested poll."""
    last,turn,yaw,top=(2102,1021,24578,272.8720703125) if fast else (2111,1031,24579,272.7560119628906)
    if end is None:
        end=last+1
    assert 462 <= end <= last+2
    g,s=enter(movie,held)
    counts=Counter()
    prev=None
    for n in range(462,end):
        p=advance(g,s,rightpad(n,fast),held)
        check_a(g,held)
        if report and n in (479,480,501,513,514,533,534,535,turn-1,turn,last,last+1):
            print("right",held,n,show(p))
        if 502<=n<514:
            assert p["action"]=="walking"
        if n==513:
            assert p["floor"]==1230 and p["speed"]==37 and p["yaw"]==yaw
        if 514<=n<=last:
            assert p["action"]=="braking" and p["yaw"]==yaw
        if 534<=n<=last:
            assert p["floor"]==1541 and p["speed"]>prev["speed"]
            assert 2251<=p["x"]<=2275 and -1668<=p["z"]<=-1644
            pairs=1 if n==534 else 2 if n<turn else 4
            assert len(p["pushes"])==2*pairs
            assert all(i in (1661,1662) for i in p["pushes"][::2])
            assert p["pushes"][1::2]==[1667]*pairs
            counts[pairs]+=1
        if n==last:
            assert p["speed"]==top
            assert (p["x"],p["z"])==(2251,-1644)
        if n==last+1:
            assert p["action"]=="freefall" and p["floor"]==1652
            assert p["pushes"]==[1662,1667,1670,1676]
        prev=p
    if report:
        print("pair counts",held,counts,flush=True)
    return g,s


def find(movie):
    """Search nearby walking histories. Rank only real right-post charging polls."""
    import runpy
    from controller_observe import observe
    from rory_landing import steer
    walk=runpy.run_path(str(Path(__file__).resolve().parent.parent/"rear-walk"/"walk.py"))
    g,s=enter(movie,True)
    sticks=walk["sticks"](g)
    first=g.save_state()
    counts=Counter()
    screened=set()
    variants=set()
    trials=[]
    for d in range(-23,-13):
        g.load_state(first)
        for n in range(462,502):
            tick(g,(0,d,127) if n<480 else rightpad(n),True)
        ground=g.save_state()
        for last in (513,512,511,510,509):
            candidates=set()
            for orientation in range(-34200,-30200,30):
                g.load_state(ground)
                pads=[]
                for n in range(502,last):
                    cam=g.read("gMarioState.area.camera.yaw")
                    pad=steer(orientation if n<last-4 else 24576,cam)
                    tick(g,pad,True)
                    pads.append(pad)
                if tuple(pads) in candidates:
                    continue
                candidates.add(tuple(pads))
                counts["walk"]+=1
                p=observe(g,s)
                if p["action"]!="walking" or p["z"] < -965 or abs(p["x"]+p["z"]-607)>20:
                    continue
                key=g.save_state()
                for j in range(-2,3):
                    lo=24576+j*16
                    for yaw in range(lo,lo+16):
                        xy=sticks.get(walk["wrap"](yaw-p["cam"]))
                        if xy:
                            break
                    else:continue
                    g.load_state(key)
                    q=advance(g,s,(0,*xy),True)
                    if q["action"]!="walking" or q["z"]< -965 or q["yaw"]!=yaw:
                        continue
                    sig=(q["x"],q["z"],q["speed"],yaw//16)
                    if sig in screened:
                        continue
                    screened.add(sig)
                    counts["approach"]+=1
                    first_pair=None
                    for n in range(last+1,560):
                        q=advance(g,s,(UP,0,0),True)
                        if q["action"]!="braking" or q["x"]>2275 or q["z"]< -1668:
                            break
                        if q["pushes"] and first_pair is None and 1667 in q["pushes"] and {1661,1662}.intersection(q["pushes"]):
                            first_pair=n
                    if n<559 or not first_pair:
                        continue
                    counts["held"]+=1
                    sig=(q["speed"],q["x"],q["z"],yaw//16)
                    if sig in variants:
                        continue
                    variants.add(sig)
                    speed=q["speed"]
                    n=559
                    while n<2500:
                        tick(g,(UP,0,0),True)
                        if g.read("gMarioState.action")!=q["act"]:
                            break
                        x,_,z=g.read("gMarioState.pos")
                        if not 2251<=x<=2275 or not -1668<=z<=-1644:
                            break
                        n+=1
                        speed=g.read("gMarioState.forwardVel")
                    trials.append((speed,n-first_pair+1,n,first_pair,d,pads+[(0,*xy)],yaw))
                    print("candidate",trials[-1],flush=True)
        print("sweep",d,counts,len(variants),flush=True)
    print("max speed",max(trials))
    print("longest",max(trials,key=lambda t:t[1]))
    print("yaw bins",Counter(t[-1]//16*16 for t in trials))


def release(movie):
    """Every raw B stick from the fast 2102 checkpoint, inherited A."""
    from collections import defaultdict
    g,s=hold(movie,True,fast=True)
    root=g.save_state()
    outcomes=defaultdict(list)
    names=g.mario_action_names()
    def read(k):
        return g.read("gMarioState."+k)
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(root)
            tick(g,(B,x,y),True)
            check_a(g,True)
            outcomes[names[read("action")]].append((
                read("forwardVel"),read("faceAngle[1]"),*read("pos"),
                read("vel[0]"),read("vel[1]"),read("vel[2]"),x,y))
    assert sum(map(len,outcomes.values()))==65536
    for name,rows in outcomes.items():
        print(name,len(rows),"speed yaw X Y Z vx vy vz",
              [(min(a),max(a)) for a in list(zip(*rows))[:8]])
        speed,*_,sx,sy=max(rows)
        print("fastest",name,max(rows))
        for h in (True,False):
            game,surfaces=hold(movie,h,fast=True)
            p=advance(game,surfaces,(B,sx,sy),h)
            check_a(game,h)
            print(h,sx,sy,show(p),flush=True)
            assert p["speed"]==speed and names[p["act"]]==name


def follow(movie):
    """Compare follow-ups from the fastest B releases."""
    from rory_arch import CENTER, air_sticks, alternatives
    menu=[seq for _,_,seq in alternatives(CENTER)]
    menu+=[[(b,x,y)] for b in (0,B) for _,x,y in air_sticks()]
    assert len(menu)==160
    for h in (True,False):
        g,s=hold(movie,h,fast=True)
        start=g.save_state()
        for label,xy in (("ground",(10,64)),("air",(7,127))):
            g.load_state(start)
            p=advance(g,s,(B,*xy),h)
            check_a(g,h)
            root=g.save_state()
            counts=Counter()
            velocity=[]
            for cmd in menu:
                g.load_state(root)
                q=advance(g,s,cmd[0],h)
                check_a(g,h)
                counts[q["action"]]+=1
                velocity.append((q["speed"],q["yaw"],q["x"],q["z"],q["vx"]))
            print("follow",h,label,show(p),counts,[(min(a),max(a)) for a in zip(*velocity)])


if __name__=="__main__":
    movie=Path(sys.argv[1])
    if "search" in sys.argv:
        find(movie)
    elif "release" in sys.argv:
        release(movie)
    elif "follow" in sys.argv:
        follow(movie)
    else:
        for h in (True,False):
            hold(movie,h,2113,True)
            hold(movie,h,2104,True,fast=True)
