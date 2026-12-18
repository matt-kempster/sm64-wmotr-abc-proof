"""JP action diagnostics at the two 5057 steering windows.

Every run starts with the ordinary warp and the local floor 982 charge.
The early state uses pads only. The late state supplies +1130 after 3629.
Clearing only the camera request is a hypothetical comparison, not an input.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import argparse
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_starts import begin, tick, CENTER
from controller_observe import observe


def precursor(g, x, y, z, speed, yaw):
    # The supplied point and the reference point are on floor 1502.
    g.write("gMarioState.pos", [x,y,z])
    g.write("gMarioState.floorHeight", y)
    g.write("gMarioState.forwardVel", speed)
    g.write("gMarioState.faceAngle[1]", yaw)


def prepare(movie, held, sample, short=False):
    g, surfaces, _ = begin(movie, held, "fast-5057")
    assert not short or sample==3673
    for t in range(3629, sample + 1):
        tick(g, CENTER, held)
        if t == 3629 and sample > 3636:
            g.write("gMarioState.faceAngle[1]", 1130)
        if short and t==3670:
            assert observe(g,surfaces)["floor"]==1502
            precursor(g,1385.,-2320.91089,-6109.,318.780700684,19774)
    return g, surfaces


def remove_request(g):
    flags = g.read("gCameraMovementFlags")
    assert flags & 0x2000
    g.write("gCameraMovementFlags", flags & ~0x2000)


def sweep(movie, sample, short):
    g, surfaces = prepare(movie, True, sample, short)
    initial = observe(g, surfaces)
    print(sample, initial, flush=True)
    remove_request(g)
    cp = g.save_state()
    read = lambda k: g.read("gMarioState." + k)
    angles, first, second, floors, hits = set(), Counter(), Counter(), Counter(), Counter()
    best = {}
    for x,y in product(range(-128,128), repeat=2):
        g.load_state(cp)
        tick(g, (0,x,y), True)
        speed = read("forwardVel")
        yaw = read("faceAngle[1]")
        angles.add(yaw)
        first[hex(read("action"))] += 1
        floors[surfaces.get(read("floor"))] += 1
        vx,_,vz = read("vel")
        sx,sz = read("slideVelX"),read("slideVelZ")
        if sample < 3650:
            if yaw in (1129,1130):
                hits["yaw"] += 1
        elif -7408 <= yaw <= -7394:
            hits["yaw"] += 1
        tick(g, CENTER, True)
        second[hex(read("action"))] += 1
        results = dict(fast=abs(speed), slow=-abs(speed), next=abs(read("forwardVel")),
                       right=vx, left=-vx, minus_z=-vz, stored=(sx*sx+sz*sz)**0.5)
        for key, score in results.items():
            if key not in best or score > best[key][0]:
                best[key] = (score,x,y,yaw,speed,vx,vz)
    assert first==second=={"0x840452":65536}
    assert not hits and best["stored"][0]<100.001 and best["next"][0]<98
    if sample>=3673:
        assert best["minus_z"][0]<-300 and best["right"][0]<36
    else:
        assert best["left"][0]<18
    print(sample, first, second, floors, hits, len(angles), min(angles), max(angles), best, flush=True)


def pad_trials(movie, held):
    # Test the two windows and a separate all-controller crossing of 1512.
    # Use the same number of active movement updates on every branch.
    for start, t in (("fast-5057",3628), ("fast-5057",3673), ("natural-1191",3702)):
        if start == "natural-1191":
            g, s, _ = begin(movie, held, start)
            for n in range(3700, t+1):
                tick(g, CENTER, held)
        else:
            g, s = prepare(movie, held, t)
        initial = g.save_state()

        def movement():
            p = observe(g, s)
            return tuple(p[k] for k in ("x","y","z","speed","yaw","floor","vx","vy","vz",
                                        "act","wall","pushes","first","request"))
        def flags():
            return g.read("gCameraMovementFlags") & 0xffff

        tick(g, CENTER, held)
        target = movement()
        assert target[5] == (1410 if t==3628 else 1512)
        assert all(target[-2:])
        tick(g, CENTER, held)
        following = movement()
        tick(g, CENTER, held)
        last = movement()
        count = 0
        # On pause schedules the analog stick stays centered in the menu.
        # Vary R/C on entry, on resume and in motion. Include A releases
        # at entry and on resuming. Never turn A back on after release.
        for pause, release, entry, resume in product(
                (False,True), ((0,1,2) if held else (0,)), (0,8,16,24), (0,8,16,24)):
            g.load_state(initial)
            tick(g,(entry | (0x1000 if pause else 0),0,0),held and release>0)
            assert movement()==target
            if pause:
                assert flags() & 0xa000 == 0xa000
                for _ in range(8):
                    tick(g,CENTER,held and release>0)
                tick(g,(0x1000|resume,0,0),held and release==2)
                tick(g,(resume,0,0),held and release==2)
                assert flags() & 0xa000 == 0x2000
                # Paused polls have no movement wall-push log.
                paused = movement()
                assert paused[:11]+paused[12:] == target[:11]+target[12:]
            cp = g.save_state()
            for buttons, xy in product((0,0x4000,0x2000,0x6000), ((0,0),(-120,0),(120,0),(0,120),(0,-120))):
                g.load_state(cp)
                tick(g,(buttons|resume,*xy),held and release==2)
                assert movement()==following
                tick(g,(entry|buttons,-xy[0],-xy[1]),held and release==2)
                assert movement()==last
                count += 1
        print("pads", held, t+1, count, target[:6], following[:6], flush=True)


def controller_crossings(movie, held):
    from controller_starts import _driver
    paths=_driver()["S"]["paths"]()
    side=paths["side"][:40]+[(0,-66,-120),(8,-58,-118),(0,0,-120)]
    side[17:19]=[(0,-40,-96),(0,-91,-125)]
    fast=paths["fast44"][:41]+[(8,-8,-11),(0,0,-120)]
    g,s,base=begin(movie,held,"charge-982")
    for t in range(3582,3585):
        tick(g,base(t),held)
    cp=g.save_state()
    for pads,leave,yaw in ((side,3688,-6),(fast,3689,2510)):
        g.load_state(cp)
        for pad in pads:
            tick(g,pad,held)
        for t in range(3628,leave+5):
            tick(g,CENTER,held)
            p=observe(g,s)
            if t==leave:
                assert p["wall"]==1191 and p["yaw"]==yaw and p["speed"]>299
                print("controller",held,t,p["speed"],yaw)
        assert p["floor"]==1512 and p["speed"]>295 and p["first"]
        print("1512",leave+4,p["speed"],p["x"],p["z"])
        start=g.save_state()
        def motion():
            p=observe(g,s)
            return tuple(p[k] for k in ("x","y","z","vx","vy","vz","speed","yaw","floor",
                                        "wall","pushes","act","first","request"))
        tick(g,CENTER,held)
        control=motion()
        for b,c,x,z in product((0,0x2000,0x4000,0x6000),range(64),(-120,0,120),(-120,0,120)):
            g.load_state(start)
            tick(g,(b|c,x,z),held)
            assert motion()==control
        g.load_state(start)
        if yaw==2510:
            for t in range(leave+5,3704):
                tick(g,CENTER,held)
                p=observe(g,s)
                assert p["action"]==("freefall" if t==3703 else "decelerating")
            assert abs(p["speed"]-285.88385)<0.00001 and p["first"]
            fall=g.save_state()
            vx=[]
            for x in (-120,120):
                g.load_state(fall)
                tick(g,(0,x,0),held)
                p=observe(g,s)
                print("real air",held,x,p["vx"],p["vz"],p["speed"],p["action"])
                vx.append(p["vx"])
                assert not p["first"] and not p["request"]
            assert vx[0]!=vx[1]


def short_targets(movie):
    # Controller prefixes recovered from to997/aim row 10195,
    # air1044/starts row 19424 and walk1205/lip-attack row 4056.
    from controller_starts import _driver
    paths=_driver()['S']['paths']()
    short=paths["short"][:40]+[(0,-125,-63),(8,-77,-113),(0,0,-120)]
    short[18]=(0,-23,-56)
    short[19]=(0,*short[19][1:])
    aligned=paths["exact44"][:41]+[(8,-46,-99),(0,0,-120)]
    aligned[17]=(0,74,24)
    lip=paths["fast44"][:38]+[(0,-38,-104),(0x4008,26,109),(0,23,110),(0,19,110),
            (0,16,111),(0,12,111),(0,9,112),(0,6,112),(0,2,112),(0,-1,112),
            (0,-4,112),(0,-8,112)]+[(0,0,0)]*3+[(0,-75,-108),(8,-11,-126),(0,0,-120)]
    g,s,base=begin(movie,True,'charge-982')
    for t in range(3582,3585):tick(g,base(t),True)
    cp=g.save_state()
    for pads, when, h, x, z, speed in (
            (short,3705,26439,1420.65198,-6159.76807,282.057068),
            (aligned,3702,19854,1350.75903,-6265.56006,273.958099),
            (lip,3714,21240,1520.39368,-6155.96338,279.618835)):
        g.load_state(cp)
        for pad in pads:
            tick(g,pad,True)
        for t in range(3585+len(pads),when+1):
            tick(g,CENTER,True)
        p=observe(g,s)
        assert p["yaw"]==h and abs(p["speed"]-speed)<.00001
        assert abs(p["x"]-x)<.0001 and abs(p["z"]-z)<.0001
        tick(g,CENTER,True)
        assert observe(g,s)["wall"]==1191
        print("before 1191",when,p["x"],p["z"],h,p["speed"])
    for _ in range(2):
        tick(g,CENTER,True)
    p=observe(g,s)
    assert p["floor"]==1508 and p["yaw"]==32026 and abs(p["speed"]+276.618835)<.00001
    print("controller 1508",p["x"],p["z"],p["speed"])
    # Only this continuation changes the heading in the game.
    g.write("gMarioState.faceAngle[1]",-7408)
    for t in range(3718,3724):
        tick(g,CENTER,True)
        p=observe(g,s)
        if t==3719:
            assert p["wall"]==1190 and p["yaw"]==-14242
        assert "pair" not in p["events"]
    assert p["wall"]==1034


def join(movie, held):
    from controller_starts import _driver, _suffix
    # walk1205/other row 11207. This point on floor 1508 uses pads alone.
    route = _driver()["S"]["paths"]()["side"][:40]
    route[17:19] = [(0,-8,107),(0,31,-6)]
    route += [(0,-67,-127),(8,-57,-125),(0,0,-120)]
    g,s,base = begin(movie,held,"charge-982")
    for t in range(3582,3585):
        tick(g,base(t),held)
    for pad in route:
        tick(g,pad,held)
    for t in range(3628,3692):
        tick(g,CENTER,held)
        if t==3689:
            assert observe(g,s)["wall"]==1191
    p=observe(g,s)
    print("side",held,p["x"],p["z"],p["yaw"],p["speed"],g.read("gMarioState.slideYaw"))
    assert p["floor"]==1508 and p["yaw"]==-28883
    save=g.save_state()
    pads=_suffix("fast-5057")
    for mode in ("controller","angle","both","tuned","lower"):
        g.load_state(save)
        if mode!="controller":
            g.write("gMarioState.faceAngle[1]",-7408)
        tick(g,CENTER,held)
        exit_point=observe(g,s)
        if mode=="controller":
            assert exit_point["floor"]==1513
        else:
            assert exit_point["wall"]==1189 and exit_point["yaw"]==-14242
            assert abs(exit_point["speed"]-292.376862)<.00001
        if mode in ("both","tuned","lower"):
            if mode=="lower":
                if held:
                    # All adjacent binary32 values in this one coarse interval.
                    point=g.save_state()
                    hits=[]
                    for i in range(257):
                        g.load_state(point)
                        g.write("gMarioState.forwardVel",314.5703125+i/32768.)
                        for _ in range(4):
                            tick(g,CENTER,held)
                        if "pair" in observe(g,s)["events"]:
                            hits.append(i)
                    assert hits==list(range(206,257))
                    g.load_state(point)
                g.write("gMarioState.forwardVel",314.57659912109375)
            else:
                g.write("gMarioState.forwardVel",314.78070068359375)
        events={}
        for t in range(3693,3870):
            pad = pads[t-16-3585] if t<=3755 else CENTER
            if mode in ("tuned","lower"):
                pad = {3699:(0,72,80),3704:(0,69,83)}.get(t,pad)
            tick(g,pad,held)
            if g.read("gCurrLevelNum")!=27 or g.read("gCurrentArea").is_null():
                break
            p=observe(g,s)
            for tag in ("pair","box","child","pickup"):
                if tag in p["events"]:
                    events.setdefault(tag,t)
            if t==3696 and mode=="angle":
                assert p["wall"]==1034
            if t==3698 and mode in ("both","tuned","lower"):
                assert p["floor"]==1033
            if t==3699:
                print("post landing",held,mode,p["action"],p["speed"])
        print("join",held,mode,events,flush=True)
        expected = {"pair":3696} if mode in ("both","tuned","lower") else {}
        if mode in ("tuned","lower") and held:
            expected.update(box=3757,child=3766,pickup=3869)
        assert events==expected


def comparison(movie, held):
    g, s = prepare(movie, held, 3670)
    assert observe(g,s)["floor"]==1502
    before = g.save_state()
    # An earlier incoming direction eventually gives air, after crossing 1512.
    precursor(g,1380.,-2322.71631,-6080.,320.780700684,22208)
    for t in range(3671,3684):
        tick(g,CENTER,held)
        p=observe(g,s)
        if t==3671:
            assert p["wall"]==1191 and p["yaw"]==31058
        if t==3674:
            assert p["floor"]==1512 and p["first"]
        if t<3683:
            assert p["action"]=="decelerating"
    assert p["action"]=="freefall" and p["first"] and abs(p["speed"]+307.780701)<.00001
    print("fall", held, p["x"], p["z"], p["speed"])
    air=g.save_state()
    for x in (-120,120):
        g.load_state(air)
        tick(g,(0,x,0),held)
        p=observe(g,s)
        assert not p["first"] and not p["request"] and p["vz"]>300
        print("air stick", held, x, p["vx"], p["vz"], p["speed"])

    # At the normal 1512 point, supplying the opposite speed sign and
    # a half-turn keeps the ground path but changes the landing action.
    g.load_state(before)
    for t in range(3671,3675):
        tick(g,CENTER,held)
    origin=g.save_state()
    from controller_starts import _suffix
    pads = _suffix("fast-5057")
    for reverse in (False,True):
        g.load_state(origin)
        g.write("gMarioState.faceAngle[1]", 25360 if reverse else -7408)
        if reverse:
            g.write("gMarioState.forwardVel", -g.read("gMarioState.forwardVel"))
        for t in range(3675,3691):
            tick(g,pads[t-3585],held)
            p=observe(g,s)
            if t==3675:
                assert p["vx"]>205 and p["vz"]< -239
            if t==3680:
                assert "pair" in p["events"] and (p["speed"]<0)==reverse
            if t==3682:
                assert p["floor"]==1033
            if t in (3680,3683,3690):
                print("sign",held,reverse,t,p["action"],p["speed"],p["x"],p["z"])
            if t==3683 and held:
                assert p["action"]==("freefall" if reverse else "butt slide air")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--sweep", type=int, choices=(3628,3629,3673,3674))
    ap.add_argument("--short", action="store_true", help="use the prepared short 1191 line on 3673")
    args = ap.parse_args()
    if args.short and args.sweep != 3673:
        ap.error("--short requires --sweep 3673")
    if args.sweep:
        sweep(args.movie, args.sweep, args.short)
    else:
        short_targets(args.movie)
        for held in (True,False):
            controller_crossings(args.movie, held)
            join(args.movie, held)
            comparison(args.movie, held)
            pad_trials(args.movie, held)
