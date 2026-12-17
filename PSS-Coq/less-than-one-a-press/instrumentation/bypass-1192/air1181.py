"""JP checks of the prepared 1181 freefall before wall 1044.

The unchanged 7649 controller prefix serves as a reference. From sample
3678 the rail tests supply position, floor and horizontal motion once.
"""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
A = runpy.run_path(str(HERE/"alternate1194.py"))
S, N = A["S"], A["N"]
STICKS = [(0,x,y) for x,y in product((-120,0,120),repeat=2)]
RAIL = (2305.128662109375, -2000.558349609375, -4082.576416015625)


def test(movie,held,sweep):
    g,floors = S["start"](movie,held)
    tick = lambda pad=N:S["tick"](g,pad,held)
    r = lambda key:g.read("gMarioState."+key)
    put = lambda key,v:g.write("gMarioState."+key,v)
    walls = lambda:[p["surface"]+683 for p in S["ENTRY"]["pushes"](g)]
    pads = S["paths"]()["tight"].copy()
    pads[18] = (pads[18][0],-75,38)
    pads[-2] = (8,27,-66)
    for k in range(3585,3678):
        tick(pads[k-3585] if k<=3608 else N)
    before = g.save_state()
    tick()
    cp = g.save_state()

    def supply(a=-19890,s=324.89599609375,base=cp):
        g.load_state(base)
        assert r("action")==S["E"]["DECEL"]
        for i,v in enumerate(RAIL):
            put(f"pos[{i}]",v)
        put("floor",g.address("sSurfacePool[498]"))
        put("floorHeight",RAIL[1])
        put("forwardVel",s)
        put("faceAngle[1]",a)

    def info(t):
        print(t,r("pos"),r("forwardVel"),r("faceAngle[1]"),r("vel[1]"),
              floors.get(r("floor")),r("floorHeight"),hex(r("action")),walls())

    def pair():
        return S["ENTRY"]["pair"](g)

    info(("controller",held,3678))
    for k in range(3679,3695):
        tick()
        assert not pair()
        if k in (3680,3690):
            info(("controller",held,k))
    supply()
    tick()
    assert r("action")==S["E"]["AIR"] and floors[r("floor")]==1517 and not walls()
    assert r("pos[1]")==RAIL[1] and r("forwardVel")==323.89599609375
    info(("drop",held,3679))
    drop = g.save_state()
    for k in range(3680,3695):
        tick()
        if k<=3682 or walls():
            info(("freefall",held,k))
        assert not pair()
    if sweep:
        shots = []
        under = Counter()
        for seq in product(STICKS,repeat=3):
            g.load_state(drop)
            for p in seq:
                tick(p)
                assert r("action")==S["E"]["AIR"] and not walls()
            under[floors[r("floor")]] += 1
            assert r("pos[1]")>r("floorHeight")
            shots.append((*r("pos"),r("forwardVel")))
        print("sticks",held,len(shots),under,[(min(x),max(x)) for x in zip(*shots)],flush=True)

    # Independent one-poll B or Z or B+Z tests, neutral before and after.
    hits = Counter()
    peak = {}
    for at in range(3680,3684):
        for b in (0x4000,0x2000,0x6000):
            for _,x,y in STICKS:
                g.load_state(drop)
                for k in range(3680,3707):
                    tick((b,x,y) if k==at else N)
                    if k==at:
                        peak[b] = max(peak.get(b,0),abs(r("forwardVel")))
                    assert not pair()
                    if 1044 in walls() or 1049 in walls():
                        hits["1044"] += 1
                        if not x and not y and b==0x4000:
                            info(("dive",held,at,k))
                        break
                    if r("pos[1]")<=r("floorHeight"):
                        hits["ground",floors.get(r("floor"))] += 1
                        break
                else:
                    hits["still air"] += 1
    print("buttons",held,peak,hits,flush=True)

    # Isolate a high-speed landing near the top of 1044.
    supply(-16500)
    for k in range(3679,3683):
        tick()
    info(("supplied yaw",held,k))
    assert r("action")==S["E"]["LAND"] and floors[r("floor")]==1046
    landing = g.save_state()
    groups = Counter()
    for b in (0,8,0x4000,0x2000,0x6000,0x4008,0x2008,0x6008):
        for _,x,y in STICKS:
            g.load_state(landing)
            tick((b,x,y))
            if not x and not y:
                info(("landing input",held,b))
            groups[hex(r("action")),floors.get(r("floor")),r("vel[0]")<0] += 1
            for _ in range(12):
                assert not pair()
                tick()
            assert not pair()
    print("next",held,groups,flush=True)
    # A second landing on the road. The high first slide is transient.
    supply(-14096)
    for k in range(3679,3688):
        tick()
        if k>=3685:
            info(("road",held,k))
        if k==3685:
            assert floors[r("floor")]==1584 and r("action")==S["E"]["LAND"]

    # Separate prepared comparison, with the same sample number as the pickup.
    # First obtain a freefall action at 3678 using the supplied rail. Then
    # supply a descending in-air point one unit above 1181 at that sample.
    supply(base=before)
    tick()
    assert r("action")==S["E"]["AIR"]
    for i,v in enumerate((2310.6279296875,-1999.317138671875,-4080.61279296875)):
        put(f"pos[{i}]",v)
    put("floor",g.address("sSurfacePool[498]"))
    put("floorHeight",-2000.317138671875)
    put("forwardVel",325.599151611328125)
    put("vel[1]",-65)
    assert r("faceAngle[1]")==-19890
    tick((0,0,10))
    tick()
    info(("exact",held,3680))
    assert r("pos")==[1700,-2133.19140625,-4294.91552734375]
    assert r("forwardVel")==322.89599609375 and r("faceAngle[1]")==-19890
    assert floors[r("floor")]==1518 and r("action")==S["E"]["LAND"]
    exact = g.save_state()
    for k in range(3681,3695):
        tick()
        if k<=3682:
            info(("after exact",held,k))
        assert not pair()
    if not sweep:
        return
    actions = Counter()
    seconds = []
    for i in range(256):
        b = (i&63)|((i&192)<<7)
        for _,x,y in STICKS:
            g.load_state(exact)
            tick((b,x,y))
            first = r("action")
            tick()
            seconds.append(r("forwardVel"))
            actions[hex(first),hex(r("action"))]+=1
    print("exact buttons",held,actions,min(seconds),max(seconds),flush=True)
    # Additional supplied facings, centered stick after the departure.
    totals = Counter()
    best = {}
    for yaw in range(-32768,0,16):
        supply(yaw)
        tick()
        if r("action")!=S["E"]["AIR"]:
            totals["no immediate drop"] += 1
            continue
        for k in range(3680,3690):
            tick()
            assert not pair()
            if r("action")==S["E"]["LAND"]:
                key = ("land",floors[r("floor")])
            elif 1044 in walls() or 1049 in walls():
                key = ("wall",hex(r("action")))
            elif r("action")!=S["E"]["AIR"]:
                key = ("other",hex(r("action")))
            else:
                continue
            totals[key] += 1
            if key not in best or abs(yaw+19890)<abs(best[key][0]+19890):
                best[key] = (yaw,k,r("pos"),r("forwardVel"),walls())
            break
        else:
            totals["in flight"] += 1
    print("heading counts",held,totals)
    for key in best:
        print("closest yaw",key,best[key])


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--sweep",action="store_true")
    args = ap.parse_args()
    for held in (True,False):
        test(args.movie,held,args.sweep)
