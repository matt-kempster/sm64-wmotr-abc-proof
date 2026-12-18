"""JP replay of the two fastest 1191 departures in the local start tables."""
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from controller_starts import begin, tick, CENTER, MOVE, UP, _driver
from controller_observe import observe


def cases():
    paths = _driver()["S"]["paths"]()
    side = paths["side"][:40] + [(0, -59, -116), (UP, -59, -128), MOVE]
    side[17:19] = [(0, -17, -118), (0, 99, 113)]
    fast = paths["fast44"][:41] + [(UP, -36, -118), MOVE]
    fast[36] = (0, -78, -80)
    return ((side, [770,779,770,1130,1139,997,1198,1191], 3688, -298.0821228027344),
            (fast, [770,779,770,785,1140,997,1197,1191], 3686, -302.88385009765625))


def replay(movie, held):
    g, surfaces, base = begin(movie,held,"charge-982")
    for sample in range(3582,3585):
        tick(g,base(sample),held)
    checkpoint = g.save_state()
    outcomes = []
    for pads, order, end, speed in cases():
        g.load_state(checkpoint)
        for pad in pads:
            tick(g,pad,held)
        assert len(pads)==43
        path = []
        prev = 0
        for n in range(3627,3721):
            if n>3627:
                tick(g,CENTER,held)
            p = observe(g,surfaces)
            assert not set(p["events"]).intersection(["pair","box","child","pickup"])
            if p["speed"]*prev < 0:
                path.append(p["wall"])
            if n==end:
                assert path==order and p["speed"]==speed
            if n==3627 or n>=end-2 and n<=end+4 or p["speed"]*prev<0:
                print(held,n,p["wall"],p["x"],p["z"],p["speed"],p["yaw"],p["floor"],p["action"])
            outcomes.append(tuple(p[k] for k in ("wall","x","y","z","speed","yaw","floor","action","pushes")))
            prev = p["speed"]
            if p["action"]!="decelerating":
                assert n>end
                break
    return outcomes


def experiment(movie,held):
    from controller_starts import _suffix
    # walk1205/other 12153. The only state intervention is after 3691.
    route = _driver()["S"]["paths"]()["side"][:40]
    route[17:19] = [(0,31,58),(0,-85,15)]
    route += [(0,-52,-99),(8,-58,-126),MOVE]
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
    print("arrive",held,p["x"],p["z"],p["yaw"],p["speed"])
    assert p["floor"]==1508 and p["yaw"]==-28936
    assert p["speed"]==-294.0153503417969
    save=g.save_state()
    pads=_suffix("fast-5057")
    for speed in (None,0,-315.78070068359375,-315.57659912109375):
        g.load_state(save)
        if speed is not None:
            g.write("gMarioState.faceAngle[1]",-7408)
        if speed:g.write("gMarioState.forwardVel",speed)
        events={}
        for t in range(3692,3870):
            pad = pads[t-16-3585] if t<=3755 else CENTER
            pad = {3699:(0,72,80),3704:(0,69,83)}.get(t,pad)
            tick(g,pad,held)
            if g.read("gCurrLevelNum")!=27 or g.read("gCurrentArea").is_null():break
            p=observe(g,s)
            for tag in ("pair","box","child","pickup"):
                if tag in p["events"]:events.setdefault(tag,t)
            if t in (3692,3696,3698,3699,3754):
                print(t,p["wall"],p["floor"],p["speed"],p["x"],p["z"],p["action"])
        print(held,speed,events)
        expected={}
        if speed==-315.78070068359375:
            expected["pair"]=3696
            if held:expected.update(box=3757,child=3766,pickup=3869)
        assert events==expected


def early(movie,held):
    from controller_starts import _suffix
    pads=_suffix("fast-5057")
    g,s,base=begin(movie,held,"charge-982")
    for t in range(3582,3617):
        tick(g,base(t) if t<3585 else pads[t-3585],held)
    g.write("gMarioState.faceAngle[1]",-5504)
    prev=-1
    order=[]
    for t in range(3617,3674):
        tick(g,CENTER,held)
        p=observe(g,s)
        if prev*p["speed"]<0 or t==3673:print(t,p["wall"],p["floor"],p["x"],p["z"],p["speed"],p["yaw"])
        if prev*p["speed"]<0:order.append(p["wall"])
        prev=p["speed"]
    assert order[-3:]==[997,1198,1191] and p["floor"]==1508
    cp=g.save_state()
    for h in (-7136,-7408):
        g.load_state(cp)
        g.write("gMarioState.faceAngle[1]",h)
        for t in range(3674,3680):
            tick(g,CENTER,held)
            p=observe(g,s)
            if p["wall"]:print(t,p["wall"],p["floor"],p["x"],p["z"],p["speed"],p["yaw"],p["events"])
            if t==3674:
                assert p["wall"]==1189 and p["speed"]==316.78070068359375
                assert p["yaw"]==(-14514 if h==-7136 else -14242)
            assert "pair" not in p["events"]


if __name__=="__main__":
    movie=Path(sys.argv[1])
    assert replay(movie,True)==replay(movie,False)
    print("Two A histories agree on the table leaders.")
    for held in (True,False):
        experiment(movie,held)
        early(movie,held)
