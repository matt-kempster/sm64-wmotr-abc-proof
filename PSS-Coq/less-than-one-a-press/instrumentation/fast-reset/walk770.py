"""JP control checks for the −5720 turn. See walk770.md."""
import sys
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parent))
from controller_starts import tick, CENTER, MOVE, _driver, _suffix
from controller_observe import observe

# Replace 3602, 3603, then 3623 through 3627 of the side template.
# The final stick taps C-up. All A inputs follow the inherited history.
CASES={
    3:[(-17,-118),(-28,-117),(-115,19),(-44,81),(-45,-128),(-28,-113),(-43,-126)],
    4949:[(-17,-118),(-28,-117),(-115,19),(-44,81),(-43,-126),(-43,-115),(-43,-126)],
    14966:[(-127,84),(44,85),(-115,19),(-64,-128),(-58,-126),(-65,-126),(-53,-124)],
}


def pads(side, key):
    altered = [(0,x,y) for x,y in CASES[key]]
    return side[:17]+altered[:2]+side[19:38]+altered[2:-1]+[(8,*altered[-1][1:]),MOVE]


def finish(g,s,held,arrival,shift=0):
    """Separate comparisons after the unmodified controller arrival."""
    tail = _suffix("fast-5057")
    for speed,yaw in ((False,False),(True,False),(False,True),(True,True)):
        g.load_state(arrival)
        if speed:
            g.write("gMarioState.forwardVel",-316.4140625)
        if yaw:
            g.write("gMarioState.faceAngle[1]",-7312)
        events = {}
        for t in range(3692,3870):
            pad = tail[t-16-3585] if 3697<=t<=3755 else CENTER
            pad = {3699:(0,72,80),3704:(0,69,83)}.get(t,pad)
            tick(g,pad,held)
            if g.read("gCurrLevelNum")!=27 or g.read("gCurrentArea").is_null():break
            p = observe(g,s)
            if speed and yaw and t in (3692,3696,3698):
                print(t+shift,p["floor"],p["x"],p["z"],p["speed"],p["yaw"],p["wall"])
                if t==3698:assert p["floor"]==1033
            for tag in ("pair","box","child","pickup"):
                if tag in p["events"]:events.setdefault(tag,t)
        print("comparison",held,speed,yaw,{k:t+shift for k,t in events.items()})
        expected={"pair":3696} if speed and yaw else {}
        if speed and yaw and held:expected.update(box=3757,child=3766,pickup=3869)
        assert events==expected


def run(movie, held):
    session = _driver()["S"]
    side = session["paths"]()["side"]
    g,s = session["start"](movie,held)
    root = g.save_state()
    traces = {}
    for key in CASES:
        g.load_state(root)
        history = []
        turns = []
        late = None
        arrival = None
        print("case",key,held)
        path = pads(side,key)
        for t in range(3585,3710):
            tick(g,path[t-3585] if t < 3585+len(path) else CENTER,held)
            p = observe(g,s)
            event = t>=3629 and history[-1][3]*p["speed"] < 0
            state = tuple(p[k] for k in ("x","y","z","speed","yaw","floor","wall","action","pushes"))
            history.append(state)
            if event:
                turns.append(p["wall"])
                if p["wall"]==1191:
                    late=t+2
            if t in (3618,3626,3627,3628,3631,3632,3633,late) or event:
                print(t,*state[:8])
            if t in (3627,3628):assert p["yaw"]==-5720
            if t==3628:assert p["action"]=="decelerating"
            if t==late:
                assert p["floor"]==1508 and p["yaw"]==-28856
                if key==14966:
                    assert t==3691 and p["speed"]==-295.3896179199219
                    arrival=g.save_state()
            if t>=3628:
                assert "pair" not in p["events"]
                if p["action"]!="decelerating":break
        print("turns",turns)
        if key!=3:
            assert turns[:8]==[770,779,770,1130,1139,997,1198,1191] and late
        if key==14966:
            assert arrival is not None
            finish(g,s,held,arrival)
        traces[key]=history
    return traces


if __name__=="__main__":
    movie = Path(sys.argv[1])
    assert run(movie,True)==run(movie,False)
    print("Both A histories agree.")
