"""Controller entries to 1191 without turning on 1198. See front1191.md."""
from argparse import ArgumentParser
from pathlib import Path
import sys, runpy
sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import _driver, tick, CENTER, MOVE
from controller_observe import observe
from fast1198 import button_check

def routes():
    paths = _driver()["S"]["paths"]()
    side = paths["side"][:40] + [(0,-74,-125), (8,-62,-128), MOVE]
    east = paths["east"][:41] + [(8,-31,-70), MOVE]
    east[17] = (0,-128,4)
    bend = [(0,-78,-117)]*14 + [(0,-83,-118),(0,0,-117),(0,0,-117),
        (0,-35,-114),(0,-28,-117),(0,-6,-5),(0,-7,-3),(0,-4,-6),
        (0,-111,-120),(0,-115,-102),(0,-120,-88),(0,-125,-75),(8,-120,-58),MOVE]
    approach = [(0,-15,-120)] + [(0,-15,-119)]*5 + [(0,-16,-120)]*4 + [(0,-17,-127)]*3 + [
        (0,-17,-121),(0,-18,-128),(0,0,-117)]
    repeat = approach + [(0,11,-124),(0,-116,-78),(0,-28,-117),(0,-6,-5),(0,-7,-3),(0,-4,-6),
        (0,-10,-128),(0,-128,-128),(0,-127,-105),(0,-126,-86),(0,-128,-71),(8,-69,-122),MOVE]
    high = approach + [(0,-5,-118),(0,-17,-118),(0,-28,-117),(2,-6,-5),(0,-7,-3),(0,-4,-6),
        (0,-102,-128),(0,-105,-109),(0,-123,-106),(0,-125,-89),(8,-122,-71),MOVE]
    direct = approach + [(0,0,-117),(0,-32,-106),(0,-71,-85),(0,-6,-5),(0,-7,-3),(0,-4,-6),(8,9,-31),MOVE]
    return {"direct":direct, "side":side, "east":east, "bend":bend, "repeat":repeat, "high":high}

TARGETS = {
    ("direct",3674): (316.58746337890625,8508,1509),
    ("side",3687): (301.88385009765625,-58,1501),
    ("east",3706): (279.3603820800781,-8576,1501),
    ("repeat",3675): (-314.72174072265625,-24158,1507),
    ("high",3672): (-318.3839416503906,-24158,1502),
}

def fast_comparison(g,surfaces,start,held):
    # Change the facing only at the end of 3618 on the faster reset.
    from fast1001 import controls
    pads=controls(13292)
    pads[18]=(0,-30,-128)
    g.load_state(start)
    for t in range(3585,3619):
        tick(g,pads[t-3585] if t<=3608 else CENTER,held)
    p=observe(g,surfaces)
    assert (p["speed"],p["yaw"]) == (-372.7271423339844,0)
    cp=g.save_state()
    for yaw,last in [(-4937,3669),(-969,3679)]:
        g.load_state(cp)
        g.write("gMarioState.faceAngle[1]",yaw)
        speed=p["speed"]
        turns=[]
        for t in range(3619,last+1):
            tick(g,CENTER,held)
            q=observe(g,surfaces)
            if q["speed"]*speed<0:
                turns.append(q["wall"])
            speed=q["speed"]
        print("comparison",held,yaw,last,turns,q["x"],q["z"],speed,q["yaw"])
        if yaw==-4937:
            assert turns==[1140,1002,1015,1199,1191]
            assert (speed,q["yaw"])==(321.7271423339844,1755)
        else:
            assert 1198 not in turns and 1191 in turns
            assert (speed,q["yaw"])==(311.7271423339844,3339)

def run(movie,held,sweep):
    g,surfaces = _driver()["S"]["start"](movie,held)
    start = g.save_state()
    history=[]
    for name,pads in routes().items():
        g.load_state(start)
        print(name,held)
        for pad in pads:
            tick(g,pad,held)
            assert not (g.read('gPlayer1Controller.buttonPressed') & 0x8000)
        seen = set()
        p = observe(g,surfaces)
        print("start",3584+len(pads),p["x"],p["y"],p["z"],p["speed"],p["yaw"],p["floor"])
        prev=p["speed"]
        saved = None
        entry = None
        for t in range(3585+len(pads),3715):
            tick(g,CENTER,held)
            p=observe(g,surfaces)
            assert "pair" not in p["events"]
            history.append(tuple(p[k] for k in ("x","y","z","yaw","speed","floor","pushes","action")))
            if (name,t) in TARGETS:
                seen.add(t)
                assert (p["speed"],p["yaw"],p["floor"]) == TARGETS[name,t]
            if sweep and (name,t) in {("direct",3668),("direct",3669),("direct",3673),
                                      ("direct",3674),("repeat",3671),("repeat",3672),
                                      ("repeat",3675),("high",3672)}:
                button_check(g,surfaces,held)
                print("identical next movement",name,t,held,2304)
            if name=="direct" and t==3674:
                entry=g.save_state()
                print("entry",p)
            if t == {"repeat":3675, "high":3672}.get(name):
                saved=(t,g.save_state())
            if p["speed"]*prev<0 or p["action"]!="decelerating" or name in ("repeat","high") and 3672<=t<=3680:
                print(t,p["wall"],p["x"],p["z"],p["speed"],p["yaw"],p["floor"],p["action"])
            prev=p["speed"]
            if p["action"]!="decelerating":
                break
        assert seen == {t for key,t in TARGETS if name==key}
        if entry:
            tail=runpy.run_path(str(Path(__file__).resolve().parents[1]/"bypass-1192/positive-join.py"))["TAIL"]
            tail[:3] = [(0,-109,56), (0,8,39), (0,-115,-23)]
            for a in [None,*range(-14033,-14015)]:
                g.load_state(entry)
                if a is not None:
                    g.write("gMarioState.faceAngle[1]",a)
                events={}
                for j in range(1+len(tail)):
                    tick(g,tail[j-1] if j else CENTER,held)
                    if g.read("gCurrLevelNum")!=27 or g.read("gCurrentArea").is_null(): break
                    p=observe(g,surfaces)
                    if j==0 and a is not None:
                        if "pair" not in p["events"]:break
                        print("drop",a,p["x"],p["y"],p["z"],p["speed"],p["action"])
                    if j==2 and a is not None:
                        assert p["floor"] == 1033 and p["action"] == "freefall land"
                    for tag in ("pair","box","child","pickup"):
                        if tag in p["events"]:events.setdefault(tag,3675+j)
                expect = {}
                if a is not None and -14032 <= a <= -14017:
                    expect["pair"] = 3675
                    if held:
                        expect.update(box=3736,child=3745,pickup=3848)
                assert events == expect, (a,held,events)
                if events:print("JP",a,events)
        if saved:
            t0, old = saved
            g.load_state(old)
            g.write("gMarioState.faceAngle[1]",-4832)
            print("changed")
            turns=[]
            prev=g.read("gMarioState.forwardVel")
            for t in range(t0+1,t0+17):
                tick(g,CENTER,held)
                p=observe(g,surfaces)
                assert "pair" not in p["events"]
                if p["speed"]*prev < 0:
                    turns.append(p["wall"])
                prev=p["speed"]
                if t==3685 and name=="repeat":
                    assert turns == [1191,1037,1190,1037]
                    assert (p["speed"],p["yaw"]) == (-304.72174072265625,-7328)
                if t==3673 and name=="high":
                    assert turns == [1191] and p["yaw"]==-7438 and p["speed"]==317.3839416503906
                if p["wall"]: print(t,p["wall"],p["x"],p["z"],p["speed"],p["yaw"],p["floor"],p["action"])
    fast_comparison(g,surfaces,start,held)
    return history

if __name__ == "__main__":
    parser=ArgumentParser()
    parser.add_argument("movie",type=Path)
    parser.add_argument("--sweep",action="store_true")
    args=parser.parse_args()
    held=run(args.movie,True,args.sweep)
    up=run(args.movie,False,args.sweep)
    assert held==up
