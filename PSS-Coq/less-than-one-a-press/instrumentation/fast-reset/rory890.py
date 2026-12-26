"""JP window replays. No movement state supplied. Kieran developed the opening.
Compare both A histories, the last east-side turn, the corner and the drop.
"""
import sys
from pathlib import Path
from collections import Counter

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import _driver, UP, MOVE, CENTER
from controller_transitions import alternatives
from movement1512 import advance
from heading_replays import late_choices
from west1193_rory import physical
from air_landing import describe

# Template, edits, last walking input, contact, signed speed after contact.
CASES = {
    "positive": ("fast44", {}, (-23,-79), 3719, 269.883850),
    "close": ("close", {3603:(-103,-31)}, (-50,-104), 3716, 263.119781),
    "incidence": ("short", {3601:(-32,120),3618:(-114,90),3625:(-28,46)},
                  (-57,-122), 3716, 265.715240),
    "precise": ("fast44", {3601:(-126,60),3625:(-39,54)}, (-62,-112), 3720, -260.867767),
    "negative": ("fast44", {3601:(115,-16),3614:(-107,28)}, (-66,-119), 3720, -261.602844),
    "shallow": ("side", {3601:(-34,-54),3623:(-68,48),3625:(-31,38)},
                (-50,-124), 3749, 239.360016),
    "earlyDrop": ("batch10-5570", {3626:(-68,-98)}, (-45,-128), 3713, -275.783844),
    "otherEnd": ("fast44", {}, (-56,-124), 3710, 278.883850),
    "fast": ("fork", {3603:(34,-51)}, (-73,64), 3687, -303.035492),
}


def plan(case):
    name, edits, aim, t, speed = CASES[case]
    paths = _driver()["S"]["paths"]()
    paths.update({k:[p[i] for i in sorted(p)] for k,p in late_choices()})
    pads = dict(enumerate(paths[name][:-2],3585))
    pads.update({i:(0,*xy) for i,xy in edits.items()})
    walk = max(pads)+1
    pads[walk] = (UP,*aim)
    pads[walk+1] = MOVE
    return pads,walk,t,speed


def survey(movie,held):
    g,s = _driver()["S"]["start"](movie,held)
    root = g.save_state()
    result = []
    count = Counter()
    for case in CASES:
        g.load_state(root)
        pads,walk,t,speed = plan(case)
        base,check,turns = {},{},[]
        for i in range(3585,t+7):
            if i >= t-9 or i in (walk-1,walk,walk+1):
                check[i] = g.save_state()
            p = advance(g,s,pads.get(i,CENTER),held)
            base[i] = p
            if i>walk+1 and p["speed"]*base[i-1]["speed"]<0:
                turns.append((i,p["wall"]))
            if i>=t-1 and i<=t+2:
                print(case,held,i,describe(p),p["pushes"],flush=True)
        drop = min(i for i in base if i>=t and "air" in base[i]["events"])
        print(case,turns,drop,flush=True)
        hit = base[t]
        assert abs(hit["speed"]-speed)<.00001
        if case=="otherEnd":
            assert turns[-1]==(t,881) and hit["vz"]<0 and hit["vx"]>0
        elif case=="fast":
            assert turns[-1]==(t,890) and drop==3691
        else:
            assert any(u==894 and v==1050 for u,v in zip(hit["pushes"],hit["pushes"][1:]))
            assert turns[-1]==(t-4,890)
            assert hit["vx"]<0 and hit["vz"]>0
            assert drop==t+(case!="earlyDrop")
            if drop!=t:
                assert hit["action"]=="decelerating" and hit["floor"]==1541
                assert 1478<=hit["x"]<=1481 and -2787<=hit["z"]<=-2785
                assert base[drop]["x"]<1456 and base[drop]["yaw"]==hit["yaw"]
        assert base[drop]["floor"]==1653 and base[drop]["action"]=="freefall"
        for start in sorted({turns[-1][0]-1,turns[-1][0],t-1,t,drop,walk-1,walk,walk+1}):
            early = start<=walk+1
            for _,_,seq in alternatives(pads.get(start,CENTER)):
                g.load_state(check[start])
                changed = False
                for i in range(start, start+8 if early else drop+1):
                    j = i-start
                    p = advance(g,s,seq[j] if j<len(seq) else pads.get(i,CENTER),held)
                    if physical(p)!=physical(base[i]):
                        changed = True
                    assert not set(p["events"]).intersection(("box","child","pickup"))
                    if p["action"]=="braking":
                        count["braking observations"]+=1
                        if not early:
                            print("late braking",case,start,seq,i,describe(p))
                count["early" if early else "late"]+=1
                if changed:
                    count["different early" if early else "different late"]+=1
                    if not early:print("different",case,start,seq)
        result.append((turns,physical(hit),physical(base[drop])))
    print(held,count,flush=True)
    assert count["different late"]==0
    return result


if __name__=="__main__":
    held=survey(Path(sys.argv[1]),True)
    up=survey(Path(sys.argv[1]),False)
    assert held==up
