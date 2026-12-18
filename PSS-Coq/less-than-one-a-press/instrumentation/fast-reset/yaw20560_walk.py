"""JP controller checks for +20560 and the inverse headings before 1135.

Fast44 after the ordinary window entry and floor 982 charge. A is inherited
or up throughout. No action, facing or position is supplied.
"""
from argparse import ArgumentParser
from bisect import bisect
from collections import Counter
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from movement1512 import advance, CENTER, MOTION
from controller_transitions import alternatives, WIDTH
from controller_starts import MOVE, B, UP, tick

AIM = runpy.run_path(str(HERE/"aim-control.py"))
S, W, FAST, wrap = (AIM[k] for k in ("S","W","FAST","wrap"))

# Desired mouth facing -> (first relative aim, two absolute aims at wall
# 698, extra polls aiming at -3550). Use the camera on each individual poll.
LIP = {
    -2173: (-1979,-6300,-3800,0),
    -2172: (-2035,-6000,-3800,0),
    -2171: (-1657,-4500,-2500,1),
    -2170: (-1749,-4350,-2000,1),
    -2169: (-1979,-4200,-2000,1),
    -2168: (-2035,-4050,-2000,1),
    -2167: (-1266,-4800,-3000,1),
    -2166: (-1151,-4950,-3000,1),
    -2165: (-1129,-2460,-2000,2),
    -2164: (-1749,-6300,-4200,0),
    -2163: (-1910,-6300,-4200,0),
    -2162: (-2035,-6000,-3800,0),
    -2161: (-1657,-4500,-2500,1),
    -2160: (-1749,-4350,-2000,1),
    -2159: (-1979,-4200,-2000,1),
    -2158: (-2035,-4050,-2000,1),
}

# aim-fine.py --facing 20560. The final walking stick can use C-up,
# or delay the button until the next poll and add B.
REAR = [
    (-114,-120),(-123,-107),(-128,-92),(-124,-73),(-123,-58),
    (-127,-46),(-117,-31),(-123,-105),(-127,-73),(-124,-56),
    (-118,-41),(-127,-31),(28,-41),(44,-39),(44,-23),
    (61,-13),(28,9),(31,13),(74,29),(47,-44),
]


def mouth(g,held,sticks,angles,h):
    def aim(target):
        a = wrap(target - g.read("gMarioState.area.camera.yaw"))
        i = bisect(angles,a)
        nearest = min(angles[i-1],angles[i%len(angles)],key=lambda b: abs(wrap(b-a)))
        return sticks[nearest]

    first, a, b, extra = LIP[h]
    pads = []
    for offset in [first] + [-8192]*17:
        p = (0,*aim(g.read("gMarioState.faceAngle[1]")+offset))
        tick(g,p,held)
        pads.append(p)
    for target in [a,b] + [-3550]*extra:
        p = (0,*aim(target))
        tick(g,p,held)
        pads.append(p)
    return pads + [(UP,*aim(h)),MOVE]


def schedule(g,held,sticks,angles,key):
    if key in LIP:
        return mouth(g,held,sticks,angles,key)
    if key=="walk":
        return [(0,x,y) for x,y in REAR[:-1]] + [(UP,*REAR[-1]),MOVE]
    return [(0,x,y) for x,y in REAR] + [(B|UP,0,-120)]


def inspect(p):
    return (p["action"],p["floor"],p["wall"],p["yaw"],p["speed"],
            p["x"],p["z"],p["first"],p["request"])


def replay(g,s,root,held,sticks,angles,key,compare,show_pads):
    g.load_state(root)
    seq = schedule(g,held,sticks,angles,key)
    if show_pads and held:
        print("pads from 3607",key,seq)
    g.load_state(root)
    last = 3606 + len(seq)
    windows = [3607,last-3,last-2,last-1,last,last+1,3653,3675]
    path = dict(enumerate(seq,3607))
    reference,states = {},{}
    turns = []
    for t in range(3607,3691):
        if t in windows:
            states[t] = g.save_state()
        p = advance(g,s,path.get(t,CENTER),held)
        if p is None:
            break
        reference[t] = p
        if t>last and p["speed"]*reference[t-1]["speed"]<0:
            turns.append((t,p["wall"],p["yaw"]))
        assert not {"pair","box","child","pickup"}.intersection(p["events"])
    q = reference[last-1]
    p = reference[last]
    print("JP",held,key,last-1,inspect(q),last,inspect(p),"turns",turns,flush=True)
    if key in LIP:
        assert q["action"]=="walking" and q["floor"]==1783 and q["yaw"]==key
        assert p["action"]=="decelerating" and p["first"] and p["request"]
        assert p["floor"]==778 and p["speed"]<-358 and p["yaw"]==key
        assert any(770 in v["pushes"] for v in reference.values())
        assert all(1135 not in v["pushes"] and 1136 not in v["pushes"] for v in reference.values())
        assert turns[0][1]==1139
        assert all(1201 not in p["pushes"] for p in reference.values())
    else:
        assert q["yaw"]==20560 and q["speed"]==-362.88385009765625
        if key=="walk":
            assert p["yaw"]==-16384 and p["action"]=="decelerating"
        elif held:
            for t in range(last,last+5):
                v=reference[t]
                assert v["action"]=="jump kick" and v["yaw"]==20560 and v["speed"]<-350
                assert v["x"]==-7536
    if compare:
        counts=Counter()
        for start in windows:
            for family,label,trail in alternatives(path.get(start,CENTER)):
                g.load_state(states[start])
                changes=set()
                prior=reference.get(start-1)
                for t in range(start,3691):
                    pad=trail[t-start] if t-start<len(trail) else path.get(t,CENTER)
                    v=advance(g,s,pad,held)
                    if v is None:
                        break
                    if t not in reference or any(v[k]!=reference[t][k] for k in MOTION):
                        changes.add("motion")
                    if "pair" in v["events"]:
                        changes.add("pair")
                    if (v["wall"] in (1135,1136) and prior and -2173<=prior["yaw"]<=-2158
                            and v["speed"]*prior["speed"]<0):
                        changes.add("desired1135")
                    prior=v
                    if 1201 in v["pushes"]:
                        changes.add("touch1201")
                        if 20560<=v["yaw"]<=20575:
                            changes.add("desired1201")
                            print("candidate",key,held,start,family,label,t,inspect(v),flush=True)
                counts.update(changes)
                counts["tested"]+=1
        assert counts["tested"]==WIDTH*len(windows)
        print("changes",held,key,sorted(counts.items()),flush=True)
    return tuple(inspect(p) for p in reference.values())


def run(movie,held,keys,compare,show_pads):
    g,s=S["start"](movie,held)
    for pad in FAST:
        tick(g,pad,held)
    root=g.save_state()
    sticks=W["sticks"](g)
    angles=sorted(sticks)
    return {k:replay(g,s,root,held,sticks,angles,k,compare,show_pads) for k in keys}


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("movie",type=Path)
    parser.add_argument("--compare",action="store_true")
    parser.add_argument("--pads",action="store_true")
    parser.add_argument("--case",choices=[str(i) for i in LIP]+["walk","kick"])
    args=parser.parse_args()
    keys=[*LIP,"walk","kick"]
    if args.case:
        keys=[next(i for i in keys if str(i)==args.case)]
    on,off=[run(args.movie,a,keys,args.compare,args.pads) for a in (True,False)]
    for k in keys:
        if k!="kick":
            assert on[k]==off[k]
