"""Controller replays for the westward walk before 1136. See docs/joint-landing.md."""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import joint_fast as fast
from joint3603 import EVENTS, replay
from controller_starts import UP, CENTER, MOVE, tick
from controller_transitions import MOTION, alternatives, WIDTH
from movement1512 import advance

# Last air stick, walk count, eastward bit mask (earliest first), sample, wall, speed, yaw.
CASES = [
    (-30,-128,5,0,3676,1188,314.3839416503906,-4196),
    (-45,-25,6,48,3677,1037,312.200408935546875,15626),
    (-118,112,6,48,3679,1190,-308.985321044921875,20476),
    (34,61,8,20,3679,1189,-308.24127197265625,-24158),
    (-62,-35,6,48,3677,1188,312.6922607421875,-4196),
    (31,76,9,449,3681,1188,306.0001525878906,-4196),
]


def pads(x,y,d,mask):
    seq = [(0,x,y)] + [CENTER]*3
    seq.extend((UP if i==d-1 else 0, 127 if mask & (1<<i) else -128, 0) for i in range(d))
    return dict(enumerate(seq+[MOVE],3603))


def test(movie,held,out,menu):
    g,floors = fast.start(movie,held)
    root = g.save_state()
    tests = changed = late = edits = pairs = 0
    for index,(x,y,d,mask,t,w,v,h) in enumerate(CASES):
        path=pads(x,y,d,mask)
        rows,turns,events = replay(g,floors,root,held,path)
        assert not events
        p=rows[t]
        assert (p["wall"],p["speed"],p["yaw"]) == (w,v,h)
        assert ((t,w) in turns) == (w!=1189)
        start=next(n for n,wall in turns if wall==1200)
        bend=next(n for n,wall in turns if wall in (1192,1193))
        print(held,index,[wall for n,wall in turns if n<=t],bend,rows[bend]["speed"],
              t,p["wall"],p["speed"],p["yaw"],p["x"],p["z"])
        # The final two examples are from the separate two-heading test.
        if out is not None and held and index<4:
            for n in range(start-1,t+1):
                r=rows[n]
                print(index,n,r["x"],r["y"],r["z"],r["speed"],r["yaw"],r["floor"],file=out)
        if not menu:
            continue
        g.load_state(root)
        starts=[3606+d,3607+d,start-1,start,bend-1,bend,bend+1,t-1,t]
        assert len(set(starts))==len(starts)
        for n in range(3603,t+1):
            pad=path.get(n,CENTER)
            if n in starts:
                cp=g.save_state()
                for family,label,seq in alternatives(pad):
                    g.load_state(cp)
                    diff=False
                    seen=set()
                    for k in range(n,t+9):
                        q=advance(g,floors,seq[k-n] if k-n<len(seq) else path.get(k,CENTER),held)
                        if q is None:
                            break
                        diff |= any(q[m]!=rows[k][m] for m in MOTION)
                        seen.update(EVENTS.intersection(q["events"]))
                    tests+=1
                    changed+=diff
                    if n>=start-1:
                        late+=1
                        edits+=diff
                    if seen:
                        pairs+=1
                        print("inspect",index,n,family,label,seen)
                g.load_state(cp)
            tick(g,pad,held)
    if menu:
        assert tests == len(CASES)*9*WIDTH
        print("menu",held,tests,changed,late,edits,pairs)


def prepared(movie,held):
    """One supplied direction change, after approaching 1189 from 1193."""
    g,floors = fast.start(movie,held)
    root = g.save_state()
    for index,t,v,h in ((0,3675,314.3839416503906,-7617), (3,3679,307.24127197265625,-7617),
                        (4,3676,312.6922607421875,-7617), (4,3676,312.6922607421875,-7616),
                        (5,3680,306.0001525878906,-7616)):
        g.load_state(root)
        path = pads(*CASES[index][:4])
        rows,_,events=replay(g,floors,root,held,path,t)
        assert not events and rows[t]["yaw"]==-24158
        g.write("gMarioState.faceAngle[1]",h)
        for n in range(t+1,t+17):
            p=advance(g,floors,CENTER,held)
            if p is None:
                break
            assert not EVENTS.intersection(p["events"])
            if n==t+1:
                assert (p["wall"],p["speed"],p["yaw"])==(1189,v,-21650-h)
            if n<=t+6:
                print("prepared",held,index,n,p["x"],p["z"],p["speed"],p["yaw"],p["wall"],p["action"])


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    parser.add_argument("--states",type=Path)
    parser.add_argument("--menu",action="store_true")
    args=parser.parse_args()
    if args.states:
        with args.states.open("w") as out:
            test(args.movie,True,out,args.menu)
    else:
        test(args.movie,True,None,args.menu)
    test(args.movie,False,None,args.menu)
    for held in (True,False):
        prepared(args.movie,held)
