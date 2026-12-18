"""Controller-only comparisons at wall 1201, preserving both speed signs."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from yaw20560_walk import S, wrap, inspect
from movement1512 import advance, CENTER, MOTION
from controller_transitions import alternatives, WIDTH
from controller_starts import MOVE, B, UP

# Suffixes start at 3623. Keep B + C-up only on the first kick poll.
KICK = [(0,-38,-126),(B|UP,22,110)] + [
    (0,x,y) for x,y in [(21,110),(21,110),(21,110),(20,110),(19,110),
                         (19,110),(18,110),(18,111),(17,111),(17,111)]
] + [CENTER]*3 + [(0,0,127)]*3 + [(UP,0,127),MOVE]
EXACT = [(0,-37,-122),(B|UP,17,111)] + [
    (0,x,y) for x,y in [(16,111),(16,111),(15,111),(15,111),(14,111),
                         (14,111),(13,111),(13,111),(12,111),(10,112)]
] + [CENTER]*3 + [(0,0,127),(0,-58,-120),(0,0,127),(UP,0,127),MOVE]


def schedules():
    paths=S["paths"]()
    short=paths["short"][:41]+[(UP,-54,-125),MOVE]
    short[18]=(0,77,-24)
    short[19]=(2,*short[19][1:])
    return {"short":short,
            "kick":paths["fast44"][:38]+KICK,
            "exact":paths["fast44"][:38]+EXACT}


def direction(p):
    return wrap(p["yaw"] + (32768 if p["speed"]<0 else 0))


def compare_inputs(g,s,held,key,path,states,ref):
    counts=Counter()
    for start,cp in states.items():
        for family,label,seq in alternatives(path.get(start,CENTER)):
            g.load_state(cp)
            events=set()
            for t in range(start,3741):
                u=seq[t-start] if t-start<len(seq) else path.get(t,CENTER)
                p=advance(g,s,u,held)
                if p is None:
                    break
                if t not in ref or any(p[f]!=ref[t][f] for f in MOTION):
                    events.add("motion")
                if "pair" in p["events"]:
                    events.add("pair")
                if 1201 not in p["pushes"]:
                    continue
                events.add("1201")
                if p["speed"]>0 and 20560<=p["yaw"]<=20575:
                    events.add("positiveBin")
                    print("positive",key,held,start,family,label,t,inspect(p),flush=True)
                if p["speed"] and direction(p)==20560:
                    events.add("exactTravel")
                    if abs(p["speed"])>=306:
                        events.add("fastExact")
            counts.update(events)
            counts["tested"]+=1
    assert counts["tested"]==WIDTH*len(states)
    print("compare",key,held,sorted(counts.items()),flush=True)


def run(g,s,root,held,key,pads,compare):
    g.load_state(root)
    path=dict(enumerate(pads,3585))
    contact=3688 if key=="short" else 3728
    windows=([3603,3604,3625,3626,3627,3683,3687,3688] if key=="short" else
             [3623,3624,3634,3639,3641,3642,3727,3728])
    states,ref,turns={},{},[]
    for t in range(3585,3741):
        if t in windows:
            states[t]=g.save_state()
        p=advance(g,s,path.get(t,CENTER),held)
        if p is None:
            break
        ref[t]=p
        if t>max(path) and p["speed"]*ref[t-1]["speed"]<0:
            turns.append((t,p["wall"],p["yaw"]))
        assert "pair" not in p["events"]
    if key!="short" and not held:
        assert ref[3624]["action"]=="move punching"
        print("A up",key,inspect(ref[3624]),"1201",any(1201 in p["pushes"] for p in ref.values()))
    else:
        p=ref[contact]
        assert p["wall"]==1201 and p["speed"]*ref[contact-1]["speed"]<0
        assert p["first"] and p["request"]
        expected={"exact":(-12208,-265.3584289550781),"kick":(-12201,-265.4158630371094),
                  "short":(20156,298.1250915527344)}
        assert (p["yaw"],p["speed"])==expected[key]
        print("turns",key,held,turns)
        print("mouth",max(path),inspect(ref[max(path)]))
        for t in range(contact-1,contact+3):
            q=ref[t]
            print(t,inspect(q),direction(q),"dXZ",q["x"]-ref[t-1]["x"],q["z"]-ref[t-1]["z"])
    if compare:
        compare_inputs(g,s,held,key,path,states,ref)


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("movie",type=Path)
    parser.add_argument("--compare",action="store_true")
    parser.add_argument("--case",choices=schedules())
    args=parser.parse_args()
    for held in (True,False):
        g,s=S["start"](args.movie,held)
        root=g.save_state()
        for key,pads in schedules().items():
            if not args.case or key==args.case:
                run(g,s,root,held,key,pads,args.compare)
