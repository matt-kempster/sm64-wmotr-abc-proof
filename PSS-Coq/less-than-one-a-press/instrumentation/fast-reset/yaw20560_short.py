"""Input witnesses for the inverse yaw bin of the short 1201 order."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from yaw20560_contact import schedules
from yaw20560_walk import S, inspect
from movement1512 import advance, CENTER
from controller_transitions import alternatives, WIDTH

# Desired facing at 3627 -> 3603 stick, 3604 camera buttons, 3626 C-up stick
CASES = {
    -7917: (30,-58,1,-73,-125),
    -7916: (80,-21,0,-66,-127),
    -7915: (43,11,1,-72,-123),
    -7914: (81,-17,1,-75,-128),
    -7913: (15,87,1,-75,-127),
    -7912: (13,-86,0,-66,-128),
    -7911: (77,-24,2,-60,-126),
    -7910: (73,-28,0,-44,-83),
    -7909: (30,-58,1,-69,-118),
    -7908: (80,-21,0,-62,-119),
    -7907: (43,11,1,-73,-125),
    -7906: (81,-17,1,-72,-123),
    -7905: (15,87,1,-72,-122),
    -7904: (-14,-51,2,-57,-120),
    -7903: (77,-24,2,-59,-124),
    -7902: (25,60,2,-60,-126),
}
ORDER = [770,779,770,779,783,1129,1209,1054,1156,997,1195,1014,1201]


def path(h):
    pads = dict(enumerate(schedules()["short"],3585))
    if h in CASES:
        u,v,c,x,y = CASES[h]
        pads[3603] = (0,u,v)
        pads[3604] = (c,*pads[3604][1:])
        pads[3626] = (8,x,y)
    return pads


def replay(g,s,held,root,h,compare,counts):
    pads=path(h)
    g.load_state(root)
    states,ref,turns={},{},[]
    for t in range(3585,3696):
        if t in (3603,3604,3625,3626,3627,3630,3646,3651):
            states[t]=g.save_state()
        p=advance(g,s,pads.get(t,CENTER),held)
        ref[t]=p
        assert p is not None and "pair" not in p["events"]
        if t>3627 and p["speed"]*ref[t-1]["speed"]<0:
            turns.append((t,p["wall"],p["yaw"]))
    assert ref[3627]["yaw"]==h and ref[3627]["action"]=="decelerating"
    if h in CASES:
        assert [(t,w) for t,w,y in turns[:5]]==[(3630,770),(3634,779),(3638,770),(3642,779),(3646,770)]
        assert all(1201 not in p["pushes"] for p in ref.values())
    else:
        assert [w for t,w,y in turns[:13]]==ORDER
    print("JP",held,h,inspect(ref[3627]),turns,flush=True)
    if h in (-7902,-7903,-7498) and held:
        for t in (3629,3630,3631,3646,3651):
            print(t,inspect(ref[t]),ref[t]["pushes"])
    if compare and h in CASES:
        for start,cp in states.items():
            for family,label,seq in alternatives(pads.get(start,CENTER)):
                g.load_state(cp)
                events=set()
                branch=[]
                last=ref[start-1]
                for t in range(start,3696):
                    pad=seq[t-start] if t-start<len(seq) else pads.get(t,CENTER)
                    p=advance(g,s,pad,held)
                    if p is None:
                        break
                    if t==3627 and -7917<=p["yaw"]<=-7902:
                        events.add("inverse")
                    if t>3627 and p["speed"]*last["speed"]<0:
                        branch.append(p["wall"])
                    if "pair" in p["events"]:
                        events.add("pair")
                    if 1201 in p["pushes"] and p["speed"]>0 and 20560<=p["yaw"]<=20575:
                        events.add("positive")
                        print("candidate",held,h,start,family,label,t,inspect(p),flush=True)
                    last=p
                walls=[w for t,w,a in turns if t<start]+branch
                if walls[:5]==ORDER[:5]:
                    events.add("first5")
                    if start>3627 or "inverse" in events:
                        events.add("first5inverse")
                counts.update(events)
                counts["tested"]+=1
    return tuple(inspect(p) for p in ref.values())


def run(movie,held,keys,compare):
    g,s=S["start"](movie,held)
    root=g.save_state()
    counts=Counter()
    results={h:replay(g,s,held,root,h,compare,counts) for h in [-7498]+keys}
    if compare:
        assert counts["tested"]==WIDTH*8*len(keys)
        print("comparisons",held,sorted(counts.items()),flush=True)
    return results


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("movie",type=Path)
    parser.add_argument("--compare",action="store_true")
    parser.add_argument("--case",type=int,choices=CASES)
    args=parser.parse_args()
    keys=[args.case] if args.case else list(CASES)
    on,off=[run(args.movie,a,keys,args.compare) for a in (True,False)]
    assert on==off
