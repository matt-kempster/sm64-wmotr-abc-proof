"""Check fixed post-kick controls and the actual return of air steering in JP."""
from collections import Counter
from pathlib import Path
from math import hypot
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from movement1512 import advance, baseline, _driver, paths, observe
from controller_starts import B, UP, CENTER, tick
from controller_transitions import original_alternatives as alternatives, MOTION
from kick1512 import keyframe, steer
from kickturns import branch, kicks, exits


def air(g,s,root,row,held):
    g.load_state(root)
    pads,original,states=baseline(g,s,held,row)
    target={1:3678,9043:3679,14485:3674}[row]
    leave=next(i for i in range(target,3701) if original[i]["action"]=="freefall")
    assert leave=={1:3686,9043:3687,14485:3688}[row]
    # Use opposite raw sticks separately before every original poll.
    for t in range(target,leave+2):
        probes=[]
        for x in (-120,120):
            g.load_state(states[t])
            obs=advance(g,s,(0,x,0),held)
            probes.append(tuple(obs[k] for k in MOTION))
        if t<=leave:
            assert probes[0]==probes[1]==tuple(original[t][k] for k in MOTION)
        else:
            assert probes[0]!=probes[1]
    g.load_state(states[leave+1])
    prev=original[leave]
    assert prev["request"] and prev["first"]
    crossed=False
    for t in range(leave+1,3740):
        p=advance(g,s,steer(prev),held)
        assert p and "pair" not in p["events"]
        if p["action"]!="freefall":
            print(row,held,"boundary",keyframe(t,p,prev))
            break
        assert not p["request"] and not p["first"]
        if t==leave+1:
            print(row,held,"air",keyframe(leave,prev,original[leave-1]),"control",keyframe(t,p,prev))
        if p["speed"]>=306 and not crossed:
            print(row,held,"306",keyframe(t,p,prev))
            crossed=True
        prev=p
    assert crossed


def sequence(g,s,root,row,w,a,e,coast=False):
    original=paths()[row]
    path=list(original[:22])
    if coast:
        path[17]=(0,w,path[17][2])
        return path+[(B|UP,0,0)]+[CENTER]*9+[(0,0,a)]+[CENTER]*3+exits()[e]
    g.load_state(root)
    for u in path:tick(g,u,True)
    return path+branch(g,s,kicks(original)[w],a,exits()[e])


def verify(g,s,root,held,name,path,t0,wall):
    g.load_state(root)
    pads=dict(enumerate(path,3585))
    states={}
    ref={}
    turns=[]
    k=next(t for t,u in pads.items() if u[0]&B)
    prev=observe(g,s)
    end=t0+15
    for t in range(3585,end+1):
        if t>=k-1:states[t]=g.save_state()
        p=advance(g,s,pads.get(t,CENTER),held)
        if not p:break
        ref[t]=p
        if t==k:
            print(name,held,"attack",p["action"])
            assert p["action"]==("jump kick" if held else
                                 "punching" if pads[t][1:]==(0,0) else "move punching")
        if not held and t==k:break
        assert not {"pair","pickup"}.intersection(p["events"])
        if prev["speed"]*p["speed"]<0:turns.append(p["wall"])
        if t in (k+10,3584+len(path),t0-1,t0,t0+1,t0+5):
            print(name,keyframe(t,p,prev),p["pushes"])
        prev=p
    if not held:return
    assert ref[t0]["wall"]==wall
    assert (ref[t0]["speed"],ref[t0]["yaw"])==EXPECTED[name]
    print("turns",turns)
    stats=Counter()
    latest=None
    for start in [k-1,k,k+10,k+14,3584+len(path),*range(t0-6,t0+2)]:
        for family,label,seq in alternatives(pads.get(start,CENTER)):
            g.load_state(states[start])
            flags=set()
            for t in range(start,end+1):
                pad=seq[t-start] if t-start<len(seq) else pads.get(t,CENTER)
                p=advance(g,s,pad,held)
                if not p:
                    flags.add("exit")
                    break
                if any(p[key]!=ref[t][key] for key in MOTION):
                    flags.add("motion")
                    latest=start
                    if t==t0:flags.add("turnChanged")
                if "pair" in p["events"]:flags.add("pair")
            stats.update(flags)
            stats["tested"]+=1
    print(name,"movement",stats,latest,flush=True)
    assert stats["tested"]==312 and not stats["pair"] and latest==3584+len(path)

CASES={
    "west1511":(1,1,288,1,False,3687,1038),
    "fork1511":(14485,2,3520,1,False,3687,1038),
    "coast1184":(9043,36,60,4,True,3691,1184),
    "coast1189":(1,-44,72,0,True,3713,1189),
}
EXPECTED={
    "west1511":(308.3280944824219,23410),
    "fork1511":(307.25103759765625,23410),
    "coast1184":(288.2737121582031,8508),
    "coast1189":(267.3941955566406,-5792),
}

def main(movie):
    saved={}
    for held in (True,False):
        g,s=_driver()["S"]["start"](movie,held)
        root=g.save_state()
        for row in paths():
            air(g,s,root,row,held)
        for name,(row,w,a,e,coast,t,wall) in CASES.items():
            if held:
                saved[name]=sequence(g,s,root,row,w,a,e,coast)
            verify(g,s,root,held,name,saved[name],t,wall)


if __name__=="__main__":
    main(Path(sys.argv[1]))
