"""JP controller checks for yaw and speed costs at selected action transitions.

Give the path to fast44.m64. The castle approach is prepared, then the JP
opening and every continuation in PSS are controller inputs. A stays held
from before the warp or stays up throughout. Sample numbers are post-update.

The standard menu overwrites pads for up to four polls, then the prefix's
normal continuation resumes by sample number. Compare the same-time
original to distinguish direct control from automatic turns. A push or an
action transition can still explain a changed facing. Counts are schedules,
not distinct game states. --trace saves all post-update observations as CSV.
"""
import argparse
from collections import Counter
import csv
from itertools import product
from math import hypot
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import _driver, _suffix, tick, B, Z, UP, CENTER
from controller_transitions import alternatives, WIDTH, MOTION
from movement1512 import advance
from crouch20560 import routes
from rollout20560 import schedule
from yaw20560_contact import schedules

# The first editable poll is t. The checkpoint precedes that poll.
WINDOWS = {
    "rear-aim": [3586,3603,3604,3606,3607,3608,3616,3625,3626,3627,3628,3632],
    "kick-punch": [3627,3629,3630,3631],
    "lip-landing": [3625,3634,3635,3637,3638,3639],
    "freefall-1136": [3662,3663,3664],
    "braking-b": [3627,3628,3629],
    "delayed-slide": [3628,3629],
    "turn": [3628,3629,3630,3655],
    "west": [3626,3627,3628],
    "roll": [3602,3603,3604,3605,3606,3620,3621,3622],
    "short": [3651,3652,3653,3654,3655,3656,3688],
}
DEPTH = 8


def all_pads():
    paths = {k: _suffix(k) for k in WINDOWS if k not in ("turn","west","short","roll")}
    crouch=routes()
    paths.update({k: crouch[k] for k in ("turn","west")})
    paths["short"] = schedules()["short"]
    return {**{k: dict(enumerate(v,3585)) for k,v in paths.items()}, "roll": schedule()}


def wrap(d):
    return (d + 32768) % 65536 - 32768


def metrics(prev,p):
    return (p["action"],round(p["speed"],6),p["yaw"],
            round(hypot(p["vx"],p["vz"]),6),
            round(hypot(p["x"]-prev["x"],p["z"]-prev["z"]),6))


def origin(g,s,root,pads,starts,held):
    g.load_state(root)
    states,ref={},{}
    for t in range(3585,max(starts)+DEPTH):
        if t in starts:
            states[t] = g.save_state()
        p = advance(g,s,pads.get(t,CENTER),held)
        assert p is not None
        ref[t] = p
    return states,ref


def run_menu(g,s,root,held,key,pads,writer):
    starts=WINDOWS[key]
    by_poll=Counter()
    states,ref=origin(g,s,root,pads,starts,held)
    for t in starts:
        before = ref[t-1]
        counts = Counter()
        actions = Counter()
        variants = list(alternatives(pads.get(t,CENTER)))
        assert len(variants)==WIDTH==30
        for j,(family,label,seq) in enumerate(variants):
            g.load_state(states[t])
            prev = before
            changed = set()
            retained = True
            first_delta = None
            for q in range(DEPTH):
                sample=t+q
                pad = seq[q] if q<len(seq) else pads.get(sample,CENTER)
                p = advance(g,s,pad,held)
                assert p is not None
                r = ref[sample]
                delta = wrap(p["yaw"]-r["yaw"])
                motion = any(p[f]!=r[f] for f in MOTION)
                if motion:
                    changed.add("motion")
                if delta:
                    changed.add("yaw")
                if p["act"]!=r["act"]:
                    changed.add("action")
                vel=hypot(p["vx"],p["vz"])
                distance=hypot(p["x"]-prev["x"],p["z"]-prev["z"])
                retained &= min(abs(p["speed"]),vel,distance)>=306
                if q==0:
                    actions[p["action"]]+=1
                    first_delta=delta
                    if delta:
                        changed.add("firstYaw")
                if delta and retained:
                    by_poll[q]+=1
                    changed.add("fastYaw")
                    if q==1 and first_delta:
                        changed.add("both")
                    if q==DEPTH-1:
                        changed.add("last")
                if writer:
                    writer.writerow([key,int(held),t,j,family,label,sample,*pad,
                                     *metrics(prev,p),delta,int(motion),int(retained),
                                     int(p["request"]),int(p["first"]),p["floor"],
                                     ",".join(map(str,p["pushes"]))])
                prev=p
            counts.update(changed)
        if key=="short":
            assert not counts  # Matching eight-poll motion and action under all 30 substitutions.
        print(key,int(held),t,"from",before["action"],round(before["speed"],6),before["yaw"],
              "first",dict(actions),"vs original",dict(sorted(counts.items())),flush=True)
    return by_poll


def turn_grid(g,s,root,held,pads):
    """Exhaust Z+C-up sticks, then center or press B on each fastest offset."""
    t=3628
    states,ref=origin(g,s,root,pads,[t],held)
    start=ref[t-1]
    assert start["yaw"]==-1646
    read=lambda k:g.read("gMarioState."+k)
    names={act:name[4:].lower().replace("_"," ") for act,name in g.mario_action_names().items()}
    counts=Counter()
    best={}
    for x,y in product(range(-128,128), repeat=2):
        g.load_state(states[t])
        tick(g,(Z|UP,x,y),held)
        action=names[read("action")]
        counts[action]+=1
        d=wrap(read("faceAngle[1]")-start["yaw"])
        v=read("forwardVel")
        if action=="crouch slide" and (d not in best or v<best[d][0]):
            best[d]=(v,x,y)
    assert counts=={"crouch slide":19234,"crouching":46077,"standing against wall":225}
    assert len(best)==28 and {d for d in best if 404<=abs(d)<=419}=={-405,-415}
    print("turn-grid",int(held),dict(counts),"crouch offsets",len(best),sorted(best),flush=True)
    for pad in [CENTER,(B,0,0)]:
        by_action=Counter()
        fast=Counter()
        for d,(v,x,y) in sorted(best.items()):
            g.load_state(states[t])
            p=advance(g,s,(Z|UP,x,y),held)
            q=advance(g,s,pad,held)
            r=advance(g,s,CENTER,held)
            assert p["speed"]==v
            by_action[q["action"]]+=1
            if wrap(q["yaw"]-start["yaw"])==d and min(abs(q["speed"]),*metrics(p,q)[3:])>=306:
                fast[q["action"]]+=1
            if 404<=abs(d)<=419:
                print("band",int(held),x,y,d,pad,metrics(start,p),metrics(p,q),metrics(q,r),flush=True)
        if pad==CENTER:
            assert fast=={"braking":28}
        print("next",int(held),pad,dict(by_action),"same facing, all three >=306",dict(fast),flush=True)


def neutral_landing(g,s,root,held,pads):
    # Rollout landing, freefall land stop. Compare a neutral B against
    # the menu's aimed B+C-up and against a control with no buttons.
    states,ref=origin(g,s,root,pads,[3621],held)
    start=ref[3620]
    assert start["action"]=="freefall land stop"
    for buttons in (0,B,B|UP):
        g.load_state(states[3621])
        p=advance(g,s,(buttons,0,0),held)
        q=advance(g,s,CENTER,held)
        print("neutral landing",int(held),buttons,metrics(start,p),metrics(p,q),flush=True)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("movie",type=Path)
    parser.add_argument("--trace",type=Path)
    parser.add_argument("--grid",action="store_true",help="Also sweep 3628 Z+C-up on turn.")
    args=parser.parse_args()
    paths=all_pads()
    fp=args.trace.open("w",newline="") if args.trace else None
    try:
        writer=csv.writer(fp) if fp else None
        if writer:
            writer.writerow("prefix held start index family label sample buttons stickX stickY action speed yaw velocity distance deltaYaw changed retained request first floor pushes".split())
        for held in (True,False):
            g,s=_driver()["S"]["start"](args.movie,held)
            root=g.save_state()
            if args.grid:
                turn_grid(g,s,root,held,paths["turn"])
            neutral_landing(g,s,root,held,paths['roll'])
            totals=Counter()
            for key in WINDOWS:
                totals.update(run_menu(g,s,root,held,key,paths[key],writer))
            fast=[totals[j] for j in range(DEPTH)]
            print("history",int(held),"branches",WIDTH*sum(map(len,WINDOWS.values())),
                  "retained through poll with different facing at poll",fast,flush=True)
            assert fast==([107,65,46,17,0,0,0,0] if held else [84,108,46,17,0,0,0,0])
    finally:
        if fp:
            fp.close()


if __name__=="__main__":
    main()
