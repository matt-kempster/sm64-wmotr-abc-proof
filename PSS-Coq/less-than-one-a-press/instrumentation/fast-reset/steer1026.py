"""JP controller replays on and around the westward 1184 return. See steer1026.md."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from collections import Counter
from drop_checks import plan
from air1026 import DIRECT
from movement1512 import _driver, advance, CENTER
from controller_transitions import alternatives, MOTION

def brief(p):
    return (p['action'],p['floor'],p['yaw'],*(round(p[k],3) for k in ('x','y','z','speed','vx','vz')),p['pushes'],p['first'],p['request'])


from fixed_r import start
from fixed_returns import route
import argparse

def cases(fixed):
    if fixed:
        yield "fixed",route("batch2-2927",3607,3625,-123,26)
    else:
        for n,row,j,stick,last in (("west","fast44",3626,(-57,-114),(-57,-114)),("wide","late",3602,(-23,-25),(-120,-120))):
            pads=dict(enumerate(_driver()["S"]["paths"]()[row],3585))
            pads[j]=(pads[j][0],*stick)
            pads[max(pads)-1]=(8,*last)
            yield n,pads
        for tag,template,n,edits,aim in [
            ("skip","batch10-5570",42,{3602:(0,-112,2)},(-7,8)),
            ("loop","batch10-5570",42,{3622:(0,-27,-43),3626:(0,-12,75)},(-63,-116)),
            ("graze","batch10-5570",43,{3603:(0,82,32),3626:(0,43,-93),3627:(0,-63,-93)},(-40,-127)),
            ("early","via1136",27,{3603:(0,70,95)},(-8,-128)),
        ]:
            _,pads=plan(dict(template=template,length=n,changes=edits,final=aim))
            yield tag,pads
        yield "direct",DIRECT
EVENTS={"pair","box","child","pickup"}
TARGETS={"direct":3674,"wide":3682,"west":3713,"fixed":3718,"loop":3719,
         "skip":3701,"graze":3712,"early":3682}
def trace(movie,held,fixed,menu):
    g,s=start(movie,held,fixed)
    root=g.save_state()
    for tag,pads in cases(fixed):
        target=TARGETS[tag]
        g.load_state(root)
        lock=max(pads)-1
        initial={3603,lock-1,lock,lock+1}
        checkpoints={}
        ref={}
        for t in range(3585,target+7):
            if t in initial or t>=3658:checkpoints[t]=g.save_state()
            p=advance(g,s,pads.get(t,CENTER),held)
            if p is None:break
            ref[t]=p
            if t>=3658 and (t==target or (1184 in p["pushes"] or 1026 in p["pushes"])):
                print(tag,held,t,*brief(p))
            assert not EVENTS.intersection(p['events'])
        print("target",tag,held,target,*brief(ref[target]),flush=True)
        if not menu or tag not in {"direct","wide","west","fixed","loop"}:continue
        near=next(i for i,p in ref.items() if 1026 in p["pushes"])
        samples=sorted(initial|{near-2,near-1,near,target-1,target})
        total=Counter()
        for k in samples:
            for kind,which,seq in alternatives(pads.get(k,CENTER)):
                g.load_state(checkpoints[k])
                flags=set()
                for n in range(k,target+3):
                    p=advance(g,s,seq[n-k] if n-k<len(seq) else pads.get(n,CENTER),held)
                    if p is None:break
                    if any(p[key]!=ref[n][key] for key in MOTION):
                        flags.add("motion")
                    flags.update(EVENTS.intersection(p["events"]))
                    if n>=3658 and abs(p["speed"])>=306:
                        if not p["first"] and not p["request"]:flags.add("control")
                        if "air" in p["events"]:flags.add("air")
                        if p["action"]=="butt slide air":flags.add("slideair")
                        if p["vx"]<0 and (p["floor"]==1509 or 1184 in p["pushes"]):flags.add("west")
                    if n<3658 and abs(p["speed"])>=306 and p["action"]=="butt slide air":
                        flags.add("earlySlideAir")
                    if n==target and any(p[key]!=ref[n][key] for key in MOTION):flags.add("changed")
                total.update((k,key) for key in flags|{"tests"})
                if flags-{"motion","changed"}:
                    print("check",tag,held,k,kind,which,flags)
        print("menu",tag,held,total,flush=True)

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("movie",type=Path)
    ap.add_argument("--menu",action="store_true")
    opts=ap.parse_args()
    for held in (True,False):
        for fixed in (False,True):trace(opts.movie,held,fixed,opts.menu)
