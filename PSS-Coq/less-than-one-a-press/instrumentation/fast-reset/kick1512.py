"""Follow up the three movement comparisons with held-A kicks and landing actions."""
from collections import Counter
from math import cos, sin, tau, hypot
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from movement1512 import advance, paths, in_goal, _driver, observe
from controller_starts import B, UP, CENTER
from controller_transitions import original_alternatives as alternatives

def steer(p,offset=0,buttons=0):
    # Intended direction follows physical travel. The air kick has negative speed.
    a=tau*(p["yaw"]+(32768 if p["speed"]<0 else 0)+offset-p["cam"])/65536
    return buttons,round(110*sin(a)),round(-110*cos(a))


def keyframe(t,p,prev):
    d=hypot(p["x"]-prev["x"],p["z"]-prev["z"])
    return (t,p["action"],p["floor"],p["yaw"],p["speed"],d,p["x"],p["z"],
            int(p["request"]),int(p["first"]))


def test(movie,row):
    g,s=_driver()["S"]["start"](movie,True)
    path=paths()[row]
    cp={}
    for t in range(3585,3585+len(path)-1):
        if t>=3607:
            cp[t]=g.save_state()
        advance(g,s,path[t-3585],True)
    stats=Counter()
    best={}
    for kick in cp:
        for offset in (0,-2048,2048,-4096,4096):
            g.load_state(cp[kick])
            p=observe(g,s)
            stats["kicks"]+=1
            for j in range(11):
                p=advance(g,s,steer(p,offset,B|UP if j==0 else 0),True)
                if j==0:assert p["action"]=="jump kick"
            if p["action"]!="freefall land" or p["speed"]>-345 or p["z"]<=4067:
                continue
            stats["fastLand"]+=1
            post=g.save_state()
            landing=kick+10
            for delay in range(1,7):
                g.load_state(post)
                base=observe(g,s)
                for _ in range(delay-1):
                    base=advance(g,s,CENTER,True)
                begin=landing+delay
                ready=g.save_state()
                for family,label,seq in alternatives(CENTER):
                    g.load_state(ready)
                    prev=base
                    flags=set()
                    info=(kick,offset,delay,family,label)
                    def keep(name,val):
                        flags.add(name)
                        record=(val,info,keyframe(t,p,prev))
                        if name not in best or val>best[name][0]:
                            best[name]=record
                    for t in range(begin,3721):
                        p=advance(g,s,seq[t-begin] if t-begin<len(seq) else CENTER,True)
                        if not p:
                            flags.add("exit")
                            break
                        v=p["speed"]
                        d=hypot(p["x"]-prev["x"],p["z"]-prev["z"])
                        if p["action"]=="walking" and not p["first"]:
                            keep("walk",abs(v))
                        if "pair" in p["events"] or "pickup" in p["events"] or in_goal(row,p):
                            print("candidate",info,t,p,flush=True)
                            flags.add("candidate")
                        if t==landing+6 and hypot(p["vx"],p["vz"])>=306:
                            flags.add("velocity")
                            if d>=306:
                                keep("travel",d)
                        if abs(v)>=306 and d>=306 and not p["request"] and not p["first"]:
                            keep("clearTravel",abs(v))
                        if (p["z"]<=4067 and prev["z"]>4067 and
                            -6869<=p["x"]<=-5845 and p["y"]>-4600 and abs(v)>=306):
                            keep("mouth",abs(v))
                            if p["yaw"]!=0:keep("angledMouth",abs(v))
                        if p["speed"]*prev["speed"]<0 and p["wall"] in (1184,1189,1041,1191,1038,1188):
                            keep(str(p["wall"]),abs(v))
                        if p["floor"]==1512:
                            keep("1512",abs(v))
                        # After the first ten postlanding polls finish all branches
                        # still capable of a fast return, including signed slides.
                        if t>=landing+10 and max(abs(v),hypot(p["vx"],p["vz"]))<270:
                            flags.add("slow")
                            break
                        prev=p
                    stats["branches"]+=1
                    stats.update(flags)
    print("row",row,stats,flush=True)
    for k,res in sorted(best.items()):print(k,res)


if __name__=="__main__":
    test(Path(sys.argv[1]),int(sys.argv[2]))
