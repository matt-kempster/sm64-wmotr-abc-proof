"""Apply controller action changes to the floor 982 approaches to T11.

Run in the workspace with the JP Wafel interpreter and fast44.m64. No
in-course state edits. Sample numbers refer to completed JP updates.
"""
from collections import Counter
import json
from math import hypot
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from bidirectional_forward import opening, lower, run_suffix, MOVE, CENTER
from controller_transitions import alternatives
from controller_starts import _driver, tick
from rory_arch import check_a

AIR = 0x0300088e
BUTT = 0x00840452
TARGET = (1596.456177,-2270.000244,-5740.785645)


def approaches():
    for k,d,t,_ in lower():
        yield k,d,t
    paths=_driver()["S"]["paths"]()
    # access1181/fresh row 3425
    short=paths["short"][:41]
    short[3603-3585]=(0,10,-118)
    yield "3425",dict(enumerate(short+[(8,-33,-74),MOVE],3585)),3740
    # short1190/cam row 13
    cam=paths["fast44"][:22]+[
        (0,-114,-120),(0,-123,-107),(0,-128,-92),(0,-124,-73),(0,-123,-58),
        (2,-127,-46),(0,-117,-31),(0,-106,-103),(0,-118,-83),(0,-122,-70),
        (0,-127,-58),(0,-119,-42),(0,-128,-32),(0,-108,-117),(0,-120,-108),
        (0,-125,-93),(0,-121,-74),(0,-120,-59),(0,-88,-119),(0,-47,-124),
        (8,-11,-128),MOVE]
    yield "13",dict(enumerate(cam,3585)),3740
    rows=Path("build/pss-tyler/fast1205/starts.jsonl").read_text().splitlines()
    for row in (2282,789,6828,44):
        yield str(row),dict(enumerate(json.loads(rows[row])+[MOVE],3585)),3740


def near(p):
    return hypot(p["x"]-TARGET[0],p["z"]-TARGET[2]) <= 1200


def main(movie):
    counts=Counter()
    high=[]
    air=[]
    visits=[]
    for name,pads,end in approaches():
        g,s=opening(movie,True,"982")
        trace={}
        states={}
        for p in run_suffix(g,s,True,3585,[pads.get(i,CENTER) for i in range(3585,end+1)]):
            n=p["sample"]
            trace[n]=p
            if n>=3648:
                states[n]=g.save_state()
        for key,n,want in (("3425",3680,(1653,307.5045166015625,-27695)),
                           ("13",3701,(1507,287.7838439941406,-13775)),
                           ("2282",3680,(1507,-307.2695617675781,20476)),
                           ("789",3686,(1653,304.3839416503906,-4196)),
                           ("6828",3677,(1510,313.2839050292969,15626)),
                           ("44",3677,(1510,311.465087890625,15626))):
            if name==key:
                p=trace[n]
                assert (p["floor"],p["speed"],p["yaw"])==want
                print(name,n,*[p[k] for k in ("action","floor","x","y","z","speed","yaw")])
        starts=set()
        for n,p in trace.items():
            if n<3650 or abs(p["speed"])<265:
                continue
            if near(p):
                starts.add(n)
                visits.append((hypot(p["x"]-TARGET[0],p["z"]-TARGET[2]),name,n,
                               p["action"],p["floor"],p["speed"],p["yaw"],p["y"]))
            if name in ("3425","789","6828","44","direct-14485","high","exit-20945","repeat") and (
                    p["act"]&2048 and not trace[n-1]["act"]&2048):
                starts.update(i for i in range(n-2,n+6) if i in states)
        if not starts:
            continue
        counts["routes"]+=1
        read=lambda k:g.read("gMarioState."+k)
        for n in sorted(starts):
            window="near" if near(trace[n]) else "exit"
            fast=abs(trace[n]["speed"])>=306 and window=="near"
            for group,tag,seq in alternatives(pads.get(n,CENTER)):
                counts[window]+=1
                if fast:
                    counts["fast_near"]+=1
                g.load_state(states[n-1])
                changed=False
                acts=set()
                for j in range(12):
                    i=n+j
                    if i not in trace:
                        break
                    tick(g,seq[j] if j<len(seq) else pads.get(i,CENTER),True)
                    check_a(g,True)
                    a=read("action")
                    acts.add(a)
                    r=trace[i]
                    if a!=r["act"] or read("forwardVel")!=r["speed"] or read("faceAngle[1]")!=r["yaw"] or list(read("pos"))!=[r["x"],r["y"],r["z"]]:
                        changed=True
                    if a in (AIR,BUTT):
                        v=read("forwardVel")
                        if v>200:
                            high.append((v,name,n,i,group,tag,hex(a)))
                        if a==AIR:
                            air.append((v,name,n,i,group,tag))
                if changed:
                    counts[window+"_changes"]+=1
                    if fast:
                        counts["fast_near_changes"]+=1
                if AIR in acts:
                    counts[window+"_airslide"]+=1
                if BUTT in acts:
                    counts[window+"_groundslide"]+=1
        print(name,len(starts),flush=True)
    print("nearest",min(visits))
    print("nearest fast",min(r for r in visits if abs(r[5])>=306))
    print(counts)
    print("high slide updates",len(high),max(high,default=None))
    print("air slide updates",len(air),max(air,default=None))


if __name__=="__main__":
    main(Path(sys.argv[1]))
