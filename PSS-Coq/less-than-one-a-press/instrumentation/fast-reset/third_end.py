"""JP pad test of the detours from 1188 back through 890 to wall 894."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import _driver, CENTER, B, Z, tick
from controller_transitions import alternatives
from movement1512 import advance
from drop_checks import plan
from air_landing import describe, air_sticks
from west1193_rory import physical

# batch, last-stick ID, controller template, length, edits, first 894 query
CASES = [
    (281,37205,"via1139",29,{3604:(0,72,119)},3717),
    (1164,14085,"short",41,{3604:(0,60,-54),3625:(0,-46,-81)},3736),
    (1998,13571,"bypass",41,{3604:(0,-85,-21),3625:(0,-98,-76)},3736),
    (1783,13056,"fast44",41,{3622:(0,-17,-37),3625:(0,-48,-60)},3749),
]

def run(movie,held):
    g,s=_driver()["S"]["start"](movie,held)
    root=g.save_state()
    result=[]
    for batch,k,name,length,changes,t in CASES:
        g.load_state(root)
        walk,pads=plan(dict(template=name,length=length,changes=changes,
                            final=(k//256-128,k%256-128)))
        turns=[]
        base={}
        cp={}
        for n in range(3585,t+7):
            if n>=t-3:cp[n]=g.save_state()
            if n<walk+1:
                tick(g,pads[n],held)
                continue
            p=advance(g,s,pads.get(n,CENTER),held)
            if n>walk+1 and prev["speed"]*p["speed"]<0:turns.append((n,p["wall"]))
            if n>=t-3:base[n]=p
            if n>=t-1: print(held,batch,n,describe(p),p["pushes"],p["wall"],p["first"],p["request"])
            prev=p
        print("turns",turns,flush=True)
        assert 894 in base[t]["pushes"] and turns[-1][1]==890 and any(w==1188 for _,w in turns)
        assert all("pickup" not in p["events"] for p in base.values())
        drop=min(n for n,p in base.items() if p["action"]=="freefall")
        assert drop == t + int(batch in (1164,1783))
        assert 894 in base[drop]["pushes"] and base[drop]["floor"]==1653
        assert base[t-1]["yaw"] == base[t]["yaw"] == base[drop]["yaw"]
        assert base[drop]["vz"]>0
        count=diff=0
        for n in range(t-3,drop+1):
            for _,_,seq in alternatives(CENTER):
                count+=1
                g.load_state(cp[n])
                changed=False
                for j in range(n,drop+1):
                    q=advance(g,s,seq[j-n] if j-n<len(seq) else CENTER,held)
                    if physical(q)!=physical(base[j]):changed=True
                diff+=changed
        print("variants through drop",count,"changed",diff,flush=True)
        assert diff==0
        air=down=closer=0
        best=immediate=actual=None
        west=[]
        lowest=1e5
        firstdown=25
        actions=set()
        for button in (0,B,Z):
            for stick in air_sticks():
                g.load_state(cp[drop+1])
                air+=1
                previous=base[drop]
                for j in range(24):
                    q=advance(g,s,(button,*stick[1:]) if not j else stick,held)
                    assert not set(q["events"]).intersection(("box","child","pickup"))
                    lowest=min(lowest,q["z"])
                    if q["vz"]<0:
                        down+=1
                        actions.add(q["action"])
                        firstdown=min(firstdown,j+1)
                        if q["vx"]<0:
                            west.append((q["vx"]**2+q["vz"]**2)**.5)
                            record=(west[-1],button,stick,drop+1+j,describe(q))
                            if best is None or record>best:best=record
                            if j==0 and (immediate is None or q["vz"]<immediate[0]):
                                immediate=(q["vz"],button,stick,describe(q),q["pushes"])
                    if q["z"] < base[drop]["z"]:closer+=1
                    if q["z"]<previous["z"] and q["x"]<previous["x"]:
                        step=(j+1,q["z"],button,stick,describe(q),q["pushes"])
                        if actual is None or step<actual:actual=step
                    previous=q
        print("air",batch,air,"updates moving downhill",down,"past drop Z",closer,flush=True)
        print("southwest",batch,len(west),best,"minZ",lowest,"first",firstdown,sorted(actions))
        print("immediate",batch,immediate,"first net southwest",actual)
        assert (immediate is not None)==(batch==1783)
        assert set(actions)<={"dive"} and (best is None or best[0]<50)
        result.append((turns,physical(base[t]),drop,count,diff,air,down,closer,best,lowest,immediate,actual))
    return result

if __name__=="__main__":
    movie=Path(sys.argv[1])
    held=run(movie,True)
    up=run(movie,False)
    assert held==up
