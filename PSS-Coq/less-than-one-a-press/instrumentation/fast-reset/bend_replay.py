"""Local JP controller runs at the bend, using Kieran's opening and nim's T11."""
import argparse
from collections import Counter
from math import hypot
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from controller_starts import _driver, UP, CENTER, MOVE, tick
from controller_transitions import alternatives, WIDTH, MOTION
from movement1512 import advance
from joint3603 import EVENTS, DECEL
from west1193 import pads
from bend1200 import OUT


def paths():
    s=_driver()["S"]["paths"]()
    fast=s["fast44"]
    yield "base",dict(enumerate(fast[:18],3585)) | pads(-62,-35,6,48),3663
    yield "rail",dict(enumerate(fast[:18],3585)) | pads(-45,-25,6,48),3663
    for label,name,air,last in (("a1015","late",(-102,23),(-86,-41)),
                                 ("a1019","via1135",(-102,82),(-8,20))):
        seq=list(s[name])
        seq[18]=(0,*air)
        seq[-2]=(UP,*last)
        yield label,dict(enumerate(seq,3585)),3662 if label=="a1015" else 3663
    for label,last,t in (("a997",(-78,-126),3688),("a1203",(-73,-122),3674),
                         ("a1205",(-72,-122),3672),("a1201",(-70,-121),3677),
                         ("a1014",(-64,-116),3679)):
        seq=fast[:38]+[(0,-64,-127),(0,-115,-125),(0,-123,-111),(UP,*last),MOVE]
        yield label,dict(enumerate(seq,3585)),t


def branches(g,s,root,path,held,name,goal,out,menu):
    g.load_state(root)
    states,rows,turns={}, {}, []
    cu=next(t for t,pad in path.items() if pad[0]&UP)
    for n in range(3585,3731):
        if n>=cu-2 and n<=goal+1 and menu:
            states[n]=g.save_state()
        p=advance(g,s,path.get(n,CENTER),held)
        if p is None:break
        rows[n]=p
        assert not EVENTS.intersection(p["events"])
        if n>cu and p["speed"]*rows[n-1]["speed"]<0 and p["act"]==DECEL:
            turns.append((n,p["wall"],p["yaw"],round(p["speed"],5)))
        if held and name in ("base","rail","a1015","a1203") and cu+1<=n<=goal+10 and abs(p["speed"])>=306:
            print(name,n,*[p[k] for k in ("x","y","z","speed","yaw","floor")],file=out)
    assert any(t==goal for t,*_ in turns)
    print("line",held,name,cu,turns,flush=True)
    if not menu:return
    checkpoints={cu-2,cu-1,cu,cu+1}
    for n,wall,_,_ in turns:
        if n<=goal:
            checkpoints.update((n-1,n,n+1))
    if name in ("base","a1015","a1203"):
        checkpoints.update(range(cu+2,goal+2))
    stats=Counter()
    best={}
    for start in sorted(checkpoints):
        early=start<=cu+1
        for family,label,seq in alternatives(path.get(start,CENTER)):
            g.load_state(states[start])
            motion=yaw=travel=False
            tags=set()
            for n in range(start,start+8):
                i=n-start
                p=advance(g,s,seq[i] if i<len(seq) else path.get(n,CENTER),held)
                if p is None:break
                motion |= any(p[k]!=rows[n][k] for k in MOTION)
                yaw |= p["yaw"]!=rows[n]["yaw"]
                travel |= (p["vx"],p["vz"])!=(rows[n]["vx"],rows[n]["vz"])
                tags.update(EVENTS.intersection(p["events"]))
            stage="early" if early else "road"
            stats[stage]+=1
            stats[stage+"Motion"]+=motion
            stats[stage+"Yaw"]+=yaw
            stats[stage+"Vector"]+=travel
            if p and p["yaw"]!=rows[n]["yaw"]:
                stats[stage+"EndYaw"]+=1
            if yaw and p and abs(p["speed"])>=306 and hypot(p["vx"],p["vz"])>=306:
                if p["yaw"]!=rows[n]["yaw"]:
                    stats[stage+"EndFast"]+=1
                prev=p["speed"]
                seen=False
                stats[stage+"Fast"]+=1
                key=(family,p["action"])
                best[key]=max(best.get(key,(0,)),(abs(p["speed"]),start,label,p["yaw"]))
                for k in range(n+1,3716):
                    q=advance(g,s,path.get(k,CENTER),held)
                    if q is None:break
                    tags.update(EVENTS.intersection(q["events"]))
                    if q["wall"]==1200 and q["speed"]*prev<0 and not seen:
                        seen=True
                        stats["turned1200"]+=1
                        print("turn",name,held,start,family,label,k,q["yaw"],q["speed"])
                    prev=q["speed"]
            if tags:print("event",name,held,start,family,label,tags)
    assert stats["early"]+stats["road"]==WIDTH*len(checkpoints)
    print("comparison",held,name,dict(stats),best,flush=True)


def checks(g,s,root,held):
    """Separate changes to the pad from one supplied yaw after an update."""
    raw={name:path for name,path,_ in paths()}
    for name,at,h,expect in (
            ("a1203",3604,0,[(3674,1203,24061)]),
            ("a1203",3604,1,[]),
            ("a1203",3604,2,[(3676,1202,-12660)]),
            ("base",3611,0,[(3662,1200,21564),(3676,1188,-4196)]),
            ("base",3666,11397,[(3668,1027,-6305),(3672,1193,3711)]),
            ("base",3664,-30423,[(3665,1199,-12017),(3672,1193,9423)]),
            ("a1015",3653,-5761,[(3663,1194,3167),(3667,1038,-13591),
                                (3670,1190,-8059),(3673,1042,-10149),(3676,1189,-11501)]),
            ("a1015",3653,-3229,[(3661,1196,9155),(3665,1035,-10375)])):
        g.load_state(root)
        path=raw[name].copy()
        if at==3604:
            path[3604]=(h,*path[3604][1:])
        if at==3611:
            path.update({3611:(UP,-34,-128),3612:MOVE,3613:(0,-120,0)})
        prev=0
        observed=[]
        for n in range(3585,3716):
            p=advance(g,s,path.get(n,CENTER),held)
            if p is None:break
            assert not EVENTS.intersection(p["events"])
            if at==3604 and n==3626:
                assert p["yaw"]==(-5919,-5152,-6510)[h]
                assert p["speed"]==-362.88385009765625
            if at==3604 and h==1 and n==3635:
                assert p["speed"]==0
            if n==at and at>3611:
                g.write("gMarioState.faceAngle[1]",h)
            if n>=3634 and prev*p["speed"]<0:
                observed.append((n,p["wall"],p["yaw"]))
                if observed[-1] in expect:
                    print("supplied" if at>3611 else "controller",held,name,at,h,n,p["wall"],
                          p["x"],p["z"],p["speed"],p["yaw"])
            prev=p["speed"]
        assert all(x in observed for x in expect),(name,h,observed)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    parser.add_argument("--menu",action="store_true")
    opt=parser.parse_args()
    OUT.mkdir(exist_ok=True)
    with (OUT/"points").open("w") as out:
        for held in (True,False):
            g,s=_driver()["S"]["start"](opt.movie,held)
            root=g.save_state()
            checks(g,s,root,held)
            for name,path,goal in paths():
                branches(g,s,root,path,held,name,goal,out,opt.menu)
