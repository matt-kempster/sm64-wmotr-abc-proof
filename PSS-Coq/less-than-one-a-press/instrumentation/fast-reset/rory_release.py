"""Retiming only the B release on Rory Coughlan's supplied JP line.

Run from the workspace with the same three local inputs as rory_pin.py.
The common state is prepared, and A is inherited throughout.
"""
import argparse
from collections import Counter
import csv
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rory_pin import BRAKE, S, advance, initial, read_inputs
from rory_arch import check_a


def tail(g, s, pads):
    events = {}
    bounce = None
    first = None
    gap = hit = None
    for t, pad in enumerate(pads[153:],154):
        p = advance(g, s, pad, True)
        if not p:
            break
        check_a(g, True)
        if t == 210:
            gap = p["y"]-p["floorHeight"]
        if p["action"]=="backward air kb" and hit is None:
            hit = (t,p["wall"])
        if t == 154:
            first = p
        if p["action"]=="butt slide air" and p["vy"]>0 and not bounce:
            bounce = (t,p["floor"])
        if p["action"]=="freefall":
            events.setdefault("freefall",t)
        for key in ("box","child","pickup"):
            if key in p["events"]:
                events.setdefault(key,t)
        if "pickup" in events:
            break
    return (first["action"],first["speed"],first["yaw"],*(bounce or (0,0)),
            *(events.get(e,0) for e in ("freefall","box","child","pickup")),gap,*(hit or (None,None)))


def alternate(g,s,root,pose,pads):
    for label,xyz,yaw,end in (("approach",pose[:3],-24128,848),
                          ("corner",(1479.9991455,-1942.6053467,-2786.1645508),-24544,972)):
        initial(g,root,s,(*xyz,pose[3],yaw))
        last = None
        for n in range(1,1201):
            p = advance(g,s,(8,0,0),True)
            check_a(g,True)
            if p["act"]!=BRAKE:
                assert n==end+1 and p["action"]=="freefall"
                print(label,n-1,last["speed"],last["floor"],last["pushes"],p["action"],p["speed"])
                break
            last = p
            if n==end:
                assert p["floor"]==1541 and p["pushes"]==[894,1050]*4
                cp = g.save_state()
                row = tail(g,s,pads)
                assert not row[8]
                print("release",label,n,row)
                g.load_state(cp)
        else:
            raise AssertionError('unexpectedly long hold')


def vary(g,s,root,pose,pads):
    # Keep the timing and every stick after the initial B stick.
    # Rank by speed before B, but keep launch speed separate.
    initial(g,root,s,pose)
    stats=Counter()
    wins = []
    for n in range(1,836):
        p=advance(g,s,(8,0,0),True)
        check_a(g,True)
        if not (158<=n<=210 and (n-158)%4==0 or n in (211,270,430,628,835)):
            continue
        cp=g.save_state()
        for x in (-127,-117,-107,-97):
            for y in range(-101,24,4):
                g.load_state(cp)
                q=advance(g,s,(0x4000,x,y),True)
                check_a(g,True)
                stats["tried"]+=1
                if q["action"]!="butt slide air":
                    continue
                stats["air"]+=1
                v=q["speed"]
                for t in range(155,212):
                    q=advance(g,s,pads[t-1],True)
                    if not q:
                        break
                    check_a(g,True)
                    if q["action"]!="butt slide air":
                        break
                if not q or t!=211 or q["action"]!="freefall":
                    continue
                stats["freefall"]+=1
                g.load_state(cp)
                changed=pads.copy()
                changed[153]=(0x4000,x,y)
                result=tail(g,s,changed)
                if result[8]:
                    wins.append((p["speed"],n,v,x,y,*result[2:]))
                    stats["collected"]+=1
        g.load_state(cp)
    assert len(wins)==5 and max(wins)[1]==162
    print("B variants",stats,"fastest hold",max(wins,default=None),
          "fastest launch",max(wins,key=lambda r:r[2],default=None))


def run(state, movie, opening, out):
    pose, pads = read_inputs(state, movie)
    g,s = S["start"](opening,True)
    root = g.save_state()
    initial(g,root,s,pose)
    data = []
    for n in range(1,837):
        p = advance(g,s,(8,0,0),True)
        check_a(g,True)
        if p["act"]!=BRAKE:
            print("lost pin",n,p["speed"],p["action"],p["floor"])
            assert n==836 and p["action"]=="freefall"
            break
        if n<3:
            continue
        cp = g.save_state()
        result = tail(g,s,pads)
        data.append((n,p["speed"],*result))
        g.load_state(cp)
    assert len(data)==833
    assert all(a[1]<b[1] for a,b in zip(data,data[1:]))
    assert data[154-3][8:11] == (224,233,336)
    if out:
        with out.open("w",newline="") as f:
            writer = csv.writer(f)
            writer.writerow("holds speed action launch yaw bounce floor freefall box child pickup gap210 hitAt wall".split())
            writer.writerows(data)
    for i in (3,153,154,155,192,270,430,628,835):
        print(*data[i-3])
    print("launches",Counter(r[2] for r in data))
    for k in (6,7,8,9,10):
        cases = [r for r in data if r[k]]
        print(k,len(cases),"last",cases[-1] if cases else None)
    assert [r[0] for r in data if r[10]]==[153,154,155,156,157]
    assert data[152-3][11]<500<data[153-3][11]
    assert data[158-3][12:]==(188,767)
    alternate(g,s,root,pose,pads)
    vary(g,s,root,pose,pads)


if __name__=="__main__":
    parser = argparse.ArgumentParser()
    for name in ("state","movie","opening"):
        parser.add_argument(name,type=Path)
    parser.add_argument("--csv",type=Path)
    opt = parser.parse_args()
    run(opt.state,opt.movie,opt.opening,opt.csv)
