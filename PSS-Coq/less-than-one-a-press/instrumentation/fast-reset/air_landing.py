"""Controller-only JP follow-ups to fast freefalls after the 982 charge.

Use Kieran's opening from the normal PSS warp. nim identified the T11 overlap.
All branches reload complete controller prefixes. No in-stage fields are set.
"""
import argparse
import math
from collections import Counter
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_starts import CENTER, MOVE, UP, Z, B, _driver, _suffix
from controller_transitions import alternatives, WIDTH
from movement1512 import advance

def starts():
    # Archived rows 0/23124, 10/304 and 10/7120 from the drop calculator.
    s=_driver()["S"]["paths"]()
    for name,when,camera,sticks in (
        ('1198',3684,2,[(-54,-128),(-97,-121),(-117,-121),(-82,-126)]),
        ('890',3731,1,[(-53,-128),(-101,-126),(-120,-124),(-126,-108),(-44,-102)]),
        ('1140',3670,None,None),
        ('1019',3680,0,[(-59,-121),(-110,-123),(-126,-117),(-88,-116)]),
        ('1156',3682,2,[(-31,-117),(-82,-128),(-96,-123),(-113,-120),(-58,-128)])):
        p=dict(enumerate(s['fast44'][:41],3585))
        if not sticks:
            p[3624]=(0,-67,103)
            p[3626]=(UP,-28,-90)
            p[3627]=MOVE
        else:
            p[3604]=(camera,*p[3604][1:])
            p.update(enumerate([(0,*xy) for xy in sticks[:-1]]+[(UP,*sticks[-1]),MOVE],3623))
        yield name,when,p

    west=runpy.run_path(str(HERE/"west-gap.py"))
    for name,seq in (("783","SHORT"),("1066","LONG")):
        yield name,west["CASES"][name][1],dict(enumerate(west["inputs"](west[seq]),3585))


DROPS = {
    '1198': ([770,779,770,779,1211,1054,1019,1198],-23622,-304.883850),
    '890': ([1212,1061,1210,1060,1211,1061,1211,1060,1211,1057,1148,1002,1196,1188,1044,890],25094,-257.783844),
    '1140': ([770,779,770,1130,1140],13004,318.883850),
    '1019': ([770,779,770,779,1212,1054,1019],-27644,308.883850),
    '1156': ([770,779,770,785,1212,1060,1209,1057,1150,1055,1156],9718,306.783844),
    '783': ([779,770,779,783],5354,-326.083801),
    '1066': ([779,770,779,770,779,770,1128,1066],9066,-308.383759),
}


def air_sticks():
    yield CENTER
    for radius in (38,120):
        for i in range(32):
            theta=math.tau*i/32
            yield 0,round(radius*math.sin(theta)),round(radius*math.cos(theta))


def describe(p):
    return tuple(round(p[k],6) if type(p[k])==float else p[k]
                 for k in ("action","floor","x","y","z","speed","yaw","vx","vz","vy"))


def valid(p):
    return p and not set(p["events"]).intersection(("pair","box","child","pickup"))


def travel(p,q):
    return math.hypot(p["x"]-q["x"],p["z"]-q["z"])


def landing(g,s,held,p,stats,log=False):
    """Try walking after 0 to 3 neutral landing polls with and without C-up."""
    cp=g.save_state()
    best=(0,)
    for wait in range(4):
        for b in (0,UP):
            for x,y in ((13,-21),(83,-64),(127,0),(-127,0),(0,127),(0,-127)):
                g.load_state(cp)
                last=p
                for i in range(wait):
                    last=advance(g,s,(0,7,0),held)
                    assert valid(last)
                q=advance(g,s,(b,x,y),held)
                assert valid(q)
                d=travel(q,last)
                after=advance(g,s,MOVE,held)
                assert valid(after)
                stats["aim"]+=1
                if q["action"]=="walking":
                    stats["walk"]+=1
                    stats["wait"+str(wait)]+=1
                    if abs(q["speed"])>=306:
                        stats["fastwalk"]+=1
                    result=(abs(q["speed"]),wait,b,x,y,round(d,6),q["yaw"],after["action"],
                            after["speed"],round(travel(q,after),6))
                    if result>best:best=result
    if log: print("landing probes",held,describe(p),best,flush=True)


def approach(g,s,root,held,pads,t,name):
    g.load_state(root)
    turns=[]
    for n in range(3585,t+1):
        if n==t:before=g.save_state()
        p=advance(g,s,pads.get(n,CENTER),held)
        assert valid(p)
        if n>=3628 and p['wall'] and p['speed']*prev['speed']<0:
            turns.append(p['wall'])
        prev=p
    order,yaw,speed=DROPS[name]
    print("drop",name,held,turns,describe(p),flush=True)
    assert p["action"]=="freefall" and p["floor"]==1653
    assert turns==order and p["yaw"]==yaw and abs(p["speed"]-speed)<.001
    assert p["first"] and p["request"]
    return before,g.save_state(),p


def probe(g,s,held,t,name,before,cp,p):
    stats=Counter()
    floors=Counter()
    best=(0,)
    for pad in air_sticks():
        g.load_state(cp)
        stats["sticks"]+=1
        q=p
        for i in range(1,53):
            prev=q
            q=advance(g,s,pad,held)
            assert valid(q) and (i!=1 or not (q["request"] or q["first"])),(i,q)
            floors[q["floor"]]+=1
            if pad==CENTER and name=="890" and i==50:print("late",t+i,describe(q))
            if q["action"]!="freefall":
                stats[q["action"]]+=1
                if pad==CENTER: print("neutral",t+i,describe(q),flush=True)
                if "air" not in q["events"]:
                    landing(g,s,held,q,stats)
                    break
                after=advance(g,s,CENTER,held)
                assert valid(after)
                value=(abs(q['speed']),pad,t+i,q["yaw"],after["speed"],round(travel(q,prev),6))
                if value>best:best=value
                stats["nextfast"]+=abs(after["speed"])>=306
                stats["minus16"]+=after["speed"]==-16
                break
        else:
            stats["still air"]+=1
    print("sticks",name,held,dict(stats),"best prior to loss",best,"floors",floors,flush=True)
    if name in ("1198","890"):
        sweep=Counter()
        for delay in range(12):
            for b in (B,Z):
                g.load_state(cp)
                for n in range(52):
                    q=advance(g,s,(b,0,0) if n==delay else CENTER,held)
                    if q is None:break
                    assert valid(q)
                    if "air" not in q["events"]:
                        print("attack",name,held,delay,b,t+n+1,describe(q),flush=True)
                        sweep[(q["floor"],q["action"])]+=1
                        if name=="1198":
                            landing(g,s,held,q,stats,log=True)
                            print("ground pound continuation",stats)
                        break
                else:sweep["no landing"]+=1
        print("delays",name,held,sweep)
    # Standard movement menu at the departure itself and on the next poll.
    for offset,checkpoint in enumerate((before,cp)):
        out=Counter()
        for family,label,path in alternatives(CENTER):
            g.load_state(checkpoint)
            air=False
            for n in range(32):
                q=advance(g,s,path[n] if n<len(path) else CENTER,held)
                assert valid(q)
                if n==1-offset:out[q["action"]]+=1
                if air and "air" not in q["events"]:
                    out["land"]+=1
                    if abs(q["speed"])>=306:
                        out["fastland"]+=1
                        landing(g,s,held,q,stats)
                    break
                air="air" in q["events"]
        print("menu",name,held,t+offset,dict(out),flush=True)


def early():
    routes=_driver()["S"]["paths"]()
    for case,t,seq,j,x,y,u,v in (
            (7716,3614,"tight",3603,123,18,0,-120),
            (5297,3614,"via1135",3602,100,15,8,-29),
            (1989,3619,"via1136",3603,-13,-109,16,33)):
        p=dict(enumerate(routes[seq],3585))
        p[j]=(p[j][0],x,y)
        p[max(p)-1]=(UP,u,v)
        yield str(case),t,p


def mouth(g,s,root,held,pads,t,name):
    """At the earlier road lip, try a quick return and retest steering."""
    g.load_state(root)
    for n in range(3585,t+1):
        p=advance(g,s,pads.get(n,CENTER),held)
        assert valid(p)
    print("mouth",name,held,t,describe(p),flush=True)
    assert p["action"]=="freefall" and p["floor"]==1653 and p["yaw"]==0
    cp=g.save_state()
    stats=Counter()
    best=(0,)
    second=(0,)
    examples=[]
    for pad in air_sticks():
        g.load_state(cp)
        q=advance(g,s,pad,held)
        assert valid(q)
        stats[q["action"]]+=1
        if q["action"]!="freefall land":
            continue
        assert q["floor"]==(778 if name=="1989" else 782) and q["speed"]<-306
        best=max(best,(abs(q["speed"]),pad,describe(q)))
        landed=g.save_state()
        landing(g,s,held,q,stats)
        trials=[path[:2] for _,_,path in alternatives(CENTER)]
        trials.extend((pad2,CENTER) for pad2 in air_sticks())
        for u,v in trials:
            g.load_state(landed)
            w=advance(g,s,u,held)
            e=advance(g,s,v,held)
            assert valid(w) and valid(e)
            stats["trials"]+=1
            stats["slope"]+=bool(w["input"]&8)
            stats["slide twice"]+=w["action"]==e["action"]=="butt slide"
            stats["fast air"]+=any("air" in k["events"] and abs(k["speed"])>=306 for k in (w,e))
            stats["first fast"]+=abs(w["speed"])>=306
            second=max(second,(abs(e["speed"]),pad,u,v,describe(w),describe(e)))
            if not examples and u==(0,7,0):
                examples.append((pad,describe(q),u,describe(w),v,describe(e)))
    print("returned",name,held,dict(stats),"fastest",best,"next",second,
          "neutral",examples,flush=True)
    assert stats["trials"]==stats["freefall land"]*(WIDTH+65)
    assert stats["aim"]==stats["freefall land"]*48


def main(movie):
    for held in (True,False):
        g,s=_driver()["S"]["start"](movie,held)
        root=g.save_state()
        for name,t,pads in early():
            mouth(g,s,root,held,pads,t,name)
        for name,t,pads in starts():
            before,cp,p=approach(g,s,root,held,pads,t,name)
            probe(g,s,held,t,name,before,cp,p)
        if held:
            # Earlier controller success as a check of the landing comparison.
            g.load_state(root)
            for pad in _suffix("lip-landing")[:3634-3584]:
                q=advance(g,s,pad,held)
            print("early control",describe(q))
            stats=Counter()
            landing(g,s,held,q,stats,log=True)
            print("early status",stats,flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    main(parser.parse_args().movie)
