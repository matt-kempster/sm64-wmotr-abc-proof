"""JP controller-only continuations from archived floor 982 input histories.

Start at Kieran's opening via the ordinary PSS warp. No heading or action
is assigned. Compare inherited A with A up. nim found T11.
"""
from bisect import bisect_left
from collections import Counter
from functools import lru_cache
from pathlib import Path
import argparse
import runpy
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from launch1184 import B, Z, UP, CENTER, _driver, advance, alternatives

HERE=Path(__file__).resolve().parent
# Non-A button mask and two signed stick coordinates starting at 3585.
# Keys are the original bank, prefix, stick ID and freefall sample.
PADS={
    (0, 10, 3631, 3715): """
        0 -15 -120  0 -15 -119  0 -15 -119  0 -15 -119  0 -15 -119  0 -15 -119  0 -16 -120  0 -16 -120
        0 -16 -120  0 -16 -120  0 -17 -127  0 -17 -127  0 -17 -127  0 -17 -121  0 -18 -128  0 0 -117
        0 0 -117  0 -17 -118  0 -28 -117  0 -6 -5  0 -7 -3  0 -4 -6  0 -94 32  0 -76 24
        0 -90 38  0 -94 32  0 -94 32  0 -93 2  0 -95 6  0 -99 36  0 -95 32  0 -127 61
        0 -128 54  0 -128 57  0 -97 37  0 -16 127  0 -53 47  0 -18 76  0 -38 -125  0 -72 -104
        0 -80 -95  0 -87 -86  8 -61 -119  0 0 -120
    """,
    (3, 11722, 18189, 3715): """
        0 -42 -117  0 -42 -117  0 -42 -117  0 -42 -117  0 -42 -117  0 -42 -117  0 -42 -117  0 -42 -117
        0 -42 -117  0 -42 -117  0 -42 -117  0 -42 -117  0 -22 -117  0 -22 -117  0 -100 -105  0 0 -117
        0 0 -117  0 -17 -118  0 -28 -117  2 -6 -5  0 -7 -3  0 -4 -6  0 -73 -92  0 -82 -85
        0 -90 -76  0 -97 -67  0 -103 -57  0 -108 -47  0 -112 -36  0 -115 -25  0 -92 -74  0 -99 -65
        0 -105 -55  0 -109 -44  0 -113 -33  0 -82 -85  0 -89 -77  0 -97 -68  0 -103 -58  0 -39 -111
        0 -99 -65  0 -105 -55  8 -57 -115  0 0 -120
    """,
    (4, 176, 42301, 3715): """
        0 -31 -123  0 -21 -116  0 -28 -115  0 -36 -122  0 -33 -121  0 -36 -115  0 -22 -126  0 -18 -116
        0 -23 -114  0 -42 -126  0 -20 -126  0 -29 -118  0 -41 -118  0 -35 -126  0 17 -125  0 0 -117
        0 0 -117  0 -65 -107  0 39 -35  0 -6 -5  0 -7 -3  0 -4 -6  0 -82 -84  0 -90 -76
        0 -97 -67  0 -52 -106  0 52 -106  0 80 -87  0 102 -60  0 115 -27  0 113 33  0 108 48
        0 117 -18  0 113 34  0 117 -16  0 103 -57  0 108 -47  0 112 -36  0 115 -25  0 113 -34
        0 116 -22  0 109 -46  0 113 -35  0 116 -24  0 97 -67  0 103 -57  0 109 -46  0 113 -35
        0 115 -24  8 37 -67  0 0 -120
    """,
}

def schedule(key):
    data=PADS[key] if key in PADS else runpy.run_path(str(HERE/"turn-drop1191.py"))["PADS"][key]
    values=data.split()
    assert len(values)%3==0
    row=iter(map(int,values))
    return dict(enumerate(zip(row,row,row),3585))

@lru_cache(None)
def stick_table(g):
    lookup=runpy.run_path(str(HERE.parent/"rear-walk"/"walk.py"))["sticks"](g)
    def axis(x):
        return abs(x)-6 if abs(x)>=8 else 0
    sticks=[(a,x,y) for a,(x,y) in sorted(lookup.items()) if axis(x)**2+axis(y)**2>=64**2]
    return [(sticks[-1][0]-65536,*sticks[-1][1:])]+sticks+[(sticks[0][0]+65536,*sticks[0][1:])]

def aim(g,p,offset):
    if offset<0:
        return CENTER
    # The actual stick changes with the camera. Nearest full-length direction.
    a=(p["yaw"]+offset-p["cam"]+32768)%65536-32768
    table=stick_table(g)
    i=bisect_left(table,(a,))
    _,x,y=min(table[i-1:i+1],key=lambda r:abs(r[0]-a))
    return 0,x,y

def describe(p):
    if p is None:
        return "out of course"
    return (p["action"],p["floor"],round(p["x"],3),round(p["y"],3),round(p["z"],3),
            round(p["speed"],6),p["yaw"],round(p["vy"],2),p["pushes"])

def cases():
    yield (0,10,3631,3715),2048,0,1408,278.347473
    yield (0,10,3631,3715),20480,-1,984,232.939301
    yield (3,11722,18189,3715),24576,-1,983,230.212555
    yield (4,176,42301,3715),38912,30720,982,-243.491150

def variations(g,s,held,t,p):
    # Try neutral, standard transitions, and 16 saturated directions right
    # after landing. Check both the first step and survival to the second.
    start=g.save_state()
    options=[[CENTER]]+[seq for _,_,seq in alternatives(CENTER)]
    for a in range(0,65536,4096):
        pad=aim(g,p,a)
        for key in (0,UP,B,B|UP,Z,Z|UP):
            options.append([(key,*pad[1:]),pad])
    count=Counter()
    best={}
    for seq in options:
        g.load_state(start)
        v=advance(g,s,seq[0],held)
        u=advance(g,s,seq[1] if len(seq)>1 else CENTER,held)
        key=v["action"],u["action"]
        count[key]+=1
        if key not in best or best[key][0]<abs(u["speed"]):
            best[key]=(abs(u["speed"]),seq[:2],describe(v),describe(u))
    print("options",count,flush=True)
    for key,item in best.items():
        print("best",key,item)
    assert len(options)==127
    if p["floor"]==1408:
        key=("butt slide",)*2
        assert count[key]==127 and abs(best[key][0]-90.681801)<.001
    elif p["floor"] in (983,984):
        key=("butt slide air",)*2
        assert count[key]==127
        if p["floor"]==984:
            assert abs(best[key][0]-234.349915)<.001
    elif p["floor"]==982:
        assert count["freefall","freefall"]==124 and count["freefall","dive"]==3
    g.load_state(start)
    v=advance(g,s,CENTER,held)
    if v["action"]=="butt slide air":
        start=g.save_state()
        for a in (0,16384,49152):
            g.load_state(start)
            q=v
            for i in range(2,16):
                pad=aim(g,q,a)
                q=advance(g,s,pad,held)
                print("turn",a,t+i,pad,describe(q))
                if p["floor"]==984 and i==7 and a:
                    assert v["yaw"]==-12117 and q["yaw"]==(-9045 if a==16384 else -15184)
                if not q or q["action"]!="butt slide air":break

def compare(movie,held):
    g,s=_driver()["S"]["start"](movie,held)
    start=g.save_state()
    direct(g,s,held)
    for key,a,b,floor,speed in cases():
        t=key[-1]
        g.load_state(start)
        path=schedule(key)
        turns=[]
        for j in range(3585,t+1):
            prev=p if j>3585 else None
            p=advance(g,s,path.get(j,CENTER),held)
            if j>max(path) and p["speed"]*prev["speed"]<0:
                turns.append((j,p["wall"]))
        print(held,key,turns,describe(p),flush=True)
        assert p["action"]=="freefall" and [w for _,w in turns[-3:]]==[1190,1037,1190]
        for dt in range(1,60):
            pad=aim(g,p,a if dt<=3 else b)
            p=advance(g,s,pad,held)
            assert p and not set(p["events"]) & {"pair","box","child","pickup"}
            print(t+dt,pad,describe(p))
            if "air" not in p["events"]:
                break
        assert p["action"]=="freefall land" and p["floor"]==floor
        assert abs(p["speed"]-speed)<.001
        variations(g,s,held,t+dt,p)

def direct(g,s,held):
    # Fastest projected drop at 1191. Compare control through the fall
    # with B, Z and other action changes on the early airborne updates.
    t=3696
    path=schedule((5,1456,34877,t))
    for j in range(3585,t+1):
        p=advance(g,s,path.get(j,CENTER),held)
    print("direct",held,t,describe(p),flush=True)
    assert p["action"]=="freefall" and p["yaw"]==18918
    base=g.save_state()
    count=Counter()
    options=[(-1,[])] + [(a,[]) for a in range(0,65536,4096)]
    options.extend((-1,[CENTER]*delay+seq) for delay in range(4)
                   for _,_,seq in alternatives(CENTER))
    for a,seq in options:
        g.load_state(base)
        q=p
        for dt in range(1,121):
            pad=seq[dt-1] if dt<=len(seq) else aim(g,q,a)
            q=advance(g,s,pad,held)
            if not q:
                count["area exit"]+=1
                break
            assert not set(q["events"]) & {"pair","box","child","pickup"}
            if a<0 and not seq and (dt<=3 or q["action"]!="freefall" and dt<30):
                print(t+dt,describe(q))
            if "air" not in q["events"]:
                count[(q["action"],q["floor"],q["speed"])]+=1
                break
        else:
            raise AssertionError("continued past observation window")
    print("direct totals",held,len(options),count,flush=True)
    assert count==Counter({"area exit":128,("ground pound land",1165,0.0):9})

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    args=parser.parse_args()
    for held in (True,False):
        compare(args.movie,held)
