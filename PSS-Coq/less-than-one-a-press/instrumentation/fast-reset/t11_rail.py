"""JP Wafel. After the rollout, test a single conditional action change.

Normal controller inputs include Kieran's opening and the stomach climb.
The supplied comparison changes only the action at sample 6569. It never
writes a position, speed, camera, controller flag, timer or object.
"""
import argparse
from collections import Counter
import csv
from pathlib import Path
import struct
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from rail783 import stomach
from uphill import start,tick,CENTER
from controller_observe import observe,_objects
from rory_arch import check_a
from movement1512 import advance

FREE=0x0100088C
BELLY=0x008C0453
GRAB=0x0800034B
LAND=0x04000471
STEPS={-1,0,1,10,37,38,60,65,66,67,68,69,70,100,300,1000,2000,
       2300,2351,2447,2557,2854,2855,2856,2874,2877,2878,2879,2885,2901,2908}
KEYS="action floor x y z vx vy vz speed yaw cam".split()
TITLES="sample offset buttonsWithoutA stickX stickY".split()+KEYS+"slideYaw timer state live".split()


def approach(movie):
    g,s=start(movie,True)
    route=stomach()
    for n in range(4411,6570):
        tick(g,route[n],True)
        check_a(g,True)
    p=observe(g,s)
    assert (p['act'],p['floor'],p['x'],p['y'],p['z'],p['vy'],p['yaw'])==(
        BELLY,1409,-5882.45849609375,-3984.2890625,-2232.359619140625,0.,16099)
    child=_objects(g).child_hint
    assert child and 'child' in p['events']
    return g,s,g.save_state()


def controls():
    # After the grab, use the published controller sequence from the other
    # 981 approach, including its original exit after the last pair.
    pads=[(0,67,31)]
    with (HERE.parent/"east-ledge/sticks.csv").open(newline="") as f:
        for row in csv.DictReader(f):
            assert len(pads)==int(row["first_update"])
            pads.extend((0,x,y) for x,y in struct.iter_unpack("bb",bytes.fromhex(row["stick_pairs_hex"])))
    assert len(pads)==2856
    pads.extend([(0,0,-117)]+[(0,-17,-117)]*18+[CENTER]*3+[(8,0,-120),(0,0,-120)]+[CENTER]*29)
    return pads


def live(g,p):
    child=_objects(g).child_hint
    return ('child' in p['events'] and 'pickup' not in p['events'] and child and
        tuple(g.read(child+"."+k) for k in ("oPosX","oPosY","oPosZ","oIntangibleTimer"))==(-6385,-4165,5770,0))


def row(g,p,i,pad):
    return [6570+i,i,*pad,*(p[k] for k in KEYS),
            *(g.read("gMarioState."+k) for k in ("slideYaw","actionTimer","actionState")),int(live(g,p))]


def run(g,s,root,supply,verbose=False):
    g.load_state(root)
    rows=[row(g,observe(g,s),-1,stomach()[6569])]
    if supply:
        g.write("gMarioState.action",FREE)
    count=0
    fastest=(0.,-1)
    thresholds=(300,306,310,333,360,400)
    crossed={}
    for i,pad in enumerate(controls()):
        p=advance(g,s,pad,True)
        if p is None:
            assert not supply
            break
        check_a(g,True)
        assert live(g,p)
        if not i:
            assert p["act"]==(GRAB if supply else BELLY)
        if i in STEPS:
            rows.append(row(g,p,i,pad))
            if verbose:
                print(i,*(p[k] for k in ("action","floor","x","y","z","speed","yaw")))
        if not supply:
            assert not(p["floor"] in (981,982) or p["act"]==GRAB)
        if supply:
            if i==38:
                assert p["act"]==BELLY and p["floor"]==981
            if 67<=i<=2855:
                assert p["z"]==-1828 and p["speed"]<0
                if i%2:
                    assert p["act"]==FREE and p["floor"]==1653
                    for v in thresholds:
                        if -p["speed"]>=v and v not in crossed:
                            crossed[v]=(i,p["speed"])
                            if i not in STEPS:
                                rows.append(row(g,p,i,pad))
                else:
                    assert p["act"]==LAND and p["floor"]==982
                    count+=1
        if abs(p["speed"])>abs(fastest[0]):
            fastest=(p["speed"],i)
    if supply:
        assert count==1394 and fastest[1]==2855 and fastest[0]<-401
        assert set(crossed)==set(thresholds)
    print("supplied" if supply else "unchanged",i,"peak",fastest,"returns",count,crossed,flush=True)
    return rows


def sweep(g,s,root,supply):
    g.load_state(root)
    if supply:
        g.write("gMarioState.action",FREE)
    before=g.save_state()
    stats=Counter()
    best=None
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(before)
            tick(g,(0,x,y),True)
            check_a(g,True)
            action=g.read("gMarioState.action")
            floor=s.get(g.read("gMarioState.floor"))
            stats[action,floor]+=1
            if action==GRAB and floor==981:
                a,b,c=g.read("gMarioState.pos")
                error=(abs(c+2228.388427734375),abs(a+5822.5458984375),x,y)
                if best is None or error<best:
                    best=error
    print("supplied" if supply else "unchanged","sweep",stats,"best",best,flush=True)
    if supply:
        assert stats=={(GRAB,981):27087,(LAND,1409):38449}
        assert best==(0.,1/2048,67,31)
    else:
        assert stats=={(BELLY,1409):65536}
    return stats


def variations(g,s,root):
    # Other action and camera buttons, A down or released once.
    # New A presses are not allowed. One emulated poll per trial.
    counts=Counter()
    for held in (True,False):
        for mask in range(128):
            b=(mask&31) | (0x4000 if mask&32 else 0) | (0x2000 if mask&64 else 0)
            for x,y in ((67,31),(0,0),(-128,0),(127,0),(0,-128),(0,127),
                        (-100,-100),(-100,100),(100,-100),(100,100)):
                g.load_state(root)
                tick(g,(b,x,y),held)
                check_a(g,held)
                p=observe(g,s)
                counts[p["act"],p["floor"],bool(p["input"]&8)]+=1
    print("button comparisons",counts,flush=True)
    assert counts=={(BELLY,1409,True):2560}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--record",action="store_true")
    ap.add_argument("--sweep",action="store_true")
    ap.add_argument("--verbose",action="store_true")
    args=ap.parse_args()
    g,s,root=approach(args.movie)
    ordinary=run(g,s,root,False,args.verbose)
    special=run(g,s,root,True,args.verbose)
    assert special==run(g,s,root,True)
    assert ordinary[0]==special[0]
    for records,name in ((ordinary,"unchanged"),(special,"supplied")):
        path=HERE/f"t11-rail-{name}.csv"
        if args.record:
            with path.open("w",newline="") as f:
                csv.writer(f,lineterminator="\n").writerows([TITLES,*records])
        with path.open(newline="") as f:
            assert list(csv.reader(f))==[TITLES]+[list(map(str,r)) for r in records]
    variations(g,s,root)
    if args.sweep:
        for supply in (False,True):
            sweep(g,s,root,supply)


if __name__=="__main__":
    main()
