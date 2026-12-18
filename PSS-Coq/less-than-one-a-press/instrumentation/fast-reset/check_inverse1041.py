"""JP checks of supplied preimages from inverse1041.cpp. See inverse1041.md.

Use Kieran's opening and the floor 982 charge. nim found T11.
Change the pose once on the row 13292 baseline. No further interventions.
"""
import argparse
from collections import Counter
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from feed1191 import controls, _driver, tick, CENTER, observe, f32

# Aim at the absolute stick directions of feed1191's 3667 finish from each
# new camera, then freeze the resulting raw pads for the entire group.
STICKS = {
    3670: [
        (97, -47), (91, -59), (-103, -29), (-74, -80), (-90, -60), (-92, -57),
        (-96, -50), (-102, 34), (-97, -46), (-105, -18), (-58, -91), (-32, -103),
        (-55, -93), (-47, -97), (-63, -88), (-58, -91), (-61, -90), (-79, -74),
        (-68, -85), (-74, -80), (-80, -73), (-82, -71), (-104, -23), (-106, -7),
        (-106, 10), (-106, 12), (-104, 23), (-104, 24), (-104, 26), (-101, 38),
        (-102, 34), (-100, 40), (-101, 36), (-98, 46), (-103, 31), (-101, 36),
        (-97, 47), (-93, 55), (-104, 26), (-44, -99), (-56, -93), (-51, -95),
        (-56, -93), (-51, -95), (-46, -98), (-80, -73), (-106, -11), (-106, -11),
        (-106, -11), (-106, -11), (-106, -11), (-106, -11), (-106, -11), (-106, -11),
        (-106, -11), (-106, -11), (-106, -11), (-106, -11),
    ],
    3673: [
        (105, 18), (105, 23), (-45, -98), (43, -99), (37, -101), (53, -94),
        (62, -89), (12, -106), (88, -64), (82, -71), (99, 43), (71, 82),
        (75, 78), (51, 95), (51, 95), (27, 104), (10, 106), (15, 106),
        (-32, 102), (-43, 99), (-53, 94), (-67, 85), (-37, 101), (-41, 100),
        (-54, 94), (-68, 84), (-69, 84), (-73, 80), (-77, 77), (-73, 81),
        (-80, 73), (-80, 73), (-87, 65), (-84, 69), (-93, 56), (-90, 60),
        (-84, 69), (-81, 73), (-100, 41), (-51, -95), (-56, -93), (-51, -95),
        (-56, -93), (-51, -95), (-46, -98), (-80, -73), (-106, -11), (-106, -11),
        (-106, -11), (-106, -11), (-106, -11), (-106, -11), (-106, -11), (-106, -11),
        (-106, -11), (-106, -11), (-106, -11), (-106, -11),
    ],
}


def finish(g, surfaces, held, pads):
    events = {}
    for i in range(1,174):
        pad = (0,*pads[i-1]) if i<=58 else (0x2000,0,0) if i==59 else CENTER
        tick(g,pad,held)
        assert not g.read("gPlayer1Controller.buttonPressed") & 0x8000
        if g.read("gCurrLevelNum")!=27 or g.read("gCurrentArea").is_null():
            break
        if i==2:
            p=observe(g,surfaces)
            events["land"]=(p["floor"],p["action"])
        if i>=52:
            p=observe(g,surfaces)
            for tag in ("box","child","pickup"):
                if tag in p["events"]:
                    events.setdefault(tag,i)
    return events


def sweep(movie, data, held):
    g,surfaces=_driver()["S"]["start"](movie,held)
    history=controls(13292)
    checkpoints={}
    for t in range(3585,3674):
        tick(g,history[t-3585] if t<=3608 else CENTER,held)
        if t in STICKS:
            checkpoints[t]=g.save_state()
    counts=Counter()
    for line in data.read_text().splitlines():
        row=line.split()
        if row[3]!="1":
            continue
        d=int(row[0])
        assert d in (0,3)
        t0=3673-d
        g.load_state(checkpoints[t0])
        x,y,z,s,h,f=map(float,row[5:11])
        assert abs(g.read("gMarioState.forwardVel"))==abs(f32(s))
        for i,value in enumerate((x,y,z)):
            g.write(f"gMarioState.pos[{i}]",value)
        g.write("gMarioState.floorHeight",y)
        g.write("gMarioState.floor",g.address(f"sSurfacePool[{int(f)-683}]"))
        g.write("gMarioState.faceAngle[1]",int(h))
        g.write("gMarioState.forwardVel",s)
        for t in range(t0+1,3679):
            tick(g,CENTER,held)
            assert not g.read("gPlayer1Controller.buttonPressed") & 0x8000
            p=observe(g,surfaces)
            if t in (3671,3673,3674,3678):
                offset={3671:11,3673:17,3674:23,3678:29}[t]
                assert [p[k] for k in ("x","y","z","speed","yaw","floor")]==[
                    f32(float(v)) for v in row[offset:offset+6]],(x,z,t,p,row)
            if t==3671:
                assert p["wall"]==1041
            if t==3674:
                assert p["wall"]==1189
        assert "pair" in p["events"] and p["action"]=="freefall"
        events=finish(g,surfaces,held,STICKS[t0])
        counts[t0,tuple(events.items())]+=1
    print("inverse",held,counts,flush=True)
    expected={"land":(1033,"freefall land")}
    if held:
        expected.update(box=61,child=70,pickup=173)
    assert counts=={(3670,tuple(expected.items())):226,(3673,tuple(expected.items())):247}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    parser.add_argument("starts",type=Path)
    args=parser.parse_args()
    for held in (True,False):
        sweep(args.movie,args.starts,held)
