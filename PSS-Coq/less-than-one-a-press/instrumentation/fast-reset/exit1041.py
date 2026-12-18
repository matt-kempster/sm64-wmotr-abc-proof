"""JP tests at actual controller positions on walls 1041 and 1189.

The assisted comparisons change only speed and/or yaw once. See exit1041.md.
nim identified T11. Kieran supplied the opening recording.
"""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_search import settings, parent_pads, search
from controller_starts import begin, tick, CENTER
from controller_observe import observe
from check_inverse1041 import finish

# Fixed pads from the update after the paired drop. The third stick
# accounts for the slide yaw stored during the last walk.
PADS = {
    1512: [
        (23, 105), (18, 105), (47, -97), (106, 16), (106, 9), (104, 25),
        (101, 37), (103, -28), (85, 68), (90, 60), (-15, 106), (-60, 90),
        (-56, 93), (-78, 75), (-79, 75), (-94, 54), (-101, 38), (-94, 53),
        (-102, 32), (-102, 35), (-101, 38), (-101, 36), (-77, 77), (-69, 84),
        (-70, 83), (-72, 81), (-69, 84), (-73, 80), (-77, 77), (-73, 81),
        (-80, 73), (-80, 73), (-87, 65), (-84, 69), (-93, 56), (-90, 60),
        (-84, 69), (-81, 73), (-100, 41), (-51, -95), (-56, -93), (-51, -95),
        (-56, -93), (-51, -95), (-46, -98), (-80, -73), (-106, -11), (-106, -11),
        (-106, -11), (-106, -11), (-106, -11), (-106, -11), (-106, -11), (-106, -11),
        (-106, -11), (-106, -11), (-106, -11), (-106, -11),
    ],
    1041: [
        (58, 92), (53, 94), (-105, 20), (102, -33), (100, -39), (104, -23),
        (106, -12), (89, -62), (102, 35), (104, 26), (33, 102), (-26, 104),
        (-21, 105), (-49, 96), (-49, 96), (-71, 82), (-83, 70), (-79, 74),
        (-98, 44), (-102, 35), (-101, 39), (-101, 36), (-77, 77), (-69, 84),
        (-69, 83), (-72, 81), (-69, 84), (-73, 80), (-77, 77), (-73, 80),
        (-80, 73), (-80, 73), (-87, 65), (-84, 69), (-93, 56), (-90, 60),
        (-84, 69), (-81, 73), (-100, 41), (-51, -95), (-56, -93), (-51, -95),
        (-56, -93), (-51, -95), (-46, -98), (-80, -73), (-106, -11), (-106, -11),
        (-106, -11), (-106, -11), (-106, -11), (-106, -11), (-106, -11), (-106, -11),
        (-106, -11), (-106, -11), (-106, -11), (-106, -11),
    ],
    1189: [
        (86, 65), (83, 70), (-11, 106), (84, -68), (80, -73), (90, -60),
        (96, -50), (61, -90), (106, -16), (104, -25), (68, 84), (25, 104),
        (30, 103), (-11, 106), (-11, 106), (-37, 101), (-52, 95), (-48, 97),
        (-77, 77), (-84, 68), (-91, 59), (-98, 45), (-77, 77), (-69, 84),
        (-70, 83), (-72, 81), (-69, 84), (-73, 80), (-77, 77), (-73, 80),
        (-80, 73), (-80, 73), (-87, 65), (-84, 69), (-93, 56), (-90, 60),
        (-84, 69), (-81, 73), (-100, 41), (-51, -95), (-56, -93), (-51, -95),
        (-56, -93), (-51, -95), (-46, -98), (-80, -73), (-106, -11), (-106, -11),
        (-106, -11), (-106, -11), (-106, -11), (-106, -11), (-106, -11), (-106, -11),
        (-106, -11), (-106, -11), (-106, -11), (-106, -11),
    ],
}
EXAMPLES = [
    ("exit-20945",1512,3679,320.6427001953125,-20696,25973,(83,-70)),
    ("exit-mirror",1041,3715,-318.6427001953125,-7328,7624,(55,-93)),
    ("exit-delay",1189,3700,315.6427001953125,-14322,-2740,(17,-105)),
]


def verify(movie, held):
    catalog=json.loads((HERE.parents[1]/"docs/controller-studies.json").read_text(encoding="utf8"))
    g,surfaces,base=begin(movie,held,"charge-982")
    root=g.save_state()
    for key,point,t,speed,yaw,slide,other in EXAMPLES:
        g.load_state(root)
        q=settings(catalog[key]["query"])
        assert q["size"]==1 and q["start"]=="charge-982" and t==3581+q["through"]
        for pad in parent_pads(q,1,3581,base)[:q["through"]]:
            tick(g,pad,held)
            assert not g.read("gPlayer1Controller.buttonPressed") & 0x8000
        p=observe(g,surfaces)
        assert p["action"]=="decelerating"
        assert p["floor" if point==1512 else "wall"]==point
        print("controller",held,t,point,p["x"],p["z"],p["speed"],p["yaw"])
        turn=g.save_state()
        for change_speed, change_yaw in [(False,False),(False,True),(True,False),(True,True)]:
            g.load_state(turn)
            if change_speed:
                g.write("gMarioState.forwardVel",speed)
            if change_yaw:
                g.write("gMarioState.faceAngle[1]",yaw)
            both=change_speed and change_yaw
            turns={1512:5,1041:3,1189:0}[point]
            pairs=[]
            for i in range(1,turns+5):
                tick(g,CENTER,held)
                p=observe(g,surfaces)
                if i==2 and point==1512 and both:
                    assert p["wall"]==1041 and p["speed"]==-318.6427001953125 and p["yaw"]==-7328
                if i==turns and both:
                    print("via 1189",t+i,p["x"],p["z"],p["speed"],p["yaw"])
                    assert p["wall"]==1189 and p["speed"]==315.6427001953125 and p["yaw"]==-14322
                if "pair" in p["events"]:
                    pairs.append(t+i)
            print("pair",change_speed,change_yaw,pairs)
            assert pairs==([t+turns+4] if both else [])
            if not both:
                continue
            launch=g.save_state()
            print("drop",t+turns+4,p["x"],p["z"],p["speed"])
            assert p["action"]=="freefall" and p["speed"]==311.6427001953125
            for adjust in (False,True):
                g.load_state(launch)
                pads=PADS[point][:]
                if not adjust:
                    pads[2]=other
                for i in range(3):
                    if i==2:
                        assert g.read("gMarioState.slideYaw")==slide
                    tick(g,(0,*pads[i]),held)
                p=observe(g,surfaces)
                print("slide",adjust,p["action"],p["floor"],p["speed"])
                g.load_state(launch)
                events=finish(g,surfaces,held,pads)
                print("events",held,adjust,events)
                assert events.get("pickup")==(173 if held and adjust else None)


def sweep(movie):
    """Test the standard alternatives at every start from 3601 through 3684."""
    catalog=json.loads((HERE.parents[1]/"docs/controller-studies.json").read_text(encoding="utf8"))
    q=catalog["exit-20945"]["query"]
    # The actual 1512 position occurs ten updates later than on the old
    # preparation. Score the 1189 departure five updates after this point.
    totals={True:[],False:[]}
    for start in range(3601,3685,8):
        query=dict(q, after=103, through=103, order="1041 1189", x=1903.3, z=-5795.4,
                   radius=.5, min=315.6427001953125, max=315.6427001953125,
                   yaw=-14322, angle=0, windows=f"{start-3581}:{min(3684,start+7)-3581}")
        result=next(e for e in search(movie,query) if e["type"]=="result")
        for r in result["runs"]:
            assert r["tested"]==1 and r["hits"]==0
            totals[r["held"]].extend(r["transitions"]["samples"])
    for held,rows in totals.items():
        assert [r["sample"] for r in rows]==list(range(3601,3685))
        print("20945",held,{k:sum(r[k] for r in rows) for k in ("tested","hits","motion","atTarget")},
              "pairs",sum(r["events"]["pair"] for r in rows),
              "latest",max(r["sample"] for r in rows if r["motion"]),flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    parser.add_argument("--sweep",action="store_true")
    args=parser.parse_args()
    for held in (True,False):
        verify(args.movie,held)
    if args.sweep:
        sweep(args.movie)
