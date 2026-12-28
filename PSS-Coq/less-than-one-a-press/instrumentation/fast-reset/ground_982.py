"""Long controller holds and local camera-button tests at the 1510 crossing.

JP Wafel, fast44.m64, inherited A. Every checkpoint comes from the same
ordinary PSS entry and floor 982 charging history as rear_incoming.py.
All branches start from the previous completed update.
"""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rear_incoming import approaches, opening, run_suffix, tick, check_a, CENTER, AIR, BUTT
from controller_starts import B, Z, UP

CAM_REQUEST = 0x2000
FIRST = 0x10
ABOVE = 8
STICKS = [(0,0),(7,0),(8,0),(-128,0),(127,0),(0,-128),(0,127),(9,60)]
ACTIONS = (0, B, Z, B|Z)


def run(movie, key):
    _, pads, _ = next(a for a in approaches() if a[0] == key)
    g, s = opening(movie, True, "982")
    trace, states = {}, {}
    def read(field):
        return g.read("gMarioState."+field)
    for p in run_suffix(g,s,True,3585,[pads.get(n,CENTER) for n in range(3585,3716)]):
        n = p["sample"]
        trace[n] = p
        if n in (3610,3611,3612,3613,3675,3676,3677):
            states[n] = g.save_state()
        if n in (3612,3613,3676,3677,3678) or n>3678 and p["action"]!=trace[n-1]["action"] or (
                n>3678 and p["request"]!=trace[n-1]["request"]):
            print(key,n,p["action"],p["floor"],p["speed"],p["yaw"],hex(read("input")),
                  hex(g.read("gCameraMovementFlags")&65535),g.read("gCamera.mode"),p["pushes"])
    assert trace[3677]["floor"]==1510 and trace[3677]["yaw"]==15626
    print("C-up",key,pads[3612],"terrain",read("area.terrainType"),flush=True)

    def trial(start, stop, pad):
        g.load_state(states[start-1])
        hits=set()
        for n in range(start,stop+1):
            tick(g,pad(n),True)
            check_a(g,True)
            a = read("action")
            inp = read("input")
            r = trace[n]
            if a in (AIR,BUTT):
                hits.add("slide")
            if a!=r["act"] or read("forwardVel")!=r["speed"] or read("faceAngle[1]")!=r["yaw"] or list(read("pos"))!=[r["x"],r["y"],r["z"]]:
                hits.add("changed")
            if not g.read("gCameraMovementFlags") & CAM_REQUEST:
                hits.add("cleared")
            if a!=r["act"]:
                hits.add("action")
            if n in (3677,3678):
                if not inp & FIRST:
                    hits.add("override")
                if inp & ABOVE and inp & FIRST:
                    hits.add("both"+str(n))
        hits.add("plans")
        return hits

    # Hold every combination of four C buttons, L, R, Z and B with each
    # stick. Start on the movement into 1510 or the one leaving it.
    for n in (3677,3678):
        total=Counter()
        for cam in range(64):
            for action in ACTIONS:
                for x,y in STICKS:
                    total.update(trial(n,3681,lambda i:(action|cam,x,y)))
        assert total["plans"] == total["both3678"] == 2048
        assert not (total["changed"] or total["cleared"] or total["slide"])
        print(key,"crossing",n,dict(total),flush=True)

    # Start one poll after the original C-up. Use each C combination
    # with and without R, holding or pulsing it alongside one B/Z plan.
    for pulse in (False,True):
        total=Counter()
        for cam in range(32):
            for action in ACTIONS:
                for x,y in ((-128,0),(127,0),(0,-128),(0,127)):
                    def pad(n):
                        return (0 if pulse and n%2==0 else cam|action,x,y)
                    total.update(trial(3613,3681,pad))
        assert total["plans"] == total["both3677"] == total["both3678"] == 512
        assert not (total["changed"] or total["cleared"] or total["slide"])
        print(key,"long pulse" if pulse else "long hold",dict(total),flush=True)

    # Move the C-up decision before the lock. Keep the original 3612
    # stick. From 3613 hold a walking direction, then at the scheduled
    # press try C-up alone or together with B, Z or both. A branch with
    # no new C-up uses the same held walking direction for 25 polls.
    from math import sin, cos, pi
    combined=Counter()
    for delay in (0,1,2,3,4,6,8,12,16,20,24,None):
        total=Counter()
        best=None
        furthest=None
        for r in range(32):
            x,y=round(118*sin(pi*r/16)),round(-118*cos(pi*r/16))
            for action in ACTIONS if delay is not None else (0,):
                g.load_state(states[3611])
                onset=None
                high=target=False
                for n in range(3612,3682):
                    if n==3612:
                        u,v=pads[3612][1:]
                    elif n<=3612+max(1,delay if delay is not None else 25):
                        u,v=x,y
                    else:
                        u,v=0,0
                    buttons=UP|action if delay is not None and n==3612+delay else 0
                    tick(g,(buttons,u,v),True)
                    check_a(g,True)
                    a=read("action")
                    speed=read("forwardVel")
                    if key=="6828" and delay is None and r==25 and n in (3629,3630):
                        assert (x,y)==(-116,-23)
                        assert a==BUTT and s.get(read("floor"))==782
                        assert speed=={3629:-357.0601806640625,3630:-96.4498062133789}[n]
                        print("control",n,x,y,"butt slide 782",speed)
                    if a in (AIR,BUTT):
                        if onset is None:
                            onset=n
                        floor=s.get(read("floor"))
                        if abs(speed)>=306:
                            high=True
                            if floor in (1510,1511,1509,1507,1508):
                                target=True
                            record=(abs(speed),n,floor,speed,r,action,hex(a),read("pos"))
                            if best is None or record[0]>best[0]:
                                best=record
                            if furthest is None or record[-1][1]>furthest[-1][1]:
                                furthest=record
                    if n==3677 and s.get(read("floor"))==1510 and abs(speed)>=306:
                        total["fast1510"]+=1
                total["plans"]+=1
                total["slide"]+=onset is not None
                total["high"]+=high
                total["near"]+=target
        combined.update(total)
        print(key,"delay",delay,dict(total),"peak",best,"highest",furthest,flush=True)
    print(key,"timing bank",dict(combined),flush=True)
    assert combined["plans"]==1440 and not combined["near"]


if __name__=="__main__":
    for key in ("6828","44"):
        run(Path(sys.argv[1]),key)
