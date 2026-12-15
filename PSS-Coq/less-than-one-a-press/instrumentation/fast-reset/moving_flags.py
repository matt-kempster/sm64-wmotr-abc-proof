"""First lost C-up request or Mario input on fixed neutral 982 returns (JP)."""
import argparse
from collections import Counter
from pathlib import Path
import runpy

R = runpy.run_path(str(Path(__file__).with_name("flags.py")))
S,E,ENTRY,N,MOVE = (R[k] for k in ("S","E","ENTRY","N","MOVE"))


def explore(movie):
    sticks = {}
    for held in (True,False):
        g,_ = S["start"](movie,held)
        def tick(pad=N):
            S["tick"](g,pad,held)
        def read(k):
            return g.read("gMarioState."+k)
        def bits():
            return bool(g.read("gCameraMovementFlags")&0x2000),bool(read("input")&16)
        for pad in S["paths"]()["fast44"][:22]:
            tick(pad)
        rear = g.save_state()
        if held:
            # Same first stick per 3607 position, facing and camera yaw as lines.py.
            for x in range(-128,128):
                for y in range(-128,128):
                    g.load_state(rear)
                    tick((8,x,y))
                    if read("action")==0x04000440 and read("actionState")==1:
                        key = (*read("pos"),read("faceAngle[1]"),read("area.camera.yaw"))
                        sticks.setdefault(key,[]).append((x,y))
            assert len(sticks)==371
        count = Counter()
        trials = [(group[0],group[1:]) for group in sticks.values()]
        for stick,others in trials:
            g.load_state(rear)
            tick((8,*stick))
            assert bits()==(True,False)
            bend = None
            for n in range(3608,4011):
                tick(MOVE if n==3608 else N)
                v = read("forwardVel")
                action = read("action")
                if n==3614:
                    if v==0:
                        assert others is not None
                        count["stop"]+=1
                        break
                    assert v==-376.783966064453125
                if not bend and v>0:
                    bend = ENTRY["pushes"](g)[-1]["surface"]+683
                    assert (n,bend) in ((3637,1135),(3638,1139))
                    if others is not None:
                        count[bend]+=1
                        if bend==1139:
                            # Also check every remaining 1139 group member.
                            trials.extend((s,None) for s in others)
                    else:
                        assert bend==1139
                if bend==1135 and n==3689:
                    assert bits()==(False,False) and action==R["AIR"]
                    assert v==301.4339599609375
                    count["air"]+=1
                    break
                assert bits()==(True,True),(stick,n)
                if bend==1135 and n==3688:
                    assert action==R["AIR"] and v==302.783966064453125
                elif n<=3765:
                    assert action==E["DECEL"] and v!=0
                    if n==3765:
                        assert v==225.783966064453125
                elif n==3766:
                    assert bend==1139 and action==E["DECEL"] and v==0
                    assert read("pos[2]")==6475
                else:
                    assert action==R["LOOK"] and v==0 and read("area.camera.mode")==6
                    if n==3781:
                        # Branch once with B, then return to the neutral continuation.
                        look = g.save_state()
                        tick((0x4000,0,0))
                        assert bits()==(False,True) and read("forwardVel")==0
                        tick()
                        assert bits()==(False,False) and read("action")==R["IDLE"]
                        assert read("forwardVel")==0 and read("area.camera.mode")==9
                        g.load_state(look)
            else:
                count["still on"]+=1
        print("held",held,count,flush=True)
        assert count=={"stop":44,1135:295,1139:32,"air":295,"still on":242}


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    explore(ap.parse_args().movie)
