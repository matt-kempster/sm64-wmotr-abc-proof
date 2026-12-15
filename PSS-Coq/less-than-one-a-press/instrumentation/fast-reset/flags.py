"""Test persistence of the camera request and Mario's sampled input separately."""
import argparse
from collections import Counter
from pathlib import Path
import runpy

R = runpy.run_path(str(Path(__file__).with_name("controls.py")))
S, E, ENTRY, N, MOVE = (R[k] for k in ("S","E","ENTRY","N","MOVE"))
DECEL = E["DECEL"]
LOOK, IDLE, AIR = 0x0c000227, 0x0c400201, 0x0100088c


def run(movie,held,sweep):
    g,floors = S["start"](movie,held)
    def tick(pad=N):
        S["tick"](g,pad,held)
    def read(k):
        return g.read("gMarioState."+k)
    def bits():
        return bool(g.read("gCameraMovementFlags")&0x2000),bool(read("input")&0x10)
    def show(tag,n):
        print(tag,held,n,hex(read("action")),read("area.camera.mode"),*bits(),
              read("forwardVel"),read("faceAngle[1]"),*read("pos"))
    for pad in S["paths"]()["fast44"][:22]:
        tick(pad)
    rear = g.save_state()

    for stick in ((11,-39),(-128,-128)):
        g.load_state(rear)
        tick((8,*stick))
        cp = g.save_state()
        assert bits()==(True,False)
        # The camera can update the request after the Mario input poll.
        successes = Counter()
        for button in (1,2,4,8,16,0x2000,0x4000):
            for when in range(3608,3626):
                g.load_state(cp)
                for n in range(3608,3638):
                    tick((button if n==when else 0,0,0))
                    if n==3608:
                        assert read("action")==LOOK and read("area.camera.mode")==6
                    if button==0x4000 and when==3623 and n in (3608,3622,3623,3624):
                        show("center",n)
                    request,sampled = bits()
                    assert read("forwardVel")==0
                    if not request:
                        assert n==when and sampled
                        successes[button,n]+=1
                        tick()
                        if button==0x4000 and when==3623:
                            show("center",n+1)
                        assert bits()==(False,False) and read("action")==IDLE
                        assert read("area.camera.mode")==9
                        break
                    assert sampled
        print("single presses",held,stick,successes)
        assert successes==Counter((b,n) for b in (1,2,4,0x4000) for n in (3623,3624,3625))

        g.load_state(cp)
        for n in range(3608,3689):
            tick(MOVE if n==3608 else N)
            assert bits()==(True,True)
            assert not ENTRY["pair"](g)
            if n<3688 or stick==(11,-39):
                assert read("action")==DECEL
            if n in (3614,3637,3688):
                show("moving",n)
    assert read("action")==AIR and read("forwardVel")==302.783966064453125
    flight = g.save_state()
    expected = {0:301.4339599609375,127:302.931793212890625,-120:299.936126708984375}
    for y,speed in expected.items():
        controls = []
        for b in (0,8):
            g.load_state(flight)
            tick((b,0,y))
            show("air"+str((b,y)),3689)
            assert read("action")==AIR and read("forwardVel")==speed
            assert bits()==(b==8,False)
            controls.append((*read("pos"),*read("vel"),read("faceAngle[1]")))
            tick()
            assert bits()==(False,False)
        assert controls[0]==controls[1]

    for b,action,speed in ((0x4000,0x0188088a,46.650001525878906),
                           (0x2000,0x008008a9,0.0)):
        g.load_state(flight)
        tick((b,0,0))
        assert bits()==(False,False)
        assert read("action")==action and read("forwardVel")==speed
        show("action"+hex(b),3689)

    if sweep:
        ranges = {}
        for x in range(-128,128):
            for y in range(-128,128):
                g.load_state(flight)
                tick((0,x,y))
                assert bits()==(False,False)
                assert read("action")==AIR and read("faceAngle[1]")==7978
                dx,_,dz = read("vel")
                assert dx>0 and dz>0
                for key,v in (("speed",read("forwardVel")),("vx",dx),("vz",dz)):
                    t = (v,x,y)
                    lo,hi = ranges.get(key,(t,t))
                    ranges[key] = min(lo,t),max(hi,t)
        print("3689 raw sticks",held,ranges,flush=True)

    g.load_state(flight)
    for n in range(3689,3717):
        tick((0,0,127))
        assert not ENTRY["pair"](g)
        if n==3711:
            show("air speed",n)
            assert read("action")==AIR and read("forwardVel")==306.19451904296875
            assert read("pos[0]")>7100 and read("pos[2]")>2300


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--sweep",action="store_true",help="all raw sticks on 3689")
    args = ap.parse_args()
    for held in (False,True):
        run(args.movie,held,args.sweep)
