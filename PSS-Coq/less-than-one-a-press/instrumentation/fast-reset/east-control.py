"""Controller options on the 1140 fast departure. JP Wafel."""
import argparse
from itertools import product
from pathlib import Path
import runpy

R=runpy.run_path(str(Path(__file__).with_name("oblique_air.py")))
S,E,ENTRY,N,MOVE,AIR = (R[k] for k in ("S","E","ENTRY","N","MOVE","AIR"))
MASKS=runpy.run_path(str(Path(__file__).with_name("controls.py")))["MASKS"]


def replay(movie,held,sweep):
    g,floors=S["start"](movie,held)
    def tick(pad=N,keep=held):
        S["tick"](g,pad,keep)
    def r(key):
        return g.read("gMarioState."+key)
    def state():
        return (r("action"),r("forwardVel"),r("faceAngle[1]"),*r("pos"),*r("vel"),
                floors.get(r("floor")),bool(g.read("gCameraMovementFlags")&0x2000),bool(r("input")&16))
    def walls():
        return [w["surface"]+683 for w in ENTRY["pushes"](g)]

    # The alternate controller line reaches 1189 instead of falling at 997.
    start = g.save_state()
    fast = S["paths"]()["fast44"]
    changes = {3624: (0,-126,44), 3626: (8,-15,-57)}
    turns = []
    for n in range(3585,3699):
        before = r("forwardVel")
        tick(changes.get(n,fast[n-3585] if n<=3627 else N))
        assert not ENTRY["pair"](g)
        if n==3627:
            assert r("forwardVel")==-361.88385009765625 and r("faceAngle[1]")==-4975
        if n>=3627:
            assert r("action")== (AIR if n==3698 else E["DECEL"])
            if before*r("forwardVel")<0:
                turns.append((n,walls()[-1],r("forwardVel"),r("faceAngle[1]")))
                print("turn",held,n,walls()[-1],state(),flush=True)
    assert turns==[(3655,1140,333.88385009765625,11589),
                   (3666,1001,-322.88385009765625,-1197),
                   (3676,1198,312.88385009765625,15271),
                   (3686,1189,-302.88385009765625,28615)]

    g.load_state(start)
    for pad in fast[:41]:
        tick(pad)
    tick((8,-38,-128))
    tick(MOVE)
    for n in range(3628,3657):
        tick()
    log={}
    states={}
    for n in range(3657,3671):
        states[n]=g.save_state()
        tick()
        log[n]=state()
        assert log[n][-2:]==(True,True)
        assert r("action")==(AIR if n==3670 else E["DECEL"])
        if n==3657:
            assert walls()[-1]==1140 and r("forwardVel")==331.88385009765625
        if n==3670:
            assert 997 in walls() and r("forwardVel")==318.88385009765625
    air=g.save_state()
    for n in (3657,3670):
        print(held,n,log[n],flush=True)

    # Each trial starts immediately before the named update.
    cnt=0
    for n,cp in states.items():
        g.load_state(cp)
        tick((0x1000,0,-120))
        assert state()==log[n] and g.read("sCurrPlayMode")==2
        for i in range(1,18):
            tick((0x1000 if i==16 else 0,96 if i==11 else 0,-96 if i in (6,8) else 0))
            assert state()==log[n] and g.read("gMenuLineNum")==1
        assert g.read("sCurrPlayMode")==0
        for j in range(n+1,3671):
            tick()
            assert state()==log[j]
        if sweep:
            sticks=(-120,0,120)
            for keep in ([False,True] if held else [False]):
                for pad in product(MASKS,sticks,sticks):
                    g.load_state(cp)
                    tick(pad,keep)
                    assert state()==log[n]
                    cnt+=1
    print(held,"pauses",len(states),"variants",cnt,flush=True)

    for b in (0,8,0x4000,0x2000,0x6000):
        g.load_state(air)
        tick((b,0,0))
        print(held,3671,hex(b),state(),walls(),flush=True)
        assert r("forwardVel")==(46.650001525878906 if b&0x4000 else
                                 0 if b&0x2000 else 317.5338439941406)
    if sweep:
        ranges={}
        for x,y in product(range(-128,128),repeat=2):
            g.load_state(air)
            tick((0,x,y))
            assert r("action")==AIR and r("faceAngle[1]")==13013 and walls()==[917]
            assert not g.read("gCameraMovementFlags")&0x2000 and not r("input")&16
            px,py,pz=r("pos")
            assert -1028<px< -1019 and -3022<py< -3021 and -3277<pz< -3258
            assert 316<r("forwardVel")<319.04 and r("vel[1]")==-4
            for k,v in zip(("speed","x","y","z","vx","vy","vz"),(r("forwardVel"),*r("pos"),*r("vel"))):
                val=v,x,y
                lo,hi=ranges.get(k,(val,val))
                ranges[k]=min(lo,val),max(hi,val)
        print(held,3671,ranges,flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--sweep",action="store_true")
    args=ap.parse_args()
    for held in (False,True):
        replay(args.movie,held,args.sweep)
