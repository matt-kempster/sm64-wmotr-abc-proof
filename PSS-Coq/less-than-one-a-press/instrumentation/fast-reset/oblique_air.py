"""Replay 1135 bypasses and two-stick air continuations in JP Wafel."""
import argparse
from itertools import product
from math import hypot
from pathlib import Path
import runpy

R = runpy.run_path(str(Path(__file__).with_name("flags.py")))
S, E, ENTRY, N, MOVE, AIR = (R[k] for k in ("S", "E", "ENTRY", "N", "MOVE", "AIR"))
# C-up sample and stick, mouth sample and speed, first freefall and signed speed.
CASES = (
    (3626, (-38, -128), 3627, -361.88385009765625, 3670, 318.88385009765625),
    (3626, (-53, -128), 3627, -361.88385009765625, 3684, -304.88385009765625),
    (3611, (-128, -128), 3618, -372.3839416503906, 3686, 304.3839416503906),
)
TARGET = (993.00006103515625, -2369.000244140625, -5614.00048828125)
STICKS = [(0,x,y) for x,y in product((-120,0,120),repeat=2)]


def replay(movie, held):
    g,_ = S["start"](movie,held)
    fast = S["paths"]()["fast44"]
    start = g.save_state()
    def tick(pad=N):
        S["tick"](g,pad,held)
    def read(k):
        return g.read("gMarioState."+k)
    def bits():
        return bool(g.read("gCameraMovementFlags")&0x2000),bool(read("input")&16)

    for press,stick,mouth,mouth_v,leave,air_v in CASES:
        g.load_state(start)
        for pad in fast[:press-3585]:
            tick(pad)
        tick((8,*stick))
        turns = []
        prior = read("forwardVel")
        bend = None
        for n in range(press+1,leave+1):
            tick(MOVE if n==press+1 else N)
            walls = [w["surface"]+683 for w in ENTRY["pushes"](g)]
            assert 1135 not in walls and not ENTRY["pair"](g)
            assert bits()==(True,True)
            assert read("action")==(AIR if n==leave else E["DECEL"])
            x,y,z = read("pos")
            v = read("forwardVel")
            if n==mouth:
                assert v==mouth_v and -6869<=x<=-5845 and y>-4600 and z<=4067
            if stick==(-38,-128):
                if n==3657:
                    assert 1139 in walls and walls[-1]==1140
                    assert v==331.88385009765625 and read("faceAngle[1]")==13013
                if n==3670:
                    assert 997 in walls and y<TARGET[1]-652
            if prior*v<0:
                turns.append((n,walls[-1]))
            if bend is None and z<=-4200:
                bend = n
            prior = v
        assert bend is not None and bend<leave and v==air_v
        print("held",held,"C-up",press,stick,"turns",turns,"Z<=-4200",bend,
              "freefall",leave,v,read("faceAngle[1]"),x,y,z,flush=True)
        air = g.save_state()
        nearest = None
        first = []
        # Three updates on the first stick, then a second stick until 20.
        for a,b in product(STICKS,repeat=2):
            g.load_state(air)
            for i in range(1,21):
                tick(a if i<=3 else b)
                assert bits()==(False,False) and not ENTRY["pair"](g)
                assert read("action")==AIR
                px,py,pz = read("pos")
                speed = read("forwardVel")
                if i==1:
                    first.append((speed,pz-z))
                point = (hypot(px-TARGET[0],pz-TARGET[2]),leave+i,speed,px,py,pz,a,b)
                nearest = point if nearest is None else min(nearest,point)
        print("first controlled speed",min(first)[0],max(first)[0],
              "minimum Z increase",min(dz for _,dz in first),"nearest XZ",nearest,flush=True)
        assert min(dz for _,dz in first)>0 and nearest[0]>1000


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    args = ap.parse_args()
    for held in (True,False):
        replay(args.movie,held)
