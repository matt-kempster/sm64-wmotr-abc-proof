"""Button comparisons on a controller walk reaching exactly -14033."""
import argparse
from math import cos,sin,tau
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
S = runpy.run_path(str(HERE.parent/"air-1044/starts.py"))
STICKS = [(-11,-116),(-111,-109),(-124,-101),(-116,-78),(18,-29),(55,-56),
          (59,-35),(49,-15),(97,24),(45,17),(37,13),(60,-8),(48,-23),
          (23,-11),(13,-10),(97,-36)]


def play(movie,held,pads=None):
    g,floors = S["start"](movie,held)
    r = lambda k:g.read("gMarioState."+k)
    tick = lambda pad:S["tick"](g,pad,held)
    def show(label,k):
        print(label,held,k,*r("pos"),r("forwardVel"),r("faceAngle[1]"),hex(r("action")),
              floors.get(r("floor")),r("input")&16,g.read("gCameraMovementFlags")&8192)
    for p in S["paths"]()["fast44"][:22]:
        tick(p)
    for xy in STICKS:
        tick((0,*xy))
    cp = g.save_state()
    if pads is None:
        tick((0,36,-43))
        pads = []
        for j in range(11):
            a = tau*(-14033+32768-r("area.camera.yaw"))/65536
            p = (0x4008 if j==0 else 0,round(112*sin(a)),round(-112*cos(a)))
            tick(p)
            pads.append(p)
        print("jump sticks",pads)
    for label,a,b in (("early",8,0),("late",0,8),("kick",0,0x4008),("z",0,0x2008),
                      ("bare",0,0x4000),("steer",0,0)):
        g.load_state(cp)
        tick((a,36,-43))
        assert r("faceAngle[1]")==-14033 and r("actionState")==1 and r("actionArg")==16384
        if label=="early":
            show(label,3623)
        for j,pad in enumerate(pads+[(0,0,0)]*3):
            tick((b,*pad[1:]) if j==0 else pad)
            if j in (0,1,10,13):
                show(label,3624+j)
            if j==0 and label=="early":
                assert r("forwardVel")==-365.183868408203125 and r("faceAngle[1]")==16384
            if j==0 and label=="kick":
                assert r("action")== (0x018008ac if held else 0x00800457)
            if label=="kick":
                assert r("faceAngle[1]")==-14033
            if j==1 and label=="kick":
                assert g.read("gCameraMovementFlags")&8192==0
            if j in (10,13) and label=="kick" and held:
                assert r("forwardVel")==-356.82147216796875 and r("action")==S["E"]["LAND"]
            if j==0 and label=="z":
                assert r("forwardVel")==0.
    return pads


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("movie",type=Path)
    movie = p.parse_args().movie
    play(movie,False,play(movie,True))
