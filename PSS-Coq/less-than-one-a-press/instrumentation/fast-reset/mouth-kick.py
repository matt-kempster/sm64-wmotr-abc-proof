"""Check steering on an kick that reaches the chute in midair."""
import runpy
from collections import Counter
from itertools import product
from pathlib import Path
from math import cos,sin,tau
K = runpy.run_path(str(Path(__file__).with_name("earlier-kick.py")))
S,g,r,tick,floors,steer = (K[k] for k in ("S","g","r","tick","floors","steer"))
E=K["G"]

def aim(h,b=0):
    a=tau*(h-r("area.camera.yaw"))/65536
    return (b,round(112*sin(a)),round(-112*cos(a)))

def state():
    return (*r("pos"),r("forwardVel"),r("faceAngle[1]"),floors.get(r("floor")),hex(r("action")))

def show():
    return tuple(round(q,3) if type(q) is float else q for q in state())

path = S["paths"]()["fast44"][:22]
for p in path:
    tick(p)
for _ in range(17):
    pad = steer(-8192)
    path.append(pad)
    tick(pad)
h = r("faceAngle[1]")
assert h==-2048
for j in range(8):
    pad = aim(h+32768,0x4008 if j==0 else 0)
    path.append(pad)
    tick(pad)
assert len(path)==3631-3584
print("crossing",show(),path[39:])
assert r("forwardVel")==-359.37335205078125 and r("action")==E["KICK"]
cp = g.save_state()
vx = []
for off in (-8192,0,8192):
    g.load_state(cp)
    p = aim(h+32768+off)
    tick(p)
    print("landing",off,p,show(),r("vel"))
    assert r("action")==E["LAND"] and r("forwardVel") < -357.69223
    vx.append(r("vel[0]"))
    landing = g.save_state()
    counts = Counter()
    for mask in range(256):
        b = (mask&63)|((mask&192)<<7)
        for x,y in product((-120,0,120),repeat=2):
            g.load_state(landing)
            tick((b,x,y))
            act,s = r("action"),abs(r("forwardVel"))
            tick()
            counts[(hex(act),s>=310,hex(r("action")),abs(r("forwardVel"))>=310)] += 1
    print(counts)
    assert counts=={("0x840452",True,"0x840452",False):2304}
    g.load_state(landing)
    for j in range(2):
        p = aim(h+32768+off)
        tick(p)
        print(3633+j,p,show())
assert vx[0]>vx[1]>vx[2] and vx[0]-vx[2]>13
up,uf = S["start"](K["movie"],False)
for k,p in enumerate(path,3585):
    S["tick"](up,p,False)
    if k in (3624,3631):
        print("A up",k,hex(up.read("gMarioState.action")),up.read("gMarioState.forwardVel"))
        if k==3624:
            assert up.read("gMarioState.action")==E["PUNCH"]
