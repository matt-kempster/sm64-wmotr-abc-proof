"""Prepared JP landings at the proposed 1220 brake. No game edits after setup."""
from collections import Counter
from pathlib import Path
from math import hypot
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))

from rory_pin import S, advance, compact, initial, read_inputs
from rory_landing import CENTER, FREEFALL, steer, reference_angles, route
from rory_arch import check_a

OPEN = Path("build/pss-tyler/into1044/fast44.m64")
PIN = Path("build/pss-tyler/rory/pin")
B = (2172.696533203125,-1863,-2097.17578125,307.028564453125,-24368)
END = (1460.,-1942.206298828125,-2782.,301.6285400390625,-24368,1220)

def prepare(g,s,root,pose=B,vy=-20):
    initial(g,root,s,pose)
    h = -(int(pose[2])*(-.09928198903799057)+1656.4080810546875)/.9950593709945679
    assert pose[1]>h
    for name,value in [('action',FREEFALL),('vel[1]',vy),('floorHeight',h),('peakHeight',pose[1])]:
        g.write("gMarioState."+name,value)
    g.write('gCameraMovementFlags',0)

def frame(g,s,pad,held):
    p=advance(g,s,pad,held)
    if p is not None:
        check_a(g,held)
        p["slide"]=g.read("gMarioState.slideYaw")
        p["intend"]=g.read("gMarioState.intendedYaw")
    return p

def six(p):
    return tuple(p[k] for k in ("x","y","z","speed","yaw","floor"))

def basic(g,s,root,held):
    prepare(g,s,root)
    for i in range(4):
        p=frame(g,s,CENTER,held)
        print("neutral",held,i+1,compact(p),p['cam'],p['slide'])
    print(six(p))
    assert six(p)==END and p["action"]=="freefall land"
    land=g.save_state()
    for pad in [CENTER,(8,0,0),(0x4000,0,0),(0x2000,0,0),(0x4008,127,0),
                steer(-24368+144,p['cam']),steer(-24368,p['cam'])]:
        g.load_state(land)
        q=frame(g,s,pad,held)
        print("next",pad,compact(q),q["input"],q["intend"])
    return land

def survey(g,s,land,held):
    actions=Counter()
    choices={}
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(land)
            S["tick"](g,(0,x,y),held)
            check_a(g,held)
            action=g.read("gMarioState.action")
            actions[action]+=1
            sp=g.read("gMarioState.forwardVel")
            if action not in choices or sp>choices[action][0]:
                choices[action]=(sp,x,y)
    for act,n in actions.items():
        speed,x,y=choices[act]
        g.load_state(land)
        p=frame(g,s,(0,x,y),held)
        print('grid',held,n,(x,y),compact(p),p["intend"],p["slide"])
    assert sum(actions.values())==65536

def replay(g,s,land,held,first,goals,pads,verbose=False):
    g.load_state(land)
    events={}
    steps=[]
    for t in range(154,337):
        if t==154:
            pad=first
        elif t<220:
            pad=steer(goals[t],g.read("gMarioState.area.camera.yaw"))
        else:
            pad=(0x2000,0,0) if t==220 else CENTER
        steps.append(pad)
        p=frame(g,s,pad,held)
        if p is None:break
        if verbose and (t in [154,155,194,195,208,209,210,211,220,224,336] or p['pushes']):
            print(t,pad,compact(p),p["y"]-p["floorHeight"])
        for k in ["box","child","pickup"]:
            if k in p["events"]:events.setdefault(k,t)
        if t==154 and p["action"]!="butt slide air":break
        if t>=229 and "box" not in events:break
    print("reference tail",first,events)
    return steps,events

if __name__=="__main__":
    pads=read_inputs(PIN.with_suffix(".st"),PIN.with_suffix(".m64"))[1]
    g,s=S['start'](OPEN,True)
    root=g.save_state()
    goals=reference_angles(g,s,root,pads)
    land=basic(g,s,root,True)
    replay(g,s,land,True,(0,-114,46),goals,pads,True)
    if '--grid' in sys.argv:
        survey(g,s,land,True)
