"""Prepared JP comparison for Rory Coughlan's 894 / 1050 guardrail pin.

Supply the local state, Rory's recording, and Kieran's opening. The pose is
supplied once per test. Only controller inputs follow. See docs/rory-pin.md.
"""
import argparse
import csv
import gzip
import math
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import _driver
from movement1512 import advance

S = _driver()["S"]
BRAKE = 0x04000445
# X, Y, Z, speed, facing. Alternate starts use the queried static floor height.
SHORT = (1974.76855, -1895.61133, -2315.96265, 290, -24272)
TURN = (1966.60266, -1895.5116, -2314.60107, 288, -24368)
EARLY = (1950.09204, -1895.61133, -2315.48975, 283, -24528)


def read_inputs(state, movie):
    with gzip.open(state, "rb") as f:
        raw = f.read(10500000)
    # Mupen64-RR JP, little-endian RDRAM words. Halfwords swap within words.
    assert len(raw)==10496988 and raw[:32]==b"85D61F5525AF708C9F1E84DCE6DC10E9"
    off = 0x1b0 + 0x339e00
    assert struct.unpack_from("<II",raw,off+12)==(BRAKE,0x04000440)
    xyz = struct.unpack_from("<fff",raw,off+60)
    speed, = struct.unpack_from("<f",raw,off+84)
    yaw, = struct.unpack_from("<h",raw,off+44)
    assert yaw==-24075 and speed==295.79998779296875
    b = movie.read_bytes()
    assert b[:8]==b"M64\x1a\x03\0\0\0" and len(b)==1024+456*4
    pads = [(buttons ^ 0x8000,x,y) for buttons,x,y in struct.iter_unpack(">Hbb",b[1024:])]
    assert [p[0] for p in pads]==[8]*153+[0x4000]+[0]*65+[0x2000]+[0]*236
    assert pads[:153]==[(8,0,0)]*153 and pads[153]==(0x4000,-117,-49)
    return (*xyz,speed,yaw), pads


def initial(g, root, surfaces, pose):
    g.load_state(root)
    x,y,z,v,a = pose
    floor = next(k for k,t in surfaces.items() if t==1541)
    fields = {"action":BRAKE,"prevAction":0x04000440,"actionTimer":0,"actionState":0,
              "actionArg":0,"faceAngle[1]":a,"slideYaw":a,"forwardVel":v,
              "floor":floor,"floorHeight":y}
    for field,value in fields.items():
        g.write("gMarioState."+field,value)
    for i,val in enumerate((x,y,z)):
        g.write(f"gMarioState.pos[{i}]",val)
        g.write(f"gMarioObject.header.gfx.pos[{i}]",val)
    g.write("gCameraMovementFlags",g.read("gCameraMovementFlags")|0x2000)


def compact(p):
    return (p["action"],p["floor"],p["yaw"],*(round(p[k],6) for k in
            ("speed","x","y","z","vy")),p["pushes"])


def air_stick(g, t):
    # Near-maximal early turn, then aim for +1150 by the end of the bounce.
    read = lambda field:g.read("gMarioState."+field)
    yaw = read("faceAngle[1]")
    if t<=184:
        rel=16080
    elif t<=194:
        rel=11008
    else:
        rate=(1150-yaw)/(211-t)/512
        rel=round(32768/math.pi*math.asin(min(1,max(-1,rate))))
    theta=(yaw-read("area.camera.yaw")+rel)*math.pi/32768
    return round(111*math.sin(theta)),round(-111*math.cos(theta))


def finish(g,s,held,pads,case,hold,expected):
    # Native sample zero is already one braking update past the edited pose.
    # Use movie sample numbers from B onward even for shorter holds.
    for j in range(hold):
        p=advance(g,s,(8,0,0),held)
        assert p["act"]==BRAKE
        if j==2 or j==hold-1:
            print(case,held,"brake",j+1,compact(p))
    assert p["floor"]==1541 and p["pushes"]==[894,1050]*4
    events={}
    for t in range(154,341):
        b,x,y=pads[t-1]
        if case=="turn" and 154<=t<=210:
            if t==154:x,y=-127,-12
            elif t==155:x,y=-127,0
            else:x,y=air_stick(g,t)
        if case=="short" and t==154:x,y=-127,12
        if case=="short" and t==155:x,y=-120,-40
        p=advance(g,s,(b,x,y),held)
        if p is None:break
        if t in (154,194,195,210,211,220,336):
            print(case,held,t,compact(p),"gap",round(p["y"]-p["floorHeight"],6))
        if t==154:assert p["act"]==0x0300088e
        for e in {"box","child","pickup","pair"}.intersection(p["events"]):
            events.setdefault(e,t)
        if "pickup" in events:break
    print("events",case,held,events,flush=True)
    assert events==({"box":224,"child":233,"pickup":336} if expected else {})


def checks(g,s,root,o):
    def at(v):
        initial(g,root,s,(*o[:3],v,o[-1]))
        for _ in range(3):
            q=advance(g,s,(8,0,0),True)
        return q
    bits=lambda v:struct.unpack("<I",struct.pack("<f",v))[0]
    flt=lambda i:struct.unpack("<f",struct.pack("<I",i))[0]
    lo,hi=bits(295.65),bits(295.70)
    assert at(flt(lo))["action"]=="freefall" and at(flt(hi))["act"]==BRAKE
    while hi-lo>1:
        mid=(lo+hi)//2
        if at(flt(mid))["act"]==BRAKE:hi=mid
        else:lo=mid
    for i in (lo,hi):
        print("edge",hex(i),flt(i),compact(at(flt(i))))
    for pose,limit in [(o,836),(EARLY,255),((*o[:3],200,o[-1]),482)]:
        initial(g,root,s,pose)
        for n in range(1,limit+1):
            p=advance(g,s,(8,0,0),True)
            if n in (limit-1,limit):print("continue",pose[3],n,compact(p))
            if n<limit:assert p["act"]==BRAKE
        if pose==EARLY:
            assert p["act"]==BRAKE and p["speed"]>315
        else:assert p["action"]=="freefall"
    return flt(hi)


def native(folder):
    def rows(name):
        with (folder/(name+".csv")).open() as f:
            return list(csv.DictReader(f))
    base,held,up=map(rows,("jp","inherited","up"))
    assert len(base)==len(held)==len(up)==457
    assert [int(r[1]["pressed"]) for r in (base,held,up)]==[0x8008,8,8]
    keys=set(base[0])-{"down","pressed"}
    assert all(a[k]==b[k] for a,b in zip(base,held) for k in keys)
    changed=next(i for i,(a,b) in enumerate(zip(held,up)) if any(a[k]!=b[k] for k in keys))
    assert changed==195
    assert held[336]["stars"]=="9" and held[336]["child"]==held[336]["used"]
    assert held[336]["child"]!="00000000" and up[336]["stars"]=="8"
    print("native",len(base),"rows, first A-up difference",changed)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for key in ("state","movie","opening"):ap.add_argument(key,type=Path)
    ap.add_argument("--native",type=Path)
    args=ap.parse_args()
    pose,pads=read_inputs(args.state,args.movie)
    if args.native:native(args.native)
    for held in (True,False):
        g,s=S["start"](args.opening,held)
        root=g.save_state()
        initial(g,root,s,pose)
        finish(g,s,held,pads,"reference",154,held)
        if held:
            edge=checks(g,s,root,pose)
            initial(g,root,s,(*pose[:3],edge,pose[-1]))
            finish(g,s,True,pads,"threshold",155,True)
            for name,start,hold in (("earlier",pose,153),("fixed",(*pose[:3],295.7,pose[-1]),154),
                                    ("short",SHORT,154),("turn",TURN,151)):
                initial(g,root,s,start)
                finish(g,s,True,pads,name,hold,True)
