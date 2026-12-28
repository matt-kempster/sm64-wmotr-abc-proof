"""Conditional JP air -> ground -> air test. No entry claim.

Restore the same PSS window checkpoint and supply a descending airborne
slide one or two updates before the desired landing. The game performs both
action changes and all collisions. A stays down after entry.
"""
import argparse
import csv
from pathlib import Path
from collections import Counter
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
sys.path.insert(0,str(HERE.parents[1]/"docs"))
from rory_arch import enter, check_a
from rory_landing import steer
from movement1512 import advance
from wall_geometry import read_sines

SIN = read_sines()
AIR = 0x0300088e
CENTER = (0,0,0)


def prepare(g, cp, row, spent=1, lead=0):
    g.load_state(cp)
    speed = float(row["speed"])
    yaw = int(row["yaw"])
    dx = SIN[(yaw%65536)//16]
    dz = SIN[((yaw%65536)//16+1024)%4096]
    travel = speed*2+1.35 if lead else speed/4
    start_speed = speed+(2.7 if lead else 1.35)
    xv,zv = dx*start_speed,dz*start_speed
    x = float(row["x"])-dx*travel
    y = float(row["y"])+(59 if lead else 8)
    z = float(row["z"])-dz*travel
    fields = {"action":AIR,"prevAction":0x00840452,"actionTimer":24,
              "actionState":spent,"actionArg":0,"faceAngle[1]":yaw,
              "forwardVel":start_speed,"slideYaw":yaw,"peakHeight":y,
              "slideVelX":xv,"slideVelZ":zv}
    for k,v in fields.items():
        g.write("gMarioState."+k,v)
    for i,v in enumerate((x,y,z)):
        g.write(f"gMarioState.pos[{i}]",v)
        g.write(f"gMarioObject.header.gfx.pos[{i}]",v)
        g.write(f"gMarioState.vel[{i}]",(xv,-28 if lead else -64,zv)[i])
    return x,y,z


def same_query(g,s):
    """IDs alone can conflate different quarters or 24 and 50 checks."""
    q = 0
    prev = None
    hits = []
    for event in g.frame_log():
        if event["type"]=="FLT_BEGIN_MOVEMENT_STEP":
            q = event["stepNum"]
            prev = None
        if q and event["type"]=="FLT_WALL_PUSH":
            wall = s[g.address(f"sSurfacePool[{event['surface']}]")]
            if prev and prev[0]!=wall and prev[1]==event["from"]:
                hits.append(f"{q}:{prev[0]}/{wall}")
            prev = (wall,event["to"])
    return q,";".join(hits)


def trial(g,s,cp,row,**kw):
    start = prepare(g,cp,row,**kw)
    if kw.get("lead"):
        pre = advance(g,s,CENTER,True)
        if not pre or pre["act"]!=AIR or pre["y"]<=pre["floorHeight"] or pre["vy"]!=-32:
            return
        check_a(g,True)
    hit = advance(g,s,CENTER,True)
    if not hit or hit["action"]!="butt slide" or hit["floor"]!=int(row["source"]):
        return
    check_a(g,True)
    if g.read("gMarioState.actionTimer") or g.read("gMarioState.actionState"):
        return
    control = steer(g.read("gMarioState.slideYaw"),hit["cam"])
    off = advance(g,s,control,True)
    if not off or off["act"]!=AIR or off["speed"]<=200:
        return
    check_a(g,True)
    assert g.read("gMarioState.actionState")==g.read("gMarioState.actionTimer")==0
    assert off["vy"]==0 and off["vx"]**2+off["vz"]**2>40000
    out = [row["source"],*start,row["speed"],row["yaw"],kw.get("spent",1),
           *(hit[k] for k in ("x","y","z","speed")),*control[1:],
           *(off[k] for k in ("floor","x","y","z","speed","yaw")),
           ";".join(map(str,off["pushes"])),*same_query(g,s)]
    recover = 0
    assert 1<=out[-2]<=4
    for j in range(1,4):
        p = advance(g,s,CENTER,True)
        if not p:
            return
        check_a(g,True)
        if p["action"] in ("butt slide","butt slide air") and p["floor"] not in (None,1652,1653):
            recover = recover or p["floor"]
        if p["act"]!=AIR:
            break
    return [*out,recover,j,p["action"],p["floor"],p["speed"],kw.get("lead",0)]


def main():
    p = argparse.ArgumentParser()
    p.add_argument("movie",type=Path)
    p.add_argument("input",type=Path)
    p.add_argument("output",type=Path)
    args=p.parse_args()
    g,s=enter(args.movie,True)
    cp=g.save_state()
    # Separate finish-room control outside the main grid. A death-plane
    # query under the raised platform can start a new slide below the top.
    room=trial(g,s,cp,dict(source=1783,x=-6182.25,y=-4587,z=5080.25,
                            speed=303,yaw=256),spent=1,lead=1)
    assert room and room[13]==1653 and room[20]==4 and room[22]==1796
    print("below platform",room)
    rows=list(csv.DictReader(args.input.open()))
    # The mesh sample thins to a few representatives per exit class.
    # Refine the thin 1659 slope near its back edge for the JP landing.
    if any(r["source"]=="1659" for r in rows):
        rows.append(dict(source="1659",x=-6818,y=-4508.7208336658205,z=3248,
                         yaw=-18432,speed=418))
    print(len(rows),"proposals",flush=True)
    counts=Counter()
    with args.output.open("w",newline="") as f:
        w=csv.writer(f)
        w.writerow("source startX startY startZ nominal yaw spent x y z incoming stickX stickY over offX offY offZ speed heading pushes quarter pairs recover age next floor final lead".split())
        for row in rows:
            for spent,lead in [(1,0),(1,1),(0,0)]:
                out=trial(g,s,cp,row,spent=spent,lead=lead)
                if out:
                    counts[out[0]]+=1
                    w.writerow(out)
    print("hits",sum(counts.values()),"floors",len(counts))
    print("unverified",sorted(set(r["source"] for r in rows)-set(counts)))


if __name__=="__main__":
    main()
