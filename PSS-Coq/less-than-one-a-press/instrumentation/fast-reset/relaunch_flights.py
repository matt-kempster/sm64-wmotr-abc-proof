"""Follow the paired-push examples to the end of the new slide in JP.

The starting state is still supplied. Reconstruct it solely from the
local CSV, then require an exact match to the original departure.
"""
import argparse
import csv
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from relaunch_local import AIR, CENTER, advance, check_a, enter, prepare, same_query
from arch_edge import aim, steer, tick

DEATH = (1652,1653,None)


def depart(g, s, cp, r):
    lead, spent = int(r["lead"]), int(r["spent"])
    row = dict(r, speed=r["nominal"])
    prepare(g, cp, row, spent, lead)
    # Restore unrounded air coordinates, rather than estimating them
    # from touchdown after the wall corrections.
    for i,k in enumerate(("startX","startY","startZ")):
        g.write(f"gMarioState.pos[{i}]",float(r[k]))
        g.write(f"gMarioObject.header.gfx.pos[{i}]",float(r[k]))
    g.write("gMarioState.peakHeight",float(r["startY"]))
    for _ in range(lead+1):
        hit = advance(g,s,CENTER,True)
        check_a(g,True)
    assert hit["floor"] == int(r["source"]) and hit["action"] == "butt slide"
    assert [hit[k] for k in ("x","y","z")] == [float(r[k]) for k in ("x","y","z")]
    off = advance(g,s,(0,int(r["stickX"]),int(r["stickY"])),True)
    check_a(g,True)
    assert off["act"] == AIR and off["floor"] == int(r["over"])
    assert [off[k] for k in ("x","y","z","speed","yaw")] == [
        float(r[k]) for k in ("offX","offY","offZ","speed","heading")]
    assert same_query(g,s) == (int(r["quarter"]),r["pairs"])


def follow(g,s,mode):
    support = bounce = 0
    for age in range(1,66):
        face = g.read("gMarioState.faceAngle[1]")
        angle = 16384 if face < -512 else -16384 if face > 512 else 0
        if mode in ("left","right"):
            angle = -16384 if mode == "left" else 16384
        tick(g,CENTER if mode=="neutral" else aim(g,angle),True)
        check_a(g,True)
        f = s.get(g.read("gMarioState.floor"))
        if not support and f not in DEATH:
            support = f
        if g.read("gMarioState.action") != AIR:
            break
        if not bounce and g.read("gMarioState.actionState"):
            bounce = f
    # The grounded action is the same as the one just before departure.
    grounded = g.read("gMarioState.action")==0x00840452 and f not in DEATH
    return (mode,support,bounce,age,hex(g.read("gMarioState.action")),
            f if grounded else 0,g.read("gMarioState.forwardVel"),*g.read("gMarioState.pos"))


def relaunch(g,s):
    """Try one more grounded update on a real slide landing."""
    assert g.read("gMarioState.actionTimer") == g.read("gMarioState.actionState") == 0
    cp = g.save_state()
    yaw = g.read("gMarioState.slideYaw")
    cam = g.read("gMarioState.area.camera.yaw")
    hits = []
    for rel in range(-32768,32768,4096):
        g.load_state(cp)
        pad = steer(yaw+rel,cam)
        off = advance(g,s,pad,True)
        check_a(g,True)
        if off and off["act"] == AIR and off["speed"]>200:
            assert g.read("gMarioState.actionTimer") == g.read("gMarioState.actionState") == 0
            hits.append((off["speed"],*pad[1:],off["yaw"],off["floor"],*same_query(g,s)))
    return max(hits,default=(0,)*7)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("movie",type=Path)
    args = ap.parse_args()
    build = Path(__file__).resolve().parents[2]/"build"
    g,s=enter(args.movie,True)
    cp=g.save_state()
    with (build/"relaunch_local.csv").open() as src, (build/"relaunch_flights.csv").open("w",newline="") as dest:
        writer=csv.writer(dest)
        writer.writerow("row source pairs over mode support rebound age action landing speed x y z again stickX stickY heading newFloor quarter walls".split())
        count = 0
        for index,r in enumerate(csv.DictReader(src),1):
            if not r["pairs"]:
                continue
            depart(g,s,cp,r)
            exit_cp = g.save_state()
            for mode in ("neutral","left","right","downhill"):
                g.load_state(exit_cp)
                result=follow(g,s,mode)
                extra=relaunch(g,s) if result[5] and result[6]>200 else (0,)*7
                writer.writerow([index,r["source"],r["pairs"],r["over"],*result,*extra])
            count += 1
    print(count,"matched departures,",4*count,"follow-ups")


if __name__=="__main__":
    main()
