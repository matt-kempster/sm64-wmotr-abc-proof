"""Controller-only turns before 6704 on the continuous JP wall climb.

Run from PSS's less-than-one-a-press with the JP calculator and -B.
Use the pad export from climb_continuous.py. Checkpoints are made in
memory from that same prefix, never supplied positions or directions.
"""
from math import hypot
from pathlib import Path

import sys
import csv
sys.path.insert(0, str(Path(__file__).resolve().parent))
from climb_continuous import A, CREST, read_csv, start, tick, verify_stream
from controller_observe import observe


def sticks(g):
    # Full sticks in the raw N64 signed-byte square. Quantize a requested
    # angle relative to the actual camera. The calculator always consumes
    # the two raw bytes, including any quantization error.
    a = [g.read(f"gArctanTable[{k}]") for k in range(1025)]
    tab = {}
    for x in range(-122, 122):
        for y in range(-122, 122):
            if abs(x) == 1 or abs(y) == 1 or x*x+y*y < 4096:
                continue
            u, v = abs(x), abs(y)
            h = a[round(1024*min(u,v)/max(u,v))]
            if u > v:
                h = 16384-h
            if y > 0:
                h = 32768-h
            def full(s):
                return s + (6 if s > 0 else -6 if s < 0 else 0)
            tab.setdefault((-h if x < 0 else h) % 65536, (A, full(x), full(y)))
    def nearest(h):
        for d in range(256):
            for i in (h-d,h+d):
                if i % 65536 in tab:
                    return tab[i%65536]
        raise ValueError(h)
    return [nearest(h) for h in range(65536)]


def roots(pads, checkpoints):
    g, faces = start()
    keep = {}
    for n, pad in pads.items():
        tick(g, pad)
        if n in (3585,4245,4254) or n in checkpoints or n == 6704:
            p = observe(g, faces)
            if n == 4245:
                assert "box" in p["events"]
            if n >= 4254:
                assert "child" in p["events"] and "pickup" not in p["events"]
            if n in checkpoints:
                assert p["action"] == "butt slide"
                keep[n] = g.save_state()
            if n == 6704:
                assert p["y"] == CREST
                break
    return g,faces,keep


def wrap(d):
    return (d+32768)%65536-32768


def search(pads):
    g,faces,cache = roots(pads, [6408,6450,6500,6550,6600,6650,6682,6698,6700,6701,6703])
    tab = sticks(g)
    read = lambda k: g.read("gMarioState."+k)

    def go(d):
        yaw = read("slideYaw")
        cam = read("area.camera.yaw")
        pad = tab[(yaw+d-cam) % 65536]
        tick(g, pad)
        return pad

    def note():
        return (read("pos"), read("slideYaw"), read("faceAngle[1]"),
                read("slideVelX"), read("slideVelZ"), faces.get(read("wall")))

    counts = dict(west_attempts=0, west=0, east_attempts=0, east=0, fast=0,
                  perpendicular=0, uphill=0, return784=0, full=0)
    best = {}
    def keep(which, score, path, n):
        if which not in best or score > best[which][0]:
            best[which] = score, n, list(path), note()

    def check(path,n):
        if read("pos")[1] > CREST:
            keep("peak",read("pos")[1],path,n)

    for n, root in cache.items():
        for west in range(-16384,0,128):
            counts["west_attempts"] += 1
            g.load_state(root)
            path = []
            for i in range(1,161):
                path.append(go(west))
                x,y,z = read("pos")
                if y>CREST: check(path,n)
                if z>=3000 or read("action")!=0x00840452:
                    break
                wall = faces.get(read("wall"))
                if wall not in (772,779):
                    continue
                counts["west"] += 1
                sy = read("slideYaw")
                if not (5100<=sy<=11900 and abs(read("forwardVel"))>=28):
                    break
                cp = g.save_state()
                for east in (8192,10240,12288,14336,15360,16384):
                    g.load_state(cp)
                    counts["east_attempts"] += 1
                    path = path[:i]
                    for j in range(1,80):
                        path.append(go(east))
                        x,y,z=read("pos")
                        if y>CREST: check(path,n)
                        if z>=4000 or read("action")!=0x00840452: break
                        wall=faces.get(read("wall"))
                        if wall not in (770,783,784): continue
                        counts["east"] += 1
                        # Test an extended turn after the initial return. Once
                        # reflected, reverse the steering sign to aim uphill.
                        retreat = z
                        moved_up = hit784 = False
                        for k in range(51):
                            x,y,z=read("pos")
                            wall = faces.get(read("wall"))
                            if y>CREST: check(path,n)
                            if z>=4000 or read("action")!=0x00840452: break
                            if wall in (783,784): hit784 = True
                            if z<retreat-1:
                                moved_up = True
                                keep("uphill",retreat-z,path,n)
                            vx,vz = read("slideVelX"),read("slideVelZ")
                            yaw,face = read("slideYaw"),read("faceAngle[1]")
                            if wall in (770,783,784) and vx>0 and hypot(vx,vz)>=21:
                                counts["fast"] += 1
                                if 15872<=yaw<=16384:
                                    error=abs(wrap(face-yaw+16384))
                                    if not error: counts["perpendicular"] += 1
                                    keep("face",-error,path,n)
                                keep("heading",-abs(wrap(yaw-16272)),path,n)
                            if k<50:
                                path.append(go(-16384 if vx<0 else 16384))
                        counts["uphill"] += int(moved_up)
                        counts["return784"] += int(hit784)
                        counts["full"] += int(k==50)
                        break
                break
        print("prefix",n,counts,flush=True)
    for tag,(score,n,path,state) in best.items():
        print(tag,score,n,len(path),state)
    return best


def confirm(tag, data, pads):
    # Fresh replay with the entire original prefix and the actual suffix
    # bytes. No save/load and no recomputation of the steering decisions.
    _,n,path,state=data
    g,faces=start()
    read=lambda k:g.read("gMarioState."+k)
    high=(-8192,0)
    prev=None
    changes=[]
    for i in range(min(pads),n+len(path)+1):
        tick(g, pads[i] if i<=n else path[i-n-1])
        if i==3585 or i==4245 or i>=4254:
            p=observe(g,faces)
            if i==4245:
                assert "box" in p["events"]
            if i>=4254:
                assert "child" in p["events"] and "pickup" not in p["events"]
        if i>=4245 and p["y"]>high[0]:
            high=(p["y"],i)
        if i>n:
            wall=faces.get(read("wall"))
            if prev!=wall and wall:
                changes.append((i,wall))
            prev=wall
    end=(read("pos"),read("slideYaw"),read("faceAngle[1]"),read("slideVelX"),
         read("slideVelZ"),faces.get(read("wall")))
    assert state==end
    print("continuous",tag,n+1,i,"peak",high,"contacts",changes,"end",end)
    if "--export" in sys.argv:
        with Path("build/climb-retreat-"+tag+".csv").open("x",newline="") as f:
            out=csv.writer(f)
            out.writerow(("sample","buttons","x","y"))
            for j in range(min(pads),n+len(path)+1):
                out.writerow((j,*(pads[j] if j<=n else path[j-n-1])))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without optimization for the replay checks.")
    stream=read_csv(Path("build/climb-continuous.csv"))
    verify_stream(stream)
    for key,best in search(stream).items():
        confirm(key,best,stream)
