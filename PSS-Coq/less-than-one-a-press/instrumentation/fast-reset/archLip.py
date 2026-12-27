"""Controller-only JP search for a faster 1220 arch departure, after Kieran's entry."""
import argparse
from collections import Counter
from pathlib import Path
import runpy
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from rory_arch import B, advance, archpad, charged, check_a, tick, air_sticks
from rory_bounces import aim
from controller_observe import observe
from air_landing import describe

def search(movie):
    held=True
    g,s=charged(movie,held,513)
    root=g.save_state()
    table=runpy.run_path(str(HERE.parent/"rear-walk"/"walk.py"))["sticks"](g)
    seen=set()
    rows=[]
    heads=set()
    for pad13 in [archpad(513)]+[(0,x,100) for x in range(-128,-47,10)]:
        g.load_state(root)
        q=advance(g,s,pad13,held)
        check_a(g,held)
        if q["action"]!="walking":
            continue
        start=g.save_state()
        sticks=[archpad(514)]
        for angle,(x,y) in table.items():
            face=(angle+q["cam"]+32768)%65536-32768
            if abs(face+24576)<(4096 if pad13==archpad(513) else 200):
                sticks.append((0,x,y))
        batch=[]
        for pad14 in sticks:
            g.load_state(start)
            p=advance(g,s,pad14,held)
            check_a(g,held)
            if p["action"]!="walking":
                continue
            heads.add(p["yaw"])
            key=(p["x"],p["z"],p["speed"],p["yaw"]>>4)
            if key in seen:
                continue
            seen.add(key)
            batch.append((pad14,p["yaw"]))
        for pad14,yaw in batch:
            g.load_state(start)
            tick(g,pad14,held)
            best=0
            for n in range(515,2610):
                tick(g,archpad(n),held)
                if g.read("gMarioState.action")!=0x04000445:
                    break
                if n>=543 and s.get(g.read("gMarioState.floor"))!=1220:
                    break
                v=g.read("gMarioState.forwardVel")
                if v<best and n>550:
                    break
                best=v
            if n>=550:
                rows.append((best,n-1,yaw,pad13,pad14))
        print("input",pad13,"walking",q["yaw"],"bins",len(batch),"headings",len(heads),
              "survivors",len(rows),"best",sorted(rows,reverse=True)[:2],flush=True)
    print("results",len(seen),len(heads),len(rows),"over 272.801",sum(r[0]>272.801 for r in rows),flush=True)
    choices=sorted(rows,reverse=True)[:6]
    for row in choices:
        release(g,s,root,True,row)
    return choices

def vary(movie,shift,combined=False):
    held=True
    g,s=charged(movie,held,502)
    root=g.save_state()
    table=runpy.run_path(str(HERE.parent/"rear-walk"/"walk.py"))["sticks"](g)
    angles=sorted(table)
    seen=set()
    rows=[]
    total=0
    hit=0
    hist=Counter()
    # Shorten or lengthen the repeated small forward-stick section by one poll.
    for n in ([502,503,504] if combined else range(502,514+shift)):
        for dx in (range(-40,41,4) if combined else range(-24,25,3)):
            for dy in (range(-40,41,4) if combined else (-18,-6,0,12)):
                g.load_state(root)
                pads=[]
                for i in range(502,514+shift):
                    pad=archpad(i if i<508 else i-shift)
                    clip=lambda t:max(-128,min(127,t))
                    if combined and 502<=i<=504:
                        pad=(0,clip(pad[1]+(dx if i<=n else dy)),pad[2])
                    elif combined and i==509+shift:
                        pad=(0,clip(pad[1]+dy),pad[2])
                    elif not combined and i==n:
                        pad=(0,clip(pad[1]+dx),clip(pad[2]+dy))
                    pads.append(pad)
                    tick(g,pad,held)
                cam=g.read("gMarioState.area.camera.yaw")
                key=(-24568-cam+32768)%65536-32768
                from bisect import bisect_left
                b=bisect_left(angles,key)
                angle=min(angles[max(0,b-1):b+1],key=lambda a:abs(a-key))
                pad=(0,*table[angle])
                pads.append(pad)
                q=advance(g,s,pad,held)
                total+=1
                if q["action"]!="walking" or q["yaw"]>>4 != -1536:
                    continue
                hit+=1
                key=q["x"],q["z"],q["speed"]
                if key in seen:
                    continue
                seen.add(key)
                for i in range(515+shift,550):
                    tick(g,archpad(i),held)
                    if g.read("gMarioState.action")!=0x04000445:
                        break
                else:
                    o=observe(g,s)
                    if o["floor"]==1220 and len(o["pushes"])>=4:
                        hist[o["speed"]]+=1
                        if hist[o["speed"]]<=2:
                            v=o["speed"]
                            for i in range(550,2610):
                                tick(g,archpad(i),held)
                                if g.read("gMarioState.action")!=0x04000445:
                                    break
                                v=g.read("gMarioState.forwardVel")
                            rows.append((v,i-1,q["yaw"],pads))
    print("earlier",combined,shift,total,hit,len(seen),hist,flush=True)
    for row in sorted(rows,reverse=True)[:5]:
        release(g,s,root,True,row,early=True)
    return sorted(rows,reverse=True)[:5]

def release(g,s,root,held,row,early=False):
    speed,n,yaw,*walk=row
    if early:
        walk=walk[0]
    g.load_state(root)
    for pad in walk+[archpad(515)]*(n-(501 if early else 512)-len(walk)):
        tick(g,pad,held)
        check_a(g,held)
    last=observe(g,s)
    assert last["speed"]==speed and last["yaw"]==yaw
    cp=g.save_state()
    air=[]
    for _,x,y in air_sticks():
        g.load_state(cp)
        p=advance(g,s,(B,x,y),held)
        check_a(g,held)
        if p["action"]=="butt slide air":
            air.append((p["speed"],(B,x,y)))
    print("top",held,row,describe(last),len(air),flush=True)
    if air:
        g.load_state(cp)
        pad=max(air)[1]
        for j in range(3):
            if j:
                pad=aim(g,16384)
            p=advance(g,s,pad,held)
            check_a(g,held)
            print("steer",n+j+1,pad,describe(p),flush=True)

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    movie=ap.parse_args().movie
    rows=search(movie)
    g,s=charged(movie,False,513)
    cp=g.save_state()
    for row in rows:
        release(g,s,cp,False,row)
    rows=[row for combined in (False,True) for shift in (-1,0,1) for row in vary(movie,shift,combined)]
    g,s=charged(movie,False,502)
    cp=g.save_state()
    for row in rows:
        release(g,s,cp,False,row,early=True)
