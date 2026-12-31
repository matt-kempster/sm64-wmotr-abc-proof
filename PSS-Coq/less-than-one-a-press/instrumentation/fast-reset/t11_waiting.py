"""Does nim's T11 still work after the box has been broken? JP Wafel.

Use Kieran's opening, the rollout and uphill inputs. Do not move the star or
change the camera. Supply Mario's incoming descent OR the minimum-launch
slide once. Replay the raw inputs independently after planning. Controls
also run with no supplied movement and with the old unrotated recording.
"""
import argparse
import csv
import sys
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from t11_prepared import BASE,LANES,XREF,ZREF,place,start,PADS
from return1412 import pads as climbing,test
from uphill import start as onroad,tick,CENTER
from controller_observe import _objects,observe
from rory_arch import check_a
from movement1512 import advance
from slide_trace import detail
from pin_launch_jp import raw_table,aim
from bidirectional_forward import run_suffix

TAKEOFF={4410:(0,-59,15),6400:(0,-33,-53),6704:(0,-46,-42)}
KEYS="action floor x y z speed yaw vy cam".split()
HEADER="prefix case update buttonsWithoutA stickX stickY".split()+KEYS+"stored timer state pushes distance overlap pickup".split()


def checkpoint(g,s):
    p=observe(g,s)
    child=_objects(g).child_hint
    assert 'child' in p['events'] and tuple(g.read(child+"."+k) for k in ["oPosX","oPosY","oPosZ","oIntangibleTimer"])==(-6385,-4165,5770,0)
    print("live",p['x'],p['y'],p['z'],p['cam'],p['floor'],flush=True)
    return g.save_state()


def reference():
    g,s,cp=start(True)
    place(g,cp,XREF,ZREF,BASE,LANES[1])
    prev=observe(g,s)
    record={}
    for t,pad in enumerate(PADS[:64],-2):
        base=g.read('gMarioState.slideYaw') if t in (0,3) else prev["yaw"]
        p=advance(g,s,pad,True)
        check_a(g,True)
        p['slide']=detail(g,s,prev,p)
        p['deg']=((g.read("gMarioState.intendedYaw")-base)%65536)//16*16
        p['mag']=g.read("gMarioState.intendedMag")
        p['oldcam']=prev['cam']
        p['pad']=pad
        record[t]=p
        prev=p
    return record


def mincase(g,s,cp):
    g.load_state(cp)
    assert g.read("gMarioState.action")==0x00840452
    at=(993.00006103515625,-2369.000244140625,-5614.00048828125)
    for i,v in enumerate(at):
        g.write(f"gMarioState.pos[{i}]",v)
        g.write(f"gMarioObject.header.gfx.pos[{i}]",v)
    for k,v in (("floor",g.address("sSurfacePool[827]")),("floorHeight",at[1]),
                ("forwardVel",311.25),("slideVelX",-305.8602294921875),("slideVelZ",57.67224884033203125),
                ("faceAngle[1]",-14490),("slideYaw",-14490),("vel[0]",-305.8602294921875),
                ("vel[1]",0.),("vel[2]",57.67224884033203125)):
        g.write("gMarioState."+k,v)
    p=observe(g,s)
    p['slide']={'stored':g.read('gMarioState.slideYaw')}
    return p,g.save_state()


def setup(g,s,cp,kind):
    g.load_state(cp)
    if kind=="minimum":
        return mincase(g,s,cp)[0]
    if kind=="descent":
        place(g,cp,XREF,ZREF,BASE,LANES[1])
    else:
        assert kind=="control"
    return observe(g,s)


def fly(g,s,cp,n,kind,ref,table,pads=None):
    prev=setup(g,s,cp,kind)
    start_at=0 if kind=="minimum" else -2
    records=[]
    for t in range(start_at,61):
        if pads is not None:
            pad=pads[t]
        elif t<0 or t==60 or t==0 and kind=="minimum":
            pad=CENTER
        elif t==0:
            pad=TAKEOFF[n]
        else:
            key=prev["slide"]["stored"] if t==3 else prev["yaw"]
            pad=aim(table,key,prev["cam"],ref[t]["deg"])
        assert pad[0]==0 or pads is not None
        p=advance(g,s,pad,True)
        if not p:
            break
        check_a(g,True)
        p['slide']=detail(g,s,prev,p)
        assert 'box' not in p['events']
        p.update(sample=t,pad=pad)
        records.append(p)
        if 'pickup' in p['events']:
            break
        prev=p
    return {p["sample"]:p for p in records}


def check(path,kind):
    if kind=="descent":
        assert path[-1]["floor"]==1510 and path[0]["slide"]["reset"]
    else:
        assert path[0]["speed"]==305.98699951171875
    assert path[0]["slide"]["launch"] and path[0]["slide"]["pair"]
    assert path[2]["floor"]==1033 and path[3]["slide"]["reset"]
    assert path[38]["floor"]==1585 and path[38]["vy"]==37.5
    assert path[52]["action"]==path[59]["action"]=="freefall"
    p=path[59]
    hit=test(p["x"],p["y"],p["z"])
    assert hit["overlap"] and "pickup" in path[60]["events"]
    assert all("child" in q["events"] for q in path.values())
    return hit["distance"]


def rows(n,kind,path):
    for t,p in path.items():
        h=test(p["x"],p["y"],p["z"])
        yield [n,kind,t,*p["pad"],*(p[k] for k in KEYS),
               *(p["slide"][k] for k in ("stored","timer","state")),
               " ".join(map(str,p["pushes"])),h["distance"],int(h["overlap"]),int("pickup" in p["events"])]


def main(movie,record):
    ref=reference()
    g,s=onroad(movie,True)
    steps=climbing()
    table=raw_table(g)
    saved=[HEADER]
    for n in range(4410,6705):
        if n>4410:
            tick(g,steps[n],True)
            check_a(g,True)
        if n not in (*TAKEOFF,6698):
            continue
        cp=checkpoint(g,s)
        if n in TAKEOFF:
            raw=fly(g,s,cp,n,"descent",ref,table,dict(enumerate(PADS,-2)))
            assert raw[0]["floor"]==1511 and not raw[0]["slide"]["launch"]
            assert not any("pickup" in q["events"] for q in raw.values())
        for kind in ("descent","minimum"):
            if kind=="minimum" and n==4410 or kind=="descent" and n==6698:
                continue
            route=fly(g,s,cp,n,kind,ref,table)
            controls={i:p["pad"] for i,p in route.items()}
            assert all(b==0 for b,x,y in controls.values())
            replay=fly(g,s,cp,n,kind,ref,table,controls)
            assert route==replay
            distance=check(replay,kind)
            # Apply the exact same inputs from the unmodified uphill state.
            ordinary=fly(g,s,cp,n,"control",ref,table,{-2:CENTER,-1:CENTER,**controls})
            assert not any("pickup" in p["events"] for p in ordinary.values())
            print(n,kind,"launch",route[0]["speed"],"distance",distance,"Y",route[59]["y"],"pickup +60")
            saved.extend(rows(n,kind,replay))
        g.load_state(cp)
    out=HERE/"t11-waiting.csv"
    if record:
        with out.open("w",newline="") as f:
            csv.writer(f,lineterminator="\n").writerows(saved)
    with out.open(newline="") as f:
        assert list(csv.reader(f))==[list(map(str,row)) for row in saved]


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--record",action="store_true")
    args=ap.parse_args()
    main(args.movie,args.record)
