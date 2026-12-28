"""Match relaxed high takeoffs to actual JP prefixes and branch on input only."""
from collections import Counter
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import MOVE, CENTER, tick, B, Z
from late1509 import schedule
from controller_transitions import alternatives
from rear_incoming import opening, run_suffix, check_a, BUTT, AIR

BASE = Path("build/pss-tyler")
# A prefix from each (first support, last support) group, plus westward extrema.
CASES = {("fast1205",789), ("fast1205",779), ("bend-inputs",8996),
         ("fast1205",10), ("bend-inputs",30278)}


def select(path):
    records = {}
    visits = set()
    lo, hi, peak = 32768, -32769, 0
    count = 0
    for line in path.open():
        r = line.split()
        assert len(r)==22 and int(r[14])==1653
        assert 303 < float(r[18]) <= 304.25 and -5400 <= int(r[19]) <= 9000
        visits.add(tuple(r[:3]))
        lo,hi=min(lo,int(r[19])),max(hi,int(r[19]))
        peak=max(peak,float(r[18]))
        count += 1
        key = (r[0].split("/")[0],int(r[1]))
        if key in CASES and (key not in records or float(r[18]) > float(records[key][18])):
            records[key]=r
    assert records.keys()==CASES
    print("screened",count,"visits",len(visits),"peak",peak,"yaw",lo,hi,flush=True)
    return records


def comparison(path):
    best={}
    visits=set()
    for line in path.open():
        r=line.split()
        visits.add((int(r[2]),r[0],r[1]))
        k=(int(r[4]),int(r[12]))
        if k not in best or float(r[18])>float(best[k][18]):
            best[k]=r
    print("comparison visits",len(visits),"earliest completed sample",min(visits)[0])
    for k,r in sorted(best.items()):
        print("best",k,r[:3],"takeoff",r[18:20])
    for k in ((1541,1541),(1510,1511),(1510,1510)):
        r=best[k]
        yield (r[0],int(r[1])),r


def exercise(movie,key,row,downhill=False):
    name,index=key
    if downhill:
        with (BASE/name).open() as fp:
            seed=next(line for i,line in enumerate(fp) if i==index).split()[:8]
        pads=schedule(dict(seed=seed,file=name))
    else:
        with (BASE / name / "starts.jsonl").open() as fp:
            pads=list(map(tuple,json.loads(next(line for i,line in enumerate(fp) if i==index))))+[MOVE]
    t=int(row[2])
    g,s=opening(movie,True,"982")
    def read(field):
        return g.read("gMarioState."+field)
    def state():
        return (read("action"),read("forwardVel"),read("faceAngle[1]"),
                *read("pos"),*read("vel"),read("floor"))
    states,reference={},{}
    assert 3585+len(pads)<=t-8
    for p in run_suffix(g,s,True,3585,pads+[CENTER]*(t+2-3585-len(pads))):
        n=p["sample"]
        if n>=t-9:
            states[n]=g.save_state()
            reference[n]=state()
        if n==t:
            assert p["floor"]==int(row[4]) and p["action"]=="decelerating"
            assert abs(p["speed"]-float(row[8]))<1e-5 and p["yaw"]==int(row[9])
        if n==t+1:
            entry=next(e for e in g.frame_log() if e["type"]=="FLT_EXECUTE_ACTION")
            assert all(abs(v-float(w))<1e-5 for v,w in zip(entry["pos"],row[5:8]))
            # The angle is recomputed on the poll that dispatches the action.
            slope=read("floorAngle")
            assert (abs((slope-int(row[9])+32768)%65536-32768)<16384)==downhill
            if not downhill:
                assert p["action"]=="freefall" and p["floor"]==1653
            print(key,t,row[4],row[12],"facing",row[9],"downhill",slope,
                  "actual next",p["action"],p["speed"],flush=True)

    def compare(first,pads):
        g.load_state(states[first-1])
        labels={"trials"}
        for i,pad in enumerate(pads,first):
            tick(g,pad,True)
            check_a(g,True)
            if not read("input")&0x10:
                labels.add("no_first_person_input")
            if state()!=reference[i]:
                labels.add("changed_motion")
            if read("action")==AIR or any(e["action"] in (BUTT,AIR) for e in g.frame_log()
                                          if e["type"]=="FLT_EXECUTE_ACTION"):
                labels.add("slide")
            if read("action")==AIR and read("forwardVel")>303:
                labels.add("fast_air")
        return labels

    menu,buttons=Counter(),Counter()
    for start in range(t-8,t+2):
        for _,_,seq in alternatives(CENTER):
            menu.update(compare(start,(seq+[CENTER]*10)[:t+2-start]))
    for camera in range(64):
        for button in (0,B,Z,B|Z):
            for x,y in ((0,0),(7,0),(8,0),(-128,0),(127,0),(0,-128),(0,127),(9,60)):
                buttons.update(compare(t+1,[(camera|button,x,y)]))
    print(key,"menu",menu,"last poll",buttons,flush=True)


if __name__=="__main__":
    for key,row in select(Path(sys.argv[2])).items():
        exercise(Path(sys.argv[1]),key,row)
    if len(sys.argv)>3:
        for key,row in comparison(Path(sys.argv[3])):
            exercise(Path(sys.argv[1]),key,row,True)
