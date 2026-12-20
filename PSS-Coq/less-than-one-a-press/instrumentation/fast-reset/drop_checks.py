"""Verify selected drop_direction.cpp rows with JP pads, and try the same
30 movement changes around each last walk, last turn and departure.
Only whole checkpoints from controller runs are restored. nim identified T11.
Kieran supplied the reference input used for the normal window opening.
"""
import argparse
import json
import sys
from pathlib import Path
from collections import Counter
from math import hypot, atan2, degrees

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from turn_before_drop import OUT, CENTER, UP, MOVE, DECEL, EVENTS, _driver, advance
from controller_transitions import alternatives, WIDTH

CASES=HERE/"drop-cases.json"
PICKS={
    "via785":(3167,18436), "via1187":(2402,28676),"via1188":(18,31112),
    "via1198":(1669,19200), "via881":(1669,17920), "near":(789,23820),
    "nearAngle":(890,22784), "nearSpeed":(2122,23820), "via1191":(2657,15880),
    "long":(2861,20236)
}

def record():
    paths=(OUT/"paths").read_text().splitlines()
    drops={}
    for line in (OUT/"new").read_text().splitlines():
        i,k,t,x,y,z,s,a,f,old,q,vx,vz,deg,dist,miss,*turns=line.split()
        if (int(i),int(k)) in PICKS.values():
            drops[int(i),int(k)]=dict(t=int(t),pos=[float(x),float(y),float(z)],
                  speed=float(s),yaw=int(a),floor=int(f),turns=list(map(int,turns)))
    cases={}
    for name,(i,k) in PICKS.items():
        template,*fields=paths[i-13].split()
        tail=list(map(int,fields))
        inputs=[tail[j:j+3] for j in range(0,len(tail),3)]
        baseline=dict(templates())[template]
        pads={3585+j:pad for j,pad in enumerate(inputs) if j>=len(baseline) or tuple(pad)!=baseline[j]}
        cases[name]=dict(template=template,length=len(inputs),changes=pads,
            final=[k//256-128,k%256-128],predicted=drops[i,k])
    CASES.write_text(json.dumps(cases,indent=2)+"\n",encoding="utf8")


def templates():
    from turn_before_drop import templates as rows
    return rows()


def plan(item):
    walk=3585+item["length"]
    pads=dict(enumerate(dict(templates())[item["template"]][:item["length"]],3585))
    pads.update({int(t):tuple(v) for t,v in item["changes"].items()})
    assert set(pads)==set(range(3585,walk))
    pads[walk]=(UP,*item["final"])
    pads[walk+1]=MOVE
    return walk,pads


def fields(p):
    return (p["x"],p["y"],p["z"],p["speed"],p["yaw"],p["floor"])


def replay(movie,held,menu):
    g,s=_driver()["S"]["start"](movie,held)
    root=g.save_state()
    cases=json.loads(CASES.read_text())
    report=Counter()
    for name,item in cases.items():
        walk,pads=plan(item)
        gt=item["predicted"]
        t=gt["t"]
        g.load_state(root)
        trace,turns={},[]
        events=set()
        for i in range(3585,t+33):
            p=advance(g,s,pads.get(i,CENTER),held)
            if p is None:break
            trace[i]=p
            events.update(EVENTS.intersection(p["events"]))
            if i>walk and i<=t and p["act"]==DECEL and p["speed"]*trace[i-1]["speed"]<0:
                turns.append((i,p["wall"]))
        pred=(*gt["pos"],gt["speed"],gt["yaw"],gt["floor"])
        ok=(t in trace and trace[t]["action"]=="freefall" and
            all(abs(a-b)<.00001 for a,b in zip(fields(trace[t]),pred)) and
            gt["turns"]==[w for _,w in turns])
        print(name,held,"matched",ok,"walk",walk,trace[walk]["action"],fields(trace[walk]),
              "turns",turns,flush=True)
        if not ok:
            print("miss",pred,trace.get(t))
            report["misses"]+=1
            continue
        p=trace[t]
        dx,dz=919-p["x"],-5600-p["z"]
        print("drop",t,fields(p),p["vx"],p["vz"],"angle",
              degrees(atan2(abs(p["vx"]*dz-p["vz"]*dx),p["vx"]*dx+p["vz"]*dz)),
              "distance",hypot(dx,dz),"events",sorted(events),flush=True)
        assert p["request"] and p["first"]
        assert not trace[t+1]["request"] and not trace[t+1]["first"]
        report["matched"]+=1
        report.update(events)
        if held:
            for k,w in turns:
                a=trace[k]
                if w in (1189,1198,1190,1191,1042,1038,1041,1140,1187,1188,881):
                    print("turn",w,k,fields(a))
            print("next",[(k,trace[k]["action"],trace[k]["floor"],round(trace[k]["speed"],4))
                         for k in range(t+1,max(trace)+1) if k==t+1 or trace[k]["act"]!=trace[k-1]["act"]])
        if not menu:continue
        windows=sorted({walk,turns[-1][0],t,t+1})
        g.load_state(root)
        checkpoints={}
        for k in range(3585,t+2):
            if k in windows: checkpoints[k]=g.save_state()
            _driver()["S"]["tick"](g,pads.get(k,CENTER),held)
        for k in windows:
            result=Counter()
            for label,side,controls in alternatives(pads.get(k,CENTER)):
                g.load_state(checkpoints[k])
                changed=False
                seen=set()
                for n in range(k,k+8):
                    control=controls[n-k] if n-k<len(controls) else pads.get(n,CENTER)
                    a=advance(g,s,control,held)
                    if not a:
                        changed=True
                        break
                    if n not in trace or fields(a)!=fields(trace[n]) or a["act"]!=trace[n]["act"]:
                        changed=True
                    seen.update(EVENTS.intersection(a["events"]))
                    if n>=t+1 and a["action"]=="walking" and abs(a["speed"])>=300:
                        seen.add("fastWalk")
                    if n>=t+1 and "land" in a["action"] and abs(a["speed"])>=300:
                        seen.add("fastLanding")
                result["tests"]+=1
                result["changed"]+=int(changed)
                result.update(seen)
            assert result["tests"]==WIDTH==30
            report.update(result)
            print("menu",held,name,k,dict(result),flush=True)
    print("summary",held,dict(report),flush=True)
    return report

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("movie",type=Path)
    parser.add_argument("--record",action="store_true")
    parser.add_argument("--menu",action="store_true")
    args=parser.parse_args()
    if args.record:record()
    results=[replay(args.movie,held,args.menu) for held in (True,False)]
    assert all(not r["misses"] for r in results)
