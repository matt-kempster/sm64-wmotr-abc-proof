"""Add real inherited-A timer, braking and fresh first-slide paths to the JP bank."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import bidirectional_forward as bank
from controller_starts import CENTER, B, Z, UP, tick, _driver
from rory_arch import archpad, check_a
from rory_bounces import aim
from controller_observe import observe
from rory_landing import steer

def lower():
    from rear_incoming import approaches
    from fresh_fall import plans
    from late_entry import approaches as arrivals
    selected={k:p for k,p,_ in approaches() if k in ("6828","44","13","3425","2282","789")}
    for k,p in selected.items():
        yield "road-"+k,[p.get(n,CENTER) for n in range(3585,3702)],(3677,3678)
    for k,p,end in arrivals():
        yield k,[p.get(n,CENTER) for n in range(3585,end+1)],(end-6,)
    yield "rebuild",list(_driver()["S"]["paths"]()["fast44"][:41])+[
        (Z|UP,-35,-104),CENTER,(B,-120,0)]+[CENTER]*7,(3628,)
    yield "late-brake",[selected["13"].get(n,CENTER) for n in range(3585,3626)]+[
        (Z|UP,92,-75)]+[CENTER]*30+[(B,0,0)]+[CENTER]*7,(3657,)
    for k,n,pads in plans():
        if k=="7380":
            yield "freefall-984",pads+[CENTER]*(n+1-3585-len(pads)),()

def upper(movie,lip):
    from carry544 import LINE
    from early_fresh import WIN,CLOSE,REFINED
    from ground_1040 import FAST
    from arch_edge import schedule,CASES
    from right_inside import rightpad
    from ground_arch_tune import approach
    def play(pad):
        tick(g,pad,True)
        check_a(g,True)
        pads.append(pad)
    for name in ("chain","speed","full","outside"):
        start,*_,age,_,_=CASES[name]
        g,s=bank.opening(movie,True,"1220")
        pads=[]
        for n in range(462,start):play(archpad(n))
        p=None
        for i in range(age+(76 if name=="chain" else 8)):
            play(schedule(g,name,p,i))
            p=observe(g,s)
        yield name,pads,(start+age+1,),start-2
    short=[(0,-18,127) if n<480 else (B if n==480 else 0,-6,127) if n<=501 else
           (0,0,-120) if n==502 else (UP,0,0) if n==503 else CENTER for n in range(462,521)]+LINE
    lines=[("road",FAST,(0,9,60)),("refined",REFINED,(0,9,60)),("speed",WIN,(0,9,60)),("near",CLOSE,(0,9,60))]
    if lip:
        for key,(_,entry) in json.loads(lip.read_text()).items():
            lines.append(("lip-"+key,entry["angles"],entry["pad"]))
    for name,plan,ground in lines:
        g,s=bank.opening(movie,True,"1220")
        pads=[]
        for m in short:play(m)
        for a in plan:play(aim(g,a))
        assert g.read("gMarioState.action")==0x00840452,name
        play(ground)
        yield "cross-"+name,pads+[CENTER]*6,(525+len(plan),),518
    _,_,right=approach(movie)
    yield "pillar",[rightpad(n,True) for n in range(462,2103)]+right+[(0,9,60)]+[CENTER]*6,(2176,),2101

def add(movie,data,source,name,pads,windows,start):
    g,s=bank.opening(movie,True,source)
    first=bank.FIRST[source]
    if name=="freefall-984":
        for m in pads:tick(g,m,True)
        for i in range(29):
            m=aim(g,32768 if i<3 else 49152)
            pads.append(m)
            tick(g,m,True)
            check_a(g,True)
        assert g.read("gMarioState.action")==0x04000471
        pads.extend([CENTER]*7)
        windows=(3744,)
        g,s=bank.opening(movie,True,source)
    trace,states={},{}
    prev=observe(g,s)
    for n,pad in enumerate(pads,first):
        if n in windows:states[n]=g.save_state()
        p=bank._step(g,s,True,n,pad,prev,True)
        if p is None:break
        trace[n]=prev=p
    rows=[p for n,p in trace.items() if n>=start]
    assert rows and all(t+3 in trace for t in windows),name
    menu=[bank.probe(g,s,True,t,states[t],trace,True) for t in windows]
    key=source+"-held"
    used=pads[:len(trace)]
    combined=data['openings'][key]['pads']+used
    data["routes"].append(dict(id="timer-"+name+"-held",source=source,held=True,controller=True,
        detailed=True,opening=key,padSHA256=sha256(bank.encoded(combined,True)).hexdigest(),
        history=dict(first=first,pads=used),rows=rows,transitions=menu,exited=len(used)<len(pads)))
    print(name,[(p['sample'],p['floor'],round(p['speed'],3),k) for p in rows
          for k in ('land','reset','brakeB','rebuild') if p['slide'][k]][:8],flush=True)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('movie',type=Path)
    ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--lip',type=Path)
    args=ap.parse_args()
    data=bank.export(args.movie,True)
    for name,pads,windows in lower():add(args.movie,data,"982",name,pads,windows,3585)
    for name,pads,windows,start in upper(args.movie,args.lip):
        add(args.movie,data,"1220",name,pads,windows,start)
    payload=json.dumps(data,separators=(",",":"),allow_nan=False)
    print("Checking all controller histories",len(data["routes"]),flush=True)
    bank.validate(args.movie,json.loads(payload))
    args.out.parent.mkdir(parents=True,exist_ok=True)
    args.out.write_text(payload,encoding='utf8')
    print("Verified",args.out,flush=True)
if __name__=="__main__":
    main()
