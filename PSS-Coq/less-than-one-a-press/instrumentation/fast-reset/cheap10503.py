"""JP comparisons after the exact 1189 arrival on lip-walk. No fresh A."""
import itertools
from collections import Counter
from pathlib import Path
import runpy
from struct import pack,unpack
import sys

F=runpy.run_path(str(Path(__file__).with_name("lip-finish.py")))
K=F["K"]
S,g,r,tick,floors,N,E=(K[k] for k in ("S","g","r","tick","floors","N","E"))
K["replay"]("exact",False)
assert tuple(r("pos"))==(1889.306640625,-2253.903564453125,-5819.15185546875)
assert r("forwardVel")==286.725433349609375 and r("faceAngle[1]")==-10503
control=g.save_state()

def state():
    p=S["ENTRY"]["pushes"](g)
    pair=next((b["surface"]+683 for a,b in zip(p,p[1:]) if a["surface"]==220
               and b["surface"] in (351,355) and a["to"]==b["from"]),0)
    return (*r("pos"),r("forwardVel"),r("faceAngle[1]"),floors.get(r("floor")),pair)

def f(v):
    return unpack("f",pack("f",float(v)))[0]

def compare(path):
    outcomes=Counter()
    mismatches=Counter()
    for line in path.read_text().splitlines():
        s,h,k,w,first,pair,x,y,z,v,a,fl=line.split()
        s,h,k,w=f(s),int(h),int(k),int(w)
        if k==1:
            bad=False
            g.load_state(control)
            if r("forwardVel")!=s:g.write("gMarioState.forwardVel",s)
            if r("faceAngle[1]")!=h:g.write("gMarioState.faceAngle[1]",h)
            outcomes["runs"]+=1
        if bad:continue
        tick()
        actual=state()
        predicted=(f(x),f(y),f(z),f(v),int(a),int(fl),int(pair))
        if w==-3:
            assert actual==(*predicted[:3],0.0,*predicted[4:])
            outcomes["flat wall stop"]+=1
            continue
        if actual!=predicted or (w>=0 and r("action")!=E["DECEL"]):
            if not mismatches[(w,hex(r("action")))]:print("first difference",s,h,k,w,actual,predicted)
            mismatches[(w,hex(r("action")))]+=1
            bad=True
            continue
        if actual[-1]:
            assert s==312.692230224609375 and h==-14033 and k==4
            outcomes["positive control"]+=1
        outcomes["matched updates"]+=1
    print("comparisons",outcomes,"first differences",mismatches,flush=True)
    assert outcomes["positive control"]==1 and not mismatches

def controls():
    def branch(pad):
        g.load_state(control)
        run=[]
        for j in range(10):
            tick(pad if j==0 else N)
            run.append((state(),r("action"),r("input")&16))
        return run
    target=branch(N)
    for i,step in enumerate(target,3708):
        print(i,step)
    assert all(step[1]==E["DECEL"] and step[2] and not step[0][-1] for step in target)
    assert target[5][0][4]==-13945
    mismatches=[]
    for mask in range(256):
        b=(mask&63)|((mask&192)<<7)
        for x,y in itertools.product((-120,0,120),repeat=2):
            if branch((b,x,y))!=target:mismatches.append((b,x,y))
    print("3708 alternatives",256*9,"different trajectories",len(mismatches),mismatches[:5])
    assert not mismatches
    # Diagnostic second turn. Only speed supplied here.
    g.load_state(control)
    g.write("gMarioState.forwardVel",415.6751708984375)
    for j in range(4):
        tick()
        print("fast turn",3708+j,state(),[e["surface"]+683 for e in S["ENTRY"]["pushes"](g)])
    assert state()==(f(1776.92834),f(-2265.4707),f(-6009.52393),411.6751708984375,-13945,1507,0)

def angles():
    hits=[]
    pickups=Counter()
    for h in list(range(-32768,32768,16))+list(range(-14047,-14032)):
        g.load_state(control)
        g.write("gMarioState.forwardVel",312.692230224609375)
        g.write("gMarioState.faceAngle[1]",h)
        for j in range(1,5):
            tick()
            if state()[-1]:
                assert j==4 and state()[-1]==1034 and r("action")==E["AIR"]
                hits.append(h)
                break
        if not hits or hits[-1]!=h:continue
        cp=g.save_state()
        for x in (-24,-25):
            g.load_state(cp)
            child=None
            events={}
            for k,pad in enumerate(F["TAIL"],3712):
                tick((0,x,127) if k==3715 else pad)
                if k==3713:
                    assert r("action")==E["LAND"] and floors[r("floor")]==1033
                if g.read(F["box"]+".oAction")==3:
                    events.setdefault("break",k)
                if "break" in events and child is None:
                    kids=[g.address(q) for q in F["pool"] if g.read(q+".behavior")==F["star"]
                          and g.read(q+".parentObj")==g.address(F["box"])]
                    if kids:
                        child,=kids
                        events["child"]=k
                if child is not None and r("usedObj")==child and r("action")==0x1904:
                    events.setdefault("pickup",k)
            print("assisted",h,x,events,flush=True)
            if events:
                assert events=={"break":3772,"child":3781,"pickup":3884}
                pickups[x]+=1
    print("pickups",pickups,flush=True)
    assert pickups=={-24:11,-25:16}
    print("hits",hits,flush=True)
    assert hits==list(range(-14048,-14032))

if __name__=="__main__":
    if "--angles" in sys.argv:
        angles()
    elif len(sys.argv)>2:
        compare(Path(sys.argv[2]))
    else:
        controls()
