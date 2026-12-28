"""Observe the first actual ground-slide dispatch after a floor-982 fall.

JP controller input only, inherited A from before PSS. The walk1205 route
IDs are from the calculator, with Kieran's opening. The action at the
end of a poll may hide an intermediate grounded butt-slide update.
"""
import sys
from pathlib import Path
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parent))
from rear_incoming import opening, run_suffix, approaches, tick, check_a, CENTER, MOVE, _driver, AIR, BUTT
from movement1512 import advance
from rory_landing import steer
from controller_starts import B, Z, UP
from controller_observe import observe
def plans():
    paths=_driver()["S"]["paths"]()
    for key,c,d,e,f,x,y in ((931,-30,27,-62,-127,-56,-122),(9089,97,45,-81,-126,-58,-126)):
        pads=list(paths["side"][:40])
        pads[17:19]=[(0,-17,-118),(0,c,d)]
        yield str(key),3714,pads+[(0,e,f),(8,x,y),MOVE]
    pads=list(paths["inner"][:41])
    pads[18]=(0,125,46)
    pads[19]=(0,*pads[19][1:])
    yield '7380',3714,pads+[(8,-37,-122),MOVE]
def arrive(movie,pads,n):
    g,s=opening(movie,True,"982")
    for j in range(3585,n+1):
        tick(g,pads[j-3585] if j-3585<len(pads) else CENTER,True)
        check_a(g,True)
    return g,s,observe(g,s)
def course(g,rel):
    return CENTER if rel<0 else steer(g.read("gMarioState.faceAngle[1]")+rel,g.read("gMarioState.area.camera.yaw"))
def show(p):return [p[k] for k in ("action","floor","x","y","z","speed","yaw")]

def survey(movie):
    names={k:dict((i,pads[i]) for i in pads) for k,pads,_ in approaches()}
    drops=[]
    for key,pads in names.items():
        g,s=opening(movie,True,"982")
        for p in run_suffix(g,s,True,3585,[pads.get(i,CENTER) for i in range(3585,3761)]):
            if (p["sample"]>=3636 and p["action"]=="freefall" and abs(p["speed"])>=265 and p["y"]>=-2450):
                drops.append((key,p["sample"],[pads.get(i,CENTER) for i in range(3585,p["sample"]+1)]))
                break
    drops.extend(plans())
    counts=Counter()
    best={}
    floors=Counter()
    choices=[-1]+list(range(0,65536,8192))
    checks={('931',0,40960):(983,29),('9089',32768,0):(1406,31),('7380',32768,49152):(984,29)}
    passed=set()
    for key,n,pads in drops:
        g,s,r=arrive(movie,pads,n)
        assert r["action"]=="freefall"
        cp=g.save_state()
        counts['prefix']+=1
        for a in choices:
            for b in choices:
                g.load_state(cp)
                counts['trials']+=1
                for j in range(1,50):
                    tick(g,course(g,a if j<=3 else b),True)
                    check_a(g,True)
                    if g.read('gMarioState.action')!=r["act"]:break
                if g.read('gMarioState.action')!=0x04000471:continue
                landing=observe(g,s)
                sample=key,a,b
                if sample in checks:
                    assert checks[sample]==(landing["floor"],j)
                    passed.add(sample)
                counts['landings']+=1
                floors[landing["floor"]]+=1
                if 1507<=landing['floor']<=1511:counts['target']+=1
                end=g.save_state()
                for angle in choices:
                    for buttons in (0,B,Z,UP,B|UP,Z|UP):
                        g.load_state(end)
                        pad=buttons,*course(g,angle)[1:]
                        p=advance(g,s,pad,True)
                        check_a(g,True)
                        execution=[e for e in g.frame_log() if e["type"]=="FLT_EXECUTE_ACTION"]
                        actions=tuple(e["action"] for e in execution)
                        if execution[0]["pos"]!=[landing[k] for k in ("x","y","z")]:
                            counts["precorrected"]+=1
                        if p["floor"] in range(1507,1512):
                            counts["next_target"]+=1
                        if "pair" in p["events"]:
                            counts["pair"]+=1
                        counts['dispatch_tests']+=1
                        if BUTT in actions:
                            first=execution[actions.index(BUTT)]
                            if first["pos"][0]>0:
                                counts["east_of_zero"]+=1
                            counts['first_slide']+=1
                            counts[p['action']]+=1
                            for k,score in [('highest',landing['y']),('fastest',abs(p['speed'])),
                                            ('air',abs(p['speed']) if p['act']==AIR else -1)]:
                                if k not in best or score>best[k][0]:
                                    best[k]=(score,sample,j,pad,show(landing),show(p))
                        if sample in checks and angle==-1 and not buttons:
                            print("confirmed",sample,j,show(landing),list(map(hex,actions)),show(p),flush=True)
    assert passed==set(checks)
    print(counts,floors)
    for key,row in best.items():
        print(key,*row)
    assert counts['first_slide']==counts['dispatch_tests']
    assert not any(counts[k] for k in ('target','next_target','pair','east_of_zero'))

if __name__=="__main__":
    survey(Path(sys.argv[1]))
