"""Positive control after the lip return. The assisted branch supplies
only signed speed and facing at the completed 1189 turn. See lip-walk.md."""
from pathlib import Path
import runpy
from collections import Counter
import sys

K=runpy.run_path(str(Path(__file__).with_name("lip-walk.py")))
S,g,r,tick,floors,N,E=(K[k] for k in ("S","g","r","tick","floors","N","E"))
PADS=[
    (-128,25),(-127,-48),(-97,-127),(-24,127),(8,70),(8,70),(13,89),
    (58,73),(-16,126),(11,72),(-128,101),(-124,39),(-119,64),(-124,41),
    (-124,61),(-125,51),(-122,39),(-127,66),(-126,43),(-124,42),(-128,55),
    (-126,45),(-121,127),(-97,126),(-103,127),(-103,127),(-95,124),
    (-109,127),(-120,127),(-120,127),(-123,115),(-124,110),(-128,100),
    (-126,104),(-127,73),(-126,91),(-119,125),(-110,119),(-125,73),
    (-84,-127),(-91,-127),(-79,-126),(-79,-124),(-76,-128),(-60,-120),
    (-127,-106),(-127,-89),(-126,-94),(-106,-125),(-117,-127),(-128,-118),
    (-126,-107),(-128,-104),(-124,-104),(-128,-103),(-126,-100),(-128,-101),(-125,-97)]
TAIL=[(0,x,y) for x,y in PADS]+[(8192,0,0)]+[N]*114
pool=[f"gObjectPool[{i}]" for i in range(240)]
box,=[p for p in pool if g.read(p+".behavior")==g.address("bhvExclamationBox")
      and g.read(p+".oPosX")==-6385 and g.read(p+".oPosZ")==5770]
star=g.address("bhvSpawnedStar")
def original():
    g0,f0=S["start"](K["movie"],True)
    path=S["paths"]()["via1135"].copy()
    path[17]=(path[17][0],-117,34)
    path[-2]=(8,8,-29)
    for k in range(3585,3691):
        S["tick"](g0,path[k-3585] if k<=3608 else N,True)
    assert g0.read("gMarioState.forwardVel")==297.55712890625
    assert g0.read("gMarioState.faceAngle[1]")==-5792
    return tuple(g0.read("gMarioState.pos")),f0[g0.read("gMarioState.floor")]


def compare(name):
    K["replay"](name,False)
    print("controller",name,K["obs"](),r("slideYaw"))
    speed=312.692230224609375 if name=="exact" else 312.692962646484375
    if name=="exact":
        assert (tuple(r("pos")),floors[r("floor")])==original()
    cp=g.save_state()
    for mask in range(4):
        g.load_state(cp)
        if mask&1:g.write("gMarioState.forwardVel",speed)
        if mask&2:g.write("gMarioState.faceAngle[1]",-14033)
        pair=[]
        for k in range(3708,3712):
            tick()
            if S["ENTRY"]["pair"](g):pair.append(k)
        print("mask",mask,pair,K["obs"]())
        assert pair==([3711] if mask==3 else [])
    assert r("action")==E["AIR"]
    assert [p["surface"]+683 for p in S["ENTRY"]["pushes"](g)]==[903,1034]
    child=None
    events={}
    for k,p in enumerate(TAIL,3712):
        tick(p)
        if k==3713:
            assert r("action")==E["LAND"] and floors[r("floor")]==1033
        if g.read(box+".oAction")==3:
            events.setdefault("break",k)
        if "break" in events and child is None:
            kids=[g.address(q) for q in pool if g.read(q+".behavior")==star
                  and g.read(q+".parentObj")==g.address(box)]
            if kids:
                child,=kids
                events["child"]=k
        if child is not None and r("usedObj")==child and r("action")==0x1904:
            events.setdefault("pickup",k)
    print("assisted",events,flush=True)
    assert events=={"break":3772,"child":3781,"pickup":3884}
    return cp

def angles(cp):
    # Arbitrary supplied yaw. Only count this direct four-update line.
    # With no intermediate turn, the low four bits do not change the
    # velocity table entry. Test representatives rather than infer all yaws.
    counts=Counter()
    for a in range(-32768,32768,16):
        g.load_state(cp)
        g.write("gMarioState.faceAngle[1]",a)
        for k in range(3708,3712):
            tick()
            if S["ENTRY"]["pair"](g):
                counts["pair"]+=1
                print("pair",a,k,K["obs"]())
                break
        counts[hex(r("action"))]+=1
    print("yaw only",counts)

if __name__=="__main__":
    compare("camera")
    point=compare("exact")
    if "--angles" in sys.argv:angles(point)
