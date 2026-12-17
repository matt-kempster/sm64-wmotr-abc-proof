"""Double supplied facing from six different controller prefixes. See reset-bypass.md."""
from pathlib import Path
import runpy
import sys

K = runpy.run_path(str(Path(__file__).resolve().parent/"skip1041.py"))
S,N,E = K["S"],K["N"],K["E"]
PADS = [
    (3441,None,(16,-85),(11,-53)),
    (5057,None,(-25,-121),(11,-47)),
    (7751,None,(-10,-80),(14,-77)),
    (14229,(1,-122),(-14,-98),(9,-32)),
    (14925,None,(-37,-111),(8,-23)),
    (35181,None,(-18,-81),(13,-65)),
]

def check(movie,held):
    g,floors = S["start"](movie,held)
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior")==g.address("bhvExclamationBox")
            and g.read(p+".oPosX")==-6385 and g.read(p+".oPosZ")==5770]
    star = g.address("bhvSpawnedStar")

    def tick(p=N):
        S["tick"](g,p,held)

    def r(k):
        return g.read("gMarioState."+k)

    def state():
        return (*r("pos"),r("forwardVel"),r("faceAngle[1]"),floors.get(r("floor")))

    def walls():
        return tuple(e["surface"]+683 for e in S["ENTRY"]["pushes"](g))

    def observe():
        return state(),walls(),r("action"),r("input") & 16,g.read("gCameraMovementFlags") & 0x2000

    def controls(sample):
        cp = g.save_state()
        steps = []
        for j in range(4):
            tick()
            steps.append(observe())
        for b in range(256):
            buttons = (b & 63) | ((b & 192)<<7)
            for x in (-100,0,100):
                for y in (-100,0,100):
                    g.load_state(cp)
                    for expected in steps:
                        tick((buttons,x,y))
                        assert observe()==expected,(sample,b,x,y,expected,observe())
        g.load_state(cp)
        print("unchanged",held,sample,2304)

    def finish():
        events = {}
        child = None
        for t,p in enumerate([(0,x,y) for x,y in K["TURN"]]+[(8192,0,0)]+[N]*115,3681):
            tick(p)
            if t==3682:
                assert floors.get(r("floor"))==1033 and r("action")==E["LAND"]
            if g.read(box+".oAction")==3:
                events.setdefault("box",t)
            if "box" in events and child is None:
                kids = [g.address(q) for q in pool if g.read(q+".behavior")==star
                        and g.read(q+".parentObj")==g.address(box)]
                if kids:
                    child, = kids
                    events["child"] = t
            if child is not None and r("usedObj")==child and r("action")==0x1904:
                events.setdefault("pickup",t)
        return events

    root = g.save_state()
    count = 0
    for key,pre,air,cup in PADS:
        g.load_state(root)
        path = S["paths"]()["fast44"][:22]+[(8,*cup),(0,0,-120)]
        if pre is not None:
            path[16] = (0,*pre)
        path[17] = (0,*air)
        for t in range(3585,3629):
            tick(path[t-3585] if t<=3608 else N)
        start = g.save_state()
        for h,f in ((None,None),(None,-7408),(1130,None),(1130,-7408),(1129,-7408),(1129,-7394),(1130,-7394)):
            g.load_state(start)
            ok = h is not None and f is not None
            trace = key==5057 and h==1130 and f==-7408
            turns,pairs = [],[]
            for t in range(3629,3681):
                if trace and "--inputs" in sys.argv and t in (3629,3673):
                    controls(t)
                before = r("forwardVel")
                tick()
                ws = walls()
                if before*r("forwardVel")<0:
                    turns.append((t,ws[-1],r("faceAngle[1]")))
                if any(a==903 and b in (1034,1038) for a,b in zip(ws,ws[1:])):
                    pairs.append(t)
                if ok:
                    assert 1041 not in ws and 1045 not in ws
                if trace and held and (t in (3629,3674,3680) or before*r("forwardVel")<0):
                    print("before",t,observe())
                if t==3629 and h is not None:
                    g.write("gMarioState.faceAngle[1]",h)
                if t==3674 and f is not None:
                    g.write("gMarioState.faceAngle[1]",f)
            assert pairs==([3680] if ok else []),(key,h,f,pairs)
            if ok:
                assert [w for _,w,_ in turns]==[1135,1009,1205,1014,1201,1191,1189],turns
                assert r("action")==E["AIR"] and walls()==(903,1034)
                events = finish()
                print("events",held,key,h,f,events,flush=True)
                assert events==({"box":3741,"child":3750,"pickup":3853} if held else {})
                if events:
                    count += 1
    assert count==(24 if held else 0)
    print("count",held,count)

if __name__=="__main__":
    for held in (True,False):
        check(Path(sys.argv[1]),held)
