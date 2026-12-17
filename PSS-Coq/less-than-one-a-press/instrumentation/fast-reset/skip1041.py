"""JP prepared bypasses of 1041 and 1045. See skip1041.md."""
from pathlib import Path
import runpy
import sys

T = runpy.run_path(str(Path(__file__).resolve().parent/"twice.py"))
S,N,E = T["S"],T["N"],T["E"]
DIRECT = T["TAIL"][:57]+[(-102,-42)]*2
FAR = T["TAIL"][:47]+[(-109,-11)]*11
NEAR = T["TAIL"][:46]+[(-108,-21)]*12
TURN = T["TAIL"][:46]+[(-109,-11)]*12
# X,Y,Z, floor, incoming facing, ordinary 1201 exit, 3674 supplied facing, sticks
PREPARED = [
    (-1780,-3080.66431,-3481.5,1456,14418,19808,-7408,None),
    (-1779.5,-3080.64771,-3482.75,1456,14394,19784,-7408,FAR),
    (-1753,-3077.05322,-3513,1455,14354,19744,-7392,NEAR),
    (-1752.25,-3076.89355,-3514.75,1455,14354,19744,-7393,NEAR),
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

    def face(h):
        g.write("gMarioState.faceAngle[1]",h)

    def finish(sticks):
        events = {}
        child = None
        pads = [(0,x,y) for x,y in sticks]+[(8192,0,0)]+[N]*116
        for t,p in enumerate(pads,3681):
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
        start = 3681+len(sticks)
        print("events",held,events)
        assert events==({"box":start+2,"child":start+11,"pickup":start+114} if held else {})

    saved = {}
    for k in range(3585,3662):
        tick(T["PATH"][k-3585] if k<=3608 else N)
        if k in (3629,3636,3637):
            saved[k] = g.save_state()
        if k==3650:
            assert r("forwardVel")==340.7767333984375
            early = g.save_state()
    assert walls()[-1]==1201 and r("faceAngle[1]")==18402
    start = g.save_state()

    def follow(t0,second,success,verbose=False):
        turns = []
        pairs = []
        for t in range(t0+1,3681):
            old = r("forwardVel")
            tick()
            ws = walls()
            if success:
                assert 1041 not in ws and 1045 not in ws
            if old*r("forwardVel")<0:
                turns.append((t,ws[-1],r("faceAngle[1]")))
            if any(a==903 and b in (1034,1038) for a,b in zip(ws,ws[1:])):
                pairs.append(t)
            if verbose and held and (ws or t==3674):
                print(t,state(),ws)
            if t==3674 and second is not None:
                if success:
                    assert not ws and state()[3]==-316.7767333984375 and state()[5]==1512
                face(second)
        print("turns",held,t0,second,turns,pairs)
        assert pairs==([3680] if success else [])
        if success:
            assert walls()==(903,1034) and r("action")==E["AIR"]
            assert r("pos[0]")>=919 and r("forwardVel")==310.7767333984375
        return turns

    if "--inputs" in sys.argv:
        # Compare ordinary controls before the second supplied turn.
        g.load_state(start)
        face(19808)
        for t in range(3662,3672):
            tick()
        assert walls()==(1192,1191)
        new1191 = g.save_state()
        def observe():
            return state(),walls(),r("action"),r("input") & 16,g.read("gCameraMovementFlags") & 0x2000
        rows = []
        for t in range(3672,3677):
            tick()
            rows.append(observe())
            if held:
                print("ordinary",t,rows[-1])
        for b in range(256):
            buttons = (b & 63) | ((b & 192)<<7)
            for x in (-100,0,100):
                for y in (-100,0,100):
                    g.load_state(new1191)
                    for expected in rows:
                        tick((buttons,x,y))
                        assert observe()==expected,(held,b,x,y,observe(),expected)
        print("matched",held,2304)

    for first in (None,19808):
        for second in (None,-7408):
            g.load_state(start)
            if first is not None:
                face(first)
            ok = first is not None and second is not None
            turns = follow(3661,second,ok,ok)
            if ok:
                assert turns==[(3671,1191,-32078),(3676,1189,-14242)]
                finish(DIRECT)

    for x,y,z,fl,h,bend,second,sticks in PREPARED:
        g.load_state(early)
        g.write("gMarioState.pos",[x,y,z])
        g.write("gMarioState.floorHeight",y)
        g.write("gMarioState.floor",next(k for k,v in floors.items() if v==fl))
        face(h)
        ck = g.save_state()
        follow(3650,None,False)
        g.load_state(ck)
        turns = follow(3650,second,sticks is not None,True)
        assert [p[1] for p in turns[:6]]==[1009,1205,1014,1201,1191,1189]
        assert turns[3]==(3661,1201,bend)
        if sticks is not None:
            finish(sticks)

    for at,x,y,z,h in (
        (3637,-6017,-3648.53296,-4196.24561,14373),
        (3636,-6156,-3680.61792,-4044.88037109375,1140),
    ):
        g.load_state(saved[at])
        if at==3636:
            assert r("pos[2]")==z and r("forwardVel")==-354.7767333984375
        g.write("gMarioState.pos",[x,y,z])
        g.write("gMarioState.floorHeight",y)
        g.write("gMarioState.floor",next(k for k,v in floors.items() if v==1414))
        face(h)
        ck = g.save_state()
        follow(at,None,False)
        g.load_state(ck)
        turns = follow(at,-7408,True,True)
        assert [p[1] for p in turns]==([1135] if at==3636 else [])+[1009,1205,1014,1201,1191,1189]
        finish(TURN)

    g.load_state(saved[3629])
    face(1118)
    follow(3629,-7408,False,True)

    # Compare the two signs on the original 3671 position.
    g.load_state(start)
    face(20560)
    for t in range(3662,3672):
        tick()
    assert walls()[-1]==1191 and r("forwardVel")==-319.7767333984375
    old = g.save_state()
    for sign,h,t1,yaw in ((-1,-7645,3678,-8067),(1,-4176,3677,-7618)):
        g.load_state(old)
        if sign==1:
            g.write("gMarioState.forwardVel",-r("forwardVel"))
        face(h)
        for t in range(3672,t1+1):
            before = r("forwardVel")
            tick()
            assert not set(walls()).intersection((1041,1045))
            if before*r("forwardVel")<0:
                print("sign",sign,t,state(),walls())
        assert r("faceAngle[1]")==yaw and r("forwardVel")>0

if __name__=="__main__":
    for inherited in (True,False):
        check(Path(sys.argv[1]),inherited)
