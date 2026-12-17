"""JP check of two supplied facings, and actual inputs at both bends."""
from pathlib import Path
import runpy
import sys

D = Path(__file__).parent
S = runpy.run_path(str(D.parent/"air-1044/starts.py"))
E = S["E"]
N = (0,0,0)
PATH = S["paths"]()["fast44"][:22]+[(8,11,-42),(0,0,-120)]
PATH[3602-3585] = (0,-5,-121)
TAIL = [
    (82,74),(78,78),(27,-107),(91,-61),(88,-66),(97,-52),(102,-42),
    (70,-85),(110,-5),(109,-16),(61,91),(16,109),(21,108),(-21,108),
    (-21,108),(-47,99),(-61,91),(-57,94),(-85,70),(-91,61),(-97,52),
    (-104,37),(-78,78),(-70,85),(-70,85),(-74,82),(-70,85),(-74,82),
    (-78,78),(-74,82),(-82,74),(-82,74),(-88,66),(-85,70),(-94,57),
    (-91,61),(-85,70),(-82,74),(-102,42),(-52,-97),(-57,-94),(-52,-97),
    (-57,-94),(-52,-97),(-47,-99),(-82,-74),(-88,-66),(-88,-66),(-74,-82),
    (-78,-78),(-82,-74),(-85,-70),(-82,-74),(-82,-74),(-82,-74),(-85,-70),
    (-82,-74),(-85,-70)]
MID = [
    (82,74),(78,78),(27,-107),(91,-61),(88,-66),(97,-52),(102,-42),
    (74,-82),(110,-5),(109,-16),(61,91),(11,109),(21,108),(-82,74),
    (-21,108),(-47,99),(-61,91),(-57,94),(-85,70),(-94,57),(-94,57),
    (-105,32),(-78,78),(-70,85),(-70,85),(-74,82),(-70,85),(-74,82),
    (-78,78),(-74,82),(-82,74),(-82,74),(-88,66),(-85,70),(-97,52),
    (-91,61),(-85,70),(-82,74),(-102,42),(-42,102),(-57,-94),(-52,-97),
    (-57,-94),(-52,-97),(-47,-99),(-82,-74),(-88,-66),(-88,-66),(-74,-82),
    (-78,-78),(-82,-74),(-66,-88),(-70,-85),(-74,-82),(-74,-82),(-78,-78),
    (-78,-78),(-82,-74)]
EARLY = [
    (82,74),(78,78),(32,-105),(91,-61),(91,-61),(97,-52),(102,-42),
    (74,-82),(110,-5),(109,-16),(61,91),(5,110),(21,108),(-27,107),
    (-21,108),(-47,99),(-61,91),(-61,91),(-82,74),(-94,57),(-97,52),
    (-104,37),(-78,78),(-70,85),(-74,82),(-70,85),(-70,85),(-74,82),
    (-78,78),(-78,78),(-78,78),(-82,74),(-88,66),(-85,70),(-97,52),
    (-91,61),(-82,74),(-85,70),(-99,47),(-52,-97),(-57,-94),(-52,-97),
    (-57,-94),(-52,-97),(-47,-99),(-82,-74),(-88,-66),(-88,-66),(-74,-82),
    (-78,-78),(-85,-70),(-88,-66),(-85,-70),(-74,-82),(-88,-66),(-66,-88),
    (-94,-57),(-70,-85)]

def check(held):
    g,floors = S["start"](Path(sys.argv[1]),held)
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
        return [e["surface"]+683 for e in S["ENTRY"]["pushes"](g)]

    def finish(at,sticks,zcount):
        child = None
        events = {}
        for j,pad in enumerate([(0,x,y) for x,y in sticks]+[(8192,0,0)]*zcount+[N]*115,1):
            tick(pad)
            if j==2:
                assert floors.get(r("floor"))==1033
                print("landing",held,at+j,state(),hex(r("action")))
            if g.read(box+".oAction")==3:
                events.setdefault("break",at+j)
            if "break" in events and child is None:
                kids = [g.address(q) for q in pool if g.read(q+".behavior")==star
                        and g.read(q+".parentObj")==g.address(box)]
                if kids:
                    child, = kids
                    events["child"] = at+j
            if child is not None and r("usedObj")==child and r("action")==0x1904:
                events.setdefault("pickup",at+j)
        print("events",held,at,events)
        return events

    def obs():
        return (*state(),r("action"),r("input") & 0x10,tuple(walls()))

    # Use one constant pad throughout each specified interval.
    def inputs(cp,expected):
        matched = 0
        for b in range(256):
            buttons = (b & 63) | ((b & 192)<<7)
            for x in (-100,0,100):
                for y in (-100,0,100):
                    g.load_state(cp)
                    for step in range(len(expected)):
                        tick((buttons,x,y))
                        if obs()!=expected[step]:
                            break
                    else:
                        matched += 1
        return matched

    saved = {}
    approach = []
    for n in range(3585,3661):
        tick(PATH[n-3585] if n<=3608 else N)
        if n==3648:
            mouth = g.save_state()
        if n>=3649:
            approach.append(obs())
        if n in (3650,3653,3655):
            saved[n] = g.save_state()
        if n>=3614:
            assert 1014 not in walls() and r("action")==E["DECEL"]
    start = g.save_state()
    reference = {}
    for first,second in ((False,False),(False,True),(True,False),(True,True)):
        g.load_state(start)
        trail = []
        for n in range(3661,3683):
            if first and not second and n==3675:
                cp = g.save_state()
            tick()
            trail.append(obs())
            if n==3661:
                assert state()==(-1468.10009765625,-2849.848876953125,-5324.58447265625,
                                 329.7767333984375,18402,1476) and walls()[-1]==1201
                if first:
                    g.write("gMarioState.faceAngle[1]",20560)
                    if not second:
                        across = g.save_state()
            if first:
                assert all(w not in (1026,1184) for w in walls())
            if n==3671 and first:
                assert walls()[-1]==1191 and r("faceAngle[1]")==32706
            if n==3675:
                if first:
                    assert walls()==[1041] and state()==(
                        1353.7308349609375,-2261.572998046875,-5175.11767578125,
                        -315.7767333984375,32706,1516)
                if second:
                    g.write("gMarioState.faceAngle[1]",-7602)
            if n==3678 and first and second:
                assert walls()[-1]==1189 and r("faceAngle[1]")==-14048
            if held and n in (3661,3665,3669,3671,3675,3678,3682):
                print("before changes",first,second,n,trail[-1])
        pair = any((a,b) in ((903,1034),(903,1038)) for t in trail
                   for a,b in zip(t[-1],t[-1][1:]))
        assert pair==(first and second)
        if not second:
            reference[first] = trail
        if first and second:
            assert walls()==[903,1034] and r("action")==E["AIR"]
            events = finish(3682,TAIL,1)
            assert events==({"break":3743,"child":3752,"pickup":3855} if held else {})
    counts = inputs(start,reference[False][:3]),inputs(cp,reference[True][14:17])
    print("matches",held,counts)
    assert counts==(2304,2304)
    longer = inputs(mouth,approach+reference[False][:1]),inputs(across,reference[True][1:15])
    print("sustained",held,longer,flush=True)
    assert longer==(2304,2304)

    # Earlier comparisons keep signed speed. After the earlier
    # preparation, only the facing on 3675 is supplied.
    for at,pos,fl,a,v,pads,expected in [
        (3650,[-1877.625,-3100.08496,-3569],1455,8472,340.7767333984375,EARLY[:7]+[(81,-82)]+EARLY[8:],
         [(3651,997,1920),(3654,1205,17648),(3657,1014,7334),(3661,1201,20516),(3671,1191,32750)]),
        (3650,[-1910.875,-3105.58643,-3549.875],1455,8503,340.7767333984375,EARLY[:7]+[(64,-82)]+EARLY[8:],
         [(3651,997,1889),(3654,1195,17679),(3657,1014,7303),(3661,1201,20547),(3671,1191,32719)]),
        (3655,[-1432,-2996.15112,-4267.0654296875],1468,17692,335.7767333984375,MID,
         [(3657,1014,7290),(3661,1201,20560),(3671,1191,32706)]),
        (3653,[-1720,-3077.16064,-3962.75],1462,1920,-337.7767333984375,EARLY,
         [(3654,1205,17648),(3657,1014,7334),(3661,1201,20516),(3671,1191,32750)])]:
        g.load_state(saved[at])
        assert r("forwardVel")==v
        print("controller",held,at,state(),"supplied",pos,a)
        g.write("gMarioState.pos",pos)
        g.write("gMarioState.floorHeight",pos[1])
        g.write("gMarioState.floor",next(x for x,i in floors.items() if i==fl))
        g.write("gMarioState.faceAngle[1]",a)
        turns = []
        for k in range(at+1,3683):
            old = r("forwardVel")
            tick()
            if old*r("forwardVel")<0:
                turns.append((k,walls()[-1],r("faceAngle[1]")))
            if k==3675:
                assert walls()==[1041] and r("faceAngle[1]")==expected[-1][-1]
                assert r("forwardVel")==-315.7767333984375
                print("glance",held,at,state())
                if at==3650:
                    # Same prepared approach without the final yaw change.
                    glance = g.save_state()
                    for step in range(7):
                        tick()
                        assert not any(u==903 and w in (1034,1038)
                                       for u,w in zip(walls(),walls()[1:]))
                    print("unchanged",held,a,state())
                    g.load_state(glance)
                g.write("gMarioState.faceAngle[1]",-7602)
        assert turns==expected+[(3678,1189,-14048)]
        assert walls()==[903,1034] and r("action")==E["AIR"]
        if at==3650 and held:
            launch = g.save_state()
            assert finish(3682,EARLY,1)=={}
            g.load_state(launch)
        events = finish(3682,pads,1)
        assert events==({"break":3743,"child":3752,"pickup":3855} if held else {})


if __name__=="__main__":
    check(True)
    check(False)
