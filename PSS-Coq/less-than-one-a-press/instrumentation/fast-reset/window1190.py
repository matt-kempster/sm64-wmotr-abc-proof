"""Supplied finishes on the speed schedule of the fast 982 return."""
from pathlib import Path
import runpy
import sys

D = Path(__file__).parent
S = runpy.run_path(str(D.parent/"air-1044/starts.py"))
E = S["E"]
N = (0,0,0)
FAST = 376.783966064453125
PATH = S["paths"]()["fast44"][:22]+[(8,-128,-128),(0,0,-120)]
# Timing starts with the crossing movement itself, at sample 3614.
STICKS49 = [
    (-110,8),(-107,-24),(105,32),(-87,68),(-104,-35),(-85,-70),(-91,-61),
    (-101,-45),(-98,-49),(-104,-37),(-91,-61),(-21,-108),(-49,-98),(-24,-107),
    (-54,-96),(-52,-97),(-47,-99),(-70,-85),(-66,-88),(-63,-90),(-78,-78),
    (-78,-78),(-107,-27),(-109,-16),(-109,-16),(-110,-8),(-109,16),(-109,16),
    (-108,21),(-106,29),(-107,27),(-105,32),(-99,-47),(-102,-42),(-107,24),
    (-104,35),(-101,45),(-98,49),(-101,45),(-68,87),(-72,-83),(-70,-85),
    (-74,-82),(-72,-83),(-66,-88),(-87,-68),(-91,-61),(-90,-63),(-76,-80),
    (-82,-74),(-110,8),(-74,-82),(-72,-83),(-74,-82),(-76,-80),(-78,-78),
    (-82,-74)]
STICKS41 = [
    (91,61),(91,61),(-32,-105),(78,-78),(78,-78),(88,-66),(91,-61),
    (61,-91),(107,-27),(105,-32),(78,78),(32,105),(37,104),(11,109),
    (5,110),(-27,107),(-42,102),(-47,99),(-66,88),(-82,74),(-85,70),
    (-97,52),(-74,82),(-70,85),(-74,82),(-74,82),(-70,85),(-74,82),
    (-78,78),(-74,82),(-82,74),(-82,74),(-88,66),(-85,70),(-94,57),
    (-91,61),(-85,70),(-82,74),(-102,42),(-52,-97),(-57,-94),(-52,-97),
    (-57,-94),(-52,-97),(-47,-99),(-82,-74),(-88,-66),(-88,-66),(-74,-82),
    (-78,-78),(-82,-74),(-82,-74),(-82,-74),(-82,-74),(-82,-74),(-85,-70),
    (-82,-74),(-85,-70)]
EARLY42 = [
    (-110,5),(-107,-27),(105,32),(-97,52),(-104,-37),(-85,-70),(-88,-66),
    (-99,-47),(-99,-47),(-102,-42),(-94,-57),(16,-109),(-47,-99),(-21,-108),
    (-52,-97),(-52,-97),(-47,-99),(-70,-85),(-61,-91),(-61,-91),(-78,-78),
    (-78,-78),(-105,-32),(-109,-16),(-109,-16),(-109,-11),(-109,16),(-109,16),
    (-109,16),(-107,27),(-107,27),(-107,27),(-104,-37),(-99,-47),(-108,21),
    (-104,37),(-102,42),(-99,47),(-99,47),(-70,85),(-74,82),(-70,-85),
    (-74,-82),(-70,-85),(-66,-88),(-85,-70),(-94,-57),(-91,-61),(-74,-82),
    (-82,-74),(-61,-91),(-61,-91),(-66,-88),(-66,-88),(-70,-85),(-70,-85),
    (-74,-82)]
EARLY41 = [
    (27,-107),(0,-110),(-57,94),(-108,21),(-102,42),(-97,52),(-94,57),
    (-47,99),(-91,61),(-74,82),(-109,-11),(-99,-47),(-109,-16),(-107,-27),
    (-110,5),(-110,5),(-109,-11),(-107,27),(-109,11),(-108,21),(-105,32),
    (-107,27),(-78,78),(-70,85),(-70,85),(-74,82),(-70,85),(-74,82),
    (-78,78),(-74,82),(-82,74),(-82,74),(-88,66),(-85,70),(-94,57),
    (-94,57),(-82,74),(-85,70),(-99,47),(-52,-97),(-57,-94),(-52,-97),
    (-57,-94),(-52,-97),(-47,-99),(-82,-74),(-88,-66),(-88,-66),(-74,-82),
    (-78,-78),(-82,-74),(-78,-78),(-85,-70),(-82,-74),(-82,-74),(-82,-74),
    (-85,-70),(-85,-70)]
CLOSE = [
    (-42,102),(-47,99),(-70,85),(88,66),(88,66),(82,74),(70,85),
    (102,42),(42,102),(47,99),(-70,85),(-97,52),(-97,52),(-104,37),
    (-99,47),(-102,42),(-104,37),(-97,52),(-104,37),(-105,32),(-102,42),
    (-104,37),(-78,78),(-70,85),(-74,82),(-70,85),(-70,85),(-74,82),
    (-78,78),(-78,78),(-78,78),(-85,70),(-85,70),(-85,70),(-97,52),
    (-91,61),(-82,74),(-85,70),(-102,42),(-52,-97),(-57,-94),(-52,-97),
    (-52,-97),(-57,-94),(-47,-99),(-82,-74),(-88,-66),(-88,-66),(-74,-82),
    (-82,74),(-85,-70),(-61,-91),(-70,-85),(-70,-85),(-74,-82),(-74,-82),
    (-74,-82),(-78,-78)]
BEFORE = [
    (94,57),(97,52),(-42,-102),(66,-88),(70,-85),(78,-78),(85,-70),
    (47,-99),(104,-37),(99,-47),(82,74),(42,102),(52,97),(21,108),
    (21,108),(-16,109),(-32,105),(-32,105),(-61,91),(-70,85),(-78,78),
    (-91,61),(-66,88),(-66,88),(-74,82),(-74,82),(-70,85),(-74,82),
    (-78,78),(-74,82),(-82,74),(-82,74),(-88,66),(-85,70),(-94,57),
    (-91,61),(-85,70),(-82,74),(-102,42),(-52,-97),(-57,-94),(-52,-97),
    (-57,-94),(-52,-97),(-47,-99),(-82,-74),(-88,-66),(-88,-66),(-74,-82),
    (-78,-78),(-88,66),(-70,-85),(-85,-70),(-82,-74),(-82,-74),(-78,-78),
    (-78,-78),(-78,-78)]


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

    def supply(pos,floor,a,s=None):
        g.write("gMarioState.pos",pos)
        g.write("gMarioState.floorHeight",pos[1])
        g.write("gMarioState.floor",next(addr for addr,i in floors.items() if i==floor))
        g.write("gMarioState.faceAngle[1]",a)
        if s is not None:
            g.write("gMarioState.forwardVel",s)

    def finish(at,sticks,zcount):
        child = None
        events = {}
        for j,pad in enumerate([(0,x,y) for x,y in sticks]+[(8192,0,0)]*zcount+[N]*115,1):
            tick(pad)
            if j==2:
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

    base = g.save_state()
    saved = {}
    for k in range(3585,3683):
        tick(PATH[k-3585] if k<=3608 else N)
        if k>=3614:
            assert r("action")==E["DECEL"] and abs(r("forwardVel"))==FAST-(k-3614)
        if k in (3614,3652,3653,3658,3659,3662,3664,3665,3669,3671,3675,3678,3682):
            print("controller",held,k,state())
            saved[k] = g.save_state()

    # Leave speed, action, slide yaw, camera and inputs unchanged.
    for title,point in [("old",[1826.552490234375,-2260.350341796875,-5925.45947265625]),
                        ("nearby",[1827.20557,-2260.22778,-5924.35352])]:
        g.load_state(saved[3662])
        assert r("forwardVel")==328.783966064453125
        supply(point,1507,-12784)
        print(title,state())
        for _ in range(3):
            tick()
        print("3665",state(),walls())
        if title=="old":
            assert walls()==[1038,1038]
            continue
        assert walls()==[903,1038] and r("action")==E["AIR"]
        events = finish(3665,STICKS49,6)
        assert events==({"break":3725,"child":3734,"pickup":3840} if held else {})

    # Longer continuations with both the sign and magnitude left intact.
    for k,pos,fl,yaw,speed,end,expected,pair,sticks,zc,pickup in [
        (3653,[1004.21655,-2249.08521,-5513.47998],1023,-12307,39-FAST,
         3665,[(3656,1189),(3659,1042),(3662,1190)],1038,EARLY42,6,3840),
        (3664,[2225,-1966.57239,-2983.44141],1583,-24714,FAST-50,
         3682,[(3668,1048),(3672,1187),(3675,1041),(3678,1189)],1034,EARLY41,1,3855)]:
        g.load_state(saved[k])
        assert r("forwardVel")==speed
        supply(pos,fl,yaw)
        turns = []
        for j in range(k+1,end+1):
            before = r("forwardVel")
            tick()
            if before*r("forwardVel")<0:
                turns.append((j,walls()[-1]))
                print("early",j,state(),walls())
        assert turns==expected and walls()==[903,pair] and r("action")==E["AIR"]
        events = finish(end,sticks,zc)
        assert events==({"break":3725 if pair==1038 else 3743,
                         "child":3734 if pair==1038 else 3752,
                         "pickup":pickup} if held else {})

    # The negative sign is supplied. With the original positive sign
    # and a half turn added, positions agree up to the drop.
    path = []
    for neg in (True,False):
        g.load_state(saved[3671])
        assert r("forwardVel")==319.783966064453125
        supply([2010,-2166.7431640625,-4588.546875],1621,-7932 if neg else 24836,
               -r("forwardVel") if neg else None)
        turns = []
        positions = []
        for k in range(3672,3683):
            before = r("forwardVel")
            tick()
            positions.append(tuple(r("pos")))
            if before*r("forwardVel")<0:
                turns.append((k,walls()[-1]))
                print("turn",k,state(),walls())
        assert turns==[(3672,1187),(3675,1041),(3678,1189)]
        assert walls()==[903,1034] and r("action")==E["AIR"]
        if neg:
            path = positions
        else:
            assert positions==path
        events = finish(3682,STICKS41,1)
        assert events==({"break":3743,"child":3752,"pickup":3855} if held and neg else {})

    # The independent fast line produces a matching magnitude on time.
    g.load_state(base)
    altered = PATH.copy()
    altered[3602-3585] = (0,-58,-117)
    for k in range(3585,3679):
        tick(altered[k-3585] if k<=3608 else N)
        assert 1014 not in walls()
        if k in (3614,3669,3673,3674,3675,3678):
            print("schedule",held,k,state(),walls())
        if k>=3614:
            assert r("action")==E["DECEL"] and abs(r("forwardVel"))==376.69781494140625-(k-3614)
        if k==3674:
            approach = g.save_state()
        if k==3675:
            assert r("forwardVel")==315.69781494140625

    for x,y,z,fl in [(1620,-2235.354,-5054.0048828125,1512),
                     (1490,-2235.38696,-5024.1796875,1514),
                     (1450,-2234.62378,-5014.978515625,1514),
                     (1410,-2234.00977,-5005.72607421875,1514)]:
        g.load_state(approach)
        assert r("forwardVel")==316.69781494140625
        supply([x,y,z],fl,-20407)
        for j in range(3675,3683):
            tick()
            if j==3675:
                print("predecessor",x,held,state(),walls())
                assert (walls()[0]==1045)==(x==1410)
                assert walls()[-1]==1041 and state()==(
                    1353.2864990234375,-2261.86669921875,-5177.03857421875,
                    -315.69781494140625,-7617,1516)
            if j==3678:
                assert walls()[-1]==1189 and r("faceAngle[1]")==-14033
        assert walls()==[903,1034] and r("action")==E["AIR"]
        events = finish(3682,BEFORE,1)
        assert events==({"break":3743,"child":3752,"pickup":3855} if held else {})

    # The close controller route reaches this precise point itself.
    g.load_state(base)
    q = runpy.run_path(str(D/"join1041.py"))["A"]["prefix"]("side",0,3626)
    q[3603-3585] = (q[3603-3585][0],90,112)
    q.extend([(8,-26,-54),(0,0,-120)])
    for k in range(3585,3722):
        tick(q[k-3585] if k-3585<len(q) else N)
        assert 1014 not in walls()
    print("close",held,state(),walls())
    assert walls()[-1]==1041 and state()==(
        1353.2864990234375,-2261.86669921875,-5177.03857421875,-265.049224853515625,-12184,1516)
    cp = g.save_state()
    for v,h in [(None,None),(None,-7617),(-315.69781494140625,None),
                (-315.692230224609375,-7617),(-315.783966064453125,-7617),
                (-315.69781494140625,-7617)]:
        g.load_state(cp)
        if v is not None:
            g.write("gMarioState.forwardVel",v)
        if h is not None:
            g.write("gMarioState.faceAngle[1]",h)
        success = v==-315.69781494140625 and h==-7617
        for j in range(1,8):
            tick()
            if j==3 and success:
                print("exit",state(),walls())
                assert walls()[-1]==1189 and r("faceAngle[1]")==-14033
            assert (walls()==[903,1034] or walls()==[903,1038])==(success and j==7)
        print("supply",v,h,state(),walls())
        if success:
            assert walls()==[903,1034] and r("action")==E["AIR"]
            events = finish(3728,CLOSE,1)
            assert events==({"break":3789,"child":3798,"pickup":3901} if held else {})


if __name__=="__main__":
    check(True)
    check(False)
