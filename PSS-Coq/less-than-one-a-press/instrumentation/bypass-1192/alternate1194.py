"""JP checks for controller row 6249, supplied yaw and a separate 7649 setup."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
R = runpy.run_path(str(HERE/"road-west.py"))
S, N = R["S"], R["N"]


# Match intended directions from the 7649 finish, allowing for camera changes.
STICKS = [
    (98, -123), (48, -72), (-119, 32), (-126, -49), (-112, -25), (-112, -16),
    (-128, -8), (-112, 89), (-101, 9), (-126, 42), (-95, -66), (-57, -70),
    (-116, -84), (-69, -65), (-103, -65), (-121, -77), (-75, -50), (-121, -47),
    (-87, -46), (-100, -47), (-119, -38), (-83, -29), (-91, 30), (-121, 56),
    (-112, 56), (-88, 51), (-115, 81), (-95, 69), (-115, 89), (-100, 88),
    (-118, 105), (-126, 111), (-124, 96), (-80, 66), (-79, 46), (-126, 81),
    (-77, 66), (-89, 76), (-98, 43), (-39, -72), (-43, -70), (-50, -91),
    (-46, -79), (-50, -91), (-47, -101), (-85, -75), (-84, -61), (-120, -88),
    (-85, -95), (-73, -74), (-99, -85), (-101, -83), (-99, -85), (-62, -58),
    (-126, -111), (-99, -85), (-73, -62), (-116, -95),
]
TAIL = [(0,*p) for p in STICKS]+R["TAIL"][58:]
assert len(TAIL)==len(R["TAIL"])


def test(movie, held):
    g,floors = S["start"](movie,held)
    tick = lambda pad=N:S["tick"](g,pad,held)
    read = lambda key:g.read("gMarioState."+key)
    put = lambda key,v:g.write("gMarioState."+key,v)
    walls = lambda:[p["surface"]+683 for p in S["ENTRY"]["pushes"](g)]
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior")==g.address("bhvExclamationBox")
            and g.read(p+".oPosX")==-6385 and g.read(p+".oPosZ")==5770]
    star = g.address("bhvSpawnedStar")
    base = g.save_state()
    pads = S["paths"]()["via1135"].copy()
    pads[17] = (pads[17][0],-117,34)
    pads[-2] = (8,8,-29)
    saves = {}
    for k in range(3585,3691):
        tick(pads[k-3585] if k<=3608 else N)
        if k==3608:
            assert (read("forwardVel"),read("faceAngle[1]"))==(-379.55712890625,0)
        if k in (3652,3653):
            saves[k] = g.save_state()
    print("controller",held,k,read("pos"),read("forwardVel"),read("faceAngle[1]"),walls())
    assert read("forwardVel")==297.55712890625 and read("faceAngle[1]")==-5792
    for sample,yaw,last in [(3652,-12371,3674),(3653,-12615,3681)]:
        g.load_state(saves[sample])
        put("faceAngle[1]",yaw)
        prev = read("forwardVel")
        for k in range(sample+1,last+6):
            tick()
            now = read("forwardVel")
            if prev*now<0 or k>=last:
                print("turn",held,sample,k,read("pos"),now,read("faceAngle[1]"),walls())
            if k==last:
                assert (now,read("faceAngle[1]"))==((313.55712890625,-10835) if sample==3652 else (306.55712890625,-14033))
                assert walls()[-1]==1190
            assert not S["ENTRY"]["pair"](g)
            prev = now

    # Start the 7649 controller route, then supply a state once just before
    # the 1044 contact. No changes to action, slide yaw, camera or later state.
    g.load_state(base)
    pads = S["paths"]()["tight"].copy()
    pads[18] = (pads[18][0],-75,38)
    pads[-2] = (8,27,-66)
    at = 3680
    for k in range(3585,at+1):
        tick(pads[k-3585] if k<=3608 else N)
    cp = g.save_state()
    x,y,z,floor,speed,yaw = 1700,-2133.19141,-4294.91552734375,1518,322.89599609375,-19890
    for title,tail in (("original",R["TAIL"]),("adjusted",TAIL)):
        g.load_state(cp)
        assert read("action")==S["E"]["DECEL"]
        for i,v in enumerate((x,y,z)):
            put(f"pos[{i}]",v)
        put("floor",next(p for p,t in floors.items() if t==floor))
        put("floorHeight",y)
        put("forwardVel",speed)
        put("faceAngle[1]",yaw)
        for k in range(at+1,3695):
            tick()
            print("supplied",held,at,k,read("pos"),read("forwardVel"),read("faceAngle[1]"),walls())
            if k in (3681,3684,3687,3690):
                assert walls()[-1]=={3681:1044,3684:1186,3687:1041,3690:1189}[k]
        assert walls()==[903,1034] and read("action")==S["E"]["AIR"]
        events = {}
        child = None
        for k,pad in enumerate(tail,3695):
            tick(pad)
            if k==3696:
                assert floors[read("floor")]==1033 and read("action")==S["E"]["LAND"]
                print("land",held,k,floors[read("floor")],read("slideYaw"))
            if k==3697:
                print("slide",title,held,read("intendedYaw"),read("forwardVel"))
            if g.read(box+".oAction")==3:
                events.setdefault("break",k)
            if "break" in events and child is None:
                kids = [g.address(p) for p in pool if g.read(p+".behavior")==star
                        and g.read(p+".parentObj")==g.address(box)]
                if kids:
                    child, = kids
                    events["spawn"] = k
            if child is not None and read("usedObj")==child and read("action")==0x1904:
                events.setdefault("pickup",k)
        print("finish",title,held,events)
        assert events==({"break":3755,"spawn":3764,"pickup":3867} if held and title=="adjusted" else {})


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    args = ap.parse_args()
    for held in (True,False):
        test(args.movie,held)
