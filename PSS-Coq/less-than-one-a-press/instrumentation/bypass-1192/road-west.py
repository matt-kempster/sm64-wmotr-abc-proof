"""JP controller comparisons and prepared road-side turns. See road-west.md."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
A = runpy.run_path(str(HERE.parent/"alternate-1042/verify.py"))
D = runpy.run_path(str(HERE/"angled-downhill.py"))
C = runpy.run_path(str(HERE/"charge-downhill.py"))
S = D["S"]
E,ENTRY = A["E"],A["ENTRY"]
N = (0,0,0)
IN = (1515.711181640625,-5382.08447265625,-314.691986083984375,-7617)
EXIT = (1889.3011474609375,-5819.1611328125,312.691986083984375,-14033)
FIRST = 312.692230224609375
LAST = 312.694000244140625
STICKS = [
    (119, 76), (115, 89), (11, -98), (78, -73), (79, -70), (127, -90),
    (126, -70), (81, -116), (75, -16), (106, -27), (83, 98), (26, 107),
    (25, 72), (-12, 121), (-9, 78), (-22, 70), (-58, 112), (-47, 96),
    (-79, 86), (-70, 58), (-94, 69), (-84, 40), (-107, 111), (-81, 97),
    (-55, 62), (-55, 62), (-66, 80), (-79, 87), (-93, 97), (-93, 97),
    (-62, 58), (-62, 55), (-65, 51), (-80, 66), (-79, 46), (-106, 69),
    (-99, 85), (-99, 85), (-100, 44), (-36, -66), (-43, -70), (-50, -91),
    (-46, -79), (-50, -91), (-47, -101), (-62, -55), (-84, -61), (-91, -67),
    (-85, -95), (-73, -74), (-99, -85), (-80, -66), (-99, -85), (-62, -58),
    (-62, -55), (-99, -85), (-73, -62), (-80, -66),
]
TAIL = [(0,*s) for s in STICKS]+[(8192,0,0)]+[N]*114


def check(movie,held):
    g,floors = S["start"](movie,held)
    base = g.save_state()
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior")==g.address("bhvExclamationBox")
            and g.read(p+".oPosX")==-6385 and g.read(p+".oPosZ")==5770]
    star = g.address("bhvSpawnedStar")

    def tick(pad=N):
        S["tick"](g,pad,held)

    def read(k):
        return g.read("gMarioState."+k)

    def state():
        return read("pos[0]"),read("pos[2]"),read("forwardVel"),read("faceAngle[1]")

    def walls():
        return A["BASE"]["walls"](g)

    def pair():
        p = ENTRY["pushes"](g)
        return any(a["surface"]==220 and b["surface"] in (351,355) and a["to"]==b["from"]
                   for a,b in zip(p,p[1:]))

    def follow(name,seq,end,expected,first=3585):
        for k in range(first,end+1):
            prev = read("forwardVel")
            tick(seq[k-first] if k-first<len(seq) else N)
            assert not pair()
            if name==6249 and k>3608 and (prev*read("forwardVel")<0 or k==3689):
                print("return",held,k,*state(),read("pos[1]"),walls())
        assert read("action")==E["DECEL"]
        print("controller",name,held,end,*state(),walls())
        assert all(abs(a-b)<.001 for a,b in zip(expected,state()))

    def finish(start,other=False):
        child = None
        events = {}
        for j,pad in enumerate(A["FINISH"]["first"] if start==3703 else TAIL,1):
            tick(pad)
            if j==2:
                assert read("action")==E["LAND"] and read("floor")==g.address("sSurfacePool[350]")
                assert read("slideYaw")==(-7206 if start==3703 else -30720 if other else -32180)
            if j==3:
                if held:
                    assert read("intendedYaw")== (3702 if start==3703 else -21241 if other else -21269)
                print("slide",start,held,pad,read("intendedYaw"),read("forwardVel"))
            if not held:
                assert g.read(box+".oAction")==2
                continue
            if g.read(box+".oAction")==3:
                events.setdefault("box",start+j)
            if "box" in events and child is None:
                children = [g.address(p) for p in pool if g.read(p+".behavior")==star
                            and g.read(p+".parentObj")==g.address(box)]
                if children:
                    child, = children
                    events["child"] = start+j
            if child is not None and read("usedObj")==child:
                events.setdefault("pickup",start+j)
        print("events",held,start,events,hex(read("action")))
        if held:
            assert events=={"box":start+61,"child":start+70,"pickup":start+173}
            assert read("action")==0x1904 and read("usedObj")==child

    def prepared(cp):
        fields = ("pos[0]","pos[2]","forwardVel","faceAngle[1]")
        for mask in range(16):
            g.load_state(cp)
            for i,(key,value) in enumerate(zip(fields,IN)):
                if mask & (1<<i):
                    g.write("gMarioState."+key,value)
            for k in range(3698,3704):
                tick()
                assert pair()==(k==3703 and mask in (13,15))
                if mask==15:
                    print("assisted",held,k,*state(),read("pos[1]"),walls())
                    if k==3699:
                        assert state()==EXIT and walls()==[1190,1189] and floors[read("floor")]==1507
                    elif k<3703:
                        assert not walls()
            if mask in (13,15):
                assert read("action")==E["AIR"] and walls()==[903,1034]
                assert read("forwardVel")==EXIT[2]-4
                finish(3703)

    def actual_exit(cp):
        for speed,yaw in [(None,None),(FIRST,None),(None,-14033),(FIRST,-14033),
                          (LAST,-14033),(EXIT[2],-14033)]:
            g.load_state(cp)
            if speed is not None:
                g.write("gMarioState.forwardVel",speed)
            if yaw is not None:
                g.write("gMarioState.faceAngle[1]",yaw)
            ok = speed in (FIRST,LAST) and yaw==-14033
            for k in range(3691,3695):
                tick()
                assert pair()==(k==3694 and ok)
            print("after 6249",held,speed,yaw,*state(),walls())
            if ok:
                assert read("action")==E["AIR"] and walls()==[903,1034]
                assert read("forwardVel")==speed-4
                start = g.save_state()
                finish(3694)
                if held and speed==FIRST:
                    for sequence in (A["FINISH"]["first"],TAIL[:2]+[(0,94,112)]+TAIL[3:]):
                        g.load_state(start)
                        for j,pad in enumerate(sequence,1):
                            tick(pad)
                            if j==2:
                                assert read("slideYaw")==-32180
                            if j==3:
                                print("tail control",pad,read("intendedYaw"),read("forwardVel"))
                                assert 289<read("forwardVel")<290
                            assert g.read(box+".oAction")==2
        if held:
            lo,hi = int(312.68995*32768),int(312.7*32768)
            launches = []
            for i in range(lo,hi+1):
                g.load_state(cp)
                g.write("gMarioState.forwardVel",i/32768)
                g.write("gMarioState.faceAngle[1]",-14033)
                for _ in range(4):
                    tick()
                if pair() and read("action")==E["AIR"]:
                    launches.append(i)
            print("sweep",lo/32768,hi/32768,hi+1-lo,len(launches))
            assert launches==list(range(int(FIRST*32768),int(LAST*32768)+1))

    follow("first",A["PADS"]["first"],3697,(1516.198364,-5382.083008,-289.095276,-17248))
    prepared(g.save_state())

    paths = S["paths"]()
    for row,name,j,x,y,u,v,k,expected in [
        (7649,"tight",3603,-75,38,27,-66,3690,(1890.231934,-5817.584961,297.835175,-5792)),
        (6249,"via1135",3602,-117,34,8,-29,3690,(1889.306641,-5819.151855,297.557129,-5792)),
        (5841,"via1135",3603,-102,82,-8,20,3680,(2026.606323,-5586.5625,-307.536926,29392)),
        (37046,"late",3603,-102,23,-86,-41,3689,(1864.293213,-5861.526367,300.313873,-5792)),
        (39565,"side",3626,-12,-32,-12,-32,3690,(1757.960205,-6041.657227,298.883850,-6709)),
        (22945,"fast44",3625,-56,-110,22,127,3697,(1547.382812,-5346.015625,-291.883850,-17312)),
        (34005,"close",3603,45,-81,-43,-102,3705,(1510.375488,-5492.560059,-274.630829,-7980)),
    ]:
        g.load_state(base)
        seq = paths[name].copy()
        seq[j-3585] = (seq[j-3585][0],x,y)
        seq[-2] = (8,u,v)
        follow(row,seq,k,expected)
        if row==7649:
            assert floors[read("floor")]==1507 and walls()==[1189,1190,1189]
            g.write("gMarioState.forwardVel",312.89599609375)
            g.write("gMarioState.faceAngle[1]",-14064)
            for turn in range(4):
                tick()
                assert pair()==(turn==3)
            assert read("action")==E["AIR"] and walls()==[903,1034]
            assert read("forwardVel")==308.89599609375
            finish(3694,other=True)
        if row==6249:
            assert floors[read("floor")]==1507 and walls()==[1190,1189]
            actual_exit(g.save_state())
            # The separate shortcut supplies just one earlier heading.
            g.load_state(base)
            follow("early",seq,3654,(-1510.150879,-4324.123047,-333.557129,9468))
            g.write("gMarioState.faceAngle[1]",-6858)
            for t in range(3655,3675):
                tick()
                assert not pair()
                if t in (3664,3668,3671,3674):
                    print("shortcut",held,t,*state(),walls())
                    assert walls()[-1]=={3664:1194,3668:1038,3671:1189,3674:1041}[t]
                if t==3671:
                    assert state()==(1889.0225830078125,-5819.63330078125,316.55712890625,-6962)

    g.load_state(base)
    seq = D["prefix"]("east",0,3626)+[(8,-33,-125),D["MOVE"]]
    seq[17] = (0,46,-72)
    follow(2927,seq,3702,(1860.394775,-5868.130371,285.823029,-13641))
    g.load_state(base)
    seq = D["prefix"]("short",1,3626)+[(8,-35,-67),D["MOVE"]]
    follow(1470,seq,3697,(1516.959229,-5381.898926,-289.761810,-17237))

    g = C["early"](movie,held)
    early = g.save_state()
    follow(14113,C["pads"](-20,-128,83,62,-78,27,85,110),3677,
           (1662.977661,-6202.560547,-308.985321,20476),3583)
    g.load_state(early)
    follow(17836,C["pads"](-24,46,-112,62,-78,26,-125,-58),3673,
           (1725.393311,-5852.596191,-314.693024,-24158),3583)


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("movie",type=Path)
    args = p.parse_args()
    for held in (True, False):
        check(args.movie,held)
