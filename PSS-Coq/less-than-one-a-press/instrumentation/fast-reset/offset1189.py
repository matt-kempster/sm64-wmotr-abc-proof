"""Check the aimed walk, unmodified 1190 exit and a separate prepared pickup."""
from pathlib import Path
import runpy

K = runpy.run_path(str(Path(__file__).with_name("earlier-kick.py")))
S, E = K["S"], K["S"]["E"]
N = (0, 0, 0)
STICKS = [
    (-9,-110),(18,-108),(44,-101),(-25,-107),(78,-78),(107,-25),(109,-14),
    (109,-14),(107,23),(106,29),(83,67),(-29,106),(-13,109),(-58,93),
    (-45,97),(-67,87),(-83,72),(-79,76),(-93,53),(-104,35),(-98,42),
    (-100,37),(-72,79),(-68,83),(-71,80),(-71,80),(-68,83),(-71,80),
    (-74,78),(-73,78),(-78,73),(-80,71),(-110,3),(-109,13),(-90,63),
    (-84,71),(-79,77),(-79,76),(-84,66),(-53,96),(-77,-74),(-71,-84),
    (-72,-79),(-70,-81),(-64,-86),(-86,-69),(-89,-59),(-88,-60),
    (-74,-78),(-79,-72),(-110,-10),(-71,-80),(-70,-80),(-72,-79),
    (-74,-78),(-75,-77),(-82,-74)]
TAIL = [(0,x,y) for x,y in STICKS]+[(8192,0,0)]*6+[N]*112


def route():
    # Construct the shared pads once from the held-A walk.
    K["prep"]()
    path = K["F"][:17]+[(0,-12,-83)]+K["F"][18:22]
    for i in range(21):
        delta = -8192 if i < 16 else -3500-K["r"]("faceAngle[1]")
        path.append(K["steer"](delta))
        K["tick"](path[-1])
    return path+[(8,-44,-126),(0,0,-120)]+[N]*(3702-3629)


def check(path, held):
    g, floors = S["start"](K["movie"],held)

    def tick(p=N):
        S["tick"](g,p,held)

    def r(k):
        return g.read("gMarioState."+k)

    def walls():
        return [p["surface"]+683 for p in S["ENTRY"]["pushes"](g)]

    def state():
        return (*r("pos"),r("forwardVel"),r("faceAngle[1]"),floors.get(r("floor")))

    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior")==g.address("bhvExclamationBox")
            and g.read(p+".oPosX")==-6385 and g.read(p+".oPosZ")==5770]
    star = g.address("bhvSpawnedStar")
    turns = []
    for k,pad in enumerate(path,3585):
        old = r("forwardVel")
        tick(pad)
        if k==3629:
            assert state()[3:]==(-359.68353271484375,-1884,778)
        if k>=3630 and old*r("forwardVel")<0:
            turns.append(walls()[-1])
    print("controller",held,k,state(),turns)
    assert k==3702 and turns==[1139,1061,1209,1055,1014,1200,1190,1042,1189,1042,1190]
    assert state()==(1826.552490234375,-2260.350341796875,-5925.45947265625,
                     286.68353271484375,-13786,1507)
    assert r("action")==E["DECEL"]
    cp = g.save_state()
    for mask in range(4):
        g.load_state(cp)
        if mask & 1:
            g.write("gMarioState.forwardVel",328.3994140625)
        if mask & 2:
            g.write("gMarioState.faceAngle[1]",-12784)
        pairs = []
        for k in range(3703,3707):
            tick()
            pushes = S["ENTRY"]["pushes"](g)
            for a,b in zip(pushes,pushes[1:]):
                if a["surface"]+683==903 and b["surface"]+683 in (1034,1038) and a["to"]==b["from"]:
                    pairs.append((k,b["surface"]+683))
            if pairs:
                break
        print("comparison",held,mask,pairs,state(),walls())
        assert pairs==([(3705,1038)] if mask==3 else [])
    assert r("action")==E["AIR"] and r("forwardVel")==325.3994140625
    child = None
    events = {}
    for k,p in enumerate(TAIL,3706):
        tick(p)
        if k==3707:
            assert r("action")==E["LAND"] and floors[r("floor")]==1033
        if g.read(box+".oAction")==3:
            events.setdefault("break",k)
        if "break" in events and child is None:
            kids = [g.address(q) for q in pool if g.read(q+".behavior")==star
                    and g.read(q+".parentObj")==g.address(box)]
            if kids:
                child, = kids
                events["child"] = k
        if child is not None and r("usedObj")==child and r("action")==0x1904:
            events.setdefault("pickup",k)
    print("assisted",held,events)
    assert events==({"break":3765,"child":3774,"pickup":3880} if held else {})


if __name__=="__main__":
    pads = route()
    check(pads,True)
    check(pads,False)
