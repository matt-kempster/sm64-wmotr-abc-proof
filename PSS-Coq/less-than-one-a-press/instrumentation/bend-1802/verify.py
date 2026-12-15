"""Compare controller-only bends with separately supplied motion at real positions."""
import argparse
import csv
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
V = runpy.run_path(str(HERE.parent / "incoming-1189/verify.py"))
ENTRY, E, A = V["ENTRY"], V["EAST"], V["A"]
SPEED, YAW = 324.2113037109375, -19922
FIRST = 3585
CHECK = {"via1136":3666, "via1139":3665, "via1135":3664, "tight":3681,
         "east":3710, "inner":3713, "outer":3751, "short":3780}
ARRIVALS = {name: list(map(float,fields)) for name,*fields in
            (line.split() for line in (HERE/"arrivals.txt").read_text().splitlines())}
FIELDS = ("route,trial,sample,action,x,y,z,vx,vy,vz,speed,yaw,floor,walls,"
          "box_action,child_seen,used_child").split(",")


def controls():
    quick = ENTRY["controls"](HERE.parent / "early-east/inputs.csv", FIRST)["quick"]
    angle = ENTRY["controls"](HERE.parent / "into-1042/inputs.csv", FIRST)["fast42"]
    # Walk a different number of updates before decelerating. Each branch
    # reaches exactly the requested positive speed at its listed sample.
    via1136 = quick[:17] + [(0,-33,-76),(0,-31,-74)] + [(0,0,0)]*3 + [
        (0,-59,-50),(0,-69,-28),(0,-65,-88),(0,-55,-105),(0,-23,-76),(8,62,-78),(0,0,-120)]
    via1139 = quick[:17] + [(0,-73,-30),(0,-13,-125)] + [(0,0,0)]*3 + [
        (0,40,-53),(0,-52,-67),(0,-57,-22),(0,103,-104),(0,-59,-67),(0,82,-35),
        (0,37,-114),(8,-27,92),(0,0,-120)]
    via1135 = quick[:17] + [(0,83,-38),(0,18,5)] + [(0,0,0)]*3 + [(8,8,-29),(0,0,-120)]
    tight = quick.copy()
    tight[17:19] = [(0,-50,-25),(0,-73,-82)]
    routes = dict(via1136=via1136, via1139=via1139, via1135=via1135, tight=tight)
    for name,a,b,c in [
        ("east", (26,-55), (-23,-48), (-31,-76)),
        ("inner", (76,-87), (119,52), (-38,-87)),
        ("outer", (-109,-76), (9,49), (-24,-72)),
        ("short", (5,-27), (90,-76), (-33,-79)),
    ]:
        line = angle.copy()
        line[17:19] = [(0,*a),(0,*b)]
        line[41] = (8,*c)
        routes[name] = line
    return routes


def finish(name):
    rows = ENTRY["read_rows"](HERE / "finish.csv")
    assert [int(r["after_pair"]) for r in rows] == list(range(1, 59))
    start = [(0, int(r[name + "_x"]), int(r[name + "_y"])) for r in rows]
    return start + V["TAILS"]["upper"][58:]


def replay(movie, held, limits):
    g = E["STAGE"]["enter_slide"](held)
    floors = {g.address(f"sSurfacePool[{i}]"): 683 + i + sum(i >= c for c in (968,970,972,974,1094))
              for i in range(1126)}
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior") == g.address("bhvExclamationBox")
            and g.read(p+".oPosX") == -6385 and g.read(p+".oPosZ") == 5770]
    star = g.address("bhvSpawnedStar")
    rows, trace = [], []

    def read(key):
        return g.read("gMarioState." + key)

    def step(pad=V["NEUTRAL"]):
        b,x,y = pad
        assert not b & A
        E["advance"](g, held, (b | (A if held else 0), x, y))
        return [e["surface"]+683 for e in ENTRY["pushes"](g) if e["surface"] < 968]

    def row(trial, n, walls, child=None):
        return [name, trial, n, f'{read("action"):08x}', *read("pos"), *read("vel"),
                read("forwardVel"), read("faceAngle[1]"), floors.get(read("floor"), -1),
                " ".join(map(str,walls)), g.read(box+".oAction"), int(child is not None),
                int(child is not None and read("usedObj") == child)]

    def play_tail(trial, keep):
        events = {}
        child = None
        for j,pad in enumerate(finish(name), 1):
            walls = step(pad)
            if j == 2 and trial in ("both", "boundary"):
                assert read("action") == V["LAND"] and floors[read("floor")] == 1033
            if g.read(box+".oAction") == 3:
                events.setdefault("break", j)
            if "break" in events and child is None:
                kids = [g.address(p) for p in pool if g.read(p+".behavior") == star
                        and g.read(p+".parentObj") == g.address(box)]
                if kids:
                    child, = kids
                    events["child"] = j
            if child is not None and read("usedObj") == child and read("action") == 0x1904:
                events.setdefault("pickup", j)
            if keep and (j in (2,61,70,173) or j in events.values()):
                rows.append(row(trial, check+duration+j, walls, child))
        assert j == 173
        return events

    def supplied(speed, yaw, trial, expect, keep=False):
        # Only this block changes any state fields on the saved controller run.
        g.load_state(cp)
        if speed is not None:
            g.write("gMarioState.forwardVel",speed)
        if yaw is not None:
            g.write("gMarioState.faceAngle[1]",yaw)
        turns = []
        # The displayed velocity vector is still from the previous move
        # on this row. Deceleration recomputes it on the next movement.
        if keep:
            rows.append(row(trial,check,[]))
        for j in range(1,duration+1):
            prev = read("forwardVel")
            walls = step()
            if walls and read("forwardVel")*prev < 0:
                turns.append((j,walls[-1]))
            if j==4 and trial=="both" and name!="outer":
                z = -4663.193359375 if name=="short" else -4663.19189453125
                assert read("pos")==[2050.531982421875,-2175.08544921875,z], (name,read("pos"))
                assert read("forwardVel")==4-SPEED and read("faceAngle[1]")==-11646
            if keep and (j in (2,4,5,8,11,15) or walls):
                rows.append(row(trial,check+j,walls))
            paired = ENTRY["pair"](g)
            assert paired == (expect and j==duration), (name,trial,speed,yaw,j,turns)
        if not expect:
            return
        assert turns[0] in ((2,1044),(2,1049)) and turns[1:] == [(5,1186),(8,1041),(11,1189)], turns
        assert read("action")==V["AIR"] and read("floorHeight")==-8191
        assert read("forwardVel")==speed-(duration if speed>0 else -duration)
        events = play_tail(trial,keep)
        if keep:
            print(name,trial,"held",held,events)
        return events

    for n,pad in E["inputs"](E["pads"](movie)[:3584], held):
        E["advance"](g,held,pad)
    assert n==3584 and read("forwardVel")==E["PEAK"]
    base = g.save_state()
    success = {"break":61, "child":70, "pickup":173}
    duration = 15
    for name,pads in controls().items():
        g.load_state(base)
        check = CHECK[name]
        touched,turns = set(),[]
        for n in range(FIRST,check+duration+1):
            prev = read("forwardVel")
            walls = step(pads[n-FIRST] if n-FIRST<len(pads) else V["NEUTRAL"])
            speed,yaw = read("forwardVel"),read("faceAngle[1]")
            assert not ENTRY["pair"](g) and g.read(box+".oAction")==2
            assert not (speed==SPEED and yaw==YAW and read("pos")==[1802,-2114.06298828125,-4154.47509765625])
            r = row("controller",n,walls)
            trace.append(r)
            if n<=check:
                touched.update(walls)
                if walls and speed*prev<0:
                    turns.append(walls[-1])
            if n in (3608,3614,3627,check-1,check,check+2,check+15) or (walls and
                    (speed*prev<0 or {1008,1009}.intersection(walls))):
                rows.append(r)
            if n==check:
                print(name,n,r[4:13],turns)
                if name in ("inner","outer","via1136","via1139"):
                    assert 1008 not in touched
                if name=="inner":
                    assert 1009 not in touched
                if name in ARRIVALS:
                    assert r[4:7]+r[10:13]==ARRIVALS[name], r
                else:
                    assert turns[0]==int(name[3:]) and speed==SPEED and yaw!=YAW
                cp = g.save_state()
        if name not in ARRIVALS:
            continue
        assert play_tail("controller",True)=={}
        supplied(SPEED,None,"speed",False,True)
        supplied(None,YAW,"yaw",False,True)
        assert supplied(SPEED,YAW,"both",True,True)==(success if held else {})
        if name=="tight":
            assert supplied(-SPEED,12846,"mirror",True,True)=={}
            if held and limits:
                for i in (10623506,10623507,10623508,10623509,10623510,10623511,10624825,10624826):
                    ok = 10623507<=i<=10623508 or 10623511<=i<=10624825
                    events = supplied(i/32768,YAW,"boundary",ok)
                    assert events == (success if ok else None), (i,events)
    return rows,trace


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--write",action="store_true")
    ap.add_argument("--limits",action="store_true")
    args = ap.parse_args()
    up,a = replay(args.movie,False,False)
    held,b = replay(args.movie,True,args.limits)
    assert a==b
    rows = [["held" if h else "up",*r] for h,logs in enumerate((up,held)) for r in logs]
    fields = ["A",*FIELDS]
    path = HERE / "observations.csv"
    if args.write:
        with path.open("w",newline="") as f:
            csv.writer(f,lineterminator="\n").writerows([fields]+rows)
    assert ENTRY["read_rows"](path)==[dict(zip(fields,map(str,r))) for r in rows]
    print(len(controls()),"controller returns,",len(a),"matching samples per A history,",
          len(ARRIVALS),"motion-assisted held pickups")


if __name__ == "__main__":
    main()
