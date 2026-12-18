"""Record JP deceleration checkpoints independently of the wall search.

From the workspace, use the guide's Wafel Python with -B, this file and
the local charge movie. Default checks docs/wall-checkpoints.json. Add
--write to regenerate it after both A histories have agreed.

Sample numbers label completed updates. Start is inclusive and contains
any preparation at that instant. Contacts and turns cover (start,end].
Each contact lists the original ordered wall pushes, including duplicates.
Normal is the signed yaw of Mario's actual wall on a sign-changing update.
Any intervening supplied yaw applies AFTER the indicated sample. Only
bypass-target has such an intervention, so it is a goal, not a natural leg.

nim identified T11 and Kieran made the reference recordings.
"""
import argparse
from ctypes import c_float
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
OUTPUT = HERE.parents[1]/"docs/wall-checkpoints.json"
S = runpy.run_path(str(HERE.parent/"air-1044/starts.py"))
CENTER = (0,0,0)


def signed(n):
    return (n+32768)%65536-32768


def wall_angle(g,wall):
    # Match the JP atan2s(normal.z,normal.x) lookup, including binary32
    # rounding. Read the wall itself, not the searcher's surface table.
    normal = g.read(f"sSurfacePool[{wall-683}].normal")
    x,z = normal["x"],normal["z"]
    u,v = abs(x),abs(z)
    ratio = c_float(min(u,v)/max(u,v)).value
    index = int(c_float(ratio*1024+.5).value)
    yaw = g.read(f"gArctanTable[{index}]")
    if u>v:
        yaw = 16384-yaw
    if z<0:
        yaw = 32768-yaw
    return signed(yaw if x>=0 else -yaw)


def replay(movie,held):
    g,surfaces = S["start"](movie,held)
    base = g.save_state()
    paths = S["paths"]()

    def read(key):
        return g.read("gMarioState."+key)

    def state(t):
        assert read("action")==S["E"]["DECEL"]
        x,y,z = read("pos")
        return dict(sample=t,x=x,y=y,z=z,speed=read("forwardVel"),
                    yaw=read("faceAngle[1]"),floor=surfaces[read("floor")])

    def advance(path,t):
        g.load_state(base)
        for k in range(3585,t+1):
            S["tick"](g,path[k-3585] if k-3585<len(path) else CENTER,held)

    def leg(name,kind,start,end,expected,changes=()):
        initial = state(start)
        turns,contacts = [],[]
        edits = dict(changes)
        for t in range(start+1,end+1):
            speed,yaw = read("forwardVel"),read("faceAngle[1]")
            S["tick"](g,CENTER,held)
            current = state(t)
            walls = [event["surface"]+683 for event in S["ENTRY"]["pushes"](g)]
            if walls:
                contacts.append(dict(sample=t,walls=walls))
            assert abs(current["speed"])==abs(speed)-1
            if current["speed"]*speed<0:
                wall = surfaces[read("wall")]
                assert wall in walls and 683<=wall<1651
                normal = wall_angle(g,wall)
                assert current["yaw"]==signed(2*normal-yaw)
                turns.append(dict(current,wall=wall,normal=normal))
            else:
                assert current["yaw"]==yaw
            if t in edits:
                assert start<t<end and not walls
                g.write("gMarioState.faceAngle[1]",edits[t])
        assert [turn["wall"] for turn in turns]==expected
        return dict(name=name,kind=kind,start=initial,end=state(end),
                    adjustments=[dict(sample=t,yaw=a) for t,a in changes],
                    turns=turns,contacts=contacts)

    # reset-bypass.py, row 5057. Start after the single supplied facing.
    fast = paths["fast44"][:22]+[(8,11,-47),(0,0,-120)]
    fast[3602-3585] = (0,-25,-121)
    advance(fast,3629)
    assert state(3629)["yaw"]==0 and read("forwardVel")==-361.78070068359375
    g.write("gMarioState.faceAngle[1]",1130)
    early = leg("5057-1130","prepared-start",3629,3671,
                [1135,1009,1205,1014,1201,1191])
    assert early["end"]["yaw"]==-32044
    after1191 = g.save_state()
    ordinary = leg("5057-unchanged","negative-control",3671,3676,[])
    g.load_state(after1191)
    goal = leg("bypass-target","assisted-goal",3671,3676,[1189],[(3674,-7408)])
    assert ordinary["start"]==goal["start"]==early["end"]
    assert goal["end"]["yaw"]==-14242

    # walk1205.py, chain. No facing supply at any point on this run.
    short = paths["short"][:41]+[(8,-60,-128),(0,0,-120)]
    short[3603-3585] = (0,84,-79)
    short[3604-3585] = (0,*short[3604-3585][1:])
    advance(short,3627)
    chain = leg("natural-997","controller",3627,3699,
                [770,779,770,779,783,1129,1209,1054,1156,997,1195,1014,1201,1191])
    assert chain["end"]["yaw"]==-32413 and chain["end"]["speed"]==-287.83734130859375
    # Compare identical controller inputs through 3669 on delayed row
    # 14755, then the same position and facing with supplied speed.
    from link1198 import approach
    advance(approach(paths["side"],14755),3669)
    start997 = g.save_state()
    default = leg("side-1001","controller",3669,3689,[1001,1198,1191])
    g.load_state(start997)
    g.write("gMarioState.forwardVel",336.625)
    fast997 = leg("speed-997","prepared-start",3669,3688,[997,1198,1191])

    # Row 34004 needs just one supplied state change after the controller leg.
    from side1198 import CHECKS, PREPARED
    raw = CHECKS["gap"]
    branch = paths["side"][:38]
    edits = [(0,x,y) for x,y in zip(raw[::2],raw[1::2])]
    branch[17:19] = edits[:2]
    branch += edits[2:-1]+[(8,*edits[-1][1:]),(0,0,-120)]
    advance(branch,3669)
    through = leg("side-1198","controller",3669,3691,[997,1198,1191])
    assert through["end"]["floor"]==1508
    speed,yaw = PREPARED["gap"]
    g.write("gMarioState.forwardVel",speed)
    g.write("gMarioState.faceAngle[1]",yaw)
    exit1189 = leg("turn-1508","prepared-start",3691,3692,[1189])
    from fast1198 import SETUPS, controls
    cases=[early,ordinary,goal,chain,default,fast997,through,exit1189]
    for key,end,middle in [(48,3673,[1130,1139]),(5766,3672,[785,1140])]:
        _,_,early_t,h,late=SETUPS[key]
        advance(controls(key,paths["fast44"]),early_t)
        assert state(early_t)["yaw"]==0
        g.write("gMarioState.faceAngle[1]",h)
        incoming=leg(f"carry-{key}","prepared-start",early_t,end,
                     [770,779,770,*middle,997,1198,1191])
        assert incoming["end"]["floor"]==1508
        g.write("gMarioState.faceAngle[1]",late)
        leaving=leg(f"exit-{key}","prepared-start",end,end+1,[1189])
        cases.extend([incoming,leaving])
    # The fast sidestep gets the speed but resets yaw to zero. Compare
    # the unchanged line with separate turns from the same 3618 state.
    from fast1001 import controls as sidestep, ROUTES, TURNS as FAST_TURNS
    x, z, speed, first, late_yaw = ROUTES[13292]
    advance(sidestep(13292), 3618)
    actual = state(3618)
    assert (actual["x"], actual["z"], actual["speed"], actual["yaw"]) == (x, z, speed, 0)
    unedited = g.save_state()
    sidestep_legs = [leg("actual-13292", "controller", 3618, 3637, [1135])]
    g.load_state(unedited)
    g.write("gMarioState.faceAngle[1]", first)
    path1001 = [w for _, w in FAST_TURNS]
    sidestep_legs.append(leg("carry-13292", "prepared-start", 3618, 3673, path1001))
    g.write("gMarioState.faceAngle[1]", late_yaw)
    sidestep_legs.append(leg("exit-13292", "prepared-start", 3673, 3674, [1189]))
    # The earlier charge reaches the first required heading with pads alone.
    from heading3618 import start, approach, WALLS, YAWS
    g, surfaces = start(movie, held)
    before_walk = g.save_state()
    for key,end in ((4949,3677),(14966,3678)):
        g.load_state(before_walk)
        seq = approach(key)
        for t in range(3572,3619):
            S["tick"](g,seq[t-3572] if t-3572<len(seq) else CENTER,held)
        assert state(3618)["yaw"] == -5720
        line = leg(f"aim-{key}","controller",3618,end,WALLS)
        assert [t["yaw"] for t in line["turns"]] == YAWS
        assert line["end"]["floor"] == 1508
        cases.append(line)
    g.write("gMarioState.forwardVel",-316.4140625)
    g.write("gMarioState.faceAngle[1]",-7312)
    cases.append(leg("exit-14966","prepared-start",3678,3679,[1189]))
    # Same incoming yaw, two different first contacts. Only the final
    # 1189 example supplies a new velocity after the controller arrival.
    from walk5841 import pads as walk
    from join5841 import controls as via1197, TURNS, SPEED, YAW
    for name, seq, end, order in [
            ("order-5841", walk("order"), 3677, WALLS),
            ("aim-8866", via1197(), 3676, [wall for _, wall in TURNS])]:
        g.load_state(before_walk)
        for t in range(3572, 3619):
            S["tick"](g, seq[t-3572] if t-3572 < len(seq) else CENTER, held)
        assert state(3618)["yaw"] == -5841
        line = leg(name, "controller", 3618, end, order)
        assert line["end"]["floor"] == 1508
        cases.append(line)
    g.write("gMarioState.forwardVel", SPEED)
    g.write("gMarioState.faceAngle[1]", YAW)
    cases.append(leg("exit-8866", "prepared-start", 3676, 3677, [1189]))
    # Higher-speed comparisons. At 3618 the stored floor is unchanged.
    # The first ground update queries the floor at the supplied point.
    from raise5841 import CASES
    for xyz, speed, yaw, z, middle, late, _ in CASES:
        g.load_state(before_walk)
        seq = via1197()
        for t in range(3572, 3619):
            S["tick"](g, seq[t-3572] if t-3572 < len(seq) else CENTER, held)
        for axis, value in enumerate(xyz):
            g.write(f"gMarioState.pos[{axis}]", value)
        g.write("gMarioState.forwardVel", speed)
        g.write("gMarioState.faceAngle[1]", yaw)
        line = leg(f"raise-{middle}", "prepared-start", 3618, 3673,
                   [770, 779, 770, 1130, 1139, middle, 1198, 1191])
        assert line["turns"][0]["z"] == z and line["end"]["floor"] == 1508
        cases.append(line)
        g.write("gMarioState.faceAngle[1]", late)
        cases.append(leg(f"late-{middle}", "prepared-start", 3673, 3674, [1189]))
    cases.extend(sidestep_legs)
    # Reach yaw -5664 through the earlier charge and the west walk.
    g.load_state(before_walk)
    from west1001 import controls as west_walk
    seq = west_walk("order")
    for t in range(3572, 3619):
        S["tick"](g, seq[t-3572] if t-3572 < len(seq) else CENTER, held)
    assert state(3618)["yaw"] == -5664
    cases.append(leg("west-1001", "controller", 3618, 3678, path1001))
    return dict(version=1,cases=cases)


def render(data):
    # Keep one checkpoint per line, including the full float values.
    def compact(obj):
        return json.dumps(obj,separators=(",",":"),allow_nan=False)
    cases = []
    for case in data["cases"]:
        fields = []
        for key,value in case.items():
            if key in ("turns","contacts") and value:
                body = "[\n      "+",\n      ".join(map(compact,value))+"\n    ]"
            else:
                body = compact(value)
            fields.append(compact(key)+":"+body)
        cases.append("  {\n    "+",\n    ".join(fields)+"\n  }")
    return '{"version":1,"cases":[\n'+",\n".join(cases)+"\n]}\n"


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    parser.add_argument("--write",action="store_true")
    args = parser.parse_args()
    records = replay(args.movie,True)
    assert records==replay(args.movie,False)
    if args.write:
        OUTPUT.write_bytes(render(records).encode("utf-8"))
    assert json.loads(OUTPUT.read_text(encoding="utf-8"))==records
    for case in records["cases"]:
        print(case["name"],case["start"]["sample"],case["end"]["sample"],
              len(case["turns"]),"turns",len(case["contacts"]),"updates with pushes")
