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

HERE = Path(__file__).resolve().parent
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
    return dict(version=1,cases=[early,ordinary,goal,chain])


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
