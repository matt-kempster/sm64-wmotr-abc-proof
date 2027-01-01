"""Compare the archived PSS inputs with independent JP course replays.

Run from PSS-Coq/less-than-one-a-press using the project's Wafel Python.
The replay uses the existing level menu, then only controller inputs.
There are no checkpoints, savestates or supplied player parameters.
"""
import argparse
import ast
import csv
import math
from pathlib import Path
import re
import struct
import sys

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
CAPTURES = PROJECT.parents[2] / "build/pss-tyler"
sys.path.insert(0, str(PROJECT.parents[1] / "SSL-Coq/less-than-one-a-press/instrumentation/wafel-jp-pilot"))
sys.path.insert(0, str(HERE))
from replay import create_game, set_input
from controller_observe import observe

A = 32768
SAMPLES = {"fly":624, "launch":624, "close":624, "pass":3795, "pound":4050}
KEYS = "action speed x y z floor_y face_yaw".split()


def boot():
    g = create_game()
    for i in range(1,460):
        level = g.read("gCurrLevelNum")
        button = A if i >= 402 else 0
        if 150 <= i < 156 or 400 <= i < 406:
            button |= 0x1000
        if 210 <= i < 390 and i % 4 == 0 and level != 27:
            button |= 0x400 if level < 27 else 0x800
        set_input(g, {"buttons":button, "stick":(0,0)})
        g.advance()
        if i >= 418:
            assert not g.read("gPlayer1Controller.buttonPressed") & A
    assert g.read("gCurrLevelNum") == 27
    assert g.read("gMarioState.pos") == [5632,6144,-5631]
    assert g.read("gMarioState.action") == 0x0c400201
    return g


def schedule(name):
    # Reuse only the list of archived relative stick requests.
    tree = ast.parse((HERE/"approach1494.py").read_text(encoding="utf-8"))
    return ast.literal_eval(next(n.value for n in tree.body if
        isinstance(n,ast.Assign) and n.targets[0].id == "LATE"))[name]


def steer(g,d):
    # rory_landing.steer, with the observed current yaw in rory_bounces.aim.
    angle = (g.read("gMarioState.faceAngle[1]")+d-g.read("gMarioState.area.camera.yaw"))*math.pi/32768
    def raw(t):
        v = round(115*t)
        return v + (6 if v>0 else -6 if v<0 else 0)
    return A,raw(math.sin(angle)),raw(-math.cos(angle))


def compare(row,state,tag):
    for key in KEYS:
        a,b = row[key],state[key]
        if key not in ("action","face_yaw"):
            a,b = struct.pack("f",float(a)),struct.pack("f",float(b))
        else:
            a,b=str(a),str(b)
        assert a==b,(tag,key,row[key],state[key])


def rows(path):
    with path.open(newline="") as f:
        return list(csv.DictReader(f))


def run(name,export):
    late = name in ("launch","fly")
    root = CAPTURES/("direct1033-film" if SAMPLES[name]==624 else "near-film")
    source = "close" if late else name
    reference = rows(root/(source+".csv"))
    assert len(reference)==SAMPLES[name]-33
    snapshots = {}
    if late:
        turns=schedule(name)
        for row in (CAPTURES/"approach1494/verify.log").read_text().splitlines():
            match = re.fullmatch(name+r" (\d+) (\(.*?\)) (\[.*\])",row)
            if match:
                snapshots[int(match[1])] = ast.literal_eval(match[2]),ast.literal_eval(match[3])
        assert 555 in snapshots
    if not export:
        film = ("check1033-"+name) if late else name
        folder = root/("check1033-"+film)
        states = rows(folder/"states.csv")
        assert len(states)==42+len(reference)
        compare(states[41],dict(action="0c400201",speed=0,x=5632,y=6144,z=-5631,floor_y=6144,face_yaw=-16384),41)
        log=(folder/"play.log").read_text(errors="replace")
        target={624:1049,3795:4220,4050:4475}[SAMPLES[name]]
        assert "Rom closed." in log and "R4300 emulator finished." in log
        assert f"Captured screenshot for frame {target}." in log
        verified = rows(root/(film+"-pads.csv"))
    g=boot()
    surfaces = {g.address(f"sSurfacePool[{i}]"):683+i+sum(i>=c for c in (968,970,972,974,1094)) for i in range(1126)}
    pads=[]
    shared=0
    observed=0
    for row in reference:
        n=int(row["sample"])
        assert n==34+len(pads)
        if late and n>=525:
            b,x,y=steer(g,turns[n-525] if n-525<len(turns) else 0)
        else:
            b,x,y=[int(row[k]) for k in ("buttons","stick_x","stick_y")]
        assert b&A and not b & ~(A|0x4000|0x2000|8)
        pads.append((1,b,x,y))
        set_input(g,{"buttons":b,"stick":(x,y)})
        g.advance()
        assert not g.read("gPlayer1Controller.buttonPressed") & A
        p=observe(g,surfaces)
        assert not set(p["events"]) & {"box","child","pickup"}
        state=dict(action=f"{p['act']:08x}",speed=p['speed'],x=p['x'],y=p['y'],z=p['z'],
                   floor_y=p['floorHeight'],face_yaw=p['yaw'])
        if not late or n<525:
            compare(row,state,(name,n,"window"))
            assert p["floor"]==int(row["floor"])
            assert p["pushes"]==[int(t) for t in row["pushes"].split()]
            shared+=1
        elif n in snapshots:
            observed+=1
            pad,packet=snapshots[n]
            assert pad==(b&~A,x,y)
            assert packet==[p[k] for k in ("action","floor","x","y","z","speed","yaw","vx","vy","vz","pushes")]
        if not export:
            assert tuple(map(int,verified[n-34].values()))==pads[-1]
            got=states[n+8]
            assert int(got["tick"])==n+8
            compare(got,state,(name,n,"Mupen"))
        if ((n in (553,555,556) and SAMPLES[name]==624) or n==3714
                or (name=="pass" and n in (3715,3738,3739))
                or (name=="pound" and n in (3730,3977))):
            print(name,n,p['action'],p['floor'],*(f"{p[k]:.6f}" for k in ('x','y','z','speed')),
                  p['yaw'],g.read("gMarioState.slideYaw"),p['cam'],p['pushes'])
    assert observed==len(snapshots) and (not late or observed==42)
    if export:
        assert late
        with (root/("check1033-"+name+"-pads.csv")).open("x",newline="") as f:
            w=csv.writer(f,lineterminator="\n")
            w.writerow(("frames","buttons","stick_x","stick_y"))
            w.writerows(pads)
            w.writerow((10,A,0,0))
    print(name,"window prefix",shared,"additional window samples",len(snapshots),
          "Mupen matches",0 if export else len(pads))


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--export", action="store_true")
    args=ap.parse_args()
    for name in (("fly","launch") if args.export else SAMPLES):
        run(name,args.export)
