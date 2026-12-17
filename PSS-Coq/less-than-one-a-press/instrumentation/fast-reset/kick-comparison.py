"""Export two inherited-A controller replays differing only in B on 3608."""
import argparse
import csv
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
S = runpy.run_path(str(HERE.parent/"air-1044/starts.py"))
E, A = S["E"], S["A"]


def inputs(movie, kick):
    yield from E["inputs"](E["pads"](movie)[:3584],True)
    for n,pad in enumerate(S["paths"]()["fast44"][:22],3585):
        yield n,(pad[0]|A,*pad[1:])
    yield 3607,(A,8,-56)
    for n in range(3608,3731):
        b = 8 if n in (3608,3622) else 0
        if n==3608 and kick:
            b |= 0x4000
        y = 127 if n<=3618 or n==3622 else -120 if n==3623 else 0
        yield n,(A|b,0,y)


def replay(movie,out,kick):
    name = "kick" if kick else "plain"
    g = E["STAGE"]["enter_slide"](True)
    r = lambda field:g.read("gMarioState."+field)
    states = {}
    with (out/(name+".csv")).open("w",newline="") as pads,(out/(name+".trace.csv")).open("w",newline="") as states_csv:
        p = csv.writer(pads,lineterminator="\n")
        s = csv.writer(states_csv,lineterminator="\n")
        p.writerow(["frames","buttons","stick_x","stick_y"])
        s.writerow(["sample","buttons","stick_x","stick_y","action","speed","x","y","z","floor_y","face_yaw","input","camera_request","vy"])
        for n,pad in inputs(movie,kick):
            E["advance"](g,True,pad)
            row = [n,*pad,f"{r('action'):08x}",r("forwardVel"),*r("pos"),r("floorHeight"),r("faceAngle[1]"),r("input"),int(bool(g.read("gCameraMovementFlags")&8192)),r("vel[1]")]
            states[n] = row
            s.writerow(row)
            p.writerow([1,*pad])
            if n in (3584,3607,3608,3609,3618,3621,3622,3623,3629,3679,3700):
                print(name,n,row[4:6],row[10:])
    assert list(states)==list(range(34,3731))
    return states


def isolate_c_up(movie):
    """Omit the first C-up tap, keeping the second tap on 3622."""
    g,_ = S["start"](movie,True)
    for pad in S["paths"]()["fast44"][:22]:
        S["tick"](g,pad,True)
    S["tick"](g,(0,8,-56),True)
    cp = g.save_state()
    r = lambda k:g.read("gMarioState."+k)
    for buttons in (0,0x4000):
        g.load_state(cp)
        for n in range(3608,3630):
            b = buttons if n==3608 else 8 if n==3622 else 0
            y = 127 if n<=3618 or n==3622 else -120 if n==3623 else 0
            S["tick"](g,(b,0,y),True)
            if n==3608:
                assert not g.read("gCameraMovementFlags")&8192
                assert r("action")== (0x018008ac if buttons else 0x04000440)
            if n==3618:
                if buttons:
                    assert r("action")==0x04000471 and r("pos[0]")==-5770.9111328125
                    assert r("forwardVel")==-374.430999755859375
                else:
                    assert r("action")==0x0100088c and abs(r("forwardVel"))<8
            if n in (3608,3618,3622,3629):
                print("omit first C-up",buttons,n,r("pos"),r("forwardVel"),hex(r("action")))


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("out",type=Path)
    args = ap.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    k,p = [replay(args.movie,args.out,v) for v in (True,False)]
    assert all(k[n][2:4]==p[n][2:4] and k[n][1]^p[n][1]==(0x4000 if n==3608 else 0) for n in k)
    assert all(k[n]==p[n] for n in range(34,3608))
    assert k[3608][4]=="018008ac" and k[3609][12]==0
    assert k[3618][5]==k[3621][5]==-374.431060791015625
    assert k[3622][4:6]==["04000440",-373.3310546875]
    assert p[3614][5]==-376.6839599609375 and p[3615][5]==0
    assert p[3616][4]=="0c000227" and all(p[n][5]==0 for n in range(3616,3712))
    assert p[3609][12]==1 and p[3609][11]&16 and not k[3609][11]&16
    assert k[3618][6]==-5771.2041015625
    isolate_c_up(args.movie)
