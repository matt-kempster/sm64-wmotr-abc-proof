"""Two 3625 inputs with matching motion give different C-up outcomes in JP."""
import argparse
from pathlib import Path
import runpy

R = runpy.run_path(str(Path(__file__).with_name("walk.py")))
S, E, ENTRY, N = (R[k] for k in ("S","E","ENTRY","N"))


def run(movie,held):
    g,floors = S["start"](movie,held)
    fast = S["paths"]()["fast44"]
    read = lambda k:g.read("gMarioState."+k)
    tick = lambda p=N:S["tick"](g,p,held)
    for pad in fast[:40]:
        tick(pad)
    cp = g.save_state()
    matched = []
    for through,stick in [(False,(-128,-128)),(True,(-35,47))]:
        g.load_state(cp)
        for n in range(3625,3701):
            pad = {3625:(0,*stick),3626:(8,-34,-128),3627:(0,0,-120)}.get(n,N)
            tick(pad)
            assert not ENTRY["pair"](g)
            v = read("forwardVel")
            h = read("faceAngle[1]")
            cam = read("area.camera.yaw")
            floor = floors[read("floor")]
            walls = [w["surface"]+683 for w in ENTRY["pushes"](g)]
            if n<=3627 or n in (3634,3690,3693,3695,3696,3699):
                print(held,stick,n,*read("pos"),v,h,cam,floor,walls)
            if n==3625:
                matched.append((*read("pos"),*read("vel"),v,h,floor,read("action"),
                                read("actionState"),read("actionArg")))
                assert h==-6144 and cam==(-3150 if through else -1574)
            if n==3626:
                assert h==(-5503 if through else -4096)
                assert walls[-1]==(773 if through else 698)
            if n==3627:
                assert v==-361.88385009765625 and h==(-5503 if through else -32768)
            if not through and n==3634:
                assert v==0
                break
            if n==3695:
                assert v==-293.88385009765625 and h==-11489 and floor==1508
            if n in (3690,3693,3696,3699):
                assert walls[-1]=={3690:1190,3693:1042,3696:1189,3699:1041}[n]
    assert matched[0]==matched[1]


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    args = ap.parse_args()
    for held in (True,False):
        run(args.movie,held)
