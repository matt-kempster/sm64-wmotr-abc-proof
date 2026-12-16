"""JP controller routes turning off the inner bend after the floor 982 charge."""
from itertools import product
from math import hypot
from pathlib import Path
import argparse
import runpy

HERE = Path(__file__).resolve().parent
C = runpy.run_path(str(HERE / "controls.py"))
S = C["S"]
N, ENTRY = S["N"], S["ENTRY"]
FAST = S["paths"]()["fast44"]
PADS = {
    1010: [(-128,-88), (-126,-105), (-127,-128), (-88,-127)],
    1018: [(-64,-127), (-49,-124), (-37,-127), (-24,-123), (-12,-116),
           (8,-54), (10,-37), (9,-20), (35,-74)],
    1027: [(-100,-121), (-87,-128), (-64,-115), (-55,-125), (-35,-127)],
    1031: [(-100,-121), (-87,-128), (-64,-115), (-55,-125), (-34,-116)],
    1202: [(-125,-119), (-109,-125), (-90,-125), (-70,-113)],
}


def clearance(g,held):
    for p in FAST[38:40]+[(0,-54,-125),(0,-40,-122),(8,-21,-127),(0,0,-120)]:
        S["tick"](g,p,held)
    for n in range(3629,3677):
        S["tick"](g,N,held)
        if n==3675:
            x,_,z = g.read("gMarioState.pos")
            assert x<=-78 and -272*(x+78)-287*(z+5725)>21947
    assert g.read("gMarioState.faceAngle[1]")==-8085 and not ENTRY["pushes"](g)
    X,_,Z = g.read("gMarioState.pos")
    i = (-8085 % 65536)//16
    a,b = (g.read(f"gSineTable[{k}]") for k in (i,i+1024))
    u,v = X-x+304*a,Z-z+304*b
    print("clearance",held,x,z,X,Z,u,v,19*u+20*v)
    assert X>=-78 and 19*u+20*v<=260 and -94*(X+78)-378*(Z+5725)>54305


def replay(movie, held, check):
    g, floors = S["start"](movie, held)
    for pad in FAST[:38]:
        S["tick"](g,pad,held)
    start = g.save_state()
    clearance(g,held)
    targets = {1010:3680,1018:3681,1027:3682,1031:3688,1202:3682}
    expected_turns = {1010:(1010,-30618),1018:(1018,2835),1027:(1027,27135),
                      1031:(1031,29034),1202:(0,-12228)}

    def m(k):
        return g.read("gMarioState." + k)

    for label, sticks in PADS.items():
        g.load_state(start)
        pads = [(0,*xy) for xy in sticks[:-1]] + [(8,*sticks[-1]),(0,0,-120)]
        for pad in pads:
            S["tick"](g,pad,held)
        turns = []
        near = {}
        count = 0
        for n in range(3623+len(pads),3731):
            before = m("forwardVel")
            branch = check and (n in (targets[label]-1,targets[label])
                                    or (label==1027 and n in (3672,3673,3677,3678,3689,3690,3693,3694)))
            if branch:
                cp = g.save_state()
            S["tick"](g,N,held)
            assert not ENTRY["pair"](g)
            v = m("forwardVel")
            x,y,z = m("pos")
            walls = [w["surface"]+683 for w in ENTRY["pushes"](g)]
            if before*v<0:
                turns.append((n,walls[-1],v,m("faceAngle[1]")))
            if (before*v<0 and n<=3702 and x>-2000) or (any(w in (1027,1031) for w in walls) and n<3692):
                print(label,n,walls,*m("pos"),v,m("faceAngle[1]"),*m("vel"))
            gap = hypot(x-993.00006103515625,z+5614.00048828125)
            for bound in (0,307.0458984375):
                if abs(v)>=bound and gap<near.get(bound,(1e6,))[0]:
                    near[bound] = gap,n,x,z,v,m("faceAngle[1]")
            if n==targets[label]:
                assert (walls[-1] if before*v<0 else 0,m("faceAngle[1]"))==expected_turns[label]
                assert abs(v)>300
                if label==1202:
                    assert walls==[1026,1026,1027]
            if branch:
                post = g.save_state()
                expected = C["movement"](g,floors)[:-1],walls
                for keep in ((True,False) if held else (False,)):
                    for pad in product(C["MASKS"],(-120,0,120),(-120,0,120)):
                        g.load_state(cp)
                        S["tick"](g,pad,keep)
                        actual = C["movement"](g,floors)[:-1],[w["surface"]+683 for w in ENTRY["pushes"](g)]
                        assert actual == expected,(label,n,held,keep,pad,expected,actual)
                        count += 1
                g.load_state(post)
        print("route",held,label,turns,near,count,flush=True)
        assert any(w==label for _,w,_,_ in turns)
        if label==1027:
            assert [w for _,w,_,_ in turns[:8]]==[1140,1002,1019,1198,1027,1194,1038,1189]


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--inputs",action="store_true")
    args = ap.parse_args()
    for held in (True,False):
        replay(args.movie,held,args.inputs)
