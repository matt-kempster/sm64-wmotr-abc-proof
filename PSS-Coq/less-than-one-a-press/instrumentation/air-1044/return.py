"""Two controller-only freefalls near the upper rail and near nim's T11.

Use Wafel JP Python, from the workspace root. The optional --sweep tries
every stick pair on the first airborne input with A inherited. No movement
state is supplied. This is a finite gameplay check outside Rocq.
"""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ENTRY = runpy.run_path(str(HERE.parent / "sequence-entry/verify.py"))
E = ENTRY["EAST"]
A, AIR, DECEL = E["A"], E["AIR"], E["DECEL"]
B, Z = 0x4000, 0x2000
ROUTES = {
    "rail": (3711, (-15,-96), (-29,-120), (-32,-67),
             [2325.824462890625,-1940.01123046875,-2760.490966796875],
             277.88385009765625, 24401, [1185,1048,881]),
    "corner": (3714, (71,-72), (35,21), (-24,-73),
               [935.07568359375,-2368.621337890625,-5588.26806640625],
               272.60260009765625, -12116, [1190,1037,1190]),
}


def replay(movie, held, sweep=False):
    game = E["STAGE"]["enter_slide"](held)
    floors = {game.address(f"sSurfacePool[{i}]"): 683+i+sum(i>=n for n in (968,970,972,974,1094))
              for i in range(1126)}
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if game.read(p+".behavior")==game.address("bhvExclamationBox")
            and game.read(p+".oPosX")==-6385 and game.read(p+".oPosZ")==5770]

    def read(k):
        return game.read("gMarioState."+k)

    def step(b=0,x=0,y=0):
        assert not b&A
        E["advance"](game,held,(b | (A if held else 0), x,y))
        w = [ev["surface"]+683 for ev in ENTRY["pushes"](game) if ev["surface"]<968]
        if 903 in w:
            assert not ENTRY["pair"](game)
        assert game.read(box+".oAction")==2
        return w

    def record(w):
        return (hex(read("action")), *read("pos"), *read("vel"), read("forwardVel"),
                read("faceAngle[1]"), floors.get(read("floor"),-1), tuple(w))

    for n,pad in E["inputs"](E["pads"](movie)[:3584],held):
        E["advance"](game,held,pad)
    assert n==3584 and read("forwardVel")==E["PEAK"]
    base = game.save_state()
    trace = []
    for name,(last,a,b,c,point,speed,yaw,prev) in ROUTES.items():
        game.load_state(base)
        controls = ENTRY["controls"](HERE.parent/"into-1042/inputs.csv",3585)["fast42"]
        controls[17:19] = [(0,*a),(0,*b)]
        controls[41] = (8,*c)
        turns = []
        for n in range(3585,last+1):
            old = read("forwardVel")
            walls = step(*(controls[n-3585] if n-3585<len(controls) else (0,0,0)))
            trace.append(record(walls))
            if n>=3627 and n<last:
                assert read("action")==DECEL
            if old*read("forwardVel")<0 and walls:
                turns.append(walls[-1])
        print(name,"held",held,last,trace[-1],turns)
        assert turns[-3:]==prev and read("pos")==point and read("action")==AIR
        assert read("forwardVel")==speed and read("faceAngle[1]")==yaw
        assert trace[-1][-2]==1653
        cp = game.save_state()
        for button in (0,B,Z,B|Z):
            game.load_state(cp)
            for j in range(1,33):
                walls = step(button if j==1 else 0)
                trace.append(record(walls))
                if j in (1,16,24,32):
                    print(name,button,last+j,trace[-1])
                if name=="rail":
                    assert 1044 not in walls and trace[-1][-2]!=888
                if name=="corner" and button==0 and j==1:
                    assert walls==[903] and read("action")==AIR
                if name=="corner" and button==Z and j==16:
                    assert trace[-1][-2]==1033 and read("action")==0x80023c and read("forwardVel")==0
        if held:
            sticks = range(-128,128) if sweep else (-128,-96,-64,-32,0,32,64,96,127)
            for button in (0,B,Z,B|Z):
                outcomes = Counter()
                lo,hi = 8192,-8192
                for x,y in product(sticks,repeat=2):
                    game.load_state(cp)
                    walls = step(button,x,y)
                    px = read("pos[0]")
                    lo,hi = min(lo,px),max(hi,px)
                    outcomes[hex(read("action")),floors.get(read("floor"),-1),tuple(walls)]+=1
                print("first poll",name,button,lo,hi,outcomes)
    return trace


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    parser.add_argument("--sweep",action="store_true")
    args = parser.parse_args()
    up = replay(args.movie,False)
    held = replay(args.movie,True,args.sweep)
    assert up==held
    print(len(held),"post-charge samples per A history")
