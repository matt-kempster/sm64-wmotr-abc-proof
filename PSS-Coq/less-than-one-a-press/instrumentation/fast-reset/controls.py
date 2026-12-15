"""JP controller-only inputs after the rear-wall reset on the fast 982 line."""
import argparse
from collections import Counter
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
S = runpy.run_path(str(HERE.parent/"air-1044/starts.py"))
N,E,ENTRY = (S[q] for q in ("N","E","ENTRY"))
MASKS = [(i&63) | ((i&192)<<7) for i in range(256)]
MOVE = (0,0,-120)
FIRST = (8,-128,-128)


def movement(g,floors):
    def read(k):
        return g.read("gMarioState."+k)
    return (tuple(read("pos")),tuple(read("vel")),read("forwardVel"),read("faceAngle[1]"),
            read("action"),floors.get(read("floor")),read("input")&16,
            g.read("gCameraMovementFlags")&0x2000,read("area.camera.mode"))


def replay(movie,held,sweep,alternate=False):
    g,floors = S["start"](movie,held)
    def tick(pad=N,keep=held):
        S["tick"](g,pad,keep)
    def state():
        return movement(g,floors)

    for pad in S["paths"]()["fast44"][:22]:
        tick(pad)
    tick((8,11,-39) if alternate else FIRST)
    bend = 3638 if alternate else 3637
    wall = 1139 if alternate else 1135
    assert g.read("gMarioState.actionState")==1 and g.read("gMarioState.actionArg")==0
    assert g.read("gCameraMovementFlags")&0x2000
    before = {}
    log = {}
    for n in range(3608,bend+1):
        before[n] = g.save_state()
        tick(MOVE if n==3608 else N)
        row = log[n] = state()
        assert row[4]==E["DECEL"] and row[6:]==(16,0x2000,9)
        if n<bend:
            assert row[3]==0
            if not alternate:
                assert row[0][0]==-5900.7216796875
        if n in (3608,3614,bend-1,bend):
            print("ordinary",held,n,row,flush=True)
    assert log[3614][2]==-376.783966064453125
    assert log[bend][2:4]==((352.783966064453125,6614) if alternate else (353.783966064453125,15514))
    assert ENTRY["pushes"](g)[-1]["surface"]+683==wall

    # Start pauses after movement. Resume using Start alone, never A.
    for start in range(3608,bend):
        g.load_state(before[start])
        tick((0x1000,0,-120))
        assert state()==log[start] and g.read("sCurrPlayMode")==2
        for i in range(1,18):
            tick((0x1000 if i==16 else 0,96 if i==11 else 0,-96 if i in (6,8) else 0))
            assert state()==log[start] and g.read("gMenuLineNum")==1
        assert g.read("sCurrPlayMode")==0
        for n in range(start+1,bend+1):
            tick()
            assert state()==log[n]
    print("pause",held,bend-3608,flush=True)
    if not sweep:
        return

    # Each trial starts immediately before the specified update. Test all
    # subsets of B, Z, L, R and the C buttons. Keep or release inherited A.
    counts = Counter()
    cameras = set()
    for n,cp in before.items():
        for keep in ([True,False] if held else [False]):
            for mask in MASKS:
                for x,y in [(0,0),(-128,127),(127,-128)]:
                    g.load_state(cp)
                    tick((mask,x,y),keep)
                    row = state()
                    if n==3608 and x==y==0:
                        assert row[2]==0 and row[4]==0x0c000227
                        counts["stopped"]+=1
                    else:
                        assert row==log[n],(n,keep,mask,x,y,row)
                        counts["match"]+=1
                        if n==3614:
                            cameras.add(g.read("gMarioState.area.camera.yaw"))
    print("single",held,counts,"3614 camera yaws",sorted(cameras),flush=True)

    # Combine different presses on successive updates, holding or pulsing
    # the selected buttons and alternating stick direction each update.
    runs = 0
    for keep in ([True,False] if held else [False]):
        for mask in MASKS:
            for mode in range(3):
                g.load_state(before[3608])
                for n in range(3608,bend+1):
                    phase = n%2
                    b = mask if not phase or mode==0 else (0 if mode==1 else mask^0x603f)
                    tick((b,127 if phase else -128,127 if n%4<2 else -128),keep)
                    assert state()==log[n],(n,mode,mask,keep,state())
                runs+=1
    print("sequences",held,runs,flush=True)

    # One full unbuttoned raw stick screen at the actual reset, a second
    # on the next flat update, and a third on the mouth crossing.
    if held and not alternate:
        for n in (3608,3609,3614):
            counts = Counter()
            for x in range(-128,128):
                for y in range(-128,128):
                    g.load_state(before[n])
                    tick((0,x,y))
                    row = state()
                    if n==3608 and abs(x)<8 and abs(y)<8:
                        assert row[2]==0 and row[4]==0x0c000227
                        counts["stopped"]+=1
                    else:
                        assert row==log[n],(n,x,y,row)
                        counts["match"]+=1
            print("sticks",n,counts,flush=True)


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--sweep",action="store_true")
    ap.add_argument("--alternate",action="store_true",help="test the 1139 line without the three full stick screens")
    args = ap.parse_args()
    for held in (False,True):
        replay(args.movie,held,args.sweep,args.alternate)
