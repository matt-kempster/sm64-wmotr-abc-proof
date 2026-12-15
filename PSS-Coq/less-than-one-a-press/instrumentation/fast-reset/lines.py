"""Which straight departures can controller input put on the other bend?"""
import argparse
from collections import Counter
from pathlib import Path
import runpy

R = runpy.run_path(str(Path(__file__).with_name("controls.py")))
S,E,ENTRY,N,MOVE = (R[k] for k in ("S","E","ENTRY","N","MOVE"))


def explore(movie):
    carried = None
    for held in (True,False):
        g,floors = S["start"](movie,held)
        def tick(pad=N):
            S["tick"](g,pad,held)
        def read(k):
            return g.read("gMarioState."+k)
        for pad in S["paths"]()["fast44"][:22]:
            tick(pad)
        cp = g.save_state()
        if carried is None:
            carried = {}
            stopped = 0
            for x in range(-128,128):
                for y in range(-128,128):
                    g.load_state(cp)
                    tick((8,x,y))
                    if read("action")!=0x04000440 or read("actionState")!=1:
                        stopped+=1
                        continue
                    assert read("actionArg")==0 and read("forwardVel")==-383.7839660644531
                    key = (*read("pos"),read("faceAngle[1]"),read("area.camera.yaw"))
                    carried.setdefault(key,[]).append((x,y))
            print("raw other",stopped,"representatives",len(carried),flush=True)
            assert stopped+sum(map(len,carried.values()))==65536

        count = Counter()
        weight = Counter()
        positions = {}
        east = (-10000,)
        seen = set()
        alternate = Counter()
        # Also replay every remaining stick in the groups whose representative
        # left on 1139, so the alternate result needs no grouping assumption.
        trials = [(group[0],len(group),group[1:]) for group in carried.values()]
        for stick,multiplicity,more in trials:
            sample = stick in [(11,-39),(-128,-128)]
            g.load_state(cp)
            tick((8,*stick))
            x0 = read("pos[0]")
            turns = []
            maximum = (-10000,)
            touched = set()
            for n in range(3608,3801):
                tick(MOVE if n==3608 else N)
                v = read("forwardVel")
                a = read("faceAngle[1]")
                hits = [w["surface"]+683 for w in ENTRY["pushes"](g)]
                assert not ENTRY["pair"](g),(stick,n)
                if n<=3638:
                    touched.update(hits)
                if sample and n in (3608,3614,3636,3637,3638,3683,3684):
                    print("example",held,stick,n,*read("pos"),v,a,hits)
                if read("action")!=E["DECEL"] or v==0:
                    break
                assert read("input")&16 and g.read("gCameraMovementFlags")&0x2000
                assert abs(v)==383.7839660644531-(n-3607)
                if n==3614:
                    px,py,pz = read("pos")
                    assert -6869<=px<=-5845 and pz<=4067 and py>-4600
                if (v>0)!=(len(turns)%2==1):
                    turns.append((n,hits[-1],a))
                if not turns:
                    assert a==0
                if n<=3684:
                    maximum=max(maximum,(read("pos[0]"),n,v,stick))
            if turns:
                branch = turns[0]
                assert branch in ((3637,1135,15514),(3638,1139,6614))
                if not multiplicity:
                    assert branch[1]==1139
                if branch[1]==1139:
                    trials.extend((other,0,[]) for other in more)
                    alternate[(1135 in touched,1136 in touched)]+=1
                    east = max(east,maximum)
                    seen.add(tuple(t for t in turns if t[0]<=3684))
            else:
                assert n==3614 and v==0 and multiplicity
                branch = (n,0,a)
            if multiplicity:
                count[branch]+=1
                weight[branch]+=multiplicity
                positions.setdefault(branch,[]).append(x0)
        assert sum(alternate.values())==weight[3638,1139,6614]==242
        print("1139 contacts with 1135 and 1136",alternate)
        print("held",held,count,"weighted",weight)
        for k,q in positions.items():
            print(k,len(set(q)),min(q),max(q))
        print("1139 farthest X",east,"variants",len(seen),"turns",min(seen),flush=True)


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    explore(ap.parse_args().movie)
