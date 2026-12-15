"""At the reached 30480 position, can changing only facing give the quick approach?"""
import argparse
from collections import Counter
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
V = runpy.run_path(str(HERE/"arrivals.py"))
S,E,ENTRY,N = (V[k] for k in ("S","E","ENTRY","N"))


def sweep(movie):
    g,floors = S["start"](movie,True)
    read = lambda k:g.read("gMarioState."+k)
    pads = V["pads_for"](30480)
    for n in range(3585,3696):
        S["tick"](g,pads[n-3585] if n-3585<len(pads) else N)
    assert read("forwardVel")==-293.6604919433594 and read("faceAngle[1]")==-11479
    assert floors[read("floor")]==1508 and read("action")==E["DECEL"]
    point = g.save_state()
    for vary,values in (("yaw",range(-32768,32768)),("speed",range(250*128,401*128+1))):
        counts = Counter()
        for v in values:
            g.load_state(point)
            if vary=="yaw":
                g.write("gMarioState.faceAngle[1]",v)
            else:
                g.write("gMarioState.forwardVel",-v/128)
            S["tick"](g)
            if read("forwardVel")<=0 or read("action")!=E["DECEL"]:
                continue
            walls = [w["surface"]+683 for w in ENTRY["pushes"](g)]
            if not walls or walls[-1] not in (1190,1189):
                continue
            counts["turn"]+=1
            if 1190 in walls:
                counts["touch1190"]+=1
            for j in range(1,7):
                S["tick"](g)
                if read("action")!=E["DECEL"]:
                    counts["exit"]+=1
                    if ENTRY["pair"](g):
                        counts["pair"]+=1
                        print(vary,v,j,read("pos"),read("forwardVel"),flush=True)
                    break
        print(vary,len(values),counts,flush=True)
        assert counts=={"turn":15888,"touch1190":10128} if vary=="yaw" else (
            counts=={"turn":19329,"touch1190":13465})


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    sweep(ap.parse_args().movie)
