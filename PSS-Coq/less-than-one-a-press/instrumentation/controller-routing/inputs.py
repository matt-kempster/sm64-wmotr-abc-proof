"""Controller-only JP checks for the rear reset, steering and speed arithmetic."""
import argparse
from collections import Counter
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
S = runpy.run_path(str(HERE.parent/"air-1044/starts.py"))
N, E, ENTRY = (S[k] for k in ("N", "E", "ENTRY"))


def controls():
    paths = S["paths"]()
    paths["turn"] = ENTRY["controls"](HERE.parent/"incoming-1189/inputs.csv",3585)["turn"]
    paths["dash"] = runpy.run_path(str(HERE.parent/"pre-1186-890/verify.py"))["controls"]()["dash"]
    paths["even"] = paths["turn"].copy()
    paths["even"][17:19] = [(0,-75,-74),(0,11,-98)]
    paths["odd"] = paths["inner"].copy()
    paths["odd"][17:19] = [(0,11,-33),(0,113,18)]
    paths["fraction"] = paths["via1139"].copy()
    paths["fraction"][18] = (0,1,15)
    paths["fraction"][-2] = (8,-36,-33)
    for name,key in (("right",1),("left",2)):
        paths[name] = paths["odd"].copy()
        paths[name][19] = (key,*paths[name][19][1:])
    return paths


def replay(movie,held,sweep):
    g,floors = S["start"](movie,held)
    base = g.save_state()
    paths = controls()

    def read(k):
        return g.read("gMarioState."+k)

    def tick(pad):
        S["tick"](g,pad,held)

    def state():
        return (tuple(read("pos")),read("forwardVel"),read("faceAngle[1]"),
                read("action"),floors.get(read("floor")),tuple(read("vel")))

    start_yaw = {"odd":-7059, "right":-6474, "left":-7427}
    for name,n in [("turn",3670),("even",3670),("dash",3667),("odd",3666),("right",3666),("left",3666),("fraction",3668)]:
        g.load_state(base)
        pads = paths[name]
        for j in range(3585,n+1):
            pad = pads[j-3585] if j-3585<len(pads) else N
            before = read("forwardVel")
            heading = read("faceAngle[1]")
            if name=="odd" and j==3626:
                angle_point = g.save_state()
            if name=="even" and j==3607:
                rear = g.save_state()
            if name=="even" and j==3653:
                late = g.save_state()
            tick(pad)
            if j in (3607,3608,3614,3626,3627,3637,3652,n):
                print(held,name,j,*state()[:-1],read("actionState"),read("actionArg"))
            if name=="even" and j==3653:
                expected = state()
            if j==3583+len(pads):
                assert pad[0]&8
                assert read("actionState")==int(name not in start_yaw)
                if name not in start_yaw:
                    assert read("actionArg")==0
            if j>=3584+len(pads):
                assert read("action")==E["DECEL"] and read("input")&0x10
                assert abs(read("forwardVel"))==abs(before)-1
                if j==3584+len(pads):
                    assert read("faceAngle[1]")==start_yaw.get(name,0)
                else:
                    assert (heading-read("faceAngle[1]"))%2==0
                assert not ENTRY["pair"](g)
        if name in start_yaw:
            assert read("forwardVel")==(-1 if name=="right" else 1)*319.6961669921875
            assert read("faceAngle[1]")=={"odd":3111, "right":-15492, "left":3479}[name]
        if name in ("odd","fraction"):
            assert read("forwardVel")==319.6961669921875
            assert read("faceAngle[1]")==(3111 if name=="odd" else 21564)
        if name in ("even","turn"):
            assert read("faceAngle[1]")==-24158
    if not sweep:
        return
    # Keep the 3608 stick, retime no other input and preserve the initial A bit.
    counts = Counter()
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(rear)
            tick((8,x,y))
            sidle = read("actionState")==1
            tick(paths["even"][23])
            counts[(sidle,read("action"),read("forwardVel"),read("faceAngle[1]"))]+=1
    print("rear",len(counts),counts.most_common(6),flush=True)
    assert counts=={(True,E["DECEL"],-376.2113037109375,0):65311,
                    (False,0x0c000227,0.0,-32768):225}
    # Alternatives at the first input after the turn on 1008.
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(late)
            tick((0,x,y))
            assert state()==expected and read("input")&0x10
    print("late",65536,"identical",flush=True)
    # Test every raw stick at 3626 from one saved controller history.
    # Continue one representative per yaw. This is a finite search, not
    # a proof of equivalence for unsampled later camera or action histories.
    reps = {}
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(angle_point)
            tick((8,x,y))
            if read("action")==0x4000440 and read("forwardVel")==-359.6961669921875:
                reps.setdefault(read("faceAngle[1]"),(8,x,y))
    arrivals = []
    for yaw,pad in reps.items():
        g.load_state(angle_point)
        tick(pad)
        tick(paths["odd"][-1])
        if read("action")!=E["DECEL"] or read("faceAngle[1]")!=yaw:
            continue
        for _ in range(39):
            tick(N)
            if read("action")!=E["DECEL"]:
                break
        if read("forwardVel")==319.6961669921875 and read("action")==E["DECEL"]:
            x,_,z = read("pos")
            a = read("faceAngle[1]")
            dist = ((x-2201.919921875)**2+(z+4782.69970703125)**2)**.5
            diff = abs((a+20519+32768)%65536-32768)
            arrivals.append((diff,dist,pad,yaw,a,x,z))
    print("directions",len(reps),min(reps),max(reps),len(arrivals),min(arrivals),
          min(arrivals,key=lambda row:row[1]),flush=True)


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--sweep",action="store_true")
    args = ap.parse_args()
    for held in (True,False):
        replay(args.movie,held,args.sweep and held)
