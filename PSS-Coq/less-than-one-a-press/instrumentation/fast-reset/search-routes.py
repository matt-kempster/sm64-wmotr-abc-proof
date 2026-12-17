"""JP validation of three search results from the 5057-1130 checkpoint.

Run with the Wafel Python and the local floor 982 movie. All tests supply
+1130 after sample 3629 and the candidate yaw after 3671. All subsequent
samples use a centered stick, with A held from before entry or up throughout.
No position or speed changes. The second heading replaces the 3674 change
in the prepared pickup. Follow all three branches through 3705.

nim identified T11 and Kieran made the reference recordings.
"""
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
C = runpy.run_path(str(HERE/"search-checkpoints.py"))
S, CENTER = C["S"], C["CENTER"]
# The first two results tie in position at 3678. Track them separately.
THREE_TURNS = [(3672,1191),(3675,1037),(3678,1189),(3681,1041),(3684,1187),
               (3687,1044),(3690,1183),(3693,1048),(3696,890)]
CASES = {
    -6817: (
        3678, (1899.3504638671875,-2252.885498046875,-5802.13818359375,
               312.78070068359375,-8895,1507),THREE_TURNS),
    -6829: (
        3678, (1899.3504638671875,-2252.885498046875,-5802.13818359375,
               312.78070068359375,-8883,1507),THREE_TURNS),
    -14769: (
        3684, (1736.338134765625,-2269.513671875,-6078.2861328125,
               306.78070068359375,-13765,1507),
        [(3672,1190),(3675,1037),(3678,1189),(3681,1042),(3684,1190),
         (3696,1201),(3700,1015),(3704,1205)]),
}


def replay(movie,held):
    g,surfaces = S["start"](movie,held)
    path = S["paths"]()["fast44"][:22]+[(8,11,-47),(0,0,-120)]
    path[3602-3585] = (0,-25,-121)

    def read(key):
        return g.read("gMarioState."+key)

    def state():
        return (*read("pos"),read("forwardVel"),read("faceAngle[1]"),surfaces[read("floor")])

    for t in range(3585,3672):
        S["tick"](g,path[t-3585] if t<=3608 else CENTER,held)
        if t==3629:
            assert read("faceAngle[1]")==0
            g.write("gMarioState.faceAngle[1]",1130)
    cases = json.loads(C["OUTPUT"].read_text(encoding="utf8"))["cases"]
    start = next(c["end"] for c in cases if c["name"]=="5057-1130")
    assert start["sample"]==3671
    assert state()==tuple(start[k] for k in ("x","y","z","speed","yaw","floor"))
    cp = g.save_state()
    results = {}
    for heading,(end,expected,sequence) in CASES.items():
        g.load_state(cp)
        g.write("gMarioState.faceAngle[1]",heading)
        turns = []
        for t in range(3672,3706):
            speed = read("forwardVel")
            S["tick"](g,CENTER,held)
            pushes = tuple(e["surface"]+683 for e in S["ENTRY"]["pushes"](g))
            turn = None
            if speed*read("forwardVel")<0:
                turn = surfaces[read("wall")]
                assert turn in pushes
                turns.append((t,turn))
            action = read("action")
            current = state()
            results[heading,t] = (current,action,pushes,turn)
            assert 903 not in pushes
            assert action==S["E"]["AIR" if end==3678 and t>=3700 else "DECEL"]
            if t==end:
                assert current==expected,(heading,t,current,expected)
            if held and (pushes or t in (3695,3700,3705)):
                print(heading,t,*current,hex(action),"turn",turn,"pushes",pushes)
        assert turns==sequence,(heading,turns)
    # The two near-position preparations first differ in XYZ after 1041.
    assert next(t for t in range(3672,3706) if
                results[-6817,t][0][:3]!=results[-6829,t][0][:3])==3682
    return results


if __name__=="__main__":
    movie = Path(sys.argv[1])
    records = replay(movie,True)
    assert records==replay(movie,False)
    print("Both JP histories match on",len(records),"updates across three supplied headings.")
