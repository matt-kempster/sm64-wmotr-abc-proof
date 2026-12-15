"""JP replay via 1041 from an earlier controller position.

Only the 'both' comparison supplies speed and yaw together after 3680.
This tests the lower endpoint motion at a different position and time.
The controller-only run is the 'unchanged' comparison.
"""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
S = runpy.run_path(str(HERE.parent / "air-1044/starts.py"))
E, ENTRY, N = S["E"], S["ENTRY"], S["N"]
SPEED, YAW = 318.6961669921875, -20519
STICKS = [
    (33,105), (-29,106), (21,-108), (110,9), (109,13), (107,25),
    (103,38), (109,-15), (85,70), (88,66), (-15,109), (-66,88),
    (-59,93), (-86,68), (-86,69), (-97,52), (-105,32), (-100,46),
    (-105,34), (-106,31), (-103,39), (-105,33), (-76,79), (-71,84),
    (-73,82), (-73,82), (-69,86), (-73,82), (-76,80), (-75,80),
    (-80,75), (-83,73), (-87,67), (-85,70), (-96,53), (-92,60),
    (-83,73), (-82,73), (-102,42), (-50,-98), (-56,-95), (-51,-97),
    (-53,-96), (-51,-98), (-44,-101), (-83,-72), (-90,-64), (-89,-65),
    (-73,-83), (-77,-78), (-83,-72), (-85,-70), (-83,-72), (-81,-75),
    (-83,-73), (-84,-71), (-84,-71), (-85,-69),
]


def verify(movie, held):
    g, floors = S["start"](movie, held)
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior")==g.address("bhvExclamationBox")
            and g.read(p+".oPosX")==-6385 and g.read(p+".oPosZ")==5770]
    star = g.address("bhvSpawnedStar")

    def read(k):
        return g.read("gMarioState."+k)

    def step(p=N):
        S["tick"](g, p, held)

    def record(n):
        walls = [e["surface"]+683 for e in ENTRY["pushes"](g)]
        print(n, *read("pos"), read("forwardVel"), read("faceAngle[1]"),
              floors.get(read("floor"), -1), hex(read("action")), walls)
        return walls

    # Start 1961 in the seeded air-1044 sample.
    pads = S["paths"]()["via1136"].copy()
    pads[17] = (pads[17][0], -61, 126)
    pads[-2] = (8, 62, -78)
    assert len(pads) == 29
    print("Inherited A", held)
    for n in range(3585, 3681):
        step(pads[n-3585] if n-3585 < len(pads) else N)
        if n in (3613, 3678, 3680):
            record(n)
    assert read("pos")==[1825.4600830078125, -2202.131103515625, -4886.7060546875]
    assert read("forwardVel")==304.62518310546875 and read("faceAngle[1]")==-4196
    assert floors[read("floor")]==1499 and read("action")==E["DECEL"]
    base = g.save_state()
    for variant in ("unchanged", "speed", "yaw", "both"):
        print(variant)
        g.load_state(base)
        if variant in ("speed", "both"):
            g.write("gMarioState.forwardVel", SPEED)
        if variant in ("yaw", "both"):
            g.write("gMarioState.faceAngle[1]", YAW)
        for n in range(3681, 3690):
            step()
            walls = record(n)
            assert ENTRY["pair"](g)==(variant=="both" and n==3689)
            if variant=="both":
                assert walls=={3682:[1041]*4, 3685:[1189,1190,1189], 3689:[903,1034]}.get(n, [])
                if n==3684:
                    assert read("pos")==[1769.925537109375, -2263.659912109375, -5624.04150390625]
                    assert read("forwardVel")==-314.6961669921875 and read("faceAngle[1]")==-7505
    assert read("action")==E["AIR"] and len(STICKS)==58
    child, events = None, {}
    for j in range(1, 174):
        step((0,*STICKS[j-1]) if j<=58 else (0x2000,0,0) if j==59 else N)
        n = 3689+j
        if j in (1, 2, 3, 38, 58, 59, 61, 70, 173):
            record(n)
        if j==2:
            assert read("action")==E["LAND"] and floors[read("floor")]==1033
        if j==3:
            assert read("action")==0x300088e
        if g.read(box+".oAction")==3:
            events.setdefault("break", n)
        if "break" in events and child is None:
            kids = [g.address(p) for p in pool if g.read(p+".behavior")==star
                    and g.read(p+".parentObj")==g.address(box)]
            if kids:
                child, = kids
                events["spawn"] = n
        if child is not None and read("usedObj")==child and read("action")==0x1904:
            events.setdefault("pickup", n)
    print(events)
    assert events==({"break":3750, "spawn":3759, "pickup":3862} if held else {})


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    args = parser.parse_args()
    for held in (True, False):
        verify(args.movie, held)
