"""JP comparison from controller positions on 1186.

The controller prefixes are starts 16446 and 40626 in air-1044/starts.py.
Only signed speed and facing may be supplied, once, after the turn on 1186.
The lower-speed example includes an adjacent binary32 test at the same yaw.
"""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
B = runpy.run_path(str(HERE / "band.py"))
S, E, N, ENTRY = (B[k] for k in ("S", "E", "N", "ENTRY"))
# Prefix, changed sample and stick, C-up stick, 1186 sample, natural
# speed and yaw, then supplied speed and yaw.
CASES = {
    16446: ("short", 3602, (25,93), (-33,-79), 3697, 286.35333251953125, -13702,
            318.76031494140625, -20422),
    40626: ("side", 3621, (-59,104), (-46,-119), 3696, 292.88385009765625, -13762,
            320.18572998046875, -20581),
}
STICKS = {
    16446: [
        (-22,108), (55,95), (28,106), (110,-1), (110,3), (109,15),
        (106,28), (107,-25), (91,62), (94,57), (-5,110), (-57,94),
        (-50,98), (-79,76), (-79,77), (-92,61), (-102,41), (-100,47),
        (-105,34), (-105,32), (-102,40), (-105,34), (-76,80), (-70,85),
        (-72,83), (-72,83), (-69,86), (-72,83), (-75,80), (-75,81),
        (-80,75), (-82,73), (-87,67), (-85,70), (-96,53), (-93,59),
        (-84,71), (-83,72), (-102,41), (-49,-98), (-55,-95), (-51,-98),
        (-53,-96), (-51,-98), (-44,-101), (-83,-72), (-90,-63), (-89,-65),
        (-73,-83), (-77,-78), (-84,-71), (-86,-69), (-84,-71), (-81,-74),
        (-83,-72), (-84,-71), (-85,-70), (-86,-69),
    ],
    40626: [
        (95,55), (84,71), (-32,105), (110,0), (110,4), (109,16),
        (106,29), (107,-24), (90,63), (93,58), (-6,110), (-58,93),
        (-51,98), (-80,75), (-80,76), (-92,60), (-102,40), (-100,46),
        (-105,33), (-106,31), (-103,39), (-105,33), (-76,79), (-71,84),
        (-73,82), (-73,82), (-69,85), (-73,82), (-76,79), (-75,80),
        (-80,75), (-83,73), (-87,67), (-85,69), (-95,56), (-90,63),
        (-81,74), (-81,74), (-101,43), (-51,-98), (-56,-95), (-51,-97),
        (-53,-96), (-51,-97), (-44,-101), (-83,-72), (-90,-64), (-89,-64),
        (-73,-83), (-77,-78), (-83,-72), (-85,-70), (-83,-72), (-80,-75),
        (-82,-73), (-83,-72), (-84,-71), (-85,-70),
    ],
}


def verify(movie, held):
    g, floors = S["start"](movie, held)
    finish = B["box_check"](g)
    base = g.save_state()

    def read(k):
        return g.read("gMarioState."+k)

    def tick(p=N):
        S["tick"](g, p, held)

    def log(n):
        walls = [p["surface"]+683 for p in ENTRY["pushes"](g)]
        print(n, *read("pos"), read("forwardVel"), read("faceAngle[1]"),
              floors.get(read("floor"), -1), hex(read("action")), walls)
        return walls

    for i,(name,k,stick,cam,end,s,a,speed,yaw) in CASES.items():
        print("Start", i, "inherited A", held)
        g.load_state(base)
        pads = S["paths"]()[name].copy()
        pads[k-3585] = (pads[k-3585][0],*stick)
        assert pads[-2][0]==8
        pads[-2] = (8,*cam)
        for n in range(3585,end+1):
            tick(pads[n-3585] if n-3585<len(pads) else N)
        walls = log(end)
        assert walls==([1187,1186] if i==16446 else [1186,1186])
        assert read("forwardVel")==s and read("faceAngle[1]")==a
        assert read("action")==E["DECEL"]
        point = g.save_state()
        variants = [("unchanged",s,a), ("speed",speed,a), ("yaw",s,yaw),
                    ("original motion",B["SPEED"],B["YAW"])]
        if i==16446:
            variants.append(("one float lower",speed-1/32768,yaw))
        for label,v,h in variants+[("both",speed,yaw)]:
            print(label, v, h)
            g.load_state(point)
            if v!=s:
                g.write("gMarioState.forwardVel",v)
            if h!=a:
                g.write("gMarioState.faceAngle[1]",h)
            for j in range(1,11):
                tick()
                if label=="both" and j in (3,6):
                    assert log(end+j)[-1]==(1041 if j==3 else 1189)
                assert ENTRY["pair"](g)==(label=="both" and j==10)
            log(end+10)
        # Inspect the rail transition, then replay the complete suffix.
        pair = g.save_state()
        for j in range(1,4):
            tick((0,*STICKS[i][j-1]))
            log(end+10+j)
            if j==2:
                assert read("action")==E["LAND"] and floors[read("floor")]==1033
        assert read("action")==0x300088e
        g.load_state(pair)
        events = finish(floors, STICKS[i], held)
        print(i, events)
        assert events==(("land","break","child","pickup") if held else ("land",))


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    args = parser.parse_args()
    for held in (True, False):
        verify(args.movie, held)
