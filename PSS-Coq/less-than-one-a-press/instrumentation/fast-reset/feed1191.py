"""JP comparisons with supplied starts before 1191 or the direct 1189 exit.

Use Kieran's opening and the ordinary PSS window warp. nim found T11.
All in-level changes are explicit in prepare(). No new A press occurs.
See feed1191.md for the limits of the comparison.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from struct import pack, unpack
import sys
import csv

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fast1001 import controls, _driver, tick, CENTER, observe

TARGET = 316.6427001953125
DIRECT = (1050, 890, 1048, 1183, 1044, 1186, 1041, 1189)
REPEAT = (890, 1050, 890, 1048, 1183, 1049, 1186, 1041, 1189, 1037, 1191, 1037, 1190, 1037)
OTHER = (1188, 1042, 1191, 1037, 1190, 1037)

# Last sample before the first turn, supplied X Y Z, floor and facing.
# Also specify the wall sequence and the expected X at the last 1037.
REPEATS = [
    (3640, 1890, -1947.63574, -2831, 1584, -13810, REPEAT, 1069.60828),
    (3658, 2121, -2152.97974, -4486, 1621, -12366, REPEAT[-8:], 1070.07935),
    (3664, 1841, -2249.29248, -5515, 1508, -14978, OTHER, 1096.25073),
    (3633, 1882, -1940.11096, -2761, 1541, -13810, REPEAT, 1068.20239),
    (3651, 2226, -2147.75464, -4455, 1621, -12366, REPEAT[-8:], 1068.33606),
    (3657, 1789, -2252.02661, -5483, 1508, -14978, OTHER, 1095.23669),
]
EXITS = [
    (3652, 1666, -1944.5011, -2805, 1541, -19904),
    (3655, 2050, -1986.79443, -3143, 1583, -12742),
    (3658, 1720, -2029.47009, -3483, 1584, -20026),
    (3661, 1921, -2071.81738, -3826, 1583, -12620),
    (3664, 1530, -2116.16992, -4165, 1518, -20148),
    (3667, 1957, -2167.04224, -4584, 1621, -11420),
]

# Fixed controller tails from 3679, selected to compensate for camera yaw.
STICKS = {
    3652: [
        (0,-106), (-20,-105), (-67,85), (-101,38), (-90,60), (-88,63),
        (-83,70), (-21,105), (-81,73), (-58,91), (-105,18), (-105,-22),
        (-106,15), (-106,0), (-104,25), (-105,18), (-105,21), (-98,45),
        (-103,29), (-102,35), (-101,39), (-101,36), (-77,77), (-69,84),
        (-69,84), (-73,81), (-69,84), (-73,81), (-77,77), (-73,81),
        (-81,73), (-81,73), (-87,65), (-84,69), (-93,56), (-90,60),
    ],
    3655: [
        (8,-106), (-18,-105), (-69,84), (-102,35), (-91,58), (-89,61),
        (-84,68), (-23,105), (-82,71), (-60,90), (-105,16), (-104,-24),
        (-106,13), (-106,-9), (-105,23), (-106,15), (-105,19), (-99,43),
        (-104,27), (-102,35), (-101,39), (-101,36), (-77,77), (-69,84),
        (-69,84), (-73,81), (-69,84), (-73,81), (-77,77), (-73,81),
        (-81,73), (-81,73), (-87,65), (-84,69), (-93,56), (-90,60),
    ],
    3658: [
        (16,-106), (-10,-106), (-74,79), (-104,28), (-95,52), (-93,55),
        (-89,62), (-30,103), (-87,65), (-66,86), (-106,9), (-103,-31),
        (-106,0), (-105,-16), (-106,15), (-106,8), (-106,12), (-101,36),
        (-105,19), (-104,28), (-101,37), (-101,36), (-77,77), (-69,84),
        (-69,84), (-73,81), (-69,84), (-73,81), (-77,77), (-73,81),
        (-81,73), (-81,73), (-87,65), (-83,69), (-92,56), (-90,61),
    ],
    3661: [
        (31,-103), (17,-105), (-85,68), (-106,13), (-101,38), (-100,41),
        (-96,49), (-45,98), (-95,52), (-78,76), (-105,-18), (-98,-45),
        (-105,-22), (-103,-31), (-106,-12), (-105,-19), (-106,-15), (-105,21),
        (-106,-8), (-106,13), (-105,22), (-104,25), (-81,72), (-69,83),
        (-69,84), (-73,81), (-69,84), (-73,81), (-77,77), (-73,81),
        (-81,73), (-81,73), (-87,65), (-84,69), (-93,56), (-90,60),
    ],
    3664: [
        (47,-97), (33,-102), (-94,54), (-106,-15), (-105,22), (-104,25),
        (-102,34), (-60,90), (-101,37), (-88,63), (-102,-35), (-90,-60),
        (-101,-38), (-97,-47), (-103,-28), (-102,-35), (-103,-32), (-106,-8),
        (-104,-24), (-106,-15), (-106,0), (-106,8), (-91,59), (-81,72),
        (-77,76), (-76,77), (-69,84), (-73,81), (-77,77), (-73,81),
        (-81,73), (-81,73), (-87,65), (-84,69), (-93,56), (-90,60),
    ],
    3667: [
        (80,-73), (70,-83), (-106,14), (-93,-55), (-103,-31), (-104,-28),
        (-105,-20), (-89,62), (-105,-16), (-104,25), (-82,-71), (-61,-90),
        (-80,-74), (-73,-80), (-86,-66), (-82,-71), (-84,-69), (-97,-48),
        (-89,-62), (-93,-55), (-97,-47), (-98,-44), (-105,20), (-102,36),
        (-100,41), (-99,43), (-94,53), (-94,54), (-93,55), (-86,65),
        (-89,62), (-85,67), (-87,64), (-84,69), (-93,56), (-90,60),
    ],
}
COMMON = [
    (-84,69), (-81,73), (-100,41), (-51,-95), (-56,-93), (-51,-95),
    (-56,-93), (-51,-95), (-46,-98), (-80,-73),
] + [(-106,-11)] * 12
TAILS = {t: [(0, x, y) for x, y in rows + COMMON] + [(0x2000, 0, 0)]
         for t, rows in STICKS.items()}


def f32(x):
    return unpack("f", pack("f", x))[0]


def verify(movie, held, rows):
    measurements = []
    g, surfaces = _driver()["S"]["start"](movie, held)
    pads = controls(13292)
    saves = {}
    starts = {r[0] for r in REPEATS + EXITS}
    for t in range(3585, 3668):
        tick(g, pads[t-3585] if t <= 3608 else CENTER, held)
        if t in starts:
            p = observe(g, surfaces)
            print("baseline", held, t, p["x"], p["z"], p["speed"], p["yaw"])
            assert p["action"] == "decelerating"
            assert abs(p["speed"]) == TARGET + 3673 - t
            saves[t] = g.save_state()

    def prepare(t0, x, y, z, f, h, sign):
        g.load_state(saves[t0])
        for i, v in enumerate((x, y, z)):
            g.write(f"gMarioState.pos[{i}]", v)
        g.write("gMarioState.floorHeight", y)
        g.write("gMarioState.floor", g.address(f"sSurfacePool[{f-683}]"))
        g.write("gMarioState.faceAngle[1]", h)
        s = g.read("gMarioState.forwardVel")
        if s * sign < 0:
            s = -s
            g.write("gMarioState.forwardVel", s)
        return s

    def step(pad=CENTER):
        tick(g, pad, held)
        assert not g.read("gPlayer1Controller.buttonPressed") & 0x8000

    for t0, x, y, z, f, h, order, target in REPEATS:
        s = prepare(t0, x, y, z, f, h, -1)
        t1 = t0 + len(order)*3 - 2
        assert t1 in (3673, 3680)
        for t in range(t0+1, t1+4):
            step()
            p = observe(g, surfaces)
            assert "pair" not in p["events"]
            if t0 == 3657 and t == t1+3:
                print("drop", held, t, p["x"], p["z"], p["speed"])
                assert p["action"] == "freefall" and p["floor"] == 1653
                assert p["first"] and p["request"] and p["speed"] == -TARGET + 3
                air = g.save_state()
                for buttons in (0, 0x4000, 0x2000, 0x6000):
                    for stick in (0, -127, 127):
                        g.load_state(air)
                        step((buttons, stick, 0))
                        q = observe(g, surfaces)
                        assert not q["first"] and not q["request"] and q["floor"] == 1653
                        if buttons & 0x4000:
                            assert q["action"] == "backward air kb"
                        elif buttons:
                            assert q["action"] == "ground pound" and q["speed"] == 0
                        else:
                            assert q["action"] == "freefall" and q["speed"] < -310
                            assert q["x"] > p["x"] and q["z"] < p["z"]
                        step()
                        if buttons & 0x4000:
                            assert g.read("gMarioState.forwardVel") == -16
                continue
            assert p["action"] == "decelerating"
            n = t-t0-1
            if n % 3 == 0:
                assert s*p["speed"] < 0 and p["wall"] == (order + (1191,))[n//3]
            else:
                assert s*p["speed"] > 0
            s = p["speed"]
            if t == t1-9:
                assert p["wall"] == 1191 and s > 0 and p["yaw"] == -7438
            if t == t1:
                assert (p["x"], s, p["yaw"]) == (f32(target), -TARGET + t1-3673, -7328)
                print("repeat", held, t0, t1, p["x"], p["z"], s, p["yaw"])

    crossings = {t: set() for t in (3668,3671,3673,3674,3678)}

    def exit_route(t0, x, y, z, f, h, launch=None):
        order = DIRECT[-((3676-t0)//3):]
        s = prepare(t0, x, y, z, f, h, -1 if len(order)%2 else 1)
        events = {}
        record = dict(prepared_after=t0,first_wall=order[0],x=x,y=f32(y),z=z,floor=f,speed=s,yaw=h)
        for t in range(t0+1, 3679):
            step()
            p = observe(g, surfaces)
            n = t-t0-1
            if n % 3 == 0 and n//3 < len(order):
                assert p["speed"]*s < 0 and p["wall"] == order[n//3]
            else:
                assert p["speed"]*s > 0
            s = p["speed"]
            if launch and t in crossings:
                crossings[t].add((p["x"],p["z"]))
                for key in ("x","z","speed","yaw"):
                    record[f"{key}_{t}"] = p[key]
                assert (s,p["yaw"]) == {
                    3668: (TARGET+5,-20696),
                    3671: (-TARGET-2,-7328),
                    3673: (-TARGET,-7328),
                    3674: (TARGET-1,-14322),
                    3678: (TARGET-5,-14322),
                }[t]
            if t == 3674 and not launch:
                print("after 1189",held,t0,p["x"],p["z"])
            if t == 3673:
                assert (p["floor"], s, p["yaw"]) == (1508, -TARGET, -7328)
                if not launch:
                    print("direct", held, t0, p["x"], p["z"], s, p["yaw"])
        assert "pair" in p["events"] and p["action"] == "freefall"
        assert (p["speed"], p["yaw"]) == (TARGET-5, -14322)
        if launch:
            assert (p["x"], p["z"]) == launch
        for t in range(3679, 3852):
            step(TAILS[t0][t-3679] if t <= 3737 else CENTER)
            if g.read("gCurrLevelNum") != 27 or g.read("gCurrentArea").is_null():
                break
            if t == 3680:
                floor = surfaces.get(g.read("gMarioState.floor"))
                if launch and floor != 1033:
                    return "missed 1033"
                assert floor == 1033
            if t >= 3730:
                p = observe(g, surfaces)
                for tag in ("box", "child", "pickup"):
                    if tag in p["events"]:
                        events.setdefault(tag, t)
        if not launch:
            print("events", held, t0, events)
        assert events == (dict(box=3739, child=3748, pickup=3851) if held else {})
        if launch:
            measurements.append(record)
        return "pickup" if "pickup" in events else "landed without pickup by 3851"

    for case in EXITS:
        exit_route(*case)
    if rows:
        stats = Counter()
        for line in rows.read_text().splitlines():
            t, x, y, z, f, h, lx, lz = line.split()
            result = exit_route(int(t), float(x), float(y), float(z), int(f), int(h),
                                (f32(float(lx)), f32(float(lz))))
            stats[int(t), result] += 1
        print("sweep", held, stats, flush=True)
        for t, points in crossings.items():
            xs,zs=zip(*points)
            print("crossings",held,t,len(points),min(xs),max(xs),min(zs),max(zs),flush=True)
        expected = "pickup" if held else "landed without pickup by 3851"
        assert stats == {(t, expected): n for t, n in zip(
            range(3652, 3668, 3), (136, 317, 267, 310, 266, 244))}

    return measurements


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("movie", type=Path)
    parser.add_argument("--rows", type=Path)
    parser.add_argument("--csv", type=Path, help="Save the verified prepared starts and their JP positions.")
    args = parser.parse_args()
    if args.csv and not args.rows:
        parser.error("--csv requires --rows")
    held = verify(args.movie, True, args.rows)
    up = verify(args.movie, False, args.rows)
    assert held == up
    if args.csv:
        with args.csv.open("w", newline="", encoding="utf-8") as out:
            writer = csv.DictWriter(out, fieldnames=[*held[0], "inherited_A", "A_up"])
            writer.writeheader()
            for record in held:
                writer.writerow(dict(record, inherited_A="pickup 3851", A_up="landed, no box by 3851"))
