"""JP Wafel. Prepared C-up braking comparisons and a finish from floor 1507."""
import csv
from ctypes import c_float
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
BRAKING = HERE.parents[1] / "braking-speed"
C = runpy.run_path(str(BRAKING / "exit-868/charge.py"))
R, BRAKE = C["R"], C["BRAKE"]
ENTRY = runpy.run_path(str(HERE.parent / "sequence-entry/verify.py"))
STICKS = [
    (-115, -13), (-126, -26), (-118, 66), (-32, 126), (-14, 121), (-9, 104),
    (-8, 106), (16, 97), (-21, 125), (8, 72), (-127, 97), (-107, 31),
    (-83, 44), (-107, 31), (-126, 56), (-128, 48), (-122, 39), (-120, 59),
    (-113, 40), (-124, 42), (-128, 53), (-127, 44), (-119, 126), (-105, 126),
    (-110, 123), (-110, 123), (-100, 120), (-108, 121), (-120, 127), (-120, 127),
    (-118, 110), (-123, 110), (-125, 98), (-128, 106), (-127, 71), (-122, 80),
    (-127, 107), (-123, 107), (-124, 45), (-53, -115), (-67, -128), (-61, -125),
    (-62, -122), (-58, -119), (-51, -125), (-126, -111), (-120, -88), (-123, -90),
    (-107, -121), (-107, -110), (-126, -111), (-123, -110), (-118, -110), (-126, -123),
    (-106, -103), (-93, -91), (-117, -114), (-97, -95), (-93, -91), (-117, -109),
    (-127, -119), (-120, -113), (-114, -108), (-125, -119), (-113, -108), (-113, -108),
]
STICKS_FAR = [
    (-113, -11), (-127, -24), (-122, 71), (-28, 113), (-13, 114), (-9, 118),
    (-8, 124), (16, 97), (-21, 126), (8, 72), (-127, 97), (-107, 31),
    (-83, 44), (-127, 36), (-126, 56), (-128, 48), (-126, 40), (-127, 62),
    (-119, 42), (-124, 42), (-125, 52), (-127, 44), (-120, 127), (-106, 127),
    (-113, 126), (-110, 123), (-100, 120), (-108, 121), (-120, 127), (-120, 127),
    (-128, 119), (-123, 110), (-118, 93), (-120, 100), (-126, 71), (-127, 83),
    (-123, 104), (-126, 110), (-124, 45), (-53, -115), (-67, -128), (-58, -119),
    (-62, -122), (-58, -119), (-51, -125), (-123, -108), (-120, -88), (-123, -90),
    (-111, -126), (-107, -110), (-126, -111), (-123, -110), (-118, -110), (-126, -123),
    (-106, -103), (-93, -91), (-117, -114), (-97, -95), (-93, -91), (-117, -109),
    (-127, -119), (-120, -113), (-114, -108), (-125, -119), (-113, -108), (-113, -108),
]
# Initial X,Y,Z, speed, yaw, floor, number of updates and expected peak.
TESTS = [
    (-844.875, -2690.57812, -5967.125, 35, 7936, 1483, 108, 107.30829620361328),
    (-805.125, -2693.36426, -5935, 131, 7936, 1484, 33, 153.08847045898438),
    (1117.5, -2330.98755, -6467.25, 300, -8448, 1501, 10, 307.8103942871094),
    (1659.5, -2280.20459, -6112.125, 305, -12288, 1507, 11, 312.8067321777344),
    (1746.625, -2268.49536, -6061.875, 309, -13056, 1507, 11, 316.83111572265625),
]
FINISH = (1807.56884765625, -2267.972412109375, -5764.3681640625, 304.4825439453125, -14480, 1507)
FAR = (1880.67236328125, -2256.505859375, -5777.86328125, 304.305908203125, -14480, 1507)


def test(held):
    g = R["enter_slide"](held)

    def tick(b=0, x=0, y=0):
        assert not b & 0x8000
        R["advance"](g, b | (0x8000 if held else 0), x, y)
        assert not g.read("gPlayer1Controller.buttonPressed") & 0x8000

    def read(k):
        return g.read("gMarioState." + k)

    def surface(f):
        return g.address(f"sSurfacePool[{f-683}]")

    with (BRAKING / "braking-inputs.csv").open() as stream:
        rows = [tuple(map(int, row)) for row in list(csv.reader(stream))[1:]]
    for pad in [r[1:] for r in rows for _ in range(r[0])][:160]:
        tick(*pad)
    assert read("action") == BRAKE and g.read("gCameraMovementFlags") == 0x2000
    assert read("area.camera.mode") == 9
    print("prefix", held, read("pos"), read("forwardVel"), read("faceAngle[1]"),
          hex(g.read("gCameraMovementFlags")), read("area.camera.mode"))
    seed = g.save_state()

    def place(x, y, z, speed, yaw, f):
        g.load_state(seed)
        # Check Y at the integer query using the JP plane coefficients.
        key = f"sSurfacePool[{f-683}]"
        normal = g.read(key + ".normal")
        xpart = c_float(normal["x"] * int(x)).value
        zpart = c_float(normal["z"] * int(z)).value
        offset = g.read(key + ".originOffset")
        plane = c_float(c_float(xpart + zpart).value + offset).value
        assert c_float(-plane / normal["y"]).value == c_float(y).value
        for i, v in enumerate((x, y, z)):
            g.write(f"gMarioState.pos[{i}]", float(v))
        g.write("gMarioState.floor", surface(f))
        g.write("gMarioState.floorHeight", float(y))
        g.write("gMarioState.forwardVel", float(speed))
        g.write("gMarioState.faceAngle[1]", yaw)

    for x, y, z, s, a, f, n, expected in TESTS:
        for sign in (1, -1):
            place(x, y, z, s*sign, a if sign == 1 else a % 65536 - 32768, f)
            streak = 0
            for j in range(1, n+1):
                tick()
                assert read("action") == BRAKE
                streak = streak + 1 if abs(read("forwardVel")) > 309 else 0
            assert read("forwardVel") == sign*expected
            print(held, s*sign, j, read("pos"), read("forwardVel"), "ending streak >309", streak)

    def finish(pose, speeds, sticks):
        place(*pose)
        pool = [f"gObjectPool[{i}]" for i in range(240)]
        box, = [p for p in pool if g.read(p + ".behavior") == g.address("bhvExclamationBox")
                and g.read(p + ".oPosX") == -6385 and g.read(p + ".oPosZ") == 5770]
        star = g.address("bhvSpawnedStar")
        for j, expected in enumerate(speeds, 1):
            tick()
            assert read("forwardVel") == expected and read("faceAngle[1]") == -14480
            print("lead", j, read("pos"), expected, hex(read("action")), hex(g.read("gCameraMovementFlags")))
            if j == 3 and pose == FAR:
                assert read("pos") == [993.00006103515625, -2369.000244140625, -5614.00048828125]
            if j < len(speeds):
                assert read("action") == BRAKE and not ENTRY["pushes"](g)
        assert read("action") == 0x100088c and read("slideYaw") == -14480
        assert ENTRY["pair"](g) and [e["surface"]+683 for e in ENTRY["pushes"](g)] == [903, 1034]
        assert read("pos") == [919.06658935546875, -2369.000244140625, -5597.623046875]
        assert g.read(box + ".oAction") == 2
        # 50 steering inputs, then 114 centered polls while the timed star
        # appears. Resume the remaining inputs and then leave the stick centered.
        events, child = {}, None
        pads = [(8192 if 60 <= i <= 61 else 0, x, y) for i, (x, y) in enumerate(sticks, 1)]
        pads[50:50] = [(0, 0, 0)] * 114
        pads.extend([(0, 0, 0)] * (264 - len(pads)))
        for n, pad in enumerate(pads, 1):
            tick(*pad)
            if n == 2:
                assert read("action") == 0x4000471 and read("floor") == surface(1033)
                events["land"] = n
            if n == 50:
                pos = read("pos")
                assert g.read("gTimeStopState") and g.read("gHudDisplay.timer") < 630
            if held and 51 <= n <= 164:
                assert read("pos") == pos
            if n == 164:
                assert not g.read("gTimeStopState")
            if g.read(box + ".oAction") == 3:
                events.setdefault("break", n)
            if child is None and "break" in events:
                kids = [g.address(p) for p in pool if g.read(p + ".behavior") == star
                        and g.read(p + ".parentObj") == g.address(box)]
                if kids:
                    child, = kids
                    events["child"] = n
            if child is not None and read("usedObj") == child:
                events.setdefault("pickup", n)
        print("box", held, events, hex(read("action")))
        if held:
            assert events == {"land": 2, "break": 176, "child": 185, "pickup": 264}
            assert read("action") == 0x1904 and read("usedObj") == child
        else:
            assert events == {"land": 2}

    finish(FINISH, [304.8926086425781, 305.49267578125, 306.0459289550781], STICKS)
    finish(FAR, [304.7159729003906, 304.934326171875, 305.4875793457031, 306.0459289550781], STICKS_FAR)


if __name__ == "__main__":
    test(True)
    test(False)
