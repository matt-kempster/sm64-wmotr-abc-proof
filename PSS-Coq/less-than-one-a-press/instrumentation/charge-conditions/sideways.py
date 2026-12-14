"""Check final air steering choices from the normal 982 record line in JP."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
V = runpy.run_path(str(HERE / "verify.py"))
E = V["E"]


def scan(movie):
    g = E["STAGE"]["enter_slide"](False)
    for n, q in E["inputs"](E["pads"](movie)[:3582], False):
        E["advance"](g, False, q)

    def read(k):
        return g.read('gMarioState.' + k)

    assert n == 3582 and read("action") == E["AIR"] and read("pos[2]") == -1828
    print('Before', read("pos"), read("forwardVel"), read("faceAngle[1]"))
    assert read('forwardVel') == -400.8504638671875 and read('faceAngle[1]') == -32758
    cp = g.save_state()
    land = g.address("sSurfacePool[299]")
    count = wide = 0
    best = side = fast = None
    for a in range(-128, 128):
        for b in range(-128, 128):
            g.load_state(cp)
            E["advance"](g, False, (0, a, b))
            if read("action") != E["LAND"] or read("floor") != land or read("pos[2]") != -1828:
                continue
            x, z = read("slideVelX"),read("slideVelZ")
            length = V["length"](x, z)
            record = length, a, b, x, z
            count += 1
            if best is None or record > best:
                best = record
            if side is None or abs(x) > abs(side[3]):
                side = record
            if abs(x) > 8.45:
                wide += 1
                if fast is None or record > fast:
                    fast = record
    assert count == 9525 and wide == 0 and fast is None
    assert best == (400.000244140625, -8, -124, -0.18406730890274048, 400.0002136230469)
    assert side == (397.49053955078125, -36, 55, -4.196091651916504, 397.4683837890625)
    print("Total landings", count, "over 8.45 sideways", wide)
    print("Peak length", best, "most sideways", side, "fastest wide", fast)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    scan(ap.parse_args().movie)
