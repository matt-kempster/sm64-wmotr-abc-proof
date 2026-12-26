"""Every B-only release stick from selected JP arch checkpoints."""
import argparse
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rory_arch import B, archpad, charged, tick

AIR = 0x0300088e
SLIDE = 0x00840452
EXPECTED = {2090:(33970, 271.9886169433594),
            2100:(37922, 273.2508544921875),
            2103:(38759, 273.6294250488281)}


def test(movie, held):
    g, s = charged(movie, held, 2090)
    read = lambda name: g.read("gMarioState." + name)
    for n in range(2090, 2104):
        if n in (2090, 2100, 2103):
            print("release", n, held, flush=True)
            root = g.save_state()
            counts = Counter()
            max_v = max_a = max_h = (-1e9,)
            min_v = min_a = min_h = (1e9,)
            for x in range(-128,128):
                for y in range(-128,128):
                    g.load_state(root)
                    tick(g, (B, x, y), held)
                    act = read("action")
                    counts[hex(act)] += 1
                    if act == AIR:
                        v, a, h = read("forwardVel"), read("faceAngle[1]"), read("pos[1]")
                        assert read("vel[1]") == 0
                        max_v, min_v = max(max_v, (v,a,x,y)), min(min_v, (v,a,x,y))
                        max_a, min_a = max(max_a, (a,v,x,y)), min(min_a, (a,v,x,y))
                        max_h, min_h = max(max_h, (h,v,x,y)), min(min_h, (h,v,x,y))
            num_air, speed = EXPECTED[n]
            assert counts == {hex(AIR):num_air, hex(SLIDE):65536-num_air}
            assert max_v[0] == speed and 260 < min_v[0] <= speed <= 274
            assert (min_a[0], max_a[0]) == (-25080, -24069)
            assert max_h[0] <= -1820
            print(n, held, counts, "speed", min_v, max_v, "yaw", min_a, max_a,
                  "height", min_h, max_h, flush=True)
            g.load_state(root)
        tick(g, archpad(n), held)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    movie = ap.parse_args().movie
    for held in (True, False):
        test(movie, held)
