"""Replay two controller-only improvements on 30480 and check the loss schedule.

Use the JP Python environment with the same incoming-room movie as
air-1190/arrivals.py. All branches start at the recorded floor 982 release.
The optimistic arithmetic bound is conditional on the listed speed updates.
"""
import argparse
from ctypes import c_float
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ARR = runpy.run_path(str(HERE.parent / "air-1190/arrivals.py"))
S, E, ENTRY, N = (ARR[k] for k in ("S", "E", "ENTRY", "N"))
FAST42 = runpy.run_path(str(HERE.parent / "into-1042/verify.py"))["PADS"]["fast42"]


def f32(x):
    return c_float(x).value


def best_air(speed):
    # Minimal signed result (largest backward magnitude) on the ordinary
    # backward branch. Stick * cosine is bounded below by -1. Each rounded
    # addition is monotone. Ignore X displacement and all wall constraints.
    return f32(f32(f32(speed + f32(0.35)) - 1.5) + 2)


def cap():
    v = E["PEAK"]
    for _ in range(19):
        v = best_air(v)
    # 3604-06 carry speed, 3607-26 lose 1.1 on the flat walking branch.
    for _ in range(20):
        v = f32(v + f32(1.1))
    # 3627-95 lose 1 per update. Reflections only switch signs.
    return -v - 69


def pads_for(camera=False):
    pads = ARR["pads_for"](30480)
    pads[:19] = FAST42[:19]
    if camera:
        # C-right on the landing and a new C-up stick before deceleration.
        pads[3604-3585] = (1, *pads[3604-3585][1:])
        pads[3626-3585] = (8, -24, -70)
    return pads


def verify(movie, held):
    g, floors = S["start"](movie, held)
    base = g.save_state()

    def read(k):
        return g.read("gMarioState." + k)

    for camera in (False, True):
        g.load_state(base)
        pads = pads_for(camera)
        for n in range(3585, 3701):
            before = read("forwardVel")
            S["tick"](g, pads[n-3585] if n-3585 < len(pads) else N, held)
            v = read("forwardVel")
            if n <= 3603:
                assert best_air(before) <= v < -300
                assert read("action") == (0x0100088c if n < 3603 else 0x04000471)
            elif n <= 3606:
                assert v == before and read("action") == 0x04000471
            elif n <= 3626:
                assert v == f32(before + f32(1.1)) and read("action") == 0x04000440
            else:
                assert abs(v) == abs(before) - 1 and read("action") == E["DECEL"]
            if n >= 3690:
                assert not ENTRY["pair"](g)
                walls = {w["surface"] + 683 for w in ENTRY["pushes"](g)}
                required = {3690: {1190}, 3693: {1042}, 3696: {1190, 1189}}
                if n in required:
                    assert walls == required[n]
            if n == 3695:
                assert floors[read("floor")] == 1508 and not walls
                assert v == -293.88385009765625
                yaw = read("faceAngle[1]")
                assert yaw == (-11449 if camera else -11479)
                print("held", held, "camera", camera, "3695", *read("pos"), v, yaw)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    args = parser.parse_args()
    assert cap() == 293.970489501953125
    print("optimistic magnitude at 3695", cap())
    for held in (True, False):
        verify(args.movie, held)
