"""Supplementary prepared JP tests, never counted as controller returns."""
from collections import Counter
from pathlib import Path
import argparse
import runpy

HERE = Path(__file__).resolve().parent
V = runpy.run_path(str(HERE / "verify.py"))
EAST, DECEL, walls = (V[k] for k in ("EAST", "DECEL", "walls"))


def headings(game, cp):
    # Start at the actual 1008 exit. Count a reflection only when the last
    # push is 1041 and the speed flips sign in uninterrupted deceleration.
    counts = Counter()
    first = {}
    for yaw in range(-32768, 32768):
        game.load_state(cp)
        game.write("gMarioState.faceAngle[1]", yaw)
        prev = -1
        for j in range(1, 21):
            EAST["STAGE"]["advance"](game)
            if game.read("gMarioState.action") != DECEL:
                break
            v = game.read("gMarioState.forwardVel")
            if v * prev < 0 and walls(game)[-1:] == [1041]:
                counts[j] += 1
                first.setdefault(j, (yaw, v, game.read("gMarioState.faceAngle[1]")))
                break
            prev = v
    print("1041 first reflections by update", counts, first, flush=True)
    return counts


def grid(game, cp):
    # Supply X, Z and signed speed in the finish room. Preserve yaw zero.
    counts = Counter()
    for i in range(89):
        v = 372 + i / 8
        for x in range(-5923, -5894):
            game.load_state(cp)
            for field, value in (("forwardVel", -v), ("pos[0]", x), ("pos[2]", 6475 - v)):
                game.write("gMarioState." + field, value)
            prev, seq = -1, []
            for _ in range(68):
                EAST["STAGE"]["advance"](game)
                s = game.read("gMarioState.forwardVel")
                if s * prev < 0:
                    hit = walls(game)
                    if not hit:
                        break
                    seq.append(hit[-1])
                    if (len(seq) <= 2 and seq != [1135, 1008][:len(seq)]) or len(seq) == 5:
                        break
                prev = s
            counts[tuple(seq)] += 1
    print("Prepared room grid", counts, flush=True)
    assert counts == {(1139,): 485, (1135, 1007): 1456,
                      (1135, 1008, 1199, 1194, 1188): 377,
                      (1135, 1008, 1199, 1194, 1187): 230,
                      (1135, 1008, 1200, 1194, 1188): 33}


def corners(movie):
    """Compare sampled headings on the approach to the two nearby rails."""
    game = EAST["STAGE"]["enter_slide"](True)
    for n, pad in EAST["inputs"](EAST["pads"](movie)[:3584], True):
        EAST["advance"](game, True, pad)
    base = game.save_state()
    a = V["A"]
    for name, sample in (("seam", 3671), ("seam", 3673), ("seam", 3674),
                         ("seam", 3675), ("direct", 3665)):
        game.load_state(base)
        q = V["PADS"][name]
        for b, x, y in q + [V["NEUTRAL"]] * (sample - 3584 - len(q)):
            EAST["advance"](game, True, (b | a, x, y))
        cp = game.save_state()
        first_air = 0
        print(name, sample, game.read("gMarioState.pos"), game.read("gMarioState.forwardVel"))
        for yaw in range(-32768, 32768, 16):
            game.load_state(cp)
            game.write("gMarioState.faceAngle[1]", yaw)
            for j in range(1, 11):
                EAST["STAGE"]["advance"](game, a, 0, 0)
                if game.read("gMarioState.action") != DECEL:
                    assert not V["ENTRY"]["pair"](game)
                    if j == 1 and game.read("gMarioState.action") == V["AIR"]:
                        first_air += 1
                        assert 1037 in walls(game)
                        for _ in range(2):
                            EAST["STAGE"]["advance"](game, a, 0, 0)
                        assert game.read("gMarioState.action") == V["AIR"]
                    break
        print("first-update freefalls", first_air, flush=True)
        assert first_air == (40 if sample == 3675 else 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--headings", action="store_true")
    parser.add_argument("--room", action="store_true")
    parser.add_argument("--corners", action="store_true")
    args = parser.parse_args()
    if args.corners:
        corners(args.movie)
        if not (args.headings or args.room):
            return
    game = EAST["STAGE"]["enter_slide"](False)
    pads = EAST["pads"](args.movie)[:3584] + V["PADS"]["direct"] + [V["NEUTRAL"]] * 44
    assert len(pads) == 3652
    for n, pad in EAST["inputs"](pads, False):
        EAST["advance"](game, False, pad)
        if n == 3608:
            assert game.read("gMarioState.faceAngle[1]") == 0
            room = game.save_state()
    assert walls(game) == [1008] * 4 and game.read("gMarioState.forwardVel") == -333.126922607421875
    after = game.save_state()
    if args.headings:
        counts = headings(game, after)
        assert counts == {20: 348}
    if args.room or not args.headings:
        grid(game, room)


if __name__ == "__main__":
    main()
