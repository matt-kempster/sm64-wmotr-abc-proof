"""JP controller replays for redirecting the second kick from floor 982.

Use the Wafel Python with -B, this script, and the local JP opening movie.
Add --sweep to try every raw stick on the single west slide poll at 3640.
The castle approach is prepared outside the level. No in-level edits.
"""
import argparse
from itertools import product
from pathlib import Path
import runpy

L = runpy.run_path(str(Path(__file__).with_name("lip-timing.py")))
S, N = L["S"], L["N"]
B, UP = 0x4000, 8
KICK, LAND, WALK, SLIDE = 0x018008AC, 0x04000471, 0x04000440, 0x00840452


def sticks(pairs, buttons=0):
    return [(buttons if i == 0 else 0, x, y) for i, (x, y) in enumerate(pairs)]


# After fast44 through 3606. First kick on 3608 along wall 735. Then turn
# east across the room. The two paths diverge on the 3639 walking input.
EAST = ([(0, -22, -123)] + sticks([
    (6,112), (-3,112), (-11,111), (-20,110), (-28,108), (-35,106),
    (-43,104), (-49,101), (-55,97), (-61,94), (-66,91)], B | UP)
    + [N]*3 + sticks([
    (60,8), (19,9), (49,22), (51,25), (67,24), (72,-8), (25,-13),
    (67,-38), (118,-51), (49,-16), (60,-13), (95,-17), (47,-15),
    (55,-24), (56,-19), (61,-37), (31,-17)]))
ROUTES = {
    "1189": ((53,-116), [(-34,107), (-29,108), (-24,109), (-19,110),
             (-14,111), (-9,112), (-4,112), (1,112), (6,112), (11,111), (16,111)],
             (-44,-122), 1097, 3730, [1136,1063,1211,1054,1192,1034,1191,1037,1189]),
    "1037": ((31,-64), [(-34,107), (-28,108), (-23,110), (-18,111),
             (-13,111), (-8,112), (-3,112), (3,112), (8,112), (13,111), (18,111)],
             (-58,-126), 355, 3716, [1136,1009,1200,1192,1037]),
}


def east(name, second=True):
    walk, kick, aim, *_ = ROUTES[name]
    return (EAST + [(0,*walk)] + sticks(kick, UP | (B if second else 0))
            + [N]*3 + [(UP,*aim), (0,0,-120)])


def replay(movie, held, sweep):
    g, floors = S["start"](movie, held)
    tick = lambda p=N: S["tick"](g, p, held)
    read = lambda k: g.read("gMarioState." + k)
    floor = lambda: floors.get(read("floor"))
    walls = lambda: tuple(w["surface"] + 683 for w in S["ENTRY"]["pushes"](g))

    def show(t):
        print(t, hex(read("action")), floor(), *read("pos"), read("forwardVel"),
              read("faceAngle[1]"), walls())

    for pad in L["A"]["FAST"]:
        tick(pad)
    start = g.save_state()
    for name, (_, _, _, yaw, end, expected) in ROUTES.items():
        for second in ([True, False] if held and name == "1189" else [True]):
            print("east", name, "held", held, "second B", second)
            g.load_state(start)
            pads = east(name, second)
            assert len(pads) == 3655 - 3606
            turns = []
            for t in range(3607, (end if held and second else 3655) + 1):
                before = read("forwardVel")
                tick(pads[t-3607] if t <= 3655 else N)
                if t in (3608, 3618, 3640, 3650, 3654, 3655) or before * read("forwardVel") < 0:
                    show(t)
                if not held or not second:
                    if not held and t in (3608, 3640):
                        assert read("action") == 0x00800457  # moving punch
                    if held and t == 3655:
                        assert read("forwardVel") == 0
                    continue
                assert 698 not in walls() and not S["ENTRY"]["pair"](g)
                if t in (3608,3640):
                    assert read("action") == KICK
                if t in (3650,3653):
                    assert floor() == 1787 and read("action") == LAND
                if t == 3654:
                    assert floor() == 1783 and read("action") == WALK
                if t == 3655:
                    assert floor() == 782 and read("faceAngle[1]") == yaw
                    assert -344 < read("forwardVel") < -343
                if t >= 3655:
                    assert read("action") == S["E"]["DECEL"]
                    if before * read("forwardVel") < 0:
                        turns.append(walls()[-1])
            if held and second:
                assert turns == expected
                assert read("faceAngle[1]") == (-8211 if name == "1189" else 15271)

    # Keep the west lip walk and ten kick polls. Change only the final
    # airborne stick, then center through the last landing update.
    g.load_state(start)
    for p in sticks(L["WALK_PADS"]) + sticks(L["KICK_PADS"][:-1], B | UP):
        tick(p)
    saved = g.save_state()
    entered, clear = [], []
    for x in range(-128, 128) if held else (20,):
        g.load_state(saved)
        tick((0,x,110))
        for _ in range(3):
            tick()
        if x in (19,20):
            print("west", x, "held", held)
            show(3637)
        tick((B | UP,-57,96))
        if read("action") == KICK and read("pos[2]") < 4067 and read("forwardVel") < -350:
            assert floor() == 778
            entered.append(x)
            if 698 not in walls():
                clear.append(x)
        if x in (19,20):
            show(3638)
            if held:
                assert walls() == ((698,773,779,779) if x == 19 else (779,779))
            tick((0,-47,101))
            show(3639)
            if held and x == 20:
                assert read("action") == LAND and floor() == 778
                landed = g.save_state()
            tick((0,30,-66))
            show(3640)
            tick()
            show(3641)
    if not held:
        assert not entered
        return
    assert entered == list(range(-42,55)) and clear == list(range(20,55))
    print("west kick in chute", len(entered), "without 698 on 3638", len(clear))
    if sweep:
        speeds, yaws, after = [], set(), 0
        for x, y in product(range(-128,128), repeat=2):
            g.load_state(landed)
            tick((0,x,y))
            assert read("action") == SLIDE and floor() == 778
            speeds.append(read("forwardVel"))
            yaws.add(read("faceAngle[1]"))
            tick()
            assert read("action") == SLIDE
            after = max(after, abs(read("forwardVel")))
        print("west slide", min(speeds), max(speeds), len(yaws), min(yaws), max(yaws), after)
        assert min(speeds) == -354.08526611328125 and after == 97.07910919189453


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--sweep", action="store_true")
    args = parser.parse_args()
    for held in (True, False):
        replay(args.movie, held, args.sweep)
