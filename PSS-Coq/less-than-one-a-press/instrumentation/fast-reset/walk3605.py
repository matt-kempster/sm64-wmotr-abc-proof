"""Earlier rear turns with controller inputs. See walk3605.md.

nim identified T11. Kieran made the opening recording. Use either A
history on the ordinary PSS warp after the prepared castle approach.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import begin, tick, CENTER, MOVE
from controller_observe import observe
from heading3618 import start, approach, FIELDS


def east():
    # Original charge through 3581. Start walking on 3605.
    pads = [(0,9,-83), (0,-14,-120)] + [(0,-20,-118)]*14 + [MOVE]*4 + [CENTER]*3
    assert len(pads) == 3604 - 3581
    return pads


def west(early):
    # Earlier charge through 3571. Start walking on 3594.
    pads = approach(4949)
    if early:
        sticks = [
            (-114,-120), (-123,-107), (-128,-92), (-124,-73), (-123,-58),
            (-127,-46), (-117,-31), (-127,-119), (-100,-68), (-120,-66),
            (-124,-54), (-124,-41), (-115,-27), (-119,-127), (-123,-109),
            (-120,-88), (-125,-75), (-118,-57), (-126,-47), (-73,-126),
        ]
        return pads[:22] + [(2 if t == 3600 else 8 if t == 3613 else 0, x, y)
                             for t, (x, y) in enumerate(sticks, 3594)] + [MOVE]
    pads[3590-3572] = (0,87,38)
    pads[3612-3572:3615-3572] = [(0,-46,-126), (0,-31,-107), (8,-43,-128)]
    return pads


def advance(g, s, pad, held, t, history, milestones):
    tick(g, pad, held)
    assert not (g.read("gPlayer1Controller.buttonPressed") & 0x8000)
    p = observe(g, s)
    assert "pair" not in p["events"]
    history.append(tuple(p[k] for k in FIELDS + ("pushes",)))
    if t in milestones:
        print(t, p["action"], p["x"], p["z"], p["speed"], p["yaw"], p["floor"], p["wall"])
    return p


def projection(g):
    # For the shortest 14 walks to -5673 only. X and Z are before pushes.
    sine = [F(g.read(f"gSineTable[{i}]")) for i in range(4096)]
    budget = 14*2048 - (32768-5673)
    assert budget == 1577
    totals = []
    for i in range(1, 6):
        low, high = -32768 + 2048*i - budget, -32768 + 2048*i
        ids = range(low//16, high//16+1)
        scale = F(9999, 10000)*374/4
        dx = min(-sine[j%4096] for j in ids)*scale
        dz = min(-sine[(j+1024)%4096] for j in ids)*scale
        # Reserve .001 per component for arithmetic and coordinate rounding.
        assert dz > 51 + F(1, 1000)
        assert max(map(abs, sine)) <= 1
        totals.append(int(dx - F(1, 1000)))
    assert all(x >= y for x, y in zip(totals, (4,22,39,55,68)))
    print("nominal quarter X bounds after allowance", totals)


def sweep(g,s):
    before=g.save_state()
    outcomes=Counter()
    headings=set()
    for x,y in product(range(-128,128),repeat=2):
        g.load_state(before)
        tick(g,(0,x,y),True)
        yaw=g.read('gMarioState.faceAngle[1]')
        if g.read('gMarioState.action')!=0x04000440:
            outcomes['other']+=1
        elif not -32297<=yaw<=-30720:
            outcomes['angle']+=1
        else:
            headings.add(yaw)
            for t,(u,v) in enumerate([(38,-31),(36,-25),(121,-64),(29,-17)],3606):
                tick(g,(0,u,v),True)
                assert g.read('gMarioState.faceAngle[1]')==yaw+2048*(t-3605)
                if g.read('gMarioState.action')!=0x04000440:
                    assert s[g.read('gMarioState.floor')]==1652
                    assert g.read('gMarioState.action')==0x0100088c
                    outcomes[t]+=1
                    break
            else:
                raise ValueError((x,y))
    assert outcomes == {"angle":33095, "other":225, 3608:31105, 3609:1111}
    assert (len(headings), min(headings), max(headings)) == (155,-32290,-30720)
    print(outcomes, len(headings), min(headings), max(headings))


def run(movie, held, full):
    history = []
    g, s, _ = begin(movie, held, "charge-982")
    for t, pad in enumerate(east(), 3582):
        p = advance(g,s,pad,held,t,history,(3582,3583,3597,3601,3604))
        if t == 3582:
            assert p["speed"] == -400.8542175292969 and p["action"] == "freefall"
        if t == 3601:
            assert p["action"] == "freefall land"
    assert (p["x"],p["z"],p["speed"],p["yaw"]) == (-5822.421875,6475,-384.4985656738281,-32768)
    cp = g.save_state()
    for pads in [[(19,-65),(38,-31),(36,-25),(121,-64)],
                 [(10,-57),(37,-34),(29,-23),(78,-49),(23,-14)]]:
        g.load_state(cp)
        for t,(x,y) in enumerate(pads,3605):
            p = advance(g,s,(0,x,y),held,t,history,range(3605,3610))
            if t == 3605:
                assert -32297 <= p["yaw"] <= -30720
            if t < 3604 + len(pads):
                assert p["action"] == "walking"
        assert p["action"] == "freefall" and p["floor"] == 1652
    if held:
        projection(g)
        if full:
            g.load_state(cp)
            sweep(g,s)

    g, s = start(movie, held)
    cp = g.save_state()
    for early in (True, False):
        g.load_state(cp)
        pads = west(early)
        turns = []
        speed = g.read("gMarioState.forwardVel")
        final = 3690 if early else 3689
        for t in range(3572, final+1):
            pad = pads[t-3572] if t-3572 < len(pads) else CENTER
            p = advance(g,s,pad,held,t,history,(3593,3594,3613,3614,3618,3619,3637,3676,3678,final))
            if t == 3594:
                assert p["action"] == "walking"
            if t == (3613 if early else 3614):
                assert p["yaw"] == -5673 and p["request"] and not p["first"]
                assert p["action"] == "walking" and g.read("gMarioState.actionState") == 0
            if t == 3618:
                assert p["yaw"] == -5673
                assert p["speed"] == (-357.88385009765625 if early else -355.4716491699219)
            if 3615 <= t < final:
                assert p["action"] == "decelerating"
            if p["speed"]*speed < 0:
                turns.append(p["wall"])
            if not early and t == 3678:
                assert (p["x"],p["z"],p["speed"],p["yaw"]) == (
                    1871.0963134765625, -5653.876953125, -295.4716491699219, -28809)
            speed = p["speed"]
        assert p["action"] == "freefall"
        expected = ([770,779,770,1128,1209,1055,1007,1201,1193,1188] if early else
                    [770,779,770,1130,1139,1001,1198,1191])
        assert turns == expected
    return history


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--sweep", action="store_true")
    args = parser.parse_args()
    first = run(args.movie, True, args.sweep)
    other = run(args.movie, False, False)
    assert first == other
    print("Both A histories agree on measured movements.")
