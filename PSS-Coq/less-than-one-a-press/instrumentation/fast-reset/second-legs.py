"""Shorter returns after 1000/1002. Conditional finite JP check outside Rocq.

Use JP Wafel and the local surface dump. Leg and candidate tests come from
east-legs.py. See second-turn.md for the travel and speed assumptions.
"""
from pathlib import Path
import runpy

D = runpy.run_path(str(Path(__file__).with_name("east-legs.py")))
BOX, turn, candidates, leg = (D[k] for k in ("BOX", "turn", "candidates", "leg"))
A = D["B"]["C"]["A"]
PAD = 300


def screen(seq, speed):
    # a is the first positive facing. Grant all headings in EastTurn's
    # interval and ignore feasibility of all contacts up through seq.
    sign = (-1)**len(seq)
    before = {b: a for a in range(6614, 14229) if (b := turn(a, seq)) is not None}
    assert not set(before).intersection(candidates(speed, sign))
    final = set(candidates(speed, -sign))
    possible = {}
    for wall, ((_, x1), (z0, _)) in BOX.items():
        # Every surviving final direction points west with nonnegative Z.
        if x1 < 993-PAD or z0 > -5614+PAD:
            continue
        ok = [a for b, a in before.items() if turn(b, [wall]) in final
              and leg(seq[-1], wall, b, sign, PAD)]
        if ok:
            possible[wall] = min(ok), max(ok)
    print(seq, speed, "incoming headings", len(before), "possible last turns", possible)
    return possible


def two_more():
    """Allow any two further ordinary turns below the start tunnel.

    The same 300-unit allowance applies independently on each leg.
    Grant every third wall, then check the height of each survivor.
    """
    walls = D["WALLS"]
    def low(w):
        return min(y for x, y, z in walls[w][1]) <= 0

    endings = [w for w, ((_, x1), (z0, _)) in BOX.items()
               if low(w) and x1 >= 993-PAD and z0 <= -5614+PAD]
    # After the second turn the sign is negative. Two more turns
    # restore that sign. Only westward final motion passes candidates().
    final = set(candidates(334, -1))
    possible = {}
    for w in walls:
        for a in range(6614, 12130):
            b = 2414 - a
            c = turn(b, [w])
            if c is None or not leg(1000, w, b, -1, PAD):
                continue
            for last in endings:
                if turn(c, [last]) in final and leg(w, last, c, 1, PAD):
                    possible.setdefault((w, last), []).append(a)
    print("two more turns", len(walls), len(endings),
          {k: (min(v), max(v)) for k, v in possible.items()})
    assert set(possible) == {(701, w) for w in (971, 972, 1193, 1194)}
    assert min(y for x, y, z in walls[701][1]) == 7035
    assert not any(low(w) for w, last in possible)


def test():
    assert len(BOX) == 606
    for i, j in ((1139, 1140), (1000, 1002), (1015, 1019), (1193, 1194), (1197, 1198)):
        assert A[i] == A[j] and BOX[i] == BOX[j]
    for seq in ([1000, 1019], [1000, 1193], [1000, 1019, 1198]):
        assert screen(seq, 334) == {}
    remote = screen([1000], 334)
    assert set(remote) == {975, 976, 1189, 1190}
    # Signed speed magnitude at 1000 <= 325. At most 325 horizontal
    # travel per subsequent update apart from PAD on each leg. The last
    # reflected direction can only move Mario on the following update.
    for w in remote:
        dx = BOX[w][0][0] - BOX[1000][0][1] - PAD
        dz = BOX[1000][1][0] - BOX[w][1][1] - PAD
        back = BOX[w][0][0] - 919 - PAD
        print(w, "minimum east, uphill, return west", dx, dz, back)
        assert dx > 0 and dz > 0 and dx*dx + dz*dz > (12*325)**2
        assert back > 325
    # At least 13 updates out and 2 back, including the launch update.
    # Unit loss per update then gives a ceiling of 310 at the probe.
    assert screen([1000], 325-13-2) == {}
    two_more()


if __name__ == "__main__":
    test()
