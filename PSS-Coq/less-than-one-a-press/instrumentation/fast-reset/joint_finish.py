"""Separate prepared comparison at the controller's own 1189 position.

Only the 'unchanged' case is a controller attempt. In the other cases we
supply speed, facing or both on sample 3690 to isolate the remaining gap.
Uses the unchanged road-west.py tail. See docs/joint-landing.md.
"""
from pathlib import Path
import argparse
import runpy
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import joint3603 as j

UNIT = 32768
LO, HI = 312.692138671875, 312.694000244140625
PICKUP = dict(pair=3694, box=3755, child=3764, pickup=3867)


def compare(movie, held, tail):
    g, floors = j._driver()["S"]["start"](movie, held)
    for pad in j.approach(0,-62):
        j.tick(g, pad, held)
    rows, turns, tags = j.replay(g, floors, g.save_state(), held, j.pads(-113,41,22,-85), 3690)
    assert not tags and (3690,1189) in turns
    assert j.fields(rows[3690]) == (1889.3065185546875,-2253.903564453125,-5819.15185546875,
                                    297.581298828125,-5792,1507)
    cp = g.save_state()

    def trial(speed=None, yaw=None, full=True):
        g.load_state(cp)
        if speed is not None:
            g.write("gMarioState.forwardVel", speed)
        if yaw is not None:
            g.write("gMarioState.faceAngle[1]", yaw)
        seen = {}
        for t, pad in enumerate([j.CENTER]*4 + tail, 3691):
            p = j.advance(g, floors, pad, held)
            if p is None:
                break
            for event in j.EVENTS.intersection(p["events"]):
                seen.setdefault(event, t)
            if t == 3694:
                if not full and "pair" not in seen:
                    return seen
                if "pair" in seen:
                    assert "air" in p["events"] and p["pushes"] == [903,1034]
            if t == 3696 and "pair" in seen:
                assert p["floor"] == 1033 and p["act"] == j.LAND
        return seen

    for label, v, h in [("unchanged",None,None), ("speed",LO,None), ("yaw",None,-14033)]:
        events = trial(v, h)
        print(held, label, events)
        assert not events
    launches = []
    for i in range(int(312.68995*UNIT), int(312.7*UNIT)+1):
        events = trial(i/UNIT, -14033, full=False)
        if events:
            launches.append(i)
            assert events == (PICKUP if held else {"pair":3694}), (held,i/UNIT,events)
    print("prepared", held, len(launches), launches[0]/UNIT, launches[-1]/UNIT)
    assert launches == list(range(int(LO*UNIT), int(HI*UNIT)+1))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    args = parser.parse_args()
    tail = runpy.run_path(str(j.HERE.parent / "bypass-1192/road-west.py"))["TAIL"]
    for held in (True, False):
        compare(args.movie, held, tail)
