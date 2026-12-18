"""Two prepared 3618 comparisons from raise5841.cpp. See join5841.md.

Use row 8866 through sample 3618, then supply position, signed speed and
facing. The optional second change supplies facing only after sample 3673.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from join5841 import controls, start, tick, CENTER, observe, _suffix

# XYZ after 3618, signed speed, yaw, 770 Z, sixth wall, yaw after 3673, stick on 3686
CASES = [
    ((-6038.42041015625, -4424.3173828125, 2352.6748046875),
     -371.0, -5740, 2038.7745361328125, 997, -7392, (110, 0)),
    ((-5939.36962890625, -4415.244140625, 2256.0),
     -368.75, -5664, 1942.548583984375, 1001, -7616, (-70, 85)),
]


def run(movie, held):
    g, surfaces = start(movie, held)
    seq = controls()
    for t in range(3572, 3619):
        tick(g, seq[t-3572] if t-3572 < len(seq) else CENTER, held)
    base = g.save_state()
    tail = _suffix("fast-5057")
    for xyz, speed, yaw, z, middle, late, stick in CASES:
        g.load_state(base)
        for axis, value in enumerate(xyz):
            g.write(f"gMarioState.pos[{axis}]", value)
        g.write("gMarioState.forwardVel", speed)
        g.write("gMarioState.faceAngle[1]", yaw)
        turns = []
        last = speed
        for t in range(3619, 3674):
            tick(g, CENTER, held)
            p = observe(g, surfaces)
            assert p["action"] == "decelerating"
            if t == 3619:
                assert (p["x"], p["z"]) == (-5895, z)
            if last*p["speed"] < 0:
                turns.append((t, p["wall"]))
            last = p["speed"]
        print(middle, held, turns, p["speed"], p["yaw"], p["x"], p["z"])
        assert turns == list(zip((3619, 3624, 3629, 3634, 3641, 3653, 3663, 3671),
                                 (770, 779, 770, 1130, 1139, middle, 1198, 1191)))
        assert (p["floor"], p["speed"]) == (1508, speed+55)
        arrival = g.save_state()
        for supplied in (False, True):
            g.load_state(arrival)
            if supplied:
                g.write("gMarioState.faceAngle[1]", late)
            events = {}
            for j in range(1, 179):
                pad = tail[3675+j-3585] if j <= 64 else CENTER
                pad = {8: (0, 72, 80), 13: (0, *stick)}.get(j, pad)
                tick(g, pad, held)
                if g.read("gCurrLevelNum") != 27 or g.read("gCurrentArea").is_null():
                    break
                p = observe(g, surfaces)
                if supplied:
                    if j == 1:
                        assert p["wall"] == 1189
                    if j == 5:
                        assert p["action"] == "freefall" and p["speed"] == -speed-60
                    if j == 7:
                        assert p["floor"] == 1033
                for tag in ("pair", "box", "child", "pickup"):
                    if tag in p["events"]:
                        events.setdefault(tag, 3673+j)
            print("supply late yaw", supplied, events)
            expected = {"pair": 3678} if supplied else {}
            if held and supplied:
                expected.update(box=3739, child=3748, pickup=3851)
            assert events == expected


if __name__ == "__main__":
    for inherited in (True, False):
        run(Path(sys.argv[1]), inherited)
