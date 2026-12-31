"""Four explicitly prepared JP returns from 799 units above the room.

Run from the PSS project with the verified climb-continuous.csv export.
Each attempt replays the controller climb up to its own sample. The one
relocation is essential. The pad exports alone do not reproduce these films.
"""
import csv
import math
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from climb_continuous import A, CREST, FIRST, start, tick, observe, read_csv, verify_stream
from controller_observe import _objects
from west_rhythm import PEAK, route, sticks

OUT = Path("../../../build/pss-tyler/height799")
B, Z = 0x4000, 0x2000
ROOM, STAR, HITBOX = -4587, (-6385, -4165, 5770), 160
HEIGHT = ROOM + 799
# X, Z, supporting road triangle. Same point for both trials on a side.
PLACE = {"west": (-6596.25, -3462.25, 1416), "east": (-5519.25, -3435.25, 1427)}
# Source sample, X aim point, first braking input, east dive, rollout B.
# Input indices count from one after the relocation.
RUNS = {
    "west":    (7111, -6402, 112, None, 145),
    "east":    (6704, -6408, 112, 213, 377),
    "west-up": (7108, -6405, 112, None, 163),
    "east-up": (6698, -6408, 114, 215, 379),
}


def prepare(name):
    sample, aim_x, brake, dive, roll = RUNS[name]
    side = name.split("-")[0]
    east = side == "east"
    g, faces = start()
    raw = sticks(g)
    pads = []

    def read(field):
        return g.read("gMarioState." + field)

    if east:
        source = read_csv(Path("build/climb-continuous.csv"))
        verify_stream(source)
        stream = source.items()
    else:
        stream = route(g, 183)
    for n, pad in stream:
        assert n == FIRST + len(pads) and pad[0] & A
        tick(g, pad)
        pads.append(pad)
        if n == 4245:
            assert "box" in observe(g, faces)["events"]
        if n == sample:
            break
    assert len(pads) == sample - FIRST + 1
    before = observe(g, faces)
    assert before["action"] == ("butt slide" if east else "stomach slide")
    if name.endswith("-up"):
        assert before["wall"] == (783 if east else 1130)
        assert before["floor"] == (1409 if east else 1408)
        assert abs(math.hypot(read("slideVelX"), read("slideVelZ")) - 4) < 1e-5
        assert read("slideVelZ") < 0
    else:
        assert before["y"] == (CREST if east else PEAK)

    # Only the position, floor and cached height are supplied. All later
    # movement, including the direction reversal, uses raw controller inputs.
    x, z, face = PLACE[side]
    g.write("gMarioState.pos", [x, float(HEIGHT), z])
    g.write("gMarioState.floorHeight", float(HEIGHT))
    g.write("gMarioState.floor", next(a for a, i in faces.items() if i == face))

    def aim(angle, press=0):
        _, u, v = raw[round(angle - read("area.camera.yaw")) % 65536]
        return A | press, u, v

    def steer(i):
        if i < brake:
            px, _, pz = read("pos")
            return aim(math.atan2(aim_x - px, STAR[2] - pz) * 32768 / math.pi)
        if i < roll:
            if not east or read("action") == 0x00840452:  # butt slide
                return aim(32768 + read("slideYaw"))
            # Walk back toward the finish line, then dive and slide backward.
            if i < brake + 89:
                return aim(32768)
            return aim(32768 if read("forwardVel") >= 0 else 0, B if i == dive else 0)
        if i < roll + 8:
            return aim(0, B if i == roll else 0)
        return A | (Z if i == roll + 8 else 0), 0, 0

    after = observe(g, faces)
    assert after["floor"] == face and after["y"] == HEIGHT
    assert all(after[k] == before[k] for k in ("speed", "act", "yaw", "vy"))
    return g, faces, pads, aim, steer


def trial(name):
    sample, _, _, _, roll = RUNS[name]
    east = name.startswith("east")
    g, faces, pads, aim, steer = prepare(name)
    pad = pads[-1]
    result = []
    apex = roll + 7
    for i in range(apex + 60):
        if i:
            pad = steer(i)
            assert pad[0] & A
            tick(g, pad)
            pads.append(pad)
        p = observe(g, faces)
        assert "child" in p["events"] and "pickup" not in p["events"]
        child = _objects(g).child_hint
        keys = ("oPosX", "oPosY", "oPosZ", "oIntangibleTimer")
        assert tuple(g.read(child + "." + k) for k in keys) == (*STAR, 0)
        distance = math.hypot(p["x"] - STAR[0], p["z"] - STAR[2])
        result.append(dict(
            n=i, sample=sample+i, x=p["x"], y=p["y"], z=p["z"], signed=p["speed"],
            stored=math.hypot(g.read("gMarioState.slideVelX"), g.read("gMarioState.slideVelZ")),
            yaw=p["yaw"], vy=p["vy"], action=p["action"],
            act="%08x" % p["act"], floor=p["floor"], wall=p["wall"], range=distance,
            shortfall=STAR[1]-HITBOX-p["y"], buttons=pad[0], sx=pad[1], sy=pad[2]))

    best = result[apex]
    assert best["range"] < 1.8 and best["shortfall"] == 31
    assert best["action"] == ("backward rollout" if east else "forward rollout")
    assert best["action"] == result[apex+1]["action"] and result[apex+1]["buttons"] & Z
    assert min(r["shortfall"] for r in result if r["range"] < 117) == 31
    print(name, "source", sample, "max rise", max(r["y"] for r in result) - ROOM,
          "apex", apex, "XZ distance", best["range"], "shortfall", best["shortfall"])
    with (OUT / (name + "-data.csv")).open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(result[0]))
        writer.writeheader()
        writer.writerows(result)
    with (OUT / (name + "-pads.csv")).open("w", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(["frames", "buttons", "stick_x", "stick_y"])
        writer.writerows((1, *pad) for pad in pads + [(A, 0, 0)] * 12)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use assertions")
    OUT.mkdir(parents=True, exist_ok=True)
    for name in RUNS:
        trial(name)
