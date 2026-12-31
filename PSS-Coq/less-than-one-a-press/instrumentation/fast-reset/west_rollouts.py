"""Two more rollouts after the west controller climb, from the normal JP window.

No supplied state inside PSS. The same input history includes the original
backward box break, then the peak on 7111 and both returns to the child.
"""
from pathlib import Path
import csv
import math
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from climb_continuous import A, FIRST, tick, start, observe
from controller_observe import _objects
from west_rhythm import route, sticks, PEAK

B = 0x4000
OUT = Path("../../../build/pss-tyler/height799/moves")


def replay():
    g, faces = start()
    raw = sticks(g)
    pads, rows = [], []

    def read(k):
        return g.read("gMarioState." + k)

    def aim(yaw, press=0):
        _, sx, sy = raw[round(yaw - read("area.camera.yaw")) % 65536]
        return A | press, sx, sy

    def play(n, pad):
        assert n == FIRST + len(pads) and pad[0] & A
        tick(g, pad)
        pads.append(pad)
        if n < 4075:
            return
        p = observe(g, faces)
        if n == 4245:
            assert "box" in p["events"]
        if n >= 4254:
            assert "child" in p["events"] and "pickup" not in p["events"]
        if n >= 7111:
            child = _objects(g).child_hint
            assert tuple(g.read(child + "." + k) for k in
                         ("oPosX", "oPosY", "oPosZ", "oIntangibleTimer")) == (-6385, -4165, 5770, 0)
        d = math.hypot(p["x"]+6385, p["z"]-5770)
        rows.append(dict(sample=n, x=p["x"], y=p["y"], z=p["z"], signed=p["speed"],
                         yaw=p["yaw"], vy=p["vy"], action=p["action"], act="%08x" % p["act"],
                         floor=p["floor"], wall=p["wall"], range=d, buttons=pad[0],
                         sx=pad[1], sy=pad[2]))

    for n, pad in route(g, 183):
        play(n, pad)
    assert n == 7111 and rows[-1]["y"] == PEAK
    for i in range(1, 490):
        if i <= 112:
            x, _, z = read("pos")
            q = aim(math.atan2(-6402-x, 5770-z)*32768/math.pi)
        elif i < 143:
            q = aim(32768 + read("slideYaw"))
        elif i <= 150:
            q = aim(30208, B if i == 143 else 0)
        elif i <= 202:
            q = (A, 0, 0)
        elif i < 422:
            q = aim(32768 if read("forwardVel") >= 0 else 0, B if i == 263 else 0)
        elif i <= 429:
            q = aim(-3072 if i < 426 else 2048, B if i == 422 else 0)
        else:
            q = (A, 0, 0)
        play(7111+i, q)

    log = {r["sample"]: r for r in rows}
    for launch, action in ((4238, "backward rollout"), (7254, "forward rollout"),
                           (7533, "backward rollout")):
        before, first = log[launch-1], log[launch]
        assert before["y"] == -4484 and before["vy"] == 0
        assert first["buttons"] & B and first["action"] == action
        assert first["y"] == -4454 and first["vy"] == 26
        top = log[launch + (5 if launch == 4238 else 7)]
        assert top["range"] < 20
        assert top["y"] == (-4364 if launch == 4238 else -4356)
        print(launch, action, before["signed"], top["sample"], top["range"], top["y"])
    assert min(-4325-r["y"] for r in rows if r["sample"] > 7111 and r["range"] < 117) == 31
    OUT.mkdir(parents=True, exist_ok=True)
    with (OUT / "continuous-data.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    with (OUT / "continuous-pads.csv").open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["frames", "buttons", "stick_x", "stick_y"])
        writer.writerows((1, *pad) for pad in pads + [(A, 0, 0)]*12)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use assertions")
    replay()
