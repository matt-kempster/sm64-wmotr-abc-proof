"""Test the HillRoute fresh branch on complete JP histories and downhill turns.

The only shared prefixes are rebuilt from raw inputs from the PSS window.
An excess here requires further checks, it is not a new height record.
"""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from struct import pack
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from climb_continuous import A, CREST, STAGE, observe, read_csv, start, tick, verify_stream
from climb_retreat import sticks
from west_rhythm import DIGEST, PEAK


class Audit:
    def __init__(self, g):
        self.read = lambda k: g.read("gMarioState." + k)
        self.count = self.review = 0
        self.best = self.high = None

    def check(self, index):
        # Check both conventions. Even stale components cannot make
        # this test accept a step which needs a separate slide proof.
        r = self.read
        x, y, z = r("pos")
        u, _, v = r("vel")
        s, t = r("slideVelX"), r("slideVelZ")
        k = max(u*u+v*v, s*s+t*t)
        d = k + 20*(y+3879.4)
        self.count += 1
        if self.high is None or y > self.high[0]:
            self.high = y, index
        if self.best is None or d >= self.best[0]-0.000001 or d >= -0.000001:
            exact = max(Fraction(a)**2+Fraction(b)**2 for a,b in [(s,t),(u,v)])
            exact += 20*Fraction(y)+77588
            self.review += exact > 0
            if self.best is None or exact > self.best[1]:
                self.best = float(exact),exact,index,x,y,z,s,t,u,v

    def show(self, name):
        print(name, "updates", self.count, "outside fresh", self.review,
              "highest", self.high, "max D", self.best, flush=True)


def run(side):
    east = side == "east"
    if east:
        pads = read_csv(Path("build/climb-continuous.csv"))
        verify_stream(pads)
        stop, height = 6704, CREST
    else:
        pads = read_csv(Path(f"build/west-verified/west-{side}.csv"))
        digest = sha256(b"".join(pack(">Hbb",*p) for p in pads.values()))
        assert digest.hexdigest() == DIGEST[side]
        stop, height = (7111 if side == 183 else 7099), PEAK
    g, faces = start()
    record, actions = Audit(g), Audit(g)
    # One-update alternatives from every part of the sustained climb.
    # Preserve the recorded stick and vary carry, B, Z and C-up.
    first = {"east":4458, 183:4489, 204:4496}[side]
    changed = clear = 0
    r = record.read
    def movement():
        return (r("action"), r("pos"), r("slideVelX"), r("slideVelZ"), r("faceAngle[1]"))
    for n,pad in pads.items():
        if first <= n <= stop:
            assert pad[0] == A
            branch = g.save_state()
            tick(g,pad)
            expected = movement()
            for mask in range(16):
                buttons = ((mask & 7)<<13) | ((mask & 8))
                if buttons == A:
                    continue
                g.load_state(branch)
                STAGE["advance"](g,buttons,pad[1],pad[2])
                assert g.read("gCurrLevelNum") == 27
                assert not g.read("gPlayer1Controller.buttonPressed") & A
                actions.check((n,buttons))
                changed += movement() != expected
                clear += not (r("input") & 8)
            g.load_state(branch)
        tick(g,pad)
        if n < 4245:
            continue
        p = observe(g, faces)
        if n == 4245:
            assert "box" in p["events"]
        if n >= 4254:
            assert "child" in p["events"] and "pickup" not in p["events"]
        record.check(n)
        if n == stop:
            assert p["y"] == height
            peak = g.save_state()
    record.show(side)
    actions.show(("buttons",side, "movement changes",changed,"slide flag clear", clear))
    if side == 204:
        return

    table = sticks(g)
    read = record.read
    def drive(offset, carry):
        _, x, y = table[(read("slideYaw")+offset-read("area.camera.yaw")) % 65536]
        STAGE["advance"](g,carry,x,y)
        assert g.read("gCurrLevelNum") == 27
        assert g.read("gPlayer1Controller.buttonDown") & A == carry
        assert not g.read("gPlayer1Controller.buttonPressed") & A

    for carry in (A,0):
        audit = Audit(g)
        schedules = 0
        for delay in range(0,27,2):
            g.load_state(peak)
            for i in range(delay):
                drive(0, A)
                audit.check((delay,None,i+1))
            common = g.save_state()
            for angle in range(-16384,20001,512):
                schedules += 1
                g.load_state(common)
                for i in range(1,131):
                    drive(angle,carry)
                    audit.check((delay,angle,i))
                p = observe(g,faces)
                assert "child" in p["events"] and "pickup" not in p["events"]
        assert schedules == 1008
        audit.show((side,carry,schedules))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    for source in (204, 183, "east"):
        run(source)
