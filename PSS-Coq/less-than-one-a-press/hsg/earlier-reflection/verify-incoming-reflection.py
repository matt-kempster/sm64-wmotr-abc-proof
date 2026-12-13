"""Verify a conditional outer-rail reflection from the position of a controller-only return."""
import csv
from hashlib import sha256
from pathlib import Path
import runpy
import struct
import sys

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]

def run(movie):
    data = movie.read_bytes()
    assert sha256(data).hexdigest() == "4c23be7497b889dc065f0beea0704d1cff5a4ffddeaa2e5d843219a9fdf44a8c"
    pads = list(struct.iter_unpack(">Hbb", data[1024:]))
    normal = runpy.run_path(str(PROJECT / "normal-entry/replay.py"))
    game = normal["enter_slide"]()
    def play(buttons=0, x=0, y=0):
        normal["advance"](game, buttons, x, y)
        assert not game.read("gPlayer1Controller.buttonDown") & 0x8000
    def state(name):
        return game.read("gMarioState." + name)
    for pad in pads[34:2006]:
        play(*pad)
    with (PROJECT / "hsg/heading-return-inputs.csv").open(newline="") as stream:
        for row in csv.DictReader(stream):
            start = int(row["first_original_input_index"])
            count = min(int(row["updates"]), max(2099 - start, 0))
            for _ in range(count):
                play(int(row["buttons_hex"], 16), int(row["stick_x"]), int(row["stick_y"]))
    assert state("pos") == [1701.5377197265625, -2276.40478515625, -5715.2275390625]
    assert state("forwardVel") == 293.182373046875 and state("faceAngle[1]") == 20906
    assert state("action") == 0x0400044a
    checkpoint = game.save_state()
    # The two quantities below are supplied. The input-only route up to
    # this position is independent of this conditional experiment.
    for edited in (False, True):
        game.load_state(checkpoint)
        if edited:
            game.write("gMarioState.forwardVel", 362.4168)
            game.write("gMarioState.faceAngle[1]", 24290)
        last = None
        reflected = False
        pair = False
        for poll in range(1, 6):
            play()
            log = game.frame_log()
            for event in log:
                if event["type"] != "FLT_WALL_PUSH":
                    last = None
                    continue
                if event["surface"] == 506:
                    reflected = True
                if last and last["surface"] == 220 and event["surface"] == 351 and last["to"] == event["from"]:
                    assert poll == 4 and state("action") == 0x0100088c and reflected
                    pair = True
                last = event
            print(edited, poll, state("pos"), state("forwardVel"), state("vel"), hex(state("action")))
        if edited:
            assert pair and state("action") == 0x04000471
            assert state("pos") == [719.2799682617188, -2337.203369140625, -5747.19970703125]
        else:
            assert not pair and state("action") == 0x0400044a
if __name__ == "__main__":
    run(Path(sys.argv[1]))
