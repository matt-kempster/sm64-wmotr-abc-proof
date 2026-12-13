"""Replay both controller-only branches from the inherited-A PSS speed buildup."""
import argparse
import csv
import runpy
import struct
from pathlib import Path

HERE = Path(__file__).resolve().parent


def replay(movie):
    inputs = list(struct.iter_unpack(">Hbb", movie.read_bytes()[1024:]))
    buildup = runpy.run_path(str(HERE.parent / "replay-held-buildup.py"))
    game = buildup["check_buildup"](movie)
    advance = runpy.run_path(str(HERE.parents[1] / "normal-entry/replay.py"))["advance"]
    charged = game.save_state()

    with (HERE / "held-input-changes.csv").open(newline="") as f:
        changes = list(csv.DictReader(f))
    with (HERE / "held-us-observations.csv").open(newline="") as f:
        observed = list(csv.DictReader(f))

    for name in ("west", "brisk"):
        game.load_state(charged)
        overrides = {}
        for row in changes:
            if row["variation"] == name:
                first = int(row["first_raw_input_index"])
                for i in range(first, first + int(row["count"])):
                    overrides[i] = (int(row["extra_buttons_hex"], 16), int(row["stick_x"]), int(row["stick_y"]))
        checkpoints = {int(r["sample"]): r for r in observed if r["variation"] == name}
        pairs = 0
        for i in range(1988, max(checkpoints)):
            # The inherited-A opening is one input longer than the original.
            original = inputs[i - 1] if i - 1 < len(inputs) else (0, 0, 0)
            if i == 1995:
                original = (0, 72, -82)
            buttons, x, y = overrides.get(i, original)
            advance(game, buttons | 0x8000, x, y)
            assert game.read("gPlayer1Controller.buttonDown") & 0x8000
            assert not game.read("gPlayer1Controller.buttonPressed") & 0x8000
            pushes = [e for e in game.frame_log() if e["type"] == "FLT_WALL_PUSH"]
            for a, b in zip(pushes, pushes[1:]):
                if {a["surface"], b["surface"]} == {220, 351} and a["to"] == b["from"]:
                    pairs += 1
            if i + 1 in checkpoints:
                row = checkpoints[i + 1]
                pos = game.read("gMarioState.pos")
                velocity = game.read("gMarioState.vel")
                fields = (*pos, game.read("gMarioState.forwardVel"), velocity[0], velocity[2])
                expected = [float(row[k]) for k in ("x", "y", "z", "signed_speed", "vx", "vz")]
                assert max(abs(a - b) for a, b in zip(fields, expected)) < 0.02
                assert game.read("gMarioState.action") == int(row["action_hex"], 16)
        assert pairs == 0
        print(name, len(checkpoints), "US observations matched. No paired T11 wall push.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    replay(parser.parse_args().movie)
