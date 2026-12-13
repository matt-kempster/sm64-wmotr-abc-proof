"""Check prepared cycles at three rail locations using Kieran's movie for the common landing action."""

import argparse
import csv
import hashlib
import math
from pathlib import Path
import runpy
import struct


HERE = Path(__file__).resolve().parent
MOVIE_HASH = "4c23be7497b889dc065f0beea0704d1cff5a4ffddeaa2e5d843219a9fdf44a8c"
# This study consumes only inputs 34 through 809. The exact-incoming-room
# variant preserves the original first 1987 inputs and changes the return.
ROOM_HASH = "bea431f29a32cfbc78a149496851577d98dc35bd2188186816ca555cbfd347de"
FREEFALL = 0x0100088C
FREEFALL_LAND = 0x04000471

# Ordered vertices identify the floor exactly. Positions are float32 coordinates
# after placing the prepared landing, before running any measured inputs.
CASES = {
    1131: ([(-6841, -3788, -2797), (-6942, -3788, -2815), (-6972, -3931, -1794)],
           [-6972.0009765625, -3926.23779296875, -1828.0], 1, 899, -333.5166015625),
    1541: ([(2275, -1812, -1477), (2275, -1945, -2810), (1456, -1945, -2810)],
           [2275.75, -1826.068359375, -1618.0], -1, 1609, -200.97454833984375),
    982: ([(-5845, -3931, -1778), (-5743, -3931, -1777), (-5721, -3839, -2592)],
          [-5742.24853515625, -3925.2431640625, -1828.0], 1, 2293, -401.0572509765625),
}


def uphill_return(game, advance):
    def stick(angle):
        cam = game.read("gMarioState.area.camera.yaw") * math.tau / 65536
        return round(117 * math.sin(angle - cam)), round(-117 * math.cos(angle - cam))

    opportunities = 0
    for _ in range(30):
        if game.read("gMarioState.pos")[1] == -4587 and game.read("gMarioState.forwardVel") < -300:
            opportunities += 1
            if opportunities == 4:
                break
        advance(game, 0, *stick(-1.1))
    assert opportunities == 4
    x, y = stick(34 * math.pi / 36)
    advance(game, 8, x, y)
    advance(game, 0, x, y)
    for _ in range(74):
        advance(game)
    assert game.read("gMarioState.pos") == [1097.4638671875, -2379.92724609375, -5827.74609375]
    assert game.read("gMarioState.forwardVel") == 272.09930419921875
    print("T11 return", game.read("gMarioState.pos"), game.read("gMarioState.forwardVel"))


def run(movie):
    raw = movie.read_bytes()
    assert hashlib.sha256(raw).hexdigest() in (MOVIE_HASH, ROOM_HASH)
    pads = list(struct.iter_unpack(">Hbb", raw[1024:]))
    startup = runpy.run_path(str(HERE.parent / "normal-entry" / "replay.py"))
    game = startup["enter_slide"]()
    advance = startup["advance"]
    for pad in pads[34:810]:
        advance(game, *pad)
    assert game.read("gMarioState.action") == FREEFALL_LAND
    landing = game.save_state()
    floor_by_vertices = {}
    for i in range(game.read("gSurfacesAllocated")):
        key = tuple(tuple(game.read(f"sSurfacePool[{i}].vertex{j}")) for j in (1, 2, 3))
        floor_by_vertices[key] = game.address(f"sSurfacePool[{i}]")
    inputs = {}
    with (HERE / "alternate-seam-inputs.csv").open(newline="") as stream:
        for row in csv.DictReader(stream):
            inputs.setdefault(row["trial"], []).append((int(row["x"]), int(row["y"])))

    for trial in inputs:
        face = int(trial.split("-")[0])
        vertices, position, sign, duration, endpoint = CASES[face]
        angle = 0 if sign == 1 else math.pi
        if trial == "1541-exact":
            position = [2275.875, position[1], position[2]]
            angle -= 0.004
            duration, endpoint = 100, -106.17469787597656
        game.load_state(landing)
        floor = floor_by_vertices[tuple(vertices)]
        # The initial placement, floor, velocity, and heading are supplied.
        # Preserve the landing action and other fields of the common state.
        heading = round(angle * 65536 / math.tau)
        vx, vz = 100 * math.sin(angle), 100 * math.cos(angle)
        for i, value in enumerate(position):
            game.write(f"gMarioState.pos[{i}]", value)
            game.write(f"gMarioObject.header.gfx.pos[{i}]", value)
        fields = {"floor": floor, "floorHeight": position[1], "vel[0]": vx,
                  "vel[1]": -4.0, "vel[2]": vz, "slideVelX": vx,
                  "slideVelZ": vz, "forwardVel": -100.0,
                  "slideYaw": (heading + 32768) % 65536 - 32768,
                  "faceAngle[1]": heading % 65536 - 32768}
        for name, value in fields.items():
            game.write("gMarioState." + name, value)
        assert len(inputs[trial]) == duration
        for step, (x, y) in enumerate(inputs[trial], 1):
            advance(game, 0, x, y)
            if step % 2:
                assert game.read("gMarioState.action") == FREEFALL
                assert game.read("gMarioState.floorHeight") == -8191.0
            else:
                assert game.read("gMarioState.action") == FREEFALL_LAND
                assert game.read("gMarioState.floor") == floor
            if face == 982 and step == 1787:
                assert game.read("gMarioState.forwardVel") == -333.15545654296875
        assert game.read("gMarioState.forwardVel") == endpoint
        print("Floor", face, "after", duration, "updates", game.read("gMarioState.pos"), endpoint)

        if face == 982:
            advance(game, 0, 0, -117)
            assert game.read("gMarioState.pos")[2] == -1427.79296875
            airborne = game.save_state()
            for _ in range(20):
                advance(game)
            assert game.read("gMarioState.pos") == [-5806.9443359375, -4587.0, 6122.515625]
            assert game.read("gMarioState.forwardVel") == -357.9071350097656
            print("Finish room", game.read("gMarioState.pos"), game.read("gMarioState.forwardVel"))
            game.load_state(airborne)
            uphill_return(game, advance)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    run(parser.parse_args().movie)
