"""Match the JP input states and both optimizers used in LowerPeaks.v."""
from pathlib import Path
import runpy
import sys

lib = runpy.run_path(str(Path(__file__).with_name("verify.py")))
E, bits = lib["E"], lib["bits"]
# slide x, slide z, signed forward speed, slide yaw, camera yaw, X,
# maximum magnitude word, edge magnitude word, release quarters
expected = {
    982: (3191634980, 1137180679, 3284664327, 10, 0, 3316871255,
          1137217426, 1137217396, 2),
    1131: (1059628537, 1137180611, 3284664211, -10, -20, 3319389947,
           1137225824, 1137225734, 4),
}


def verify(floor, wall, pads, record):
    game = E["STAGE"]["enter_slide"](False)
    for _, pad in E["inputs"](pads[:-1], False):
        E["advance"](game, False, pad)

    def field(name):
        return game.read("gMarioState." + name)

    x, z, s, yaw, camera, px, top, edge, quarters = expected[floor]
    assert field("action") == E["LAND"] and field("squishTimer") == 0
    assert field("pos[2]") == -1828
    assert field("floor") == game.address(f"sSurfacePool[{floor - 683}]")
    assert (field("slideYaw"), field("area.camera.yaw")) == (yaw, camera)
    keys = ("slideVelX", "slideVelZ", "forwardVel", "pos[0]")
    assert tuple(bits(field(k)) for k in keys) == (x, z, s, px)
    landing = game.save_state()
    for pad, best, action, steps in (
        ((0, -7, -128), top, E["SLIDE"], 4),
        (pads[-1], edge, E["AIR"], quarters),
    ):
        game.load_state(landing)
        E["advance"](game, False, pad)
        pushes = [e["surface"] + 683 for e in game.frame_log()
                  if e["type"] == "FLT_WALL_PUSH"]
        assert pushes == [wall] * steps and field("action") == action
        assert bits(-field("forwardVel")) == best
        if action == E["AIR"]:
            assert field("forwardVel") == record
        print(floor, pad, "speed", field("forwardVel"), "velocity",
              field("vel")[::2], "front contacts", pushes)


if __name__ == "__main__":
    for case in lib["cases"](Path(sys.argv[1])):
        verify(*case)
