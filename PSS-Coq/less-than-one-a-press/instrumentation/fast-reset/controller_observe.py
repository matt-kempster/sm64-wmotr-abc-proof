"""Read one completed JP update without changing the game or advancing it.

Start observing before the box is destroyed, as in the controller starts.
Tags describe this update. Keep first occurrences per input history.
"""
from functools import lru_cache


_POOL = tuple(f"gObjectPool[{i}]" for i in range(240))


class _Objects:
    """The PSS box's pool slot survives as a parent pointer after deletion."""

    def __init__(self, g):
        self.names = {act: name[4:].lower().replace("_", " ")
                      for act, name in g.mario_action_names().items()}
        self.box_behavior = g.address("bhvExclamationBox")
        self.star_behavior = g.address("bhvSpawnedStar")
        self.box, = [p for p in _POOL
                     if g.read(p + ".behavior") == self.box_behavior
                     and g.read(p + ".oPosX") == -6385
                     and g.read(p + ".oPosZ") == 5770]
        self.parent = g.address(self.box)
        self.child_hint = None

    def star(self, g, path, used):
        # The child is already inactive on the pickup update. Reject other
        # inactive slots, which may retain old behavior and parent fields.
        return (g.read(path + ".behavior") == self.star_behavior
                and g.read(path + ".parentObj") == self.parent
                and (g.read(path + ".activeFlags") & 1 or g.address(path) == used))

    def events(self, g, act, tags):
        if (g.read(self.box + ".behavior") == self.box_behavior
                and g.read(self.box + ".activeFlags") & 1):
            action = g.read(self.box + ".oAction")
            if action == 3:
                tags.append("box")
            return action

        # The box slot can be reused a single update after spawning the star.
        # The hint can also refer to a different branch after load_state.
        used = g.read("gMarioState.usedObj") if act == 0x1904 else None
        if not self.child_hint or not self.star(g, self.child_hint, used):
            self.child_hint = next((p for p in _POOL if self.star(g, p, used)), None)
        if self.child_hint:
            tags.append("child")
            if g.address(self.child_hint) == used:
                tags.append("pickup")
        return None


@lru_cache(maxsize=2)
def _objects(g):
    # One JP game per A history. Only the pool layout and names are fixed.
    return _Objects(g)


def observe(g, surfaces):
    """Return JSON-compatible post-update state and ordered static wall pushes."""
    objects = _objects(g)
    read = g.read
    x, y, z = read("gMarioState.pos")
    vx, vy, vz = read("gMarioState.vel")
    act = read("gMarioState.action")
    bits = read("gMarioState.input")
    tags = []
    if act & 0x0800:  # ACT_FLAG_AIR
        tags.append("air")

    pushes = []
    last = None
    for event in g.frame_log():
        if event["type"] != "FLT_WALL_PUSH":
            continue
        wall = surfaces.get(g.address(f"sSurfacePool[{event['surface']}]"))
        if (wall in (1034, 1038) and pushes and pushes[-1] == 903
                and last == event["from"] and "pair" not in tags):
            tags.append("pair")
        pushes.append(wall)
        last = event["to"]

    box_action = objects.events(g, act, tags)
    return dict(
        x=x, y=y, z=z, speed=read("gMarioState.forwardVel"),
        yaw=read("gMarioState.faceAngle[1]"), vx=vx, vy=vy, vz=vz,
        floor=surfaces.get(read("gMarioState.floor")),
        floorHeight=read("gMarioState.floorHeight"),
        wall=surfaces.get(read("gMarioState.wall")), pushes=pushes,
        action=objects.names.get(act, f"0x{act:08x}"), act=act,
        request=bool(read("gCameraMovementFlags") & 0x2000),
        first=bool(bits & 0x10), neutral=bool(bits & 0x20), input=bits,
        cam=read("gMarioState.area.camera.yaw"), mode=read("gMarioState.area.camera.mode"),
        boxAction=box_action, events=tags,
    )
