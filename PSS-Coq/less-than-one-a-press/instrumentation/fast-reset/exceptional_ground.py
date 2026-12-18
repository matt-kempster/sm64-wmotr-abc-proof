"""Check a controller prefix and prepared JP ground steps beneath three arches.

Run with the local JP Wafel Python and fast44.m64. See docs/exceptional-ground.md.
Kieran supplied the original opening. nim identified T11.
"""
from collections import defaultdict
from itertools import product
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
DOCS = HERE.parents[1] / "docs"
sys.path[:0] = [str(HERE), str(DOCS)]
from controller_starts import CENTER, _driver, _suffix, tick
from controller_observe import observe
from wall_geometry import read_mesh


def bounds(rows):
    """Conditional area bounds. No claim that the expanded boxes are exact tests."""
    mesh = read_mesh()
    assert mesh[1652][-1] == [[8192,-8191,-8191],[-8191,-8191,8192],[8192,-8191,8192]]
    assert mesh[1653][-1] == [[8192,-8191,-8191],[-8191,-8191,-8191],[-8191,-8191,8192]]
    assert set(rows) == {i for i, t in mesh.items() if abs(t[1]) <= .01}
    grid = defaultdict(list)
    for i in rows:
        vertices = mesh[i][-1]
        cells = [range((min(p[a] for p in vertices)-100)//128,
                       (max(p[a] for p in vertices)+100)//128+1) for a in (0, 2)]
        for cell in product(*cells):
            grid[cell].append(i)
    # An ordinary previous ground snap would need a floor at the raised Y.
    # Include every upward triangle whose XZ box overlaps the start box.
    for z,y,below,above in [(-1693,-1452,-1812,-1370),
                            (57,-1101,-1431,-1018),
                            (1690,-845,-1201,-763)]:
        heights = [(min(p[1] for p in t[-1]), max(p[1] for p in t[-1]))
                   for t in mesh.values() if t[1] > .01 and
                   all(min(p[a] for p in t[-1])-182 <= origin <= max(p[a] for p in t[-1])+182
                       for a,origin in ((0,1860),(2,z)))]
        assert all(hi <= below or lo >= above for lo,hi in heights)
        assert max(hi for lo,hi in heights if hi < y) == below
        assert min(lo for lo,hi in heights if lo > y) == above
        print("No static floor triangle in open height interval",z,below,above)
    out = []
    for axis in (0, 1):
        for sign in (-1, 1):
            # For one resolver pass, every static face sees the same initial XZ.
            # Charge every outward candidate the entire 101 units of allowance.
            hi = max(128 * (sign*cell[axis] + int(sign > 0)) +
                     101 * sum(sign*mesh[i][2*axis] > 0 for i in ids)
                     for cell, ids in grid.items())
            out.append(sign*hi)
    floor = [p for i,t in mesh.items() if i not in (1652,1653) and t[1]>.01 for p in t[-1]]
    extent = [(min(p[a] for p in floor),max(p[a] for p in floor)) for a in range(3)]
    print("Static pushes, final X and Z bounds",out,"other floor vertices",extent)
    assert out == [-8010,6804,-7444,7700]
    assert extent == [(-7688,6292),(-4587,7035),(-7167,7088)]


def run(movie, held, rows):
    g,s = _driver()["S"]["start"](movie,held)
    path = _suffix("fast-5057")
    for pad in path[:45]:
        tick(g,pad,held)
    p = observe(g,s)
    assert p["action"] == "decelerating" and p["first"] and p["yaw"] == 0
    root = g.save_state()
    turns = []
    for j,pad in enumerate(path[45:95],3630):
        before = p
        tick(g,pad,held)
        p = observe(g,s)
        if p["action"] != "decelerating":
            break
        if p["speed"]*before["speed"] < 0:
            w = p["wall"]
            d = abs((rows[w][0]-before["yaw"]+32768)%65536-32768) if w else None
            turns.append((j,w,d))
    print("5057, held",held,"through",j,"turns (sample,wall,incidence)",turns)
    assert all(d is not None and not 10922 <= d <= 21845 for _,_,d in turns)

    for y,z,floor,a,b,ceiling in [(-1452,-1693,1220,1672,1679,-1421),
                                   (-1101,57,1231,1715,1719,-1070),
                                   (-845,1690,1246,1754,1760,-814)]:
        for dy in (0,-60,-380):
            g.load_state(root)
            # Position, yaw and speed are supplied. Game recomputes floor,
            # wall and velocity. The panel and other objects are far away.
            for k,v in zip(("pos[0]","pos[1]","pos[2]","forwardVel","faceAngle[1]"),
                           (1860.,float(y+dy),float(z),-350.,-15000)):
                g.write("gMarioState."+k,v)
            tick(g,CENTER,held)
            p = observe(g,s)
            log = g.frame_log()
            steps = [e for e in log if e["type"]=="FLT_BEGIN_MOVEMENT_STEP"]
            start, = [e for e in log if e["type"]=="FLT_EXECUTE_ACTION"]
            contact = [e["to"] for e in log if e["type"]=="FLT_WALL_PUSH"]
            print("prepared",y+dy,z,"quarters",len(steps),"wall",p["wall"],
                  "after",p["speed"],p["yaw"],"floor",p["floor"],p["floorHeight"],
                  "start",start["pos"],"last push",contact[-1:] or None)
            assert p["action"]=="decelerating" and start["faceAngle"][1]==-15000
            assert g.read("gMarioState.ceilHeight")==ceiling
            if dy==-380:
                assert len(steps)==4 and not p["pushes"] and p["speed"]==-349 and p["yaw"]==-15000
                continue
            assert p["floor"]==floor and p["y"]>p["floorHeight"]+100
            assert p["y"]+160>=ceiling and len(steps)==1 and p["speed"]==349
            assert [p["x"],p["y"],p["z"]]==start["pos"]
            if dy==-60:
                assert not p["pushes"] and p["wall"] is None and p["yaw"]==-15000
            else:
                assert p["wall"]==b and p["pushes"]==[a,b] and p["yaw"]==15000
                assert abs((rows[b][0]+15000+32768)%65536-32768)==17768
                assert contact[-1][1]==y+60 and abs(contact[-1][2]-z)<24


if __name__=="__main__":
    rows = runpy.run_path(str(DOCS/"wall-orders.py"))["read_table"]()
    bounds(rows)
    for held in (True,False):
        run(Path(sys.argv[1]), held, rows)
