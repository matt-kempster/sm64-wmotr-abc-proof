"""JP diagnostic. Supply parts of a four-field join at sample 3679 only."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
D = runpy.run_path(str(HERE/"late-neighbor.py"))
P,S,E,N,T90_ALT,T91 = (D[k] for k in ("P","S","E","N","T90_ALT","T91"))


def replay(movie,held):
    g = P["early"](movie,held)
    r = lambda k:g.read("gMarioState."+k)
    put = lambda k,v:g.write("gMarioState."+k,v)
    tick = lambda pad=N:S["tick"](g,pad,held)
    pushes = lambda:S["ENTRY"]["pushes"](g)
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior")==g.address("bhvExclamationBox")
            and g.read(p+".oPosX")==-6385 and g.read(p+".oPosZ")==5770]
    star = g.address("bhvSpawnedStar")
    start = g.save_state()
    for wall in (1190,1191):
        g.load_state(start)
        pads = P["pads"](*D["C"]["CASES"][wall])
        for k in range(3583,3678):
            tick(pads[k-3583] if k-3583<len(pads) else N)
        assert pushes()[-1]["surface"]+683==wall
        assert r("forwardVel")=={1190:-308.985321044921875,1191:-308.556365966796875}[wall]
        tick()
        tick()
        print("unchanged",wall,held,r("pos"),r("forwardVel"),r("faceAngle[1]"))
        base=g.save_state()
        x,z,v,b,tail = {
            1190:(1293.859130859375,-5696.80126953125,317.0357666015625,-13744,T90_ALT),
            1191:(1294.105224609375,-5689.0205078125,315.683746337890625,-13952,T91),
        }[wall]
        for mask in range(16):
            g.load_state(base)
            for i,(key,value) in enumerate([("pos[0]",x),("pos[2]",z),("forwardVel",v),("faceAngle[1]",b)]):
                if mask & (1<<i):put(key,value)
            tick()
            tick()
            events = pushes()
            walls = [e["surface"]+683 for e in events]
            if mask!=15:
                assert 903 not in walls
                continue
            assert walls==[903,1038] and events[0]["to"]==events[1]["from"]
            assert r("action")==E["AIR"] and r("forwardVel")==v-2
            assert r("pos")=={
                1190:[919.48223876953125,-2369.7158203125,-5597.8984375],
                1191:[919.40155029296875,-2369.536865234375,-5597.8447265625],
            }[wall]
            print(wall,held,mask,walls,r("pos"),r("forwardVel"))
            success = held and wall==1191
            for k,pad in enumerate(tail,3682):
                tick(pad)
                if k==3683:
                    assert r("action")==E["LAND"] and r("floor")==g.address("sSurfacePool[350]")
                if k<3742 or not success:
                    assert g.read(box+".oAction")==2
                if k==3742 and success:
                    assert g.read(box+".oAction")==3
                if k==3751 and success:
                    child, = [g.address(p) for p in pool if g.read(p+".behavior")==star
                              and g.read(p+".parentObj")==g.address(box)]
            print("result",hex(r("action")),g.read(box+".oAction"))
            if success:
                assert r("action")==0x1904 and r("usedObj")==child
            else:
                assert r("action")!=0x1904


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    args = ap.parse_args()
    for held in (True,False):
        replay(args.movie,held)
