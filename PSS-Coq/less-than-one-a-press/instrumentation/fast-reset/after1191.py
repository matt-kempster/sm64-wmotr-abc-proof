"""JP controls and contact histories on the four updates after 1191."""
from pathlib import Path
import runpy
import sys

D = Path(__file__).parent
T = runpy.run_path(str(D/"twice.py"))
S, N = T["S"], T["N"]


def run(movie,held,quick=False):
    g,floors = S["start"](movie,held)

    def tick(p=N):
        S["tick"](g,p,held)

    def r(key):
        return g.read("gMarioState."+key)

    def walls():
        return tuple(e["surface"]+683 for e in S["ENTRY"]["pushes"](g))

    def state():
        return (*r("pos"),r("forwardVel"),r("faceAngle[1]"),floors.get(r("floor")),
                r("action"),r("input") & 16,r("area.camera.mode"),
                g.read("gCameraMovementFlags") & 0x2000)

    for i in range(3585,3672):
        tick(T["PATH"][i-3585] if i<=3608 else N)
        if i==3661:
            assert walls()[-1]==1201 and r("faceAngle[1]")==18402
            g.write("gMarioState.faceAngle[1]",20560)
    assert walls()[-1]==1191 and state()[:6]==(
        1358.294921875,-2300.054443359375,-6423.3779296875,-319.7767333984375,32706,1501)
    start = g.save_state()
    # Two prepared comparisons from the same point. Keep signed speed.
    g.load_state(start)
    g.write("gMarioState.faceAngle[1]",-9325)
    turns = []
    for j in range(4):
        before = r("forwardVel")
        tick()
        if r("forwardVel")*before < 0:
            turns.append((j+1,walls()[-1],r("faceAngle[1]")))
    print("detour",held,turns,state())
    assert turns==[(1,1191,-2945),(4,1037,-15263)]
    assert state()[:6]==(1175.1668701171875,-2327.306640625,-5474.705078125,
                        -315.7767333984375,-15263,1510)

    # Another point along the 1191 offset, still on floor 1501.
    g.load_state(start)
    g.write("gMarioState.pos",[1551,-2288.53271,-6294.90771])
    g.write("gMarioState.floorHeight",-2288.53271)
    g.write("gMarioState.faceAngle[1]",25392)
    for j in range(3):
        tick()
    print("drop",held,state())
    assert state()[:7]==(943.432861328125,-2374.010986328125,-5583.98046875,
                        -316.7767333984375,25392,1653,0x0100088C)
    air = g.save_state()
    outcomes = {}
    for b in (0,0x4000,0x2000,0x6000,0x4008,8):
        for x in (-100,0,100):
            for y in (-100,0,100):
                g.load_state(air)
                landed = False
                for j in range(1,23):
                    tick((b,x,y))
                    row = state()
                    ws = walls()
                    assert not any(u==903 and v in (1034,1038) for u,v in zip(ws,ws[1:]))
                    if j==1:
                        outcomes.setdefault(hex(row[6]),[]).append(row[3])
                        if (b,x,y)==N:
                            print("center",held,row,ws)
                            assert ws==(901,903) and row[3]==-314.4267272949219
                            assert row[7:]==(0,9,0)
                        if b==0x2000:
                            assert row[3]==0
                    if j==2 and b & 0x4000:
                        assert row[3]==-16
                    if row[5]==1033:
                        assert b==0x2000
                        if not landed and row[1]==r("floorHeight"):
                            if (x,y)==(0,0):
                                print("ground pound",held,j,row)
                            landed = True
                assert landed==(b==0x2000)
    print("first airborne action",held,{k:(len(v),min(v),max(v)) for k,v in outcomes.items()})
    assert {k:len(v) for k,v in outcomes.items()}=={
        '0x100088c':18,'0x10208b0':27,'0x8008a9':9}
    g.load_state(start)
    if quick:
        return

    reference = []
    for k in range(4):
        tick()
        reference.append((state(),walls()))
        print("reference",held,3672+k,*reference[-1],flush=True)
    assert reference[-1][0][3:5]==(-315.7767333984375,32706)
    assert reference[-1][1]==(1041,)

    def play(k,history):
        if k==4:
            return 1
        count = 0
        cp = g.save_state()
        for b in range(16):
            g.load_state(cp)
            tick((b,0,0))
            assert (state(),walls())==reference[k],(history+[b],state(),walls())
            count += play(k+1,history+[b])
        return count

    g.load_state(start)
    count = play(0,[])
    print("C masks",held,count,flush=True)
    assert count==65536
    # A separate set of directional inputs and changing B, Z, L, R.
    pads = [(0,0,0),(0x4000,-100,0),(0x2000,100,0),(0x6000,0,100),
            (0x4010,0,-100),(0x2020,-90,90),(0x18,90,90),(0x24,90,-90),
            (0x4008,-90,-90),(0x2001,8,0),(0x4002,7,0),(0x6010,0,0)]
    def mix(k):
        if k==4:
            return 1
        count = 0
        cp = g.save_state()
        for p in pads:
            g.load_state(cp)
            tick(p)
            assert (state(),walls())==reference[k],(p,state(),walls())
            count += mix(k+1)
        return count
    g.load_state(start)
    count = mix(0)
    print("mixed",held,count,flush=True)
    assert count==20736


if __name__=="__main__":
    for inherited in (True,False):
        run(Path(sys.argv[1]),inherited,"--quick" in sys.argv[2:])
