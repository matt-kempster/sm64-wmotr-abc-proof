"""JP controller replays and action tests. No Mario state fields are supplied."""
import argparse
import csv
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
S = runpy.run_path(str(HERE/"starts.py"))
E,A,ENTRY,N = (S[k] for k in ("E","A","ENTRY","N"))
MASKS = [((i & 0xc0) << 7) | (i & 63) for i in range(256)]
# Step on which to test the next turn, last turn in that comparison, expected wall.
CHECK = {"tight":(3683,3683,1048), "east":(3700,3700,1044), "outer":(3749,3749,1044),
         "inner":(3709,3709,1044), "short":(3782,3782,1049), "exact44":(3700,3700,1044),
         "fast44":(3698,3698,1044), "return":(3714,3720,1044), "closer":(3790,3804,1044),
         "chain":(3744,3756,1044)}
FIELDS = ("route,trial,sample,action,x,y,z,vx,vy,vz,speed,yaw,floor,walls,first_person").split(",")


def routes():
    pads=S["paths"]()
    for label,base,j,x,y,u,v in [
        ("return","fast44",3621,-74,-112,-36,-77),
        ("closer","short",3603,79,-98,-33,-79),
        ("chain","east",3603,-109,92,-31,-76),
    ]:
        path = pads[base].copy()
        path[j-3585] = (0,x,y)
        path[-2] = (8,u,v)
        pads[label] = path
    return pads


def replay(movie,held,sweep):
    g,floors=S["start"](movie,held)
    base=g.save_state()
    paths=routes()
    rows=[]
    def rd(f):
        return g.read("gMarioState."+f)
    def tick(q=N,keep=held):
        S["tick"](g,q,keep)
    def movement():
        walls = [p["surface"]+683 for p in ENTRY["pushes"](g) if p["surface"]<968]
        return [f'{rd("action"):08x}',*rd("pos"),*rd("vel"),rd("forwardVel"),
                rd("faceAngle[1]"),floors.get(rd("floor"),-1)," ".join(map(str,walls)),
                int(bool(rd("input")&16))]
    count=0
    for name,(end,stop,wall) in CHECK.items():
        pads=paths[name]
        c=3583+len(pads)
        g.load_state(base)
        states={}
        log={}
        for n in range(3585,max(end+13,stop)+1):
            if n==c:
                early=g.save_state()
            if end-3<=n<=end:
                states[n]=g.save_state()
            tick(pads[n-3585] if n-3585<len(pads) else N)
            assert not ENTRY["pair"](g)
            if n in (c,c+1) or n>=end-3:
                log[n]=movement()
                if n<=end+1 or log[n][-2] or n==end+13:
                    rows.append([name,"original",n,*log[n]])
            if c+1<=n<=end:
                assert rd("action")==E["DECEL"] and rd("input")&16
                assert g.read("gCameraMovementFlags")&0x2000
        assert int(log[end][-2].split()[-1])==wall
        if name=="return":
            assert log[end][7:9]==[-274.88385009765625,-15939]
            assert [log[j][-2].split()[-1] for j in (3717,3720)]==["1186","1044"]
        if name=="closer":
            assert log[end][7:9]==[-197.01559448242188,-13582]
            assert [log[j][-2].split()[-1] for j in (3794,3799,3804)]==["1186","1041","1188"]

        if name=="chain":
            assert log[end][7:9]==[-242.07220458984375,-13941]
            assert [log[j][-2].split()[-1] for j in (3748,3752,3756)]==["1186","1041","1188"]

        # Try changing the action at the start of the coast, where the
        # first-person input flag is still clear. Keep subsequent sticks.
        for trial,b in [("omit",0),("Z",0x2000),("B",0x4000),("BZ",0x6000)]:
            g.load_state(early)
            for j in range(16):
                tick((b,*pads[-2][1:]) if j==0 else pads[-1] if j==1 else N)
                if j in (0,1,2,3,5,15):
                    rows.append([name,trial,c+j,*movement()])
            assert abs(rd("forwardVel"))<260

        # Start a button hold on any of the four final updates. In the
        # inherited case, also try releasing A and never pressing it again.
        if not sweep:
            continue
        for first,cp in states.items():
            for b in MASKS:
                for steer in (False,True):
                    for keep in ((True,False) if held else (False,)):
                        g.load_state(cp)
                        for n in range(first,end+1):
                            x,y=((-128,127) if n%2 else (127,-128)) if steer else (0,0)
                            tick((b,x,y),keep)
                            assert movement()==log[n],(name,n,b,steer,keep,movement(),log[n])
                        count+=1
    print(count,"button holds with initial A",held,flush=True)
    return rows


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--sweep",action="store_true")
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    rows=replay(args.movie,False,args.sweep)
    held=replay(args.movie,True,args.sweep)
    assert [r for r in rows if r[1]=="original"]==[r for r in held if r[1]=="original"]
    rows=[[a,*r] for a,records in (("up",rows),("held",held)) for r in records]
    FIELDS.insert(0,"A")
    path=HERE/"actions.csv"
    if args.write:
        with path.open("w",newline="") as f:
            csv.writer(f,lineterminator="\n").writerows([FIELDS]+rows)
    assert ENTRY["read_rows"](path)==[dict(zip(FIELDS,map(str,r))) for r in rows]
    print("Verified",len(rows),"observations across both A histories")
