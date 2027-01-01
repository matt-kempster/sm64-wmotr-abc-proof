"""Exact HillRoute comparison and controller exits from recorded brushes."""
from fractions import Fraction as F
from pathlib import Path
from collections import Counter
import csv
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from hill_brush import origin, normals, sticks, tick, observe


def rows(name):
    with Path("build/brush-"+name+".csv").open() as f:
        return list(csv.DictReader(f))


def square(row):
    return sum(F(float(row[k]))**2 for k in ("vx","vz"))


def excess(row):
    return square(row)+20*F(float(row["y"]))+77588


def compare():
    # Recompute using the exact dyadic values recovered from the JP trace.
    # HillFuel.cost + HillRoute.response makes K + 20h nonincreasing
    # when K' exceeds 16.01. |y-h| <= .4 at both ends allows at most 16.
    xs=[r for r in rows("east-gain") if 6732<=int(r["sample"])<=6741]
    assert [int(r["sample"]) for r in xs]==list(range(6732,6742))
    assert all(r["floor"]=="1404" and r["wall"]=="784" and int(r["pushes"])>=3 for r in xs)
    assert all(square(r)>F(1601,100) and excess(r)<0 for r in xs)
    delta=excess(xs[-1])-excess(xs[0])
    assert delta>16
    print("784 same floor",float(delta),"minimum increase in K + 20h",float(delta-16))
    for name,n in [("west-streak",98),("west-inward-pressure",18),("east-streak",94),("east-east",13)]:
        xs=rows(name)[-n:]
        assert all(float(r["inward"])>1 and int(r["pushes"])>0 for r in xs)
        print(name, xs[0]["sample"],xs[-1]["sample"],"walls",sorted({r["wall"] for r in xs}),
              "drop",float(xs[0]["y"])-float(xs[-1]["y"]),"end inward",xs[-1]["inward"])


def exits(name):
    side=name.split("-")[0]
    g,faces,last=origin(side)
    tab=sticks(g)
    wall=normals()
    read=lambda k:g.read("gMarioState."+k)
    act=read("action")
    best={}
    c=Counter()
    def note(k,v,info):
        if k not in best or best[k][0]<v:
            best[k]=v,info
    for row in rows(name):
        last+=1
        assert int(row["sample"])==last
        tick(g,tuple(int(row[k]) for k in ("buttons","sx","sy")))
        assert read("pos")==[float(row[k]) for k in ("x","y","z")]
        assert (read("slideVelX"),read("slideVelZ"))==(float(row["vx"]),float(row["vz"]))
        if float(row["inward"])<=1:continue
        c["roots"]+=1
        y0=read("pos[1]")
        base=g.save_state()
        for a in range(-32768,32768,2048):
            g.load_state(base)
            c["turns"]+=1
            for j in range(1,65):
                tick(g,tab[(read("slideYaw")+a-read("area.camera.yaw"))%65536])
                if read("action")!=act:
                    c["action exits"]+=1
                    break
                x,y,z=read("pos")
                vx,vz=read("slideVelX"),read("slideVelZ")
                w=faces.get(read("wall"))
                nx,nz=wall.get(w,(0,0))
                d=vx*vx+vz*vz+20*y+77588
                info=(last,a,j,x,y,z,vx,vz,w)
                c["slide updates"]+=1
                note("rise",y-y0,info)
                note("D",d,info)
                note("uphill speed",-vz,info)
                if -nx*vx-nz*vz>1:
                    note("inward uphill speed",-vz,info)
                if w in (783,784) and vx>=20.4:
                    note("784 high-X uphill speed",-vz,info)
                if z>4200 or y< -4484:break
        g.load_state(base)
    p=observe(g,faces)
    assert "child" in p["events"] and "pickup" not in p["events"]
    print(name,sorted(c.items()),flush=True)
    for k,(v,info) in best.items():
        print(k,round(v,6),tuple(round(t,5) if t is not None else None for t in info),flush=True)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions")
    compare()
    for route in ("east-east","east-park","east-gain","west-inward-pressure","west-streak","east-streak"):
        exits(route)
