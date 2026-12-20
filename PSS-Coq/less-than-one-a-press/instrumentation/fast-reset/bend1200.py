"""Collect the controller-start rows previously used for positive-join.md."""
from pathlib import Path
from collections import Counter
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))

ROOT=Path("build/pss-tyler")
OUT=ROOT/"bend1200"
BANK=("air1044/starts","angled-downhill/gen.starts","angled-downhill/all.starts",
      "charge-downhill/combined","downhill/triple","downhill/walk",
      "before1190/variants","late-branches/short","positive-join/kicks","positive-join/varied")

def bank():
    OUT.mkdir(exist_ok=True)
    with (OUT/"bank").open("w") as f:
        for i,file in enumerate(BANK):
            for j,line in enumerate((ROOT/file).read_text().splitlines(),1):
                v=line.split()
                if i==3:
                    r=[3611,*v[5:9],0,1782]
                elif i in (4,5):
                    r=[3613,*v[7:13]]
                else:
                    r=v[7:14]
                assert len(r)==7
                print(i,j,*r,file=f)

def aimed(movie):
    """Change camera and walking headings before the C-up walk."""
    from bisect import bisect_left
    import runpy
    from controller_starts import tick, _driver, UP, MOVE
    s=_driver()["S"]
    g,floors=s["start"](movie,True)
    info=runpy.run_path(str(Path(__file__).resolve().parent.parent/"rear-walk/walk.py"))
    sticks=info["sticks"](g)
    angles=sorted(sticks)
    wrap=info["wrap"]
    r=lambda name:g.read("gMarioState."+name)
    def aim(a,b=0):
        rel=wrap(a-r("area.camera.yaw"))
        i=bisect_left(angles,rel)
        best=min((angles[i-1],angles[i%len(angles)]), key=lambda h:abs(wrap(h-rel)))
        return b,*sticks[best]
    base=g.save_state()
    fast=s["paths"]()["fast44"]
    seen=set()
    count=0
    with (OUT/"aim").open("w") as out, (OUT/"sticks").open("w") as pads:
        for c in (0,1,2):
            g.load_state(base)
            for n,pad in enumerate(fast[:38],3585):
                tick(g,(c,*pad[1:]) if n==3604 else pad,True)
            cp=g.save_state()
            for a in range(-2048,1,160):
                for extra in (0,1,2):
                    g.load_state(cp)
                    steps=[]
                    for i in range(3+extra):
                        p=aim(a if i==0 else r("faceAngle[1]")-4096)
                        tick(g,p,True)
                        steps.append(p)
                    if r("action")!=0x04000440:
                        continue
                    before=g.save_state()
                    h=r("faceAngle[1]")
                    for change in range(-2048,2049,16):
                        g.load_state(before)
                        p=aim(h+change,UP)
                        tick(g,p,True)
                        tick(g,MOVE,True)
                        count+=1
                        if r("action")!=0x0400044a or r("forwardVel")>-330:
                            continue
                        key=(*r("pos"),r("forwardVel"),r("faceAngle[1]"),floors[r("floor")])
                        if key in seen:continue
                        seen.add(key)
                        print(10,len(seen),3627+extra,*key,file=out)
                        print(c,*(v for q in steps+[p] for v in q[1:]),file=pads)
            print("camera",c,"tested",count,"distinct",len(seen),flush=True)


def summarize():
    from ast import literal_eval
    for name in ("roads","turns"):
        stats=Counter()
        choices=Counter()
        with (OUT/name).open() as data:
            for line in data:
                stats["rows"]+=1
                _,_,*events=line.split()
                stats["pairs"]+=events.count("pair")
                turns=[v.split(",") for v in events if v!="pair"]
                walls=[int(x[0]) for x in turns]
                for i,wall in enumerate(walls):
                    if wall==1200:
                        stats["1200"]+=1
                        prev=walls[i-1] if i else None
                        choices[prev]+=1
                        later=walls[i+1:]
                        if 1193 in later and later[0]!=1193:
                            stats["intermediate"]+=1
                        if later[:1]==[1193] and i and int(turns[i-1][2])!=1532:
                            stats["changedDirect"]+=1
        print(name,stats,choices)
    summaries={True:Counter(),False:Counter()}
    with (OUT/"menu").open() as data:
        for line in data:
            assert not line.startswith("event ")
            if line.startswith("comparison "):
                _,held,_,result=line.split(" ",3)
                summaries[held=="True"].update(literal_eval(result.split("} ")[0]+"}"))
    print(summaries)
    for totals in summaries.values():
        assert totals["early"]==1080 and totals["road"]==8580 and not totals["roadMotion"]


if __name__=="__main__":
    if sys.argv[1:]==["--report"]:
        summarize()
    else:
        bank()
        if len(sys.argv)>1:
            aimed(Path(sys.argv[1]))
