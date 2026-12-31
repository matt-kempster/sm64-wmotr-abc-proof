"""JP Wafel comparisons for supplied T11 approaches. No controller-origin claim.

Use the normal castle camera prefix, then one supplied start from the table.
All following actions, collision checks and object interactions use game input.
"""
from collections import Counter
import csv
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from incoming1510 import start,initial,CENTER
from bidirectional_forward import run_suffix
from bidirectional_verify import finish

OUT=HERE.parents[1]/"build/t11-checks"
LOW=-2274.525390625
HIGH=-2269.000244140625
BASE=-2270.000244140625
LANES=(310.3404541015625,310.340484619140625)
ZREF=-5740.78564453125
XREF=1596.4561767578125
PADS=(CENTER,CENTER)+finish("land1510")
FIELDS="held start lane x_step z_step y face stored reset0 reset3 contact target box child pickup final pre_x pre_y pre_z pre_action camera0 camera1 speed3".split()


def place(g,cp,x,z,y,speed,face=-14216,stored=-14216):
    from relaunch_t11 import SIN
    initial(g,cp,12,y,stored,face,0)
    for k,p in ((0,x),(2,z)):
        g.write(f"gMarioState.pos[{k}]",p)
        g.write(f"gMarioObject.header.gfx.pos[{k}]",p)
    a=face%65536//16
    g.write("gMarioState.forwardVel",speed)
    for d,j,key in ((0,a,"X"),(2,(a+1024)%4096,"Z")):
        v=speed*SIN[j]
        g.write(f"gMarioState.vel[{d}]",v)
        g.write("gMarioState.slideVel"+key,v)


def play(g,s,cp,held,name,lane,i,j,y,face=-14216,stored=-14216,report=False):
    g.load_state(cp)
    if name!="unaltered":
        place(g,cp,XREF+i/8192,ZREF+j/2048,y,LANES[lane],face,stored)
    events={}
    checkpoints={}
    pre={}
    for p in run_suffix(g,s,held,-2,PADS,True):
        n=p["sample"]
        if n<=3:
            checkpoints[n]=p
            if report:
                print(n,p["action"],p["floor"],p["x"],p["y"],p["z"],p["speed"],p["yaw"],p["cam"],p["slide"]["timer"],p["slide"]["stored"],p["pushes"])
        if n==59:
            pre=p
        for e in ("box","child","pickup"):
            if e in p["events"]:
                events.setdefault(e,n)
        if "pickup" in events:
            break
    first=checkpoints[0]["slide"]
    last=checkpoints[3]
    equal=(last["x"],last["y"],last["z"],last["speed"],last["yaw"],last["slide"]["stored"])==(
        409.9150390625,-2401.808349609375,-5706.978515625,302.046539306640625,-13810,-13810)
    state=[lane,i,j,y,face,stored] if name!="unaltered" else [""]*6
    result=[int(held),name,*state,int(first["reset"]),int(last["slide"]["reset"]),
            int(first["pair"]),int(equal),*(events.get(k,"") for k in ("box","child","pickup")),n,
            *(pre.get(k,"") for k in ("x","y","z","action")),
            checkpoints[0]["cam"],checkpoints[1]["cam"],last["speed"]]
    if report:
        print(name,result,flush=True)
    return result


def sample(held):
    g,s,cp=start(held)
    yield play(g,s,cp,held,"unaltered",1,0,0,BASE,report=True)
    with (HERE/"t11-columns.csv").open() as f:
        pairs=[(int(r["x_steps"]),int(r["z_steps"])) for r in csv.DictReader(f)]
    assert len(pairs)==50
    for y in [BASE,LOW,HIGH]:
        for lane in [1,0]:
            for i,j in pairs:
                yield play(g,s,cp,held,"column",lane,i,j,y,report=i==0 and j==0 and y==BASE and lane==1)
    for i,j in [(1,0),(197,0),(0,-201),(197,-201),(97,-100),(98,-101)]:
        for y in [BASE,LOW,HIGH]:
            for lane in [1,0]:
                yield play(g,s,cp,held,"other",lane,i,j,y)
    for face in (-14224,-14209):
        for stored in (-14225,-14216):
            for y in (LOW,HIGH):
                for lane in (1,0):
                    yield play(g,s,cp,held,"angles",lane,0,0,y,face,stored)
    for y in (LOW-1/4096,HIGH+1/4096):
        yield play(g,s,cp,held,"outside-height",1,0,0,y,report=True)


def main():
    OUT.mkdir(parents=True,exist_ok=True)
    for held in (True,False):
        tally=Counter()
        with (OUT/("columns-held.csv" if held else "columns-released.csv")).open("w",newline="") as f:
            w=csv.writer(f,lineterminator="\n")
            w.writerow(FIELDS)
            for num,row in enumerate(sample(held),1):
                assert len(row)==len(FIELDS)
                w.writerow(row)
                tally[(row[1],*row[8:15])]+=1
                if num%50==0:
                    print(num,held,tally,flush=True)
                    f.flush()
        print("completed",held,num,tally,flush=True)
        normal=(62,71,174) if held else ("","","")
        expected=Counter()
        for kind,count,good in (("column",300,262),("other",36,0),("angles",16,8)):
            expected[(kind,1,1,1,1,*normal)]=good
            expected[(kind,1,1,1,0,*normal)]=count-good
        for kind,count in (("outside-height",2),("unaltered",1)):
            expected[(kind,0,0,0,0,"","","")]=count
        assert num==355 and tally==+expected


if __name__=="__main__":
    main()
