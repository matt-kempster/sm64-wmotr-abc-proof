"""JP probes before 1184. Kieran provided the opening and nim found T11.

Start at the ordinary PSS window warp, with inherited A or with A up.
Use only pads in PSS. Restore complete earlier controller checkpoints.
"""
import argparse
import sys
from collections import Counter
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import CENTER, UP, B, Z, MOVE, _driver
from controller_transitions import MOTION, alternatives
from movement1512 import advance
from steer1026 import brief
from check_air1026 import schedules

OUT=Path("build/pss-tyler/launch1184")

def paths():
    bank=_driver()["S"]["paths"]()
    def path(key,last,changes):
        return dict(enumerate(bank[key][:last-3584],3585))|changes
    yield "direct",schedules()["fast"],3661,3669,1184,321.783966,8508
    yield "via1201",path("east",3625,{
        3601:(0,-39,-114),3602:(0,45,-122),3603:(0,11,11),3604:(1,-6,-5),
        3626:(UP,-72,-125),3627:MOVE}),3687,3699,None,288.171204,19402
    yield "via1026",path("fast44",3622,{
        3603:(0,-83,-98),3604:(2,-6,-5),3623:(0,-32,-107),3624:(0,-79,-118),
        3625:(0,-103,-127),3626:(0,-57,-100),3627:(UP,-30,-105),3628:MOVE
    }),3682,3701,None,287.599060,21351
    yield "brush",path("via1136",3609,{
        3610:(0,-66,24),3611:(UP,-30,-128),3612:MOVE}),3662,3686,None,304.311310,-4196
    yield "fastBrush",path("fast44",3606,{
        3602:(0,2,-126),3603:(0,-36,-121),3607:(0,-63,-98),3608:(0,-118,-40),
        3609:(0,-102,-119),3610:(0,-122,-26),3611:(UP,-30,-127),3612:MOVE
    }),3662,3686,None,304.374023,-4196

def held_sequences(length):
    # Test each combination of the B, Z, L, R and C buttons with each
    # of five fixed sticks, applying the same pad throughout the interval.
    for keys in range(256):
        mask=(keys&63)|((keys&192)<<7)
        assert not mask&0x8000
        for stick in [(0,0),(-120,0),(120,0),(0,-120),(0,120)]:
            yield [(mask,*stick)]*length

def replay(g,s,root,held,row,menu):
    name,path,first,last,wall,v,yaw=row
    cu=max(path)-1
    late={first-1,first,first+1,last-1,last}
    if name=="direct":late|={3664,3665,3666}
    early={cu-1,cu,cu+1}
    saves,trace={},{}
    turns=[]
    g.load_state(root)
    end=last+4
    for t in range(3585,end+1):
        if t in late|early|{last+1}:saves[t]=g.save_state()
        p=advance(g,s,path.get(t,CENTER),held)
        assert p is not None and "pair" not in p["events"]
        trace[t]=p
        if t>max(path) and trace[t-1]["speed"]*p["speed"]<0:turns.append((t,p["wall"]))
        if t in (first,last,last+1) or t in (3657,3658,3682,3683) and name in ("direct","via1201"):
            print(name,held,t,*brief(p))
    p=trace[last]
    assert abs(p["speed"]-v)<.001 and p["yaw"]==yaw
    assert p["wall"]==wall if wall else p["action"]=="freefall"
    print(name,held,"turns",turns,flush=True)
    if not menu or name=="fastBrush":return
    for label,window in (("early",early),("late",late),("long",{first-1}),("after",{last+1})):
        counts=Counter()
        for t in sorted(window):
            finish=last if label=="long" else end
            sequences=held_sequences(finish-t+1) if label=="long" else (
                seq for _,_,seq in alternatives(path.get(t,CENTER)))
            for seq in sequences:
                g.load_state(saves[t])
                flags={"tests"}
                for n in range(t,finish+1):
                    pad=seq[n-t] if n-t<len(seq) else path.get(n,CENTER)
                    q=advance(g,s,pad,held)
                    if q is None:
                        flags.add("exit")
                        break
                    if any(q[key]!=trace[n][key] for key in MOTION):flags.add("motion")
                    if q["action"]!=trace[n]["action"]:flags.add("action")
                    if not q["first"] and not q["request"] and n>=first:
                        flags.add("steer")
                        if abs(q["speed"])>=306:flags.add("steer306")
                    if n>=first and "air" in q["events"] and abs(q["speed"])>=306:flags.add("air306")
                    if q["floor"]==1509 and q["vx"]<0:flags.add("west")
                    flags.update(set(q["events"])&{"pair","pickup","box","child"})
                counts.update(flags)
        print(name,held,label,counts,flush=True)

def summary():
    for table in "abr":
        rows=[line.split() for line in (OUT/table).read_text().splitlines()]
        print(table)
        for row in rows:
            if not row[0].startswith("fast12"):
                print(*row)
        for wall in (1201,1202):
            pos=[(int(r[9]),int(r[1])) for r in rows if r[0].startswith("fast%d."%wall) and float(r[8])>0]
            if pos:print(wall,"positive 306+",sum(n for h,n in pos),min(pos)[0],max(pos)[0])

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--menu",action="store_true")
    ap.add_argument("--summary",action="store_true")
    args=ap.parse_args()
    if args.summary:summary()
    for held in (True,False):
        game,surfaces=_driver()["S"]["start"](args.movie,held)
        root=game.save_state()
        for row in paths():
            replay(game,surfaces,root,held,row,args.menu)
