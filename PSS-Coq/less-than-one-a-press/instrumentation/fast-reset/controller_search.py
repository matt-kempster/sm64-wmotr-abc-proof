"""Bounded controller search over complete JP Wafel states. No A in the input alphabet."""
import itertools
import math
import re
import time
from collections import Counter

from controller_starts import STARTS, begin, tick
from controller_observe import observe
import controller_transitions as moves

BUTTONS = {"B":0x4000, "Z":0x2000, "L":0x20, "R":0x10,
           "CU":8, "CD":4, "CL":2, "CR":1}
EVENTS = ("air", "takeoff", "landing", "pair", "launch", "box", "child", "pickup",
          "clear", "unlock", "neutral", "push", "reverse", "change", "request", "first")
MAX_UPDATES = 500000
MAX_LENGTH = 256


def check(ok, message):
    if not ok:
        raise ValueError(message)


def number(value, lo, hi, label, integer=False):
    check(type(value) in (int, float) and lo <= value <= hi and
          (not integer or value == int(value)), f"{label} must be in {lo}…{hi}.")
    return int(value) if integer else float(value)


def values(token, lo, hi):
    """Comma-separated integers and inclusive min:max[:step] ranges."""
    result = {}
    for segment in token.split(","):
        fields = segment.split(":")
        check(1 <= len(fields) <= 3 and all(re.fullmatch(r"-?[0-9]{1,4}", s) for s in fields),
              "Use integers, comma lists or ranges such as -128:127:16.")
        a = int(fields[0])
        b = int(fields[1]) if len(fields)>1 else a
        step = int(fields[2]) if len(fields)==3 else 1
        check(lo <= a <= b <= hi and step > 0, f"Use ascending {lo}…{hi} with positive step.")
        result.update(dict.fromkeys(range(a,b+1,step)))
    return tuple(result)


def buttons(token):
    if token == "-":
        return 0
    result = 0
    for name in token.upper().split("+"):
        check(name in BUTTONS, "Use -, B, Z, L, R or CU/CD/CL/CR. Set A only via the history option.")
        result |= BUTTONS[name]
    return result


def parse_program(program, horizon):
    check(isinstance(program,str) and len(program)<=8192, "Input schedule must fit 8,192 characters.")
    blocks = []
    combinations = 1
    for line in program.splitlines():
        items = line.partition("#")[0].split()
        if not items:
            continue
        durations = values(items[0],1,MAX_LENGTH)
        if len(items)==2 and items[1].lower()=="base":
            options = (durations,(None,),(0,),(0,))
        else:
            check(len(items)==4, "Each line needs duration buttons X Y, or duration base.")
            keys = tuple(dict.fromkeys(buttons(s) for s in items[1].split(",")))
            options = (durations,keys,values(items[2],-128,127),values(items[3],-128,127))
        combinations *= math.prod(map(len,options))
        blocks.append(options)
    check(sum(any(len(axis)>1 for axis in block) for block in blocks)<=32,
          "Use at most 32 variable blocks. Fixed input histories can fill the replay.")
    check(sum(max(opts[0]) for opts in blocks)<=horizon, "Longest schedule exceeds the replay length.")
    return blocks,combinations


def pad_string(pad):
    b,x,y = pad
    return " ".join(["+".join(name for name,mask in BUTTONS.items() if b&mask) or "-",str(x),str(y)])


def schedule(trace):
    return "\n".join(f"{sum(1 for _ in group)} {pad_string(pad)}"
                     for pad,group in itertools.groupby(row["pad"] for row in trace))


def settings(raw):
    check(isinstance(raw,dict), "Expected a search object.")
    limits = {"ticks":(1,MAX_LENGTH), "after":(1,MAX_LENGTH), "release":(0,MAX_LENGTH),
              "limit":(1,131072), "keep":(1,12)}
    q = dict(ticks=4, after=1, release=0, limit=4096, keep=5, history="held", program="", windows="",
             event="", action="", order="", tail="base", rank="physical")
    optional = {"through":(1,MAX_LENGTH), "floor":(0,2048), "min":(-65536,65536), "max":(-65536,65536),
                "physical":(0,65536), "travel":(0,65536), "yaw":(-32768,32767), "angle":(0,32768),
                "x":(-32768,32768), "z":(-32768,32768), "radius":(0,65536)}
    check(set(raw).issubset(set(q)|set(optional)|{"start"}),"Unknown search field.")
    q.update(raw)
    for k in ("start","history","event","action","order","tail","rank","windows"):
        check(isinstance(q.get(k),str) and len(q[k])<=256, "Invalid "+k)
    check(q["start"] in STARTS, "Select a replay prefix.")
    check(q["history"] in ("held","up","both"), "Select an A history.")
    check(q["tail"] in ("base","center"), "Choose baseline or center for the remaining updates.")
    check(q["event"] in ("",)+EVENTS, "Unknown event.")
    check(q["rank"] in ("physical","magnitude","position","angle","earliest"), "Choose a ranking.")
    for k,(lo,hi) in limits.items():
        q[k]=number(q[k],lo,hi,k,True)
    for k,(lo,hi) in optional.items():
        if q.get(k) is not None:
            q[k]=number(q[k],lo,hi,k,k in ("floor","yaw","angle","through"))
        else:
            q.pop(k,None)
    check(q["after"]<=q["ticks"] and q["release"]<=q["ticks"],"First scored update and A release must fit the length.")
    q.setdefault("through",q["ticks"])
    check(q["after"]<=q["through"]<=q["ticks"],"Last scored update must be between the first and the replay length.")
    q["starts"]=values(q["windows"].strip(),1,q["ticks"]) if q["windows"].strip() else ()
    check(len(q["starts"])<=moves.MAX_WINDOWS,"Choose up to eight transition start updates.")
    check(q["history"]!="up" or not q["release"], "A is already up.")
    check(("x" in q)==("z" in q), "Enter both X and Z.")
    check(("radius" not in q and q["rank"]!="position") or "x" in q, "Enter a target X and Z.")
    check(("angle" not in q and q["rank"]!="angle") or "yaw" in q, "Enter a target facing.")
    check(q.get("min",-65536)<=q.get("max",65536),"Speed limits are reversed.")
    order = q["order"].replace(","," ").replace("→"," ").split()
    check(all(s.isdecimal() and 683<=int(s)<=1813 for s in order), "Use ordered PSS wall numbers.")
    q["walls"] = list(map(int,order))
    q["action"]=q["action"].strip().lower()
    q["blocks"],q["size"]=parse_program(q["program"],q["ticks"])
    return q


def state(g, surfaces, before, index, sample, pad=None, held=False):
    row = observe(g,surfaces)
    row.update(index=index,sample=sample,held=held,pad=pad,
               horizontal=math.hypot(row["vx"],row["vz"]))
    tags = list(row["events"])
    if before is not None:
        for key,tag in (("request","clear"),("first","unlock")):
            if before[key] and not row[key]:
                tags.append(tag)
        if before["act"]!=row["act"]:
            tags.append("change")
        if before["speed"]*row["speed"]<0:
            tags.append("reverse")
        if "air" in tags and "air" not in before["events"]:
            tags.append("takeoff")
        if "air" not in tags and "air" in before["events"]:
            tags.append("landing")
        if "air" in tags and "pair" in tags:
            tags.append("launch")
    for key,tag in (("neutral","neutral"),("request","request"),("first","first"),("pushes","push")):
        if row[key]:
            tags.append(tag)
    row["events"]=list(dict.fromkeys(tags))
    return row


def evaluate(q, row, matched, previous=None):
    if not q["after"]<=row["index"]<=q["through"] or matched!=len(q["walls"]):
        return None
    if q["event"] and q["event"] not in row["events"]:
        return None
    if q["action"] and row["action"].lower()!=q["action"]:
        return None
    if "floor" in q and row["floor"]!=q["floor"]:
        return None
    if not q.get("min",-math.inf)<=row["speed"]<=q.get("max",math.inf):
        return None
    if row["horizontal"]<q.get("physical",0):
        return None
    if "travel" in q and math.hypot(row["x"]-previous["x"],row["z"]-previous["z"])<q["travel"]:
        return None
    distance = math.hypot(row["x"]-q["x"],row["z"]-q["z"]) if "x" in q else 0
    delta = abs((row["yaw"]-q.get("yaw",row["yaw"])+32768)%65536-32768)
    if distance>q.get("radius",math.inf) or delta>q.get("angle",32768):
        return None
    metric = {"physical":-row["horizontal"], "magnitude":-abs(row["speed"]),
              "position":distance, "angle":delta, "earliest":row["index"]}[q["rank"]]
    return (metric,distance,delta,-row["horizontal"],row["index"])

def parent_pads(q, number, first, base):
    """Decode a one-based schedule number, including inputs after an area exit."""
    index=number-1
    choices=[]
    for options in reversed(q["blocks"]):
        values=[]
        for axis in reversed(options):
            index,j=divmod(index,len(axis))
            values.append(axis[j])
        choices.append(tuple(reversed(values)))
    assert index==0
    pads=[]
    for duration,b,x,y in reversed(choices):
        for _ in range(duration):
            pads.append(base(first+1+len(pads)) if b is None else (b,x,y))
    while len(pads)<q["ticks"]:
        pads.append(base(first+1+len(pads)) if q["tail"]=="base" else (0,0,0))
    return pads


def search(movie,raw):
    """Yield incremental counts followed by one complete, serializable result.

    Split at variable inputs, then test movement changes. Prefixes are full JP
    snapshots. No two different states are merged when extending schedules.
    """
    q=settings(raw)
    meta=STARTS[q["start"]]
    histories={"held":[True],"up":[False],"both":[True,False]}[q["history"]]
    # Reserve a bounded companion pass, including replay of its parent.
    # Charge even the shared prefix to each trial for a conservative bound.
    slots=len(q["starts"]) or min(moves.MAX_WINDOWS,max(1,q["ticks"]-3))
    reserve=1+slots*moves.WIDTH
    count=min(q["limit"],q["size"],MAX_UPDATES//(len(histories)*q["ticks"])-reserve)
    output={"type":"result","query":raw,"prefix":meta,"size":str(q["size"]),
            "perHistory":count,"partial":count<q["size"],"runs":[]}
    yield {"type":"progress","size":str(q["size"]),"perHistory":count,"done":0,
           "total":count*len(histories),"phase":"Building JP prefix"}
    started=time.monotonic()
    for branch,held in enumerate(histories):
        g,surfaces,base=begin(movie,held,q["start"])
        first=meta["sample"]
        initial=state(g,surfaces,None,0,first,held=held)
        stats={"held":held,"initial":initial,"tested":0,"hits":0,"updates":0,"ended":0,
               "events":Counter(),"actions":Counter()}
        root=g.save_state()
        parent=None
        top={}
        path=[]
        last=time.monotonic()
        yield {"type":"progress","done":branch*count,"total":count*len(histories),
               "phase":"Inherited A" if held else "A up","hits":0}

        def advance(pad, counters=stats):
            i=len(path)+1
            keep_a=held and (not q["release"] or i<q["release"])
            # A failed route can unload PSS during the requested tail. Do
            # not poll the old camera or simulate a second level entry.
            try:
                tick(g,pad,keep_a)
            except AssertionError:
                if g.read("gCurrLevelNum")!=27:
                    return False
                raise
            if g.read("gCurrentArea").is_null():
                return False
            row=state(g,surfaces,path[-1] if path else initial,i,first+i,pad,keep_a)
            counters["updates"]+=1
            path.append(row)
            return True

        def rank_path(start):
            matched=0
            best=None
            previous=initial
            for row in path:
                for wall in row["pushes"]:
                    if matched<len(q["walls"]) and q["walls"][matched]==wall:
                        matched+=1
                if row["index"]>=start:
                    rank=evaluate(q,row,matched,previous)
                    if rank is not None and (best is None or rank<best):
                        best=rank
                previous=row
            return best

        def retain(table,best,number,**info):
            i=best[-1]
            row=path[i-1]
            # Collapse tied display rows only. Keep exploring every branch.
            key=tuple(row[k] for k in ("index","act","x","y","z","speed","yaw","vx","vy","vz",
                                        "floor","request","first","neutral"))+(tuple(row["pushes"]),)
            if key in table or (len(table)>=q["keep"] and best>=max(t[0] for t in table.values())):
                return
            table[key]=(best,dict(match=i,trace=path[:],program=schedule(path),number=number,**info))
            if len(table)>q["keep"]:
                del table[max(table,key=lambda k:table[k][0])]

        def score():
            nonlocal parent
            if len(path)<q["ticks"]:
                stats["ended"]+=1
            stats["tested"]+=1
            best=rank_path(1)
            # Keep the top match, or the first longest attempted schedule on
            # a miss. Selection never requires success at the target.
            priority=(best is None,best,-len(path))
            if parent is None or priority<parent[0]:
                parent=(priority,stats["tested"],path[:])
            stats["events"].update(sorted({tag for row in path for tag in row["events"]}))
            stats["actions"][path[-1]["action"] if len(path)==q["ticks"] else "area ended"]+=1
            if best is not None:
                stats["hits"]+=1
                retain(top,best,stats["tested"])

        def walk(depth):
            nonlocal last
            if depth==len(q["blocks"]):
                n=len(path)
                while len(path)<q["ticks"]:
                    if not advance(base(first+len(path)+1) if q["tail"]=="base" else (0,0,0)):
                        break
                score()
                del path[n:]
                if time.monotonic()-last>=0.25:
                    yield {"type":"progress","done":branch*count+stats["tested"],
                           "total":count*len(histories),"phase":"Inherited A" if held else "A up",
                           "hits":stats["hits"]}
                    last=time.monotonic()
                return
            options=q["blocks"][depth]
            n=len(path)
            saved=g.save_state() if any(len(axis)>1 for axis in options) else None
            for j,(duration,b,x,y) in enumerate(itertools.product(*options)):
                if j:
                    g.load_state(saved)
                for _ in range(duration):
                    if not advance(base(first+len(path)+1) if b is None else (b,x,y)):
                        # The rest of this branch can no longer affect play.
                        multiplicity=math.prod(len(a) for opts in q["blocks"][depth+1:] for a in opts)
                        for _ in range(min(count-stats["tested"],multiplicity)):
                            score()
                        break
                else:
                    yield from walk(depth+1)
                del path[n:]
                if stats["tested"]>=count:
                    return

        yield from walk(0)
        stats["rows"]=[v for k,v in sorted(top.values(),key=lambda t:t[0])]
        # Rebuild one parent from the same complete JP checkpoint, saving
        # only one intervention state at a time. Keep all original counts.
        _,number,original=parent
        recipe=parent_pads(q,number,first,base)
        assert recipe[:len(original)]==[p["pad"] for p in original]
        starts=sorted(moves.windows(original,q))
        alt=stats["transitions"]=dict(moves.counts(), parent=number, samples=[],
            families={}, rows=[], updates=0, skipped=sorted(set(q["starts"])-set(starts)))
        variants={}
        example=None
        g.load_state(root)
        phase="Movement transitions · "+("inherited A" if held else "A up")
        total=len(starts)*moves.WIDTH
        yield dict(type="progress",done=0,total=total,phase=phase)
        for start in starts:
            while len(path)<start-1:
                ref=original[len(path)]
                if not advance(ref["pad"],alt) or path[-1]!=ref:
                    raise AssertionError("JP prefix changed during transition replay")
            snap=g.save_state()
            entry=dict(moves.counts(),sample=first+start,index=start)
            alt["samples"].append(entry)
            signatures=set()
            for family,label,pads in moves.alternatives(recipe[start-1]):
                g.load_state(snap)
                trial=recipe[:]
                trial[start-1:start-1+len(pads)]=pads[:q["ticks"]-start+1]
                signatures.add(tuple(trial))
                for pad in trial[start-1:]:
                    if not advance(pad,alt):
                        break
                best=rank_path(start)
                obs=moves.compare(path,original,start,best is not None,q["ticks"],q["through"])
                obs["shortened"]=int(len(path)<start-1+len(pads))
                bucket=alt["families"].setdefault(family,moves.counts())
                for dest in (entry,bucket,alt):
                    moves.add(dest,obs)
                info=dict(family=family,variant=label,start=start)
                if best is not None:
                    retain(variants,best,alt["tested"],**info)
                # A failed search can still show useful action changes.
                if obs["actions"] and best is None:
                    i=next(i for i in range(start-1,min(len(path),len(original)))
                           if path[i]["act"]!=original[i]["act"])
                    strength=path[i]["horizontal"]
                    if example is None or strength>example[0]:
                        example=(strength,dict(match=i+1,trace=path[:],program=schedule(path),
                                              number=alt["tested"],diagnostic=True,**info))
                del path[start-1:]
                if time.monotonic()-last>=0.25:
                    yield dict(type="progress",done=alt["tested"],total=total,phase=phase)
                    last=time.monotonic()
            entry["distinct"]=len(signatures)
            g.load_state(snap)
            del snap
        alt["rows"]=[v for k,v in sorted(variants.values(),key=lambda t:t[0])]
        if not stats["hits"] and original:
            alt["rows"].append(dict(match=min(q["through"],len(original)),trace=original,
                                    program=schedule(original),number=number,reference=True))
        if example is not None:
            alt["rows"].append(example[1])
        output["runs"].append(stats)
        del root
        del g
    output["seconds"]=round(time.monotonic()-started,3)
    yield output
