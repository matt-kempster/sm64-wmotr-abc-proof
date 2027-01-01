"""Verify archived 784 returns from the window without running the search."""
from pathlib import Path
import csv
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from brush_alt784 import history, origin
from steer784 import opening, replay, FIELDS

base=Path(__file__).resolve().parent


def check(g,mesh,root,t,name,action):
    with (base/(name+".csv")).open() as f:
        rows=list(csv.DictReader(f))
    pads=[tuple(int(q[k]) for k in ("buttons","sx","sy")) for q in rows]
    assert all(b==32768 for b,_,_ in pads)
    result=replay(g,mesh,root,t,pads,action)
    assert len(rows)==len(result)>0
    for q,row in zip(rows,result):
        # The raw game fields are exact. The last two derived fields use
        # the normal of 784, even when the reported wall changes.
        for k,v in zip(FIELDS,row):
            if v is None:assert not q[k]
            else:assert float(q[k])==v,(name,row[0],k)
    print(name,len(rows),rows[-1]["sample"],rows[-1]["y"],flush=True)


if __name__=="__main__":
    if not __debug__:raise SystemExit("Assertions required")
    g,mesh,roots=opening([6640,6670,6692])
    for t,label in ((6640,"steer784_charged"),(6640,"steer784_equal13"),
                    (6670,"steer784_highX"),(6692,"steer784_streak"),
                    (6640,"turn784_charged_gain"),(6670,"turn784_highX_gain"),
                    (6670,"cross779_lower"),(6670,"cross779_upper"),
                    (6670,"cross779_early"),(6670,"cross779_lift"),
                    (6670,"cross779_return"),(6670,"cross779_gain"),
                    (6640,"cross779_touch")):
        check(g,mesh,roots[t],t,label,"butt slide")
    h,faces,roots=origin(history("belly"),[6636])
    for label in ("brush784_trim","brush784_pair","brush784_early",
                  "turn784_trim_gain","turn784_least_gain","cross779_belly"):
        check(h,faces,roots[6636],6636,label,"stomach slide")
