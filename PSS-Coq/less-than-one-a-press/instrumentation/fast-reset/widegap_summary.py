"""Keep interval results separate from the finite set of prepared joins."""
import csv
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
build = here.parents[1] / "build"
with (here / "lead19.csv").open() as f:
    groups = {(int(r["floor"]), int(r["bounce_update"]), int(r["subsequent_moves"])): r
              for r in csv.DictReader(f)}
gap, sample, edge, above = {}, {}, [], []
for line in (build / "widegap.log").read_text().splitlines():
    r = line.split()
    if r[0] == "group":
        f,j,n,cells,bins,calls,*masks = map(int, r[1:])
        key = f,j,n
        assert key not in gap and cells == int(groups[key]["cells"])
        assert bins == int(groups[key]["remaining_flight_bins"])
        assert len(masks) == 6 and (calls > 0) == (bins > 0)
        gap[key] = masks
    elif r[0] == "edge":
        edge.append(int(r[1]))
    elif r[0] == "box" and r[4] == "5":
        above.append((tuple(map(int, r[1:4])), *map(int,r[5:7]), float(r[7])))
for line in (build / "leadremote.log").read_text().splitlines():
    if line.startswith("group "):
        _,f,j,n,count,_,total = line.split()
        key = int(f),int(j[1:]),int(n[1:])
        assert key in groups and key not in sample
        sample[key] = int(total),int(count)
assert len(groups) == 19 and gap.keys() == groups.keys()
assert sum(v[0] for v in sample.values()) == 4414
assert sum(v[1] for v in sample.values()) == 726 and sum(v[1]>0 for v in sample.values()) == 9
assert edge == [863] and len(above) == 1
key,lo,hi,height = above[0]
assert key == (1597,1,32) and -39888 <= lo <= hi <= -35025 and height < 85.1
assert sum(v[0]>0 for v in gap.values()) == 13
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow(("floor","bounce_update","subsequent_moves","cells","flight_bins",
              "free_mask","live_slope_mask","downhill_mask","downhill_above_mask",
              "downhill_off_mask","any_facing_above_mask","tested_schedules","supplied_active_joins"))
for key,row in sorted(groups.items()):
    m = gap[key]
    assert m[0] == m[1] == m[2] == (15 if int(row["remaining_flight_bins"]) else 0)
    assert m[3:] == [0,0,15 if key==(1597,1,32) else 0]
    out.writerow((*key,row["cells"],row["remaining_flight_bins"],*m,*sample.get(key,(0,0))))
