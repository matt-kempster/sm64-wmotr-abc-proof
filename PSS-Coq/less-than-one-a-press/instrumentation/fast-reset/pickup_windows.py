"""Backward contact intervals and regression checks. No emulator or supplied edit."""
from pathlib import Path
from struct import pack, unpack
import argparse
import csv
import math

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def read(path):
    with path.open(encoding="utf-8-sig", newline="") as f:
        return list(csv.DictReader(f))


def single(n):
    return unpack("f", pack("f", n))[0]


def disk(x, z):
    a, b = single(single(x)+6385), single(single(z)-5770)
    return single(math.sqrt(single(single(a*a)+single(b*b)))) < 117


def poll(row):
    return disk(float(row['x']), float(row['z'])) and -4325 <= float(row['y']) <= -4115


def vertical(t):
    # Completed movements since Z. Ordinary 15-update startup.
    k = min(t, 10)
    return k*(21-k) - sum(min(75, 50+4*i) for i in range(t-15))


def vertical_windows(path):
    # Use integer bounds at native Y resolution in this range. Interval
    # endpoints are inclusive, including a one-tick exclusion at an open end.
    rows = []
    for t in range(1, 11):
        bottom = -4370-vertical(t)
        top = -4370-vertical(t-1)-1/2048
        # The first enabled check is also the highest usable one here.
        y = max(bottom, -4325-vertical(t+12))
        rows.append(("intact", t, t+12, vertical(t+12), bottom, top, y if y<=top else "", top if y<=top else ""))
    # At first-live movement e the otherwise identical stationary arc
    # sees the star from poll e onward. Include checks on descent.
    for e in range(16):
        unseen = [(-4435, -4096)]
        for t in range(e, 19):
            gain = vertical(t)
            next_unseen = []
            for l, h in unseen:
                a, b = max(l, -4325-gain), min(h, -4115-gain)
                if b < a:
                    next_unseen.append((l,h))
                    continue
                rows.append(("already_broken",e,t,gain,l,h,a,b))
                if a > l:
                    next_unseen.append((l,a-1/2048))
                if h > b:
                    next_unseen.append((b+1/2048,h))
            unseen = next_unseen
        assert not unseen
    assert min(r[-2] for r in rows[:10] if r[-2] != "") == -4424
    assert sum(r[-2]!="" for r in rows[:10]) == 3
    with path.open("w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(("box","first_overlap_or_enable","poll","dy","candidate_y_low","candidate_y_high","first_pickup_y_low","first_pickup_y_high"))
        writer.writerows(rows)
    print("Height partitions", len(rows), "including all 16 enable ages")


def check_traces():
    # Check child identity. Collision consumes the previous row's overlap.
    for case, expected in (("side-pass",(156,156,157)), ("side-miss",(157,None,None)),
                           ("top-double",(172,180,181)), ("top-neutral",(172,None,None))):
        rows = read(ROOT/"evidence"/(case+".csv"))
        live = [r for r in rows if int(r["star_type"],16) == 4096 and
                int(r["star_parent"],16) and r["star_parent"] == r["box"]]
        assert live and all(float(r["star_y"]) == -4165 for r in live)
        hit = next((r for r in live if poll(r)), None)
        grab = next((r for r in rows if int(r["stars"])), None)
        if hit:
            assert grab and grab["used"] == hit["star"]
        observed = (int(live[0]["tick"]), int(hit["tick"]) if hit else None,
                    int(grab["tick"]) if grab else None)
        print(case, observed)
        assert observed == expected
    targets = [r for r in read(HERE/"finish_targets.csv")
               if r["stage"]=="before Z" and r["evidence"]=="JP from prepared start"]
    assert len(targets)==9 and all(r["action"]=="freefall" and r["pickup"] for r in targets)
    assert all(disk(float(r["x0"]),float(r["z0"])) for r in targets)
    assert sum(-4424 <= float(r["y0"]) < -4370 for r in targets)==8
    jp = [r for r in read(ROOT/"hsg/upper-charge/finish-jp.csv") if r["carry_A"]=="1" and r["supplied_launch"]=="1"]
    us = [r for r in read(ROOT/"hsg/upper-charge/finish-us.csv") if r["supplied_launch"]=="1"]
    for version,rows in (("jp",jp),("us",us)):
        by = {int(r["sample"]):r for r in rows}
        # The archive keeps the peak during time stop, then the
        # first descent leading to the star grab, with a gap in between.
        assert not poll(by[3317]) and poll(by[3422])
        assert abs(float(by[3317]["y"])-50-float(by[3422]["y"])) < .001
        assert int(by[3423]["action"],16)==0x1904
        if version=="us":
            assert by[3423]["used"]==by[3422]["child"]!="00000000"
        else:
            assert by[3423]["used_child"]=="1"
            assert float(by[3305]["x"])!=float(by[3307]["x"])
        print(version,"delayed descent",by[3422]["y"])


def enclosure():
    count = 0
    for name in ("via1220counts", "via1220tiles"):
        r = read(HERE/(name+".csv"))[-1]
        assert r["xlo"] == "all"
        assert -1543 <= float(r["min_Z"]) <= float(r["max_Z"]) <= -833
        assert float(r["max_speed"]) <= 250.125
        assert -16384 <= int(r["min_yaw"]) <= int(r["max_yaw"]) <= -4621
        count += int(r["rebound_1585"])
    assert count == 865362
    print("Archived rebound counts within the enclosure", count, "including repeats")


def controllers():
    near = ROOT.parents[2]/"build/pss-tyler/near-pound"
    for path,cnt in ((near/"held.csv",3),(near/"released.csv",3),(ROOT/"build/trace1585.csv",10)):
        rows = read(path)
        inside = [r for r in rows if disk(float(r["x"]),float(r["z"]))]
        assert len(inside)==cnt
        assert all(r["action"]=="butt slide" and float(r["y"])==-4484 for r in inside)
        print(path.name,len(rows),"inside disk",len(inside),"all grounded at deck height")


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--controller-logs",action="store_true",help="also use generated local trace files")
    args=p.parse_args()
    vertical_windows(ROOT/"build/pickup_windows.csv")
    check_traces()
    enclosure()
    if args.controller_logs:
        controllers()
