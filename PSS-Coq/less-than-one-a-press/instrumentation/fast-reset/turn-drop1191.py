"""JP controller replays from Kieran's normal entry. No supplied facing or speed."""
import argparse
from collections import Counter
from math import hypot, sin, cos, tau
from pathlib import Path
import sys

# (bank, prefix, stick, freefall sample) -> successive buttons, X, Y from 3585.
# 0/1 via west1509.pads, 3/4/5 via sweep1184. Keep the selected pads here so
# these replays do not require the search tables or the geometric model.
PADS = {
    (5, 1456, 34877, 3696) : """
        0 -15 -120   0 -15 -119   0 -15 -119   0 -15 -119   0 -15 -119   0 -15 -119   0 -16 -120   0 -16 -120
        0 -16 -120   0 -16 -120   0 -17 -127   0 -17 -127   0 -17 -127   0 -17 -121   0 -18 -128   0 0 -117
        0 0 -117   0 -17 -118   0 -28 -117   1 -6 -5   0 -7 -3   0 -4 -6   0 -128 -113   0 -117 -78
        0 -122 -66   0 -51 -94   0 23 -45   0 19 -41   0 20 -15   0 20 -8   0 60 -8   0 64 -8
        0 43 -12   0 51 -25   0 35 -15   0 26 -23   0 68 -49   0 39 -22   0 49 -21   0 59 -22
        0 72 -19   0 67 -37   0 47 -22   0 38 -15   0 51 -37   0 44 -27   0 64 -31   0 28 -13
        0 13 -28   8 8 -67   0 0 -120
    """,
    (3, 16526, 6914, 3708) : """
        0 -15 -120   0 -15 -120   0 -15 -120   0 -15 -120   0 -15 -120   0 -15 -120   0 -15 -120   0 -15 -120
        0 -15 -120   0 -56 -102   0 -15 -120   0 -15 -120   0 -15 -120   0 -15 -120   0 -82 -94   0 0 -117
        0 0 -117   0 1 -69   0 -48 -92   1 -6 -5   0 -7 -3   0 -4 -6   0 -88 -78   0 -98 -65
        0 -104 -55   0 -109 -45   0 -113 -34   0 -116 -23   0 -97 -67   0 -103 -57   0 -112 -37   0 -117 -19
        0 -117 -12   0 -116 -19   0 -113 -34   0 -116 -23   0 -104 -56   0 -64 -99   0 -112 -38   0 -115 -27
        0 -109 -45   8 -101 -126   0 0 -120
    """,
    (3, 18025, 13313, 3715) : """
        0 -18 -119   0 -16 -121   0 -23 -124   0 -28 -118   0 -17 -123   0 -16 -121   0 -33 -128   0 -37 -124
        0 -22 -124   0 -30 -126   0 -28 -120   0 -18 -123   0 -41 -125   0 -36 -116   0 -48 -95   0 0 -117
        0 0 -117   0 14 -79   0 -28 -117   0 -6 -5   0 -7 -3   0 -4 -6   0 -82 -85   0 -90 -77
        0 -23 -116   0 -88 -79   0 -95 -70   0 -102 -60   0 -107 -50   0 -111 -39   0 -115 -28   0 -102 -59
        0 -108 -48   0 -112 -38   0 -115 -26   0 -100 -63   0 -106 -53   0 -110 -42   0 -114 -31   0 -101 -62
        0 -106 -51   0 -111 -41   8 -76 -127   0 0 -120
    """,
    (3, 8963, 29448, 3707) : """
        0 -22 -117   0 -22 -117   0 -22 -117   0 -22 -117   0 -22 -117   0 -22 -117   0 -14 -117   0 -14 -117
        0 -14 -117   0 -14 -117   0 -14 -117   0 -14 -117   0 -14 -117   0 -14 -117   0 -14 -117   0 0 -117
        0 0 -117   0 29 -115   0 -28 -117   1 -6 -5   0 -7 -3   0 -4 -6   0 -89 -78   0 -99 -64
        0 -105 -54   0 -110 -43   0 -113 -32   0 -97 -67   0 -103 -57   0 -108 -47   0 -112 -36   0 -116 -19
        0 -117 -12   0 -116 -19   0 -113 -35   0 -116 -24   0 -104 -56   0 -109 -46   0 -113 -35   0 -65 -99
        0 -112 -37   0 -115 -26   8 -13 -120   0 0 -120
    """,
    (4, 4354, 36202, 3702) : """
        0 -33 -128   0 -18 -127   0 -15 -123   0 -23 -117   0 -14 -117   0 -41 -116   0 -14 -121   0 -23 -117
        0 -33 -123   0 -33 -117   0 -24 -122   0 -32 -121   0 -38 -120   0 -31 -126   0 -18 -128   0 0 -117
        0 0 -117   0 68 -86   0 10 -107   2 -6 -5   0 -7 -3   0 -4 -6   0 -74 -92   0 -83 -84
        0 -91 -76   0 -98 -66   0 56 -104   0 84 -83   0 104 -55   0 116 -22   0 102 60   0 86 81
        0 69 96   0 57 103   0 84 83   0 77 -89   0 86 -81   0 93 -73   0 100 -63   0 105 -53
        0 110 -42   0 114 -31   0 95 -70   0 34 -113   0 96 -69   0 102 -60   0 107 -49   0 112 -39
        0 115 -27   0 105 -54   8 13 -22   0 0 -120
    """,
    (0, 2728, 23808, 3712) : """
        0 -15 -120   0 -15 -119   0 -15 -119   0 -15 -119   0 -15 -119   0 -15 -119   0 -16 -120   0 -16 -120
        0 -16 -120   0 -16 -120   0 -17 -127   0 -17 -127   0 -17 -127   0 -17 -121   0 -18 -128   0 0 -117
        0 0 -117   0 -17 -118   0 -28 -117   1 -108 -121   0 -7 -3   0 -4 -6   0 -94 32   0 -76 24
        0 -90 38   0 -94 32   0 -94 32   0 -93 2   0 -95 6   0 -99 36   0 -95 32   0 -127 61
        0 -128 54   0 -128 57   0 -97 37   0 -16 127   0 -53 47   0 -18 76   0 -53 -128   0 -101 -126
        0 -120 -124   0 14 79   8 -35 -128   0 0 -120
    """,
    (1, 103553, 14339, 3699) : """
        0 -15 -120   0 -15 -119   0 -15 -119   0 -15 -119   0 -15 -119   0 -15 -119   0 -16 -120   0 -16 -120
        0 -16 -120   0 -16 -120   0 -17 -127   0 -17 -127   0 -17 -127   0 -17 -121   0 -18 -128   0 0 -117
        0 -39 -114   0 45 -122   0 11 11   1 -6 -5   0 -7 -3   0 -4 -6   0 -94 32   0 -76 24
        0 -90 38   0 -94 32   0 -94 32   0 -93 2   0 -95 6   0 -99 36   0 -95 32   0 -127 61
        0 -128 54   0 -128 57   0 -97 37   0 -16 127   0 -53 47   0 -18 76   0 -115 19   0 -44 81
        0 -35 47   8 -72 -125   0 0 -120
    """,
}
EXPECTED = {1456:(292.083801,18918), 16526:(-280.269684,26792), 18025:(273.345642,-12125),
            8963:(281.672607,26213), 4354:(285.226440,18671), 2728:(-269.086182,-4256),
            103553:(288.171204,19402)}


def summary(src):
    rows = [tuple((float if 4 <= i <= 7 else int)(x) for i,x in enumerate(line.split()))
            for line in src.read_text().splitlines()]
    east = [r for r in rows if vx(r) > 0]
    west = [r for r in rows if vx(r) < 0]
    touched = [r for r in rows if r[14]]
    assert len(east) + len(west) == len(rows)
    assert all(vx(r) > 0 for r in touched)
    for name,group in [('east',east),('west',west),('1191 push',touched)]:
        print(name,len(group),'from',Counter(r[10] for r in group),'last turn',Counter(r[11] for r in group))
        for key,f in [('x',lambda r:r[4]), ('z',lambda r:r[6]), ('speed magnitude',lambda r:abs(r[7])),
                      ('vx',vx),('vz',vz),('distance from 103553',lambda r:hypot(r[4]-1687.125,r[6]+6269.965820)),
                      ('distance from paired drop',lambda r:hypot(r[4]-921.320251,r[6]+5599.138184)),
                      ('distance from marker',lambda r:hypot(r[4]-919,r[6]+5600))]:
            lo,hi = min((f(r),r[:4]) for r in group),max((f(r),r[:4]) for r in group)
            print(key,lo,hi)
    assert set(PADS) <= {r[:4] for r in rows}


def vx(r):
    return r[7] * sin(tau * (r[8]//16) / 4096)


def vz(r):
    return r[7] * cos(tau * (r[8]//16) / 4096)


def early_menu(g,s,held,p,schedule,ref,states,d):
    from launch1184 import CENTER, advance, alternatives
    counts = Counter()
    nearest = (float("inf"),)
    redirected = (float("inf"),)
    turned = []
    for j,save in states.items():
        for name,side,seq in alternatives(schedule[j]):
            g.load_state(save)
            changed = set()
            for k in range(j,d+1):
                v = advance(g,s,seq[k-j] if k-j < len(seq) else schedule.get(k,CENTER),held)
                if not v:
                    changed.add("exit")
                    break
                if v["yaw"] != ref[k]["yaw"]:
                    changed.add("yaw")
                if v["action"] != ref[k]["action"]:
                    changed.add("action")
                if abs(v["speed"]) >= 250 and "air" in v["events"]:
                    changed.add("fast_air")
                    dist = hypot(v["x"]-921.320251,v["z"]+5599.138184)
                    point = (dist,k,j,name,side,v["yaw"],v["speed"])
                    nearest = min(nearest,point)
                    if "yaw" in changed:
                        redirected = min(redirected,point)
                    if 1500<=v["x"]<=2000 and -6500<=v["z"]<=-6100:
                        changed.add("near1191")
                        if v["vx"] < 0:
                            changed.add("west1191")
                    if dist < 100:
                        changed.add("near_pair")
                changed.update(set(v["events"]) & {"pair","box","pickup","child"})
            if v and v["yaw"]!=ref[d]["yaw"]:
                changed.add("new_heading_at_drop_sample")
            if v and v["action"]=="freefall" and v["yaw"]!=ref[d]["yaw"]:
                changed.add("freefall_changed_yaw_at_drop_sample")
                turned.append((j,name,side,v["x"],v["z"],v["speed"],v["yaw"]))
            counts.update(["trials",*changed])
    print("early",held,p,counts,"nearest",nearest,flush=True)
    print("turned",held,p,turned,"nearest after yaw change",redirected,flush=True)


def pound(g,s,held,p,d):
    from launch1184 import CENTER, Z, advance
    cp = g.save_state()
    for delay in (0,1,None):
        g.load_state(cp)
        for i in range(140):
            v = advance(g,s,(Z,0,0) if i==delay else CENTER,held)
            if not v:
                print("exit",held,p,delay,d+i+1)
                break
            assert not set(v["events"]) & {"pair","box","pickup","child"}
            if "air" not in v["events"]:
                print("landing",held,p,delay,d+i+1,v["action"],v["floor"],v["speed"])
                break
        else:
            raise AssertionError("still airborne")


def replay(movie,menu,early):
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    from launch1184 import _driver, advance, CENTER, alternatives
    from controller_transitions import MOTION
    for held in (True,False):
        g,s = _driver()['S']['start'](movie,held)
        cp = g.save_state()
        for (_,p,_,d),data in PADS.items():
            g.load_state(cp)
            controls = list(map(int,data.split()))
            assert len(controls)%3 == 0 and not any(b & 0x8000 for b in controls[::3])
            schedule = dict(enumerate(zip(*[iter(controls)]*3),3585))
            turns,states,ref,bends = [],{},{},{}
            for j in range(3585,d+2):
                if early and max(schedule)-2 <= j <= max(schedule):
                    bends[j] = g.save_state()
                if menu and d-15 <= j <= d:
                    states[j] = g.save_state()
                v = ref[j] = advance(g,s,schedule.get(j,CENTER),held)
                assert v
                if j==d and p==18025:
                    before = g.save_state()
                    pound(g,s,held,p,d)
                    g.load_state(before)
                if j > max(schedule) and v["speed"]*ref[j-1]["speed"] < 0:
                    turns.append((j,v["wall"]))
            v = ref[d]
            if p in (103553, 1456):
                pre = ref[d-1]
                print("before",held,p,*(pre[k] for k in ("x","y","z","speed","yaw","floor")))
            assert (v["action"],v["floor"]) == ("freefall",1653)
            assert all("pair" not in w["events"] for w in ref.values())
            speed,yaw = EXPECTED[p]
            assert abs(v["speed"]-speed) < .00001 and v["yaw"] == yaw
            print("drop",held,p,d,*(v[k] for k in ("x","y","z","speed","yaw","vx","vz","pushes")),
                  "next",ref[d+1]["pushes"],"turns",turns,flush=True)
            if bends:
                early_menu(g,s,held,p,schedule,ref,bends,d)
            counts = Counter()
            for j,save in states.items():
                for name,side,seq in alternatives(CENTER):
                    g.load_state(save)
                    changed = set()
                    for k in range(j,d+1):
                        v = advance(g,s,seq[k-j] if k-j < len(seq) else CENTER,held)
                        assert v
                        if any(v[key]!=ref[k][key] for key in MOTION):
                            changed.add("motion")
                        if v["yaw"]!=ref[k]["yaw"]:
                            changed.add("yaw")
                        if v["action"]!=ref[k]["action"]:
                            changed.add("action")
                        if any(v[key]!=ref[k][key] for key in ("request","first","neutral")):
                            changed.add("flags")
                    counts.update(["trials",*changed])
                    if "yaw" in changed:
                        print("different yaw",held,p,j,name,side,v["yaw"],v["speed"],v["action"])
            if states:
                print("menu",held,p,counts,flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path,nargs="?")
    parser.add_argument("--summary",type=Path)
    parser.add_argument("--menu",action="store_true")
    parser.add_argument("--early",action="store_true")
    args = parser.parse_args()
    if args.summary:
        summary(args.summary)
    if args.movie:
        replay(args.movie,args.menu,args.early)
    if not args.summary and not args.movie:
        parser.error("supply a movie or --summary")
