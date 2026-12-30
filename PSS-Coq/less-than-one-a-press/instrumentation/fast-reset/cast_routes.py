"""Local movement samples from normal-entry PSS inputs. All logs stay in build/."""
import csv
import subprocess
import struct
from pathlib import Path

P = Path(__file__).resolve().parents[2]
BASE = P.parents[2] / 'build/pss-tyler'
OUT = P / 'build/cast_routes'
SRC = Path(__file__).parent
FILES = {'east': '982route/stock-us.csv', 'arch': 'arch985-film/carry.csv',
         'pass': 'near-film/pass.csv', 'control': 'turn1509-film/control.csv'}
TABLES = {'near': BASE / 'corner-study', 'chop': P / 'build/lift41cast'}


def record():
    OUT.mkdir(exist_ok=True)
    with (OUT/"charge").open("w") as dest, (P/"instrumentation/east-charge/charge.csv").open() as source:
        for row in csv.DictReader(source):
            pairs = struct.iter_unpack("bb",bytes.fromhex(row["stick_pairs_hex"]))
            for i,(x,y) in enumerate(pairs,int(row["first_sample"])):
                if i%2==0:
                    print(i,x,y,file=dest)
    mesh = {}
    for row in (TABLES['near']/'surfaces').read_text().splitlines():
        words = row.split()
        mesh[':'.join(words[5:])] = words[0]
    with (OUT/'states').open('w') as data:
        for label, path in FILES.items():
            first = 35 if label == 'east' else 34
            with (BASE/path).open() as file:
                n = first
                for row in csv.DictReader(file):
                    i = int(row['sample'])
                    if i < first:
                        continue
                    assert i == n
                    n += 1
                    if label == 'east':
                        assert int(row['level']) == 27 and not int(row['pressed']) & 32768
                        assert not int(row['down']) & 32768
                        row['floor'] = mesh[row['floor']]
                        row['speed'] = row['forward']
                    else:
                        assert int(row['buttons']) & 32768
                    print(label, i, int(row['action'], 16), row['floor'],
                          *(row[k] for k in ('x','y','z','speed','face_yaw','floor_y','vx','vy','vz')),
                          *(row.get(k, 0) for k in ('slide_yaw','slide_vx','slide_vz','intended_yaw','intended_mag')),
                          file=data)
                print(label, first, n-1)


def run():
    record()
    for mode, table in TABLES.items():
        subprocess.run([OUT/'check', OUT/'states', OUT/mode], cwd=table, check=True)
    subprocess.run([OUT/"check", OUT/"states", "sticks", OUT, TABLES["chop"]/"surfaces"], cwd=TABLES["near"], check=True)


def summarize():
    def read(mode, ext):
        return [row.split() for row in (OUT/f"{mode}.{ext}").read_text().splitlines()]
    def floats(values):
        return tuple(struct.unpack("<f", struct.pack("<f",float(v)))[0] for v in values)

    original, altered = [read(m,"cycles") for m in TABLES]
    assert len(original)==len(altered)==2667 and all(a[1]=="1" for a in original)
    for a,b in zip(original,altered):
        assert a[0]==b[0] and a[2:5]==b[2:5] and a[6:]==b[6:]
    diffs=[(int(a[0]),abs(floats(a[5:6])[0]-floats(b[5:6])[0]))
           for a,b in zip(original,altered) if a[5]!=b[5]]
    print('982 vx changes',len(diffs),min(diffs),max(diffs),max(v for _,v in diffs))
    original, altered = [read(m,"quarters") for m in TABLES]
    assert len(original)==len(altered) and all(a[:3]==b[:3] for a,b in zip(original,altered))
    fits=[(a,b) for a,b in zip(original,altered) if a[3]=="1"]
    assert all(a[4]==b[4] and a[6]==b[6] for a,b in fits)
    target=next((a,b) for a,b in fits if a[:3]==["east","107","4"])
    assert floats([r[10] for r in target])==(6135.029296875,6135.0302734375)
    for held in ("0","1"):
        test=next(r for r in (OUT/"walk").read_text().splitlines() if r.startswith(held+" 94 "))
        assert test.split()[3:7]==["788","3033.12060546875","6135.029296875","-5631.0"]
    print("tested",len(original),"matched",len(fits))
    with (OUT/"results.csv").open("w",newline="") as f:
        out=csv.writer(f,lineterminator="\n")
        out.writerow("trace,matched_updates,matched_quarters,departures,changed_floor,changed_leave,closest_sample,quarter,margin,margin_alternate,fast_sample,quarter,margin,margin_alternate".split(","))
        for label in FILES:
            group=[(a,b) for a,b in fits if a[0]==label]
            def closest(speed):
                a,b=min((r for r in group if abs(float(r[0][12]))>=speed),key=lambda r: abs(float(r[0][11])))
                return [*a[1:3],*floats([a[11],b[11]])]
            out.writerow([label,len({a[1] for a,b in group}),len(group),sum(a[4]=="1" for a,b in group),
                          sum(a[6]!=b[6] for a,b in group),sum(a[4]!=b[4] for a,b in group),*closest(0),*closest(200)])
    print((OUT/"results.csv").read_text())
    sticks=list(csv.DictReader((OUT/"stick.csv").read_text().splitlines()))
    assert len(sticks)==1520
    with (OUT/"branches.csv").open("w",newline="") as f:
        out=csv.writer(f,lineterminator="\n")
        fields="leave_near leave_chop changed_action changed_quarter changed_floor".split()
        out.writerow(["support","states","trials",*fields,"nearest","alternate","id","stick_x","stick_y"])
        for support in ("977","984","985","982"):
            group=[r for r in sticks if r["support"]==support]
            best=min(group,key=lambda r:abs(float(r["nearest"])))
            out.writerow([support,len(group),65536*len(group),*(sum(int(r[k]) for r in group) for k in fields),
                         *floats([best["nearest"],best["alternate"]]),best["id"],best["raw_x"],best["raw_y"]])
    print((OUT/"branches.csv").read_text())


if __name__ == '__main__':
    run()
    summarize()
