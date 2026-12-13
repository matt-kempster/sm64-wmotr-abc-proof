"""Check the normal PSS controller run and conditional transfers on JP face 868."""
import csv
from pathlib import Path
import sys

out = Path(sys.argv[1])
def rows(name):
    with (out / (name + ".csv")).open() as stream:
        return list(csv.DictReader(stream))

def verify(record, tick, action, speed):
    assert int(record["tick"]) == tick and record["action"] == action, record
    assert abs(float(record["speed"]) - speed) < 0.00001, record
    print(tick, action, record["speed"], record["x"], record["y"], record["z"])

normal = rows("normal")
verify(normal[272], 272, "04000445", 131.335876)
for mode, last, peak, departure in [("negative-z", 115, 597.534058, 602.425659),
                                     ("positive-z", 112, 582.859253, 587.750854)]:
    trace = rows(mode)[160:]
    assert float(trace[0]["speed"]) == 35
    assert max(float(row["speed"]) for row in trace[:61]) < 333
    verify(trace[61], 221, "04000445", 333.387573)
    verify(trace[last], 160 + last, "04000445", peak)
    assert all([int(row[field]) for field in ("floor_v1_x", "floor_v1_y", "floor_v1_z")]
               == [-4057, 4137, 3312] for row in trace[:last + 1])
    verify(trace[last + 1], 161 + last, "0100088c", departure)
    assert float(trace[last + 1]["floor_y"]) == -8191

transfer = rows("b-transfer")
verify(transfer[226], 226, "04000445", 357.845581)
verify(transfer[227], 227, "0300088e", 355.647095)
