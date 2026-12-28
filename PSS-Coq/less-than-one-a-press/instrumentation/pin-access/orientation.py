"""Use the local two-probe calculator on actual 523 contact positions.
Grant one *free* choice of the subsequent braking heading as a diagnostic.
No controller is known to preserve braking while making that change.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'docs'))
from brake_hold import CORNERS, braking

# X, Z, signed speed and yaw from entry.py menu. All six end on 1541.
RETURNS = [
    (1479.897705078125, -2786.143798828125, 118.16483306884766, -32279),
    (1479.903076171875, -2786.143798828125, 118.12007141113281, -32279),
    (1479.865966796875, -2786.141357421875, 118.14076232910156, -32290),
    (1479.888671875, -2786.142822265625, 118.17799377441406, -32269),
    (1479.9444580078125, -2786.138671875, 117.79605865478516, -32198),
    (1479.99560546875, -2786.1474609375, 118.00778198242188, -32026),
]


def sweep(row):
    x,z,speed,yaw = row
    site = CORNERS[-1]
    state = x,-1942.6053466796875,z,speed,1541
    assert braking(site, state, yaw)[1:] == (0,0,'floor 1584')
    repeated = []
    best = []
    for heading in range(-32768,32768,16):
        history = []
        end,n,_,reason = braking(site,state,heading,limit=1700,history=history)
        assert reason != 'limit'
        if n and any(q[2] == site.pair or q[3] == site.pair for q in history[:4]):
            repeated.append(heading)
        best.append((end[3],heading,n,reason))
        if end[3] > 136:
            assert heading == -24544
            # Even a second free choice on the following poll must
            # complete four quarters inside the local road model.
            counts = {}
            for h in range(-32768,32768,16):
                _,steps,_,result = braking(site,end,h,limit=1)
                counts[result] = counts.get(result, 0) + 1
                assert steps == 0
            print('terminal',end,'next movement',counts,flush=True)
    print('at',speed,'repeats',len(repeated),'range',min(repeated),max(repeated),
          'closest turn',min(abs((h-yaw+32768)%65536-32768) for h in repeated),
          'above 136',sum(v > 136 for v,*_ in best),'best',max(best),flush=True)


if __name__ == '__main__':
    for row in RETURNS:
        sweep(row)
