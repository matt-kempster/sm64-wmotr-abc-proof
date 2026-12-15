"""Check the angular projection premises of RearWalk.v with JP table values.

Use exact fractions for the tabulated values and the real-valued length
interval. Rounding during gameplay belongs in the extra motion allowances.
"""
from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
R = runpy.run_path(str(HERE/"walk.py"))
G = R["E"]["STAGE"]["enter_slide"](True)
S = [F(G.read(f"gSineTable[{i}]")) for i in range(4096)]


def angles(lo,hi):
    # One heading unit here is the maximum walking turn of 2048 yaw units.
    # The initial facing is -32768. Include every occupied lookup block
    # between the two inclusive endpoints, for either mirror orientation.
    for sign in (-1,1):
        j,k = sorted((2048*lo*sign,2048*hi*sign))
        for i in range((32768+j)//16,(32768+k)//16+1):
            yield sign,i


def forward(radius):
    c = max(S[(i+1024)%4096] for _,i in angles(-radius,radius))
    return ceil(385*max(0,c))


def lateral(lo):
    c = min(-sign*S[i%4096] for sign,i in angles(lo,16-lo))
    return floor(c*(F(995,1000)*364 if c>0 else 385))


if __name__=="__main__":
    assert max(map(abs,S))<=1
    z = [forward(r) for r in range(8,17)]
    x = [lateral(lo) for lo in range(-2,8)]
    print("depth",z,"side",x)
    assert z==[0,76,148,214,273,321,356,378,385]
    assert x==[-148,-76,0,70,138,201,256,301,334,355]
    air = runpy.run_path(str(HERE.parent/"before-1190/charge.py"))
    v = R["E"]["PEAK"]
    for _ in range(19):
        v = air["best_air"](v)
    print("rear speed magnitude bound",-v)
    assert -v<=384.971
    print("walk loss",R["f"](v+R["f"](1.1))-v)
    assert R["f"](v+R["f"](1.1))-v>=1.1
