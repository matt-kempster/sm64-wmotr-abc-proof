# Does the 100-unit departure change at an actual landing?

**We found no switch between staying grounded and leaving the road from these controller histories.** This test compares two static collision tables. The [alternate table](lift41cast.md) rounds only the reciprocal used to build the surfaces toward zero. The inputs come from N64 gameplay and JP Wafel. No Wii VC observation is implied.

## A simple way to tell the two predictions apart

Enter through the castle window, wait at the start, then hold straight forward with raw stick (0, 80). In two JP Wafel runs, one with A held since before the warp and the other with A released, the 94th forward update was a butt slide on 788. No other button was needed. Mario reached X 3033.12060546875, Z −5631, speed +34.52728653 and facing −16384.

| Floor 788, integer X 3033, Z −5631 | Mario’s feet Y when on the road |
| --- | ---: |
| Observed JP, both A histories | 6135.029296875 |
| Original surface calculation | 6135.029296875 |
| Alternate reciprocal | 6135.0302734375 |

The X cell is decisive. Floor 788 has zero normal Z. Confirm that the selected floor is still 788. The difference of 0.0009765625 is too small to judge by eye. A recording with three or more decimal places of height should distinguish these values at this cell. A two-decimal readout would display 6135.03 for both.

There is also a **stock US** comparison in the [original 982 replay](../east-charge/README.md). On sample 107 in a dive slide, X was 3033.64306640625, Z −5631, speed +46.73019790649414 and the height was 6135.029296875. The inherited-A JP arch line has the same reading. From JP sample 34 through 107, use (0,127), substituting Y=69 on 85 and 93, 58 on 91 and 70 on 92. Add B on 67, 78 and 94. The calculator starts this movement at the sample 106 position (3079.4814453125, 6144, −5631) and uses the recorded horizontal velocity. Both tables end in the identical X/Z cell.

## What changes during the charge on 982?

Start at the freefall landing on sample 917, using the stock US trace. The [calculator](cast_routes.cpp) propagates the local stomach-slide and freefall sequence for the next 2,667 updates with each table. This run feeds in the logged intended stick magnitude and heading. It carries forward the position, horizontal velocity, slide vector, speed and facing without reloading the trace each movement. It assumes the same action sequence, checks the ground exit and subsequent landing conditions, and stops at the 3584 release.

The original calculation matched all 2,667 recorded end states. With the alternate reciprocal, 86 samples had a different X velocity, by just 0.0000000074505806. All those differences were between samples 954 and 1578. Positions, selected floors, signed speeds and both yaw values stayed the same. Mario still released at −401.120728. This tests the movement once charging has begun. Earlier access, camera divergence and subsequent play require separate checks.

## Can a different stick get closer?

From [222 previous plans](arch-edge.md), the [JP replay](cast_routes_jp.py) reproduced 186 distinct grounded slide states with A held from before the warp. For each, the calculator tested all 65,536 signed raw stick pairs, varying only that update. It also tested all pairs from all 1,334 freefall landings on the 982 charge, holding the ordinary stomach-slide branch fixed. Camera yaw came from the JP state or from the stock US intended yaw minus the angle of the [logged charge stick](../east-charge/charge.csv). This includes controller values outside the physical stick gate.

| Support | States | Input trials per table | Left ground in each table | Closest signed margin on the original table |
| --- | ---: | ---: | ---: | ---: |
| 977 | 179 | 11,730,944 | 11,637,056 | +10.31226 |
| 984 | 1 | 65,536 | 65,536 | +10.13354 |
| 985 | 6 | 393,216 | 393,216 | +10.16357 |
| 982 | 1,334 | 87,425,024 | 40,472,361 | −99.99438 |

In [99,614,720 paired trials](cast_routes_branches.csv), no corresponding update changed its ground departure result, ending quarter or final queried floor. Margin is feet Y minus (floor height + 100), measured after wall pushes. A positive value clears the gap check. Many releases on 982 instead go over the death plane. The closest high-speed arch example starts on 984 after the 2048 B release with stick (85,85), relative air angles 29448 for seven movements then 17775 through sample 2084. Stick (−128,−128) on the next update gives a calculated margin of +10.133544921875 in each table. The sweeps are local movement tests from recorded states. They freeze the incoming state and camera, including the original landing height. They do not simulate a full alternate-platform run or enumerate previous inputs.

## Comparison on recorded movements

The [trace summary](cast_routes.csv) uses the US east line, JP [985 carry](arch-edge.md), [near-T11 pass](near-pound.md) and the unchanged [1509 control](../bypass-1192/positive-join.md). These histories share many earlier updates. Each local reconstruction starts from the original previous sample and reuses the end velocity, except that the pre-reflection deceleration velocity is calculated from the preceding yaw and speed. The scan filters for ordinary moving and leave-ground updates. It retains a movement only when position, floor ID, floor height and departure result match the recorded endpoint on the original mesh. Of 22,233 candidate quarters, 22,217 were in matched movements. No retained quarter changed the departure decision or floor ID. These are reconstructed quarters, with no claim to have observed the intermediate positions on hardware.

The closest gap was 103 on the stairs at sample 2136, at just +43.984 speed. At magnitude 200 or more the closest gap was 111.2216796875 on the 985 → 1420 launch, sample 2069. Neither changed. A different contact earlier in the course could still matter.

## Reproduction

The [surface comparison](lift41cast.md) produces the two surface tables. Use the [arch screen](arch-edge.md#reproduce) to produce `build/edge-final.txt`. Keep the existing local stock log and JP recordings in the paths listed in [cast_routes.py](cast_routes.py). From the PSS proof directory in PowerShell use the existing Wafel runtime.

```powershell
& ../../SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe -B instrumentation/fast-reset/cast_routes_jp.py
```

Then in Ubuntu-24.04 from the same directory run the following.

```sh
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include \
  instrumentation/fast-reset/cast_routes.cpp -o build/cast_routes/check
python3 instrumentation/fast-reset/cast_routes.py
cmp build/cast_routes/results.csv instrumentation/fast-reset/cast_routes.csv
cmp build/cast_routes/branches.csv instrumentation/fast-reset/cast_routes_branches.csv
```
