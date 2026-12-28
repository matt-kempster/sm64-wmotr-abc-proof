# Can either upper arch supply the T11 descent?

**Neither direct launch bank matches the demonstrated incoming state.** The air steering changes facing but leaves the stored slide yaw alone. Changing course in the air can therefore leave the stick aimed incorrectly on the next ground movement. A landing and new departure can refresh that stored direction. In this search, those departures were already too far west.

The destination for this comparison is the [prepared double reset](../../docs/relaunch.md#the-useful-connection-to-t11). Its start is (1596.456177, −2270.000244, −5740.785645) at +310.340485, facing and stored slide yaw −14224, vertical speed −48. The intended landing on 1510 is (993.000122, −2369.000244, −5614.000488). All distances here are Euclidean in three dimensions.

## A restriction on a direct approach

Kieran’s opening and the two controller charge schedules give 996 retained left-post starts and 1,106 right-post starts, all with zero vertical velocity. The best launch speed among them is +273.629425. Left facing ranges from −25080 to −24069. Right facing ranges from +24069 to +25091.

For an uninterrupted first flight before any rebound, using ordinary airborne butt slide without wind or vertical correction, vertical velocity reaches −48 after 12 updates. Mario has fallen 264 units, from the sum 0 + 4 + … + 44. Three comparisons apply at once.

* The tested releases put Y between −2102.541 and −2092.662 then. Even the lowest is over 167 units too high.
* The facing can change at most 512 per update, or 6,144 total. Even the closest launch facing needs 9,845 yaw units to reach −14224. The stored slide yaw stays fixed under ordinary airborne steering.
* Above +32, the fastest air input gives about +0.15 per update after drag. Even giving it +0.151 throughout leaves speed below +275.45.

These are source-level checks on this bank and this uninterrupted action. They neither establish a minimum speed for T11 nor rule out a different approach, a rebound, or a second launch. In particular, the supplied incoming timer of 24 is not needed for the comparison.

## Controller search

The [calculator](arch_incoming.cpp) sampled two steering intervals, with 768 plans per retained start. It also tried an immediate relaunch after a sufficiently fast slide landing and a third steering interval after a successful restart. Of 764,928 left and 849,408 right trials, the model found 22,726 fast restarts on the left and none on the right. No sampled air endpoint came within 300 units of the target, and no sampled endpoint was over 1510 or landed there. The static model approximates stick and collision behavior. Plans can coincide after quantization or an early action change.

The [JP check](arch_incoming.py) shortlisted plans by airborne distance, height, vertical velocity, heading, landing, a combined score and restarted-flight distance. It replayed 275 left and 88 right plans from the established PSS entry with inherited A and no new press, using checkpoints reached by controller input. There were 35 actual high-speed relaunches. No monitored air endpoint was over 1510 and no landing was on 1510. The stored slide yaw stayed at its launch value throughout each monitored flight, including touchdown.

| Closest observed JP result in the shortlist | B poll and stick | First relative angle and duration | Second relative angle | Age | X, Y, Z | Speed | Facing | Stored yaw | Distance |
|---|---|---|---|---:|---|---:|---:|---:|---:|
| Air above +200 | 2085 (111, −46) | 48548 for 20 | 35131 | 18 | 93.911, −2450.241, −5880.005 | +236.495 | +31262 | −25077 | 1519.708 |
| Air at vertical speed −48 | 2103 (111, 46) | 49152 for 16 | 49152 | 12 | 152.441, −2102.540, −4615.005 | +253.907 | −31215 | −25077 | 1838.642 |
| Grounded landing, measured against the desired touchdown | 2032 (118, 23) | 47283 for 15 | 49149 | 20 | 150.025, −2551.869, −6147.239 | +229.174 | +30347 | −25105 | 1014.096 |

The first row flew over 1489. The third landed on 1488. The closest flight without a speed cutoff came within 1333.119 at +114.713, already more than 1,069 units too low. The closest restarted flight endpoint was 2655.556 away. These are sample results only.

## Reproduction

Use the established JP Wafel Python and Kieran’s fast44 opening as described in the [relaunch survey](../../docs/relaunch.md#how-to-repeat-the-checks). First generate the right launch bank if needed with `relaunch_jp.py <movie> --setup`. From the workspace root in Ubuntu-24.04 use the existing corner-study mesh and arch-launch data.

```bash
p=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
  "$p/instrumentation/fast-reset/arch_incoming.cpp" -o "$p/build/arch_incoming"
cd build/pss-tyler/corner-study
d="../../../$p/build"
export OMP_NUM_THREADS=2
"$d/arch_incoming" ../rory890/arch-launches 768 > "$d/arch_incoming_left.txt"
"$d/arch_incoming" "$d/relaunch_jp_right.txt" 768 > "$d/arch_incoming_right.txt"
```

Then run `arch_incoming.py <movie>` using the JP interpreter from the Windows workspace root. It writes `build/arch_incoming_jp.csv` inside the PSS project. No prepared trajectory is loaded by that script.
