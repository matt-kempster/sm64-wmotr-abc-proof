# Controller approaches without turning on 1198

**The controller can leave 1191 with positive speed using 1202 or 1037 instead.** The tested arrivals lack either speed or direction. A stronger return uses 1184 and skips 1191, reaching a pickup after a single supplied facing. The required direction change remains open.

nim identified T11. Kieran made the opening recording. The [JP replays](front1191.py) use the ordinary PSS window warp after a prepared castle approach and the floor 982 charge. The controller traces use only pads in PSS. Both A histories agree on the measured approaches. The separate assisted comparisons change Mario's facing once, without changing position, action, speed or camera.

## What the controller supplies

The [forward screen](front1191.cpp) stops at the first turn on 1198. These representative paths were checked in JP.

| Inputs | Result | Sample | X, Z | Speed | Yaw |
| --- | --- | ---: | --- | ---: | ---: |
| side, neighborhood 588 | 1007 → 1202 → 1191 | 3687 | 1414.201, −6386.107 | +301.883850 | −58 |
| east, access1181 629 | 1188 → 1037 → 1191 | 3706 | 1505.207, −6325.436 | +279.360382 | −8576 |
| bend, bend-inputs 42697 | 1192 → 1038 → 1191 | 3678 | 1654.662, −6197.656 | −308.556213 | +29856 |
| high, fast1205 789 | Two movements after 1193 | 3672 | 1291.454, −6270.447 | −318.383942 | −24158 |
| repeat, bend-inputs 41481 | Three movements after 1193 | 3675 | 1520.191, −6062.248 | −314.721741 | −24158 |
| direct, fast1205 14485 | Five movements after 1184 | 3674 | 1221.522, −5667.026 | +316.587463 | +8508 |

On the east line, the second turn on 1191 gives the closest positive heading to −7438 on the tested input tables, but by then Mario is too slow for the known direct launch. On the high and repeat lines the unaltered motion goes to 1188. On the direct line it goes to 1186. The [calculator](../../docs/wall-orders.md) includes side, repeat and direct with no supplied facing.

## One supplied change

* At **3672 on high**, supply −4832. Mario obtains +317.383942 and −7438 on 1191 and then hits 1034 instead of 1037.
* At **3675 on repeat**, supply −4832. Mario takes 1191 → 1037 → 1190 → 1037. He obtains −7328 on 3685 at X 1046.321, Z −5628.243 and speed −304.721741. He returns to 1191 on 3688. The last turn has a [position constraint](return1191.md) even when the incoming state changes.
* On the [−372.727142 reset](reset5673.md), supply **−4937 on 3618**. The sequence 1140 → 1002 → 1015 → 1199 → 1191 yields +321.727142 at yaw +1755 on 3669. Alternatively −969 gives a later 1199 → 1191 approach at X 1828.830, Z −5627.851 on 3679. This is within 29.682 units of the earlier target, but the speed is +311.727142 and yaw is +3339.
* On **direct**, the controller turns on 1135 → 1007 → 1204 → 1015 → 1201 → 1026 → 1184. At 3674 the camera request and first-person input are both active. Changing only yaw from +8508 to **−14032…−14017** gives a successful pickup with inherited A. The angular change is 22,525…22,540 units. Neither neighboring yaw −14033 nor −14016 produces the same pair on the next update.

### The direct finish

Center on 3675. The supplied bin yields a paired drop at +315.587463, X 921.320251 and Z −5599.138184. Use (−109, 56), (8, 39), (−115, −23) on 3676…3678. From 3679 onward keep the corresponding polls from the [earlier 1184 finish](../bypass-1192/positive-join.md). These three adjustments let Mario leave the rail airborne after landing on 1033, preserving speed through the slide.

All 16 inherited-A comparisons land on 1033 at 3677, break the box on 3736, spawn its child on 3745 and collect that star on **3848**. With A up, all land on 1033 but miss the box. This is another position and heading bin in the existing 1184 family. Supplying a facing is still necessary in these replays.

The [button check](fast1198.py) independently varies all 256 combinations of B, Z, L, R and C buttons and nine sticks with each axis in {−120, 0, 120}. On direct use the states after 3668, 3669, 3673 and 3674. On repeat use 3671, 3672 and 3675. On high use 3672. For the eight states across both A histories all 36,864 next updates match the centered movement, action, pushes and two camera bits. This leaves changes earlier in the trajectory and longer input histories open.

## Finite search and reproduction

Run the static model on 62,147 [fast1001 rows](fast1001.md#reproduction) and 229,226 additional rows from the earlier [controller tables](to997.md). Tables may overlap. Follow deceleration for up to 115 movements while starting each at magnitude ≥ 280. Stop at a drop, an unsupported movement or a turn on 1198. No unmodified row produced the paired upper query. The second set has 8,429 positive **turn events** at 1191, sometimes several on one row. Their predecessors are 1035, 1037, 1038, 1199, 1200, 1201 and 1202. The first set has only negative 1191 departures.

Separate diagnostic branches aim toward the 1037 repeat or a direct pickup near T11. For the repeat try −4832 at negative speed, or −13376 at positive speed with a first turn on 1037 or 1042. The model finds 20,977 and 78,645 matching continuations, respectively by table set. For the direct search vary the exit yaw by 16 from −15040 to −13568, with either immediate travel or an initial 1189 turn. The model stops before air control. Only the selected routes were checked in JP. No controller reachability claim follows from these branches.

Use the [guide variables](../../docs/guide.md) in PowerShell. Omit the sweep flag to skip the one-update checks.

```powershell
& $python -B "$pss/instrumentation/fast-reset/front1191.py" $movie --sweep
```

Use the [local surface dump](../late-1042/search/README.md) from the workspace root in Ubuntu-24.04. Running without arguments sweeps all 65,536 initially supplied facings on five separate starts.

```sh
f=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/return1191
g++ -Ireference-sm64-decomp/include -O3 -ffp-contract=off -std=c++17 "$f/front1191.cpp" -o build/pss-tyler/return1191/front
cd build/pss-tyler/corner-study
../return1191/front
../return1191/front ../fast1001/rows \
    ../air1044/starts ../angled-downhill/gen.starts ../angled-downhill/all.starts \
    ../before1190/variants ../late-branches/short ../positive-join/kicks \
    ../positive-join/varied ../fork-kick/kick ../into-1194/new \
    ../into-1194/delay ../into-1194/exact ../access1181/fresh \
    ../lip-early/starts ../lip-early/fine ../short1190/new \
    ../short1190/fine ../short1190/cam ../short1190/zoom \
    ../join1041/fresh ../lip-walk/both ../side1026/walk \
    ../side1026/lip-jump ../walk1205/aim ../walk1205/zoom \
    ../walk1205/lip-attack ../walk1205/neighborhood ../walk1205/other \
    ../walk1205/outer
```
