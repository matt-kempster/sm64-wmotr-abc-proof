# From 1008 to 1205 and from 1191 to 1041

**Controller access to 1205 is confirmed. The continuous box-star route remains open.** The most useful entry for reproducing the earlier turn is **997**. Two prepared runs now take a real turn there and collect the box’s own star. Both still require an initial preparation before 997 and a change to facing at 1041. One more ordinary wall reflection before 1041 cannot supply the latter on these lines.

nim identified T11. Kieran developed the reference recordings. All JP controller checks start with the prepared castle approach, ordinary window warp, Kieran’s opening and the floor 982 charge. They use inherited A or a separate A-up history without a new A press. The prepared comparisons are identified below. A supplied state is never counted as controller access.

## What the controller can do

These [JP replays and exact inputs](walk1205.md) work on both A histories. The table lists selected turns. Incidental pushes can occur between turns.

| Route | Measured result | Missing step |
| --- | --- | --- |
| 1008 → 1205 | +300.783844 at yaw +10744 | Returns to 1008. The prepared comparison leaves 1205 at +336.776733 and +17648. |
| 1009 → 1205 → 1014 | +316.883850 at +15573 on 1205, then −313.883850 at +9409 on 1014 | Short by 19.892883 speed and 2075 yaw units on 1205. All 5,713 such transfers in a focused 40,926-row model screen turned next on 1202. |
| 997 → 1195 → 1014 → 1201 → 1191 | +298.837341 at +20143 on 1201, then −287.837341 at −32413 on 1191 | Four movements later, misses the earlier 1041 glance by 154.778 XZ units. |

The [fast rear reset](fast1205.md) has more speed. On 1008/1009 it leaves at +1532 and cannot cover enough westward distance on the straight segment. On the walking route, aiming farther west does reach 1205, but changes the next three reflection angles. The triangles 1201 and 1202 have the same normal yaw, +13925. Substituting one for the other at the same incoming yaw leaves the reflection direction unchanged.

## Two assisted pickups via 997

[JP verification](twice.py) uses the [row 146 inputs](before1184.md#the-two-facing-changes). At 3650 the unmodified run already has **+340.776733**, at X −1490.754, Z −3882.143 and yaw +15514. Each comparison supplies position, floor 1455 with matching floor height, and heading at 3650. The speed, camera and action are left alone. The next five sign changes use the game’s own reflections.

| Sample | Signed speed | Via 1205 | Via 1195 |
| ---: | ---: | --- | --- |
| 3650 | +340.776733 | (−1877.625, −3100.08496, −3569), **+8472** | (−1910.875, −3105.58643, −3549.875), **+8503** |
| 3651 | −339.776733 | 997 at +1920 | 997 at +1889 |
| 3654 | +336.776733 | 1205 at +17648 | 1195 at +17679 |
| 3657 | −333.776733 | 1014 at +7334 | 1014 at +7303 |
| 3661 | +329.776733 | 1201 at +20516 | 1201 at +20547 |
| 3671 | −319.776733 | 1191 at +32750 | 1191 at +32719 |
| 3675 | −315.776733 | 1041 glance, +32750 → **−7602 supplied** | 1041 glance, +32719 → **−7602 supplied** |
| 3678 | +312.776733 | 1189 at −14048 | 1189 at −14048 |
| 3682 | +308.776733 | 903 → 1034 | 903 → 1034 |

Without the second change, neither run reaches the pair by 3682. They are already near Z −3039. With that change both land on 1033 at 3684. Using the previous `EARLY` sticks misses the box with inherited A. On **3690** change only (74, −82) to **(81, −82)** via 1205 or **(64, −82)** via 1195. Both inherited-A runs break the box on 3743, identify its child on 3752 and collect that same star on 3855. With A up both land and miss the box using those inputs.

The [static search](via997.cpp) supplied departures on the radius-50 offset of 997 at all integer yaws +1876 through +1984. For each timing it tested 891,402 starts. With three movements to the outer wall, 106,013 followed the specified turns to a glance and 102 reached the launch filter after supplying −7602. With four movements there were no such glances. The earlier grid before 997 uses X from −1920 to −1810 and Z from −3620 to −3510 at 1/8 spacing, retaining appropriate floors. It found 1,051 launches with +8472 and 714 with +8503. This filter requires the 903 → 1034 pair, air and corrected X ≥ 919. Only the two rows above were checked through collection in this search.

## What Rocq establishes

The [LipTurns boundary](../../proofs/LipTurns.v) checks the following statements for JP and US. The full audit passed with 46 of 46 proof modules in the capstone. All three assumption checks passed. These are conditional geometric results. They do not assert that the game must remain in the given action or reach any of the supplied states.

**Entry from 1008.** Let h be the facing before 1205 or 1195. If the next two turns are 1014 and 1201 or 1202 and the last facing r is +20452 through +20560, then h = 22436 − r. That requires **+1876 through +1984**. If the previous turn was on 1008 or 1009, its incoming heading must be 17046 − h. For r = +20516 the two required headings are +15126 and +1920.

Suppose the earlier departure satisfies X ≥ −1454 and Z ≤ −3419, and the next contact requires X ≤ −1672 and Z ≥ −4417. These are explicit hypotheses motivated by the [wall offsets](fast1205.md#why-speed-alone-misses). Write the displacement as a nonnegative distance scale times the negative sine/cosine vector for h plus (u,v), including pushes and rounding. The generated tables imply **25v/128 − u > 23**. Pure straight travel fails for any speed under these bounds. A contact with additional displacement or a different departure can escape the bound. The working 997 turns are already west of X −1635.

**One extra turn after 1191.** Let the departing heading be a signed 16-bit wrap of +32256 through +34304. This includes +32706, +32750, +32719 and the controller’s −32413. A sign-changing reflection on one wall followed by a real turn on 1041 or 1045 would need a first wall normal in **5900 to 7000 modulo 32768** to leave in either of the two tested bins, −7632 through −7601. For +32706 → −7602 the required normal is exactly 6142 modulo 32768. [EastTurn](../../proofs/EastTurn.v) computes headings from the generated mesh and arctangent table. Of 1,126 decoded triangles in each version, 606 pass the mesh wall test. **None has such a normal.** For +32706 the missing change at 1041 is 25,228 yaw units (138.58°). The exclusion holds independently of speed, location and contact timing. This leaves other starting angles, different final walls, more turns, objects and non-reflection actions open.

**Four movements.** On the [original prepared line](before1184.md#the-two-facing-changes) Z increases by 1248.260254 to reach the glance. Assume at least 1248 are needed and ordinary Z travel in the first three movements totals at most 953.4, allowing the sum of their three speed magnitudes. A positive-speed approach reflecting to the desired negative-speed bins requires yaw −20423 through −20392. Already holding the desired facing with negative speed also points toward decreasing Z. The cosine table gives a loss of at least 3/8 times the last movement scale t in either case. The total extra displacement along Z from all other effects must be at least **294.6 + 0.375t**, or **407.1** for t ≥ 300. This does not bound all possible pushes or a heading change after movement.

## Controller inputs and alternatives after 1191

The [JP input test](after1191.py) keeps only the first supplied facing on 3661 of row 146. At 3671 Mario is at X 1358.295, Z −6423.378 with −319.776733 and +32706. On 3672–3675 the test branches across all 16 C-button masks at each update with centered stick (65,536 histories), then separately across 12 mixed stick and button choices per update (20,736 histories). Both sets run with each A history. These sets can overlap. Every measured position, speed, yaw, action, floor, ordered wall list, camera mode, request bit and first-person input bit matches the corresponding centered update. The only push is the 1041 glance on 3675. This tests changing inputs over four updates, extending the [constant-pad comparison](before1184.md). It does not enumerate every raw pad.

The [ground model](after1191.cpp) allows 15 movements, stopping on air or an unsupported transition. It detects 903 followed by 1034 or 1038 in the same upper wall query. None of the following ground trials produced the pair.

- At the exact 3671 position, grant each of 65,536 headings at −319.776733, then repeat with reversed speed. Every start stays grounded for at least four movements. At the original sign, 144 negative-speed endpoints are within three horizontal units of the glance, but the smallest yaw error is 25,167. Of 5,869 ending negative with at least two turns, the closest misses by 348.766. The JP comparison confirms this example. Supplying −9325 causes another turn on 1191 and then one on 1037, keeping −315.776733 but facing −15263.
- Slide the start along the radius-50 offset of 1191, stepping X by one from 999 to 1683. Sample headings every eight yaw units within the outgoing cone. This gives 1,870,735 starts per sign, including 9,416 early drops by movement four per sign. The nearest such drop is still 511.409 horizontal units from the glance. With reversed sign 450 negative-speed endpoints in the −7616 through −7601 bin miss by at least 734.935.
- From each early drop the [air model](flight1033.h) tries center or eight full-strength directions, chosen separately for the first three updates and the remainder. In 1,525,392 trials there is no 1033 floor query and no pair. The approximation starts with zero vertical speed and stops at a floor, loss of support, knockback, Y below −2437 or the 30-update limit. It omits ceiling and ledge behavior and does not simulate a ground pound.

**A prepared drop can restore control.** On 3671 supply (1551, −2288.53271, −6294.90771) on the same floor 1501, the corresponding floor height and yaw +25392. JP reaches freefall three movements later at X 943.433, Y −2374.011, Z −5583.980 with −316.776733. Mario is about 104 units below the rail here. In 54 constant-pad comparisons of 22 updates per A history, centered input clears both first-person bits at −314.426727 while touching 901 and 903, already moving away from 1033. B with centered stick gives backward air knockback at +299.426727 then −16 on the next update. Only the nine Z-only button cases land on 1033. The ground pound zeros speed immediately and centered Z lands on its 16th update. No tested pad gives the T11 pair here.

## Next test

**[Follow-up results](../../docs/wall-orders.md).** The [controller comparison](to997.md) now reaches the 997 exit within 0.005 XZ units on a slower run. The alternative [through 1009](reset-bypass.md) skips 1041 and 1045 and collects after two supplied heading changes.

Use the controller [997 line](walk1205.md#reaching-1195--1014--1201--1191) as a comparison. At 3677 it leaves 997 at (−1613.848, −3351.384) in XZ with −309.837341 and +2293. The prepared 1205 branch at 3651 leaves at (−1635.765, −3339.457) with −339.776733 and +1920. The difference is **24.952 horizontal units, 29.939392 speed magnitude and 373 yaw units (2.05°)**. These differences compare two runs. They give no minimum speed. At the measured −359.837341 on 3627, reaching −339.776733 with unit losses allows at most 20 more movements. This controller line uses 50. The fast row 146 already has the right speed one step before the target turn, but at 3650 it is 497.723 horizontal units from the preparation and faces +15514. Test an earlier, faster line into 997 at incoming +8472. At the same time a useful finish still needs to avoid the 1041 glance or change heading after moving. Reproducing the early half alone would not solve the course.

## Reproduction

Use the [guide variables](../../docs/guide.md) and the [1008](walk1205.md#search-limits-and-reproduction) and [fast reset](fast1205.md#scope-and-reproduction) batches. From the workspace root in PowerShell run

```powershell
$study = "$pss/instrumentation/fast-reset"
& $python -B "$study/after1191.py" $movie
& $python -B "$study/twice.py" $movie
```

Use the existing [surface table](../late-1042/search/README.md) in Ubuntu-24.04 from the workspace root.

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
out=build/pss-tyler/window1190
mkdir -p "$out"
for name in after1191 via997
do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
        "$study/$name.cpp" -o "$out/$name"
done
cd build/pss-tyler/corner-study
export OMP_NUM_THREADS=3
../window1190/after1191
../window1190/after1191 -1
../window1190/after1191 1
../window1190/via997
```

In Ubuntu from the PSS project directory run

```sh
bash pipeline/discipline-check.sh --full-build --build-timeout 600 --assumption-timeout 240 \
    PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.LipTurns lip_turns_checked \
    PSS.Proofs.Lip1189 lip1189_checked
```
