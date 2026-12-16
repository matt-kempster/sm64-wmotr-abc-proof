# Getting to the braking finish on 1507

**A controller run reaches 1507 heading west at −308.943 after turns on 1192, 1038 and 1190.** It misses the T11 launch to the uphill side and stays in deceleration. Two [braking pickups](brake-local.md) work at lower entry speeds in prepared states. Neither is connected to that return. nim identified T11. Kieran made the reference recordings.

## Controller approaches and action selection

The [ground search](road.cpp) follows the same 40,854 inherited-A starts as the [1044 test](../exit-1186/shortcut.md), stopping on leaving the model or sample 3795. It records 19,410 completed positions on 1507, including 1,285 at speed magnitude ≥304. None is on 1177 at the end of a supported update in this sample. The [JP replays](road.py) verify the following five paths from the prepared castle approach and ordinary PSS entrance with A inherited and separately with A up. None has a new A press or changes game state inside the level. All five observations are in first-person deceleration.

| Start | Sample | X, Z | Signed speed | Yaw | Why it matters |
| --- | ---: | --- | ---: | ---: | --- |
| 40 | 3679 | 1662.932, −6202.638 | −308.942719 | +20476 | Most westward, X velocity −285.607 |
| 17 | 3677 | 1875.517, −5842.512 | −307.706940 | −24158 | 64.854 from the four-update start, moving east |
| 2151 | 3674 | 1505.283, −6061.619 | −316.213715 | −24158 | Highest magnitude, also east |
| 9886 | 3724 | 1889.335, −5792.199 | −263.529938 | −12087 | 16.750 from the four-update start |
| 29163 | 3729 | 1818.953, −5750.641 | −258.245026 | −17246 | 17.834 from the three-update start |

**Late westward turn.** Use the via1136 template with (100,41) on 3603 and C-up with (62,−78) on the template’s C-up poll. On 3672 the last push is 1192, speed −315.943 at yaw +31702. On 3676 the last push is **1038**, giving +311.943 and yaw +23410. On 3679 **1190** (coplanar with 1189) gives velocity (−285.607,+117.789). This is a different continuation from the three [1037 replays](../bypass-1192/late-west.md). It crosses X = 993 between (1103.132,−5971.766) and (825.845,−5857.408) without a push. The entire crossing is over 240 units uphill of the working point. Its negative-speed yaw is 461 units above even the upper end of the conditional 1510 launch window at magnitude ≤320.

[Changing the approach before 1192](../bypass-1192/downhill.md) moves the unpushed X = 993 crossing from Z = −5926.346 to −5926.245. The better-positioned 1191 return falls east of the overlap. The two signs of the speed and the contribution along each axis matter for the launch.

**What if Mario could start braking immediately?** The static comparison grants that change at each 1507 observation, with the existing speed. It tests the existing heading and then the physical direction corresponding to positive speed at −14480. It also tries 4,096 facing values at spacing 16 on each of the 1,285 faster observations, a further 5,263,360 tests. None gives the airborne 903 → 1034 pair with corrected X ≥919. Each trial uses up to six braking updates, stays on floors 1506–1511 until the target drop, and stops on a non-glancing last-quarter wall or earlier exit. It does not cover all trajectories or control of the action transition.

**What Rocq checks.** [GroundChoice.v](../../proofs/GroundChoice.v) executes the opening tests of the generated JP and US turning-around and crouch-slide handlers. With a valid Mario input load and `INPUT_ABOVE_SLIDE` set, turning around reaches the call requesting begin sliding, and crouch slide reaches the butt-slide call. These precede the braking calls. The older walking proof also selects begin sliding when the slide predicate succeeds. Holding A, C-up or neutral input does not override these first checks. The proof stops at each setter call. It does not establish the flag on every possible arrival, or rule out entering the area with braking already active.

## Can Mario brake across 1177 into either setup?

[Reverse check](prior1507.py) uses the [static wall-query assumptions](../before-1190/reverse.py) and [prior ground probes](../exit-1186/prior1630.py). It needs only the last two or three quarters of a single completed update, with no further speed change after applying slope acceleration. Keep yaw −14480, four ordinary quarters and the given local static floors. In addition to the exact target, allow ±1 on each of X and Z and any post-acceleration speed in [304,305]. This extension concerns approach feasibility. The pickups were verified at the exact points.

| Target | Quarters back to 1177 | Exact drop required | Minimum in wider box |
| --- | ---: | ---: | ---: |
| Four updates before T11 | 2 | 104.651855 | 104.405518 |
| Three updates before T11 | 3 | 104.518799 | 104.253906 |

All cases force a **drop greater than 100** onto 1507. The only candidate last corrections in this interval use both 1189 and 1190 at radius 50. Testing the heights of possible preceding floors, including an earlier radius-24 correction, eliminates them. The calculation is outside Rocq. It excludes the specified continuous grounded arrivals under the assumptions. Airborne arrivals, other motion and other locations remain open.

## What happens at the edge in JP

[drop1177.py](drop1177.py) uses the camera and action of the prepared braking experiments. Supply a point on top of 1177 once with yaw −14480 and initial speed adjusted for braking there. From (2030.284180, −2140.187988, −5805.480957) at +304.617889, the first quarter reaches X 1955.521729 and Z −5791.679688 in **freefall** at +304.482544. The Y gap is 104.518799. From (2029.5, −2140.206543, −5805.319824) at +304.441254 the gap is 104.651855. Both reproduce the drops. On the first route Mario is already 209.450 above 1510 on update four and over the void on update five. A single B or Z on updates two through six followed by neutral did not reach T11 before landing or during the 31-update test. B on update four gave a landing on 1511 at about +34.5 on the first route. Z on update five lands on 1510 stopped.

**The delayed slide cap really can carry speed into air.** At that first rail position, supply +316.135345 in braking to give +316 after slope deceleration, then press B on the departure update. For each A history, all 65,536 raw stick pairs enter butt-slide air and stay in it after the following centered update. **28,356** still have horizontal velocity magnitude above 309 there. Stick (10,73) gives +316.098602 at takeoff and horizontal magnitude **314.748608** on update two. Across the grid the observed second-update yaw spans −14992 to −13983. Only four representatives per history were continued through update eleven. None produced the pair. No controller prefix is known to put Mario on 1177 in braking at that speed.

## Reproduction

Use [the guide](../../docs/guide.md) for the local movie and Wafel Python and the [1044 procedure](../exit-1186/shortcut.md) for the starts and surface dump. From the workspace root in PowerShell run

```powershell
$dir = "$pss/instrumentation/near-charge"
& $python -B "$dir/road.py" $movie
& $python -B "$dir/prior1507.py"
& $python -B "$dir/drop1177.py"
```

From the workspace root in Ubuntu-24.04 run

```sh
dir=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/near-charge
out=build/pss-tyler/corner-study
g++ -std=c++17 -O3 -ffp-contract=off -Ireference-sm64-decomp/include "$dir/road.cpp" -o "$out/road"
(cd "$out" && ./road < ../cut1044/starts)
```
