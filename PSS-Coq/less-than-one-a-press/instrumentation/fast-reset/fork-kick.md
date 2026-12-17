# Changing the approach to 1184

**A controller route turns west on the road at 1189 after a different 1184 bounce.** At that turn the position already supports a box-star pickup if speed and yaw are supplied. The unmodified return misses. A jump kick can also feed 1184, with less speed. nim found T11 and Kieran made the reference movies.

The [JP replays](fork-kick.py) use the prepared castle approach, ordinary PSS window entry and [982 charge](../east-charge/README.md). The same in-level controls are checked with inherited A and with A up where indicated. No new A press occurs. The pickup comparison is the only JP test that supplies motion.

## The westward turn

Use the [fork template](../air-1044/starts.py) from 3585 through 3608. Replace the 3602 stick with **(−98, 126)**. Use C-up on 3607 with **(−76, −51)** or **(−116, 23)** from the [two previous pickups](../bypass-1192/positive-join.md#a-pickup-by-supplying-only-facing). Center after 3608. Either choice gives the following turns with both A histories. After 1135 → 1007 → 1204 → 1015, the route uses 1200 → 1018 → 1199 → 1026 → 1196 → 1031.

| Sample | Event | Signed speed | Yaw |
| ---: | --- | ---: | ---: |
| 3683 | 1184 after the extra turn on 1031 | +302.245544 | +5434 |
| 3687 | Pushes from 1038 then 1034 on 1511 | −298.245544 | −15858 |
| 3691 | 1189 → 1190 → 1189 pushes, ends on 1507 | +294.245544 | −5792 |
| 3693 | On 1512 at X 1591.405, Z −5312.980 | +292.245544 | −5792 |

At 3691 Mario is at **(1897.175415, −2253.100830, −5805.821777)**. He is already on the road side of 1177 and traveling west. His velocity is approximately (−155.1, +250.0). He travels too far downhill before closing the distance in X.

**Prepared finish.** Keep the first 3607 choice and the controller state through 3691. Supply **+314.1640625 and yaw −14208** at that one point. That is 19.918518 more speed and a turn of −8416 yaw units (−46.23°). Keep the position, floor, action and camera. Center for four updates, then use the [matched finish](../lower-t11/verify.py). JP gives 903 → 1034 at +310.1640625 on 3695, a landing on 1033 on 3697, the box break at 3756, its child at 3765 and use of that child in pickup action 0x1904 at 3868 with inherited A. A up lands and misses. The unmodified controls, supplying only speed and supplying only yaw each miss the pair through 3695 under either A history. The working motion is an example, with no claim of a minimum.

The [static search](fork-kick.cpp) tried speeds +295 through +360 by 1/128 and yaws −15424 through −12000 by 16 from this position, for up to five movements through the first turn, drop or unsupported step. In 1,789,015 trials, 635 pairs appeared, including 114 airborne results with corrected X ≥ 919. Only the stated positive example was followed through pickup here.

## Varying 3602 alone

The JP screen tried every raw stick at 3602 for both 3607 choices with inherited A. All 131,072 trials reached deceleration at 3608. Deduplicating XYZ, speed, facing and floor gives 16,325 starts for neutral ground simulation. The second 3607 choice added no new start on these fields. This does not imply equality of camera or game history.

* The model recorded 6,048 positive turns on 1184 at yaw +8508 and 1,501 at +5434. The fastest positive turn heading west and toward increasing Z in the comparison region was the 1189 departure above.
* Stick **(47, −55)** reaches (1220.097290, −5667.729980) at **+316.331238** and yaw +8508 on 3674. The position is 0.0073 from the rounded [target center](../bypass-1192/positive-join.md#can-the-last-grounded-updates-reach-those-states). Using the first 3607 choice, supplying **only yaw −14000 through −13985** in the earlier finish gives 903 → 1038 and pickup at 3848 for all 16 with inherited A. A up misses. The turn to −14000 would require 22,508 yaw units.
* The closest update heading west with increasing Z and at least 306 speed magnitude was still 1,453.467 from that center. Stick **(38, −22)** turns on 1186 on 3679 with −310.451996, facing +24912. Both of these comparisons were replayed in JP under both A histories and both 3607 choices.

## Changing the attack timing

Keep either original 3602 stick. Press B and C-up together on one update from 3602 through 3607 at (0, 127), replacing the scheduled input from then on. Continue that stick through the eleventh update and center three times. A 3602 attack replaces the original 3602 stick itself. In JP both A histories give dive slide by one update after a 3602 or 3603 attack. Attacking on 3604–3606 gives stationary first person on the next update. On 3607, inherited A gives jump kick and A up gives moving punch.

For the larger inherited-A search, offset each original 3602 stick by X in {0, −8, 8, −32, 24} and Y in {0, −8, 8, 32, 96}. Walk zero through three times starting on 3607 with the corresponding 3607 stick and no buttons. Press B and C-up on the next update. For the 11 kick sticks, try centered or aim backward relative to facing with offset 0, ±4096, ±8192 or ±14336. Center for the next three landing updates. Require a landing at Z > 4067 and speed below −345. From each survivor try one through six walking updates holding a cardinal stick, tapping C-up on the last one. Use (0, −120) on the next poll, then center.

Of 1,600 attempts, 800 qualified at landing. The 16,998 walking attempts yielded 6,417 distinct deceleration starts below −340. The model recorded 60 positive turns on 1184, split between 22 at yaw +5434 and 38 at +8508. The following are JP controller replays from this batch.

| Row | Sample | Result |
| ---: | ---: | --- |
| 2359 | 3690 | Fastest 1184 exit, +287.884949 at yaw +8508 |
| 1916 | 3703 | X 1281.354, Z −5646.508 after 1184, +270.312683 at +8508 |
| 4052 | 3705 | 1184 at +276.010559 and yaw +5434 through 1031 |
| 1614 | 3716 | After 1184 → 1038 → 1189, +264.775848 at −5792 |
| 2138 | 3688 | Via 1192 → 1038, +307.203705 at +23410, moving east |
| 2149 | 3686 | On 1511 at X 901.091, Z −5763.750, −307.999207 at +31702, then turns on 1038 |
| 5267 | 3687 | West after 1188 at +308.193665, yaw −4196, X 2109.448 and Z −5234.013 |

The A-up comparisons on these seven attacks leave the kick path immediately. Row 2359 gives a stationary punch and the other six give moving punch.

## Scope and reproduction

Neither batch gave 903 followed by 1034 or 1038 in the same upper movement query. The model checks neutral deceleration until the first drop, unsupported step, sample 3750 or starting magnitude below 260. Position comparisons use X 0–3000 and Z −7400 to −4200. Results are finite and outside Rocq. No action or input history outside the tested sets is excluded.

An additional diagnostic grid varies the state just before the rear departure, supplying yaw zero, Y −4587 and Z 6475. Vary X −6930 through −5780 by 2 and initial speed magnitude 330 through 384 by 1/32 with negative sign. Over 995,904 starts, each followed through 104 updates or starting magnitude below 275, there were no pairs. The 1184 turns at positive speed occurred at rear magnitudes up through 359.5625 and from 377.3125 upward, with gaps. The ordinary fast jump kick often puts Mario in the intervening range. This grid includes positions with no demonstrated controller input. A promising target is a shorter path to the **+5434** exit, avoiding the detour to 1196 and 1031 while retaining the approach toward 1034.

Use the [guide variables](../../docs/guide.md) in PowerShell. The fixed JP tests need no batch output. The optional full screens use the second command.

```powershell
$out = "build/pss-tyler/fork-kick"
New-Item -ItemType Directory -Force $out
$movie = "build/pss-tyler/into1044/fast44.m64"
& $python -B "$pss/instrumentation/fast-reset/fork-kick.py" $movie
& $python -B "$pss/instrumentation/fast-reset/fork-kick.py" $movie --direct "$out/direct" --kicks "$out/kick"
```

With the [local surface dump](../late-1042/search/README.md), in Ubuntu-24.04 from the workspace root run

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
    "$study/fork-kick.cpp" -o build/pss-tyler/fork-kick/screen
cd build/pss-tyler/corner-study
../fork-kick/screen ../fork-kick/direct ../fork-kick/kick
../fork-kick/screen --assisted
OMP_NUM_THREADS=4 ../fork-kick/screen > ../fork-kick/grid
```
