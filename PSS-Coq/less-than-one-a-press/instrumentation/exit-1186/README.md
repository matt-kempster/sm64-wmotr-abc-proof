# From floor 982 to the wall 1186 departure

[The 1183 to 1044 shortcut study](shortcut.md) finds 33 positions for the assisted pickup and checks the rail crossing before them.

**Mario reaches the right part of 1186 by controller. The requested motion remains open.** The fastest arrival found in the working strip leaves at **+290.112274, yaw −13765**. He needs **+319.696167, yaw −20519** for the tested continuation. Supplying those two fields once is enough to collect the box star. Keeping the controller motion leads back to 1044.

nim identified T11. Kieran made the T11 and high-speed recordings. JP Wafel uses the [982 controller route](../east-charge/README.md) from the window warp and ordinary PSS spawn. The initial castle approach is prepared. All sample numbers count completed inputs on the aligned movie timeline. In the half-press trials A is already held before the warp. There is no fresh A press. No input-only pickup or general impossibility proof follows from these tests.

## Best controller position on 1186

Follow `fast44` from sample 3585 after the −401.120728 release. Use (60, −60) at 3602, (71, −32) at 3603, add C-right to the existing stick at 3604 and use C-up with (−54, −120) at 3626. Keep the template's last input at 3627, then center the stick. [Replay](upstream.py) · [Post-launch steering](steering.csv) in columns `0_x` and `0_y`.

| Sample | Event | Signed speed | Yaw |
| ---: | --- | ---: | ---: |
| 3627 | Chute mouth | −360.112274 | −6691 |
| 3694 | Turn on 1045 | −293.112274 | −18351 |
| 3697 | 1186 on floor 1621 at (2201.919922, −2187.041504, −4782.699707) | +290.112274 | −13765 |
| 3700 | Next natural turn on 1044 | −287.112274 | −17803 |
| 3697 | Alternative, supply only speed and yaw at that same position | +319.696167 | −20519 |
| 3700 | 1041 | −316.696167 | −7505 |
| 3703 | Pushes on 1189, 1190, 1189 | +313.696167 | −14145 |
| 3707 | T11 pair 903/1034 at (920.488098, −5598.565430) in X/Z | +309.696167 | −14145 |

The gap is **29.583893 speed and 6754 yaw units (37.10°)**. Both motions head west. Only the target heads toward decreasing Z. Neither changing speed alone nor changing yaw alone produces the pair during those ten neutral updates. The exact earlier replay speed is +319.6961669921875. Entering +319.696 literally rounds to +319.696014404296875 and also works at this position.

With inherited A, Mario lands on 1033 at 3709 without a ground pound. The steering lasts 58 updates after T11. Z at 3766 breaks the box at 3768. The verifier identifies its spawned star by parent at 3777 and checks that Mario uses that object in the pickup action at **3880**. With A up throughout, the same assisted motion and inputs reach the landing but fail the box sequence.

## How wide is the departure?

[Static plane scan](planes.cpp) · [JP test](band.py) · [Controller search](positions.cpp) · [Nine replays](joins.py)

On the 50-unit 1186 plane with +319.6961669921875 and yaw −20519, the static scan found 648 consecutive Z values at spacing 1/2048. These run from **−4783.01171875 to −4782.69580078125**, a span of 0.315918. X runs from 2201.910156 to 2201.919922. The preceding 1044 plane has 647 such values from −4364.522461 to −4364.207031 at −322.696167 and yaw −11597. Both scans test the ordered turns and the launch. They cover one choice of plane, movement and sampling rule.

JP tested all 648 points on 1186 using the [prepared 1630 approach](../before-1190/README.md#bypassing-the-obstruction). After the earlier motion change at 3686, the test varies position and floor height at 3690. Every point gave a pickup with inherited A. The next Z sample on either side missed the launch. The 647 count on 1044 is from the static model.

The 40,854 starting states from [air-1044](../air-1044/starts.py) gave 5,949 turns on 1186 from 5,075 starts by 3795 or earlier exit from the ground model. Nine reached the strip. All nine yielded JP pickups after changing just speed and yaw with A inherited. Three arrive at 3697 and six at 3744. The best of the nine is 9514 at +289.568665, yaw −13745. The separate camera and flight refinement above gains 0.543610.

[Direction comparison](charge.py) · Among the sampled turns, 420 from 414 starts had positive speed toward decreasing X and Z. The fastest was +265.883850 at yaw −16745. Start 39945 then went through 1045 → 1187 → 1041 → 1189 and back to 1041. The closest heading in that group was −18534 at +193.015594. The largest magnitude in either direction was −311.783966 and took Mario to 1048. These are sample extrema.

## Joining earlier

The [upstream verifier](upstream.py) takes all controller turns in five Z windows of radius 0.40 around the earlier departures. It tests unchanged motion, changing signed speed alone, changing yaw alone and changing both. No unchanged or single-field trial hit the pair in the prescribed time. **159 of the 430 earlier turns** completed the ordered sequence, exact 1186 departure motion and box-star pickup with both fields supplied once and A inherited. Each row gives the fastest joining example in the window. Counts describe replay cases and can share coordinates.

| Earlier wall | Pickups / tested | Start and sample | Actual speed, yaw | Supplied speed, yaw | Pickup sample |
| ---: | ---: | --- | --- | --- | ---: |
| 1050 | 4 / 10 | 16633 at 3742 | −245.212799, −17322 | −334.696167, −12919 | 3940 |
| 890 | 5 / 17 | 21708 at 3758 | +224.334015, −13898 | +331.696167, −19849 | 3953 |
| 1048 | 47 / 198 | 25131 at 3683 | +307.783966, +7978 | −328.696167, −12797 | 3875 |
| 1183 | 3 / 4 | 17827 at 3715 | +271.761810, −15968 | +325.696167, −19971 | 3904 |
| 1044 | 100 / 201 | 6764 at 3690 | +297.261139, +11610 | −322.696167, −11597 | 3876 |

All 100 successful 1044 cases arrive at positive speed and yaw +11610. They would turn up the slide. The continuation needs negative speed and yaw −11597. The best 1048 case has a smaller magnitude gap of 20.912201 but also the wrong sign and direction. Compare physical headings after adding a half turn for a negative speed. The gap there is 11993 yaw units (65.88°). The five displayed examples all fail after landing when replayed with A up. The remaining earlier cases were checked for pickups with inherited A only.

[Other motion on 1186](cheap.py) · Start 16446 reaches a different point at Z = −4812.123535 on floor 1499. Supplying **+318.76031494140625, yaw −20422** gives a pickup at 3880. One binary32 step lower misses the launch at this heading. This gives a cheaper example without establishing a global minimum. Start 40626 at +292.883850, yaw −13762 takes **+320.185730, yaw −20581**, a magnitude gap of 27.301880. It collects at 3879. Both need inherited A for these inputs.

## Which direction must Mario approach from?

The [reverse calculation](reverse.py) uses the local static floor and wall queries. Reversing the last quarter without a push puts Mario over 1180 with a drop of at least 106.642334. Ordinary deceleration would leave the ground. The lower-only double contact fails the height test. The remaining upper contact on 1185/1186 requires incoming yaw **−11597**. The refined controller approach comes from 1045 at **−18351**.

A more restrictive calculation assumes consecutive ordinary turns, departures at plane distance 50 ± 0.01, travel errors bounded by 0.01 per axis, and only destination-plane pushes in the last update of a crossing. It places the prior departure three updates earlier on 1044/1049 at X 1479.8563–1479.8957, Z −4364.5327 to −4364.1950. Following this pattern backward leads to 1183, 1048, 890 and 1050 at three-update intervals. The same corridor has no earlier turn feeding 1050. This leaves entries between turns, other contact patterns, air and action changes open.

As a check, two prepared upper starts at sample 3674 with X 1770, Y −1962.822876, Z −2952.743164 or −2952.743408, +335.696167 and yaw −19727 converge before 1044. They exactly match the 1630 line at the 1044 and 1186 turns and collect at 3873. Neither supplies a controller route to 3674.

## What Rocq checks

[Exit1186.v](../../proofs/Exit1186.v) feeds [pss_speed_boundary](../../proofs/MainTheorem.v). Both US and JP use the [generated road cuts and travel assumptions](../../docs/transport-1042.md). Starting with the whole movement crossing Z = 4067, assume the nine ordered road crossings, at least one magnitude lost on each later update and movement lengths bounded by the speed magnitude plus individual nonnegative allowances. **Extra travel** below means the sum of those allowances. A wall push or rounding gain can require such an allowance.

* For X ≥ 2200 and Z ≥ −4813, a final magnitude of at least t in the tested range 318.760315 to 319.696167 needs a mouth speed of at least **t + 46** if extra travel is at most 157. Thus the original target requires **365.696167**. At a mouth speed of at most 362, that target requires more than **1281** extra units. Even the lower endpoint needs more than **962**.
* With no excess travel, the corresponding 1044 and 1183 departures require mouth magnitudes of at least **367.696167** and **372.696167**. At a mouth magnitude of at most 376.808, the 890 and 1050 targets need more than 655 and 1619 extra units respectively.
* After a turn at X ≤ −5807 with next movement magnitude at most 352.784, assume the three road cuts at X = −2003, −31 and 620. The known 1048 departure then needs **more than 547 extra units**. Reaching the point two updates before 1183 at magnitude ≥327.696167 needs **more than 152** if the final two updates satisfy 0.4 ΔX + ΔZ ≤ 34.
* Counting instead from the rear reversal at Z ≥ 6092 with next magnitude at most 381.808, bend X + Z ≤ −10187 and the [six-cut path](../../proofs/Direct1185.v), the same approach to 1183 needs more than 69 extra units.

The theorem leaves the crossings, speed ceilings, excess travel and the two-update projection as conditions. It does not prove that every controller route respects them. The JP replays and reverse wall enumeration are separate checks. The full PSS audit passed with 25 of 25 modules connected and four allowed foundations.

## Best next test

Start 25131 crosses the mouth at −376.783966. It still has +328.783966 at 3662, but is at X −1145.443, Z −5407.047. It reaches the useful 1048 point 21 updates later. By 3671, the last update with at least 319.696167 magnitude under unit loss, it is at X 550.945, Z −6305.253.

**Target the approach between 1183 and 1044**, where a complete earlier 1183 turn may be avoidable. The [1630 controller position](../before-1190/README.md#bypassing-the-obstruction) already works with +323.696167 and yaw −19971 supplied one update before 1044. On the fast 25131 loss schedule this motion must be available by sample **3667**. Search for an earlier crossing from the 1135 bend that changes heading before 1008, including an airborne or other action transition. A full ordinary turn at 1183 incurs the extra travel bound above. The same sample number need not apply to other loss schedules.

## Reproduction

Use the [guide's PowerShell variables](../../docs/guide.md) in the workspace. The first five scripts work without saved scan output. The last command generates the existing controller start set if needed.

```powershell
$study = "$pss/instrumentation/exit-1186"
$out = "build/pss-tyler/exit1186"
New-Item -ItemType Directory -Force $out
foreach ($name in 'joins','charge','cheap','upstream','reverse') {
    & $python -B "$study/$name.py" $movie
}
& $python -B "$study/../air-1044/starts.py" $movie "$out/starts"
```

In Ubuntu-24.04 at the same workspace root use the [local surface dump](../late-1042/search/README.md).

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/exit-1186
out=build/pss-tyler/exit1186
for tool in planes positions; do
  g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$study/$tool.cpp" -o "$out/$tool"
done
cd build/pss-tyler/corner-study
OMP_NUM_THREADS=5 ../exit1186/planes > ../exit1186/planes.out
../exit1186/positions < ../exit1186/starts > ../exit1186/positions.out
```

Then in PowerShell from the workspace root run the comparisons and all selected earlier turns.

```powershell
& $python -B "$study/band.py" $movie --planes "$out/planes.out"
& $python -B "$study/joins.py" $movie --positions "$out/positions.out"
& $python -B "$study/charge.py" $movie --positions "$out/positions.out"
& $python -B "$study/upstream.py" $movie --scan "$out/starts" "$out/positions.out"
```
