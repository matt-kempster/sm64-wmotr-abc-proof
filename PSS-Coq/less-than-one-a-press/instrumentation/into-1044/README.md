# From 982 to the 1044 departure

**The controller reaches the exact XYZ after 1044. Speed and direction are still missing.** The target comes from the [1185 preparation](../transfer-1042/assisted.csv) at sample 3687. nim identified T11 and Kieran made the reference recordings.

## Controller replays

These start at the regular PSS spawn after the prepared castle approach. Use the [east charge](../east-charge/README.md) through sample 3584 at −401.120728, then [inputs.csv](inputs.csv) and neutral controls after 3627. JP gives the same recorded controller rows with A released or already held. No run presses A again. In all three, the last pushing wall is 1044, speed changes sign and the floor is 1518. None gets the T11 pair or breaks the target box through sample 3755.

| Run | Magnitude crossing Z = 4067 | Completed sample | X, Z | Signed speed | Facing |
| --- | ---: | ---: | --- | ---: | ---: |
| exact44 | 351.016602 | 3700 | 1477.923218, −4398.461914 | −278.016602 | −23795 |
| near44 | 356.619263 | 3699 | 1477.923340, −4398.461914 | −284.619263 | −23738 |
| fast44 | 361.883850 | 3698 | 1473.797852, −4470.498047 | −290.883850 | −23858 |
| Target | — | — | 1477.923218, −4398.461914 | −321.975891 | −11687 |

On exact44, Y also matches at −2147.737793 and pushes are 1044, 1049, 1044, 1049, 1044. The gap is 43.959290 speed and 12108 facing units (66.51°). The departure velocity has positive Z, while the target has negative Z. Only three inputs change from [timed](../sequence-entry/inputs.csv), at samples 3603, 3617 and 3626. On near44 only X differs by one binary32 step (1/8192), with gaps of 37.356628 and 12051 units (66.20°). Fast44 is 72.154 horizontal units from the target. These are examples, not extrema.

All three controller approaches reflect off **1188** four updates earlier at Z between −5319 and −5207. They travel toward increasing Z. The successful approach comes from **1185** three updates earlier at Z = −4072.730225 and travels toward decreasing Z. This difference explains why matching XYZ still leaves such a large heading error.

Stock US runs with A released match JP for samples 35–3755 on action, XYZ, velocity, signed speed and facing (11,163 comparisons). The US logs show A up with no press. The launcher's wait limit expired on these runs. All three observer logs reached sample 3755 and passed the independent replay check. The assisted tests below use JP only.

## Separate JP tests with supplied motion

Starting with the two closest controller arrivals and A inherited, change only the indicated fields once after the completed 1044 sample. The [observations](observations.csv) separate these trials from the controller runs.

* Speed alone sends Mario to 1183 on update 4. Facing alone gets 1186 and 1041 on updates 3 and 7 and 1189 on update 11 (exact44) or 10 (near44). Both miss the pair through update 13.
* Supply both speed and facing. Mario turns on 1186, 1041 and 1189 at +3, +6 and +9. At +13 he leaves the road at X = 921.369080 with both 903 and 1034 pushes on the first quarter, speed +308.975891 and facing −14055. He lands on 1033 two updates later. The target box breaks 61 updates after launch, its own star appears at +70 and becomes Mario's used object at +173 in action 0x1904.
* At that supplied speed, test every integer yaw −11693 through −11683. Both positions give the pair at +13 for −11692 through −11684. The two outside tests miss. With fixed finish inputs per run, all nine collect on exact44 and the last five collect on near44. On near44 the other four reach the pair but fail to break the box during the finish. A pure sequence of reflections of the form `2 * wallYaw - yaw` modulo 65536 preserves parity. A start at yaw zero therefore excludes the odd −11687 under that rule, yet five even yaws work on exact44.

The [long test](long.csv) supplies XYZ, speed +336.975891 and yaw −20289 once on the earlier [near](../alternate-1042/README.md) route after 3672. It then runs neutral for 28 updates. The turns are 1050 → 890 → 1048 → **1185** → 1044 → 1186 → 1041 → 1189 every three updates. At 3687 it reproduces the requested 1044 departure exactly. At 3700 it launches and completes the pickup on the same event schedule. Each finish replaces the first inputs of the alternate near finish with the corresponding CSV in this directory. No controller route to that earlier preparation is known.

### A slower departure also collects

At the exact controller position, **−321.841644287109375 with yaw −11682** yields X = 920.890686, +308.841644 at the pair, landing on 1033 and the full pickup at the same offsets. Yaws −11683 and −11681 work too. The magnitude is 0.134247 below the original target. It still exceeds the controller magnitude at that position by 43.825043.

The [static heading search](angles.cpp) uses the [quarter-step filter](../late-1042/search/README.md). At each of the three controller positions and its own unmodified signed speed it tests all 65,536 headings for up to 24 deceleration updates. The first three turns match 1186 → 1041 → 1189 for 1,511, 1,395 and 1,232 headings respectively. No run produces the paired upper pushes. At the original supplied speed and exact position the filter recovers the nine working headings.

A second screen tests every binary32 magnitude from 321.5 to 322 inclusive, each yaw −11712 through −11665, the three turns on updates 3, 6, 9 and a paired airborne exit on update 13. Across 786,480 cases it finds just two bands.

| Departure yaws | Magnitude interval | Values per yaw |
| --- | --- | ---: |
| −11683 to −11681 | 321.841644287109375 to 321.855987548828125 | 470 |
| −11692 to −11684 | 321.956298828125 to 321.976165771484375 | 652 |

JP replay verifies pickups at both endpoints for all three yaws in the first row and at −11687 in the second. The immediately adjacent float outside each end misses the pair for those tests. The static model omits general action changes, ceilings and dynamic objects. This result gives alternatives to the target, without establishing a global minimum or access by controller.

## What Rocq checks

[Transport1044.v](../../proofs/Transport1044.v) feeds [MainTheorem](../../proofs/MainTheorem.v) for both US and JP. Let T be any target magnitude between the two tested values 321.841644287109375 and 321.97589111328125. The theorem allows the entire first movement crossing Z = 4067, then requires the magnitude to decrease by at least one per update. Extra travel is the sum of allowances for displacement beyond the individual speed magnitudes. The first four rows assume the nine [road cuts](../../docs/transport-1042.md). They give necessary conditions for reaching the indicated areas with at least the indicated speed. No conclusion requires the headings to be controllable.

| Intended departure | Region (X, Z) | Required magnitude | Conditional result |
| --- | --- | ---: | --- |
| 1044 | X ≥ 1477.92, Z ≥ −4398.47 | T | With zero extra travel, mouth speed ≥ T + 45. At mouth speed ≤ 362 the shortfall exceeds 1670 distance units. |
| Recorded 1185 | X ≥ 2224, Z ≥ −4073 | T + 3 | With zero extra travel, mouth speed ≥ T + 50. |
| 890 or 1183 | X ≥ 2180, Z ≥ −3406 | T + 9 | At mouth speed ≤ 376.808, more than 606 extra units needed. |
| Earlier 1050 or 1048 | X ≥ 1440, Z ≥ −3059 | T + 12 | At mouth speed ≤ 376.808, more than 1599 extra units needed. |

The verifier checks the three controller paths through all nine cuts using rational interpolation of consecutive completed positions from Z = 4067. It checks that each chord from the mouth through 1044 fits the speed allowance, including only the part after the crossing on the first update. All three lose one unit per update after the crossing. The upper bound of 376.808 belongs to the [specified 982 rear-return assumptions](../../proofs/Transport1042.v). It is not a bound for every route from 982.

Two additional results narrow the faster [quick](../early-east/README.md) approach.

* A bend with X + Z ≤ −10187, then the three road cuts at X = −2003, −31 and 620, needs more than 113 extra distance units to reach X ≥ 1440, Z ≥ −3800 at T + 6 from a mouth speed ≤ 376.808. This covers the recorded 1048 position before 1185. The actual 1135 turn on quick has X + Z = −10196.439.
* At completed sample 3649, quick has X = −1788.655, Z = −3909.394 and magnitude 341.783966. Starting the next move at ≤ 340.784, the two remaining cuts at X = −31 and 620 leave more than 12 distance units missing even for the wider 1185/1186 area X ≥ 2180, Z ≥ −4104 at T + 3. For the exact 1185 point and original target, [budget.py](budget.py) gives a deficit of 67.269. The same test leaves room to reach 1044 directly.

These are bounds under travel and region assumptions. They leave open a different approach from the road interior, earlier turns, skipped cuts, a change in movement or extra displacement. The most useful new search would enter the 1185 area before the quick route commits to 1008, or approach 1044 from larger Z without first crossing to 1188.

## Working backward and testing the rear turn

[reverse.py](reverse.py) starts at the original target and reverses the wall headings. It assumes alternating X bands [1440,1511] and [2180,2226], unpushed motion until the last update of each crossing, vertical floor normal in [0.97,1], one unit of coordinate tolerance and a final opposing push with |ΔZ| ≤ 0.058 |ΔX|. Its surface candidate test also assumes a wall distance of 49–51, the stated height and span tolerances and a crossing confined to X in [1400,2275] until contact. Two updates cannot span the gap. Three unimpeded updates would leave that strip. With those restrictions the candidate predecessors of 1044 are 1185/1186, then 1048/1050, then 890/1183, then 1048/1050 in reverse order. The fifth search has no matching wall. The long preparation starts in the road interior. This calculation is separate from the proof of travel bounds.

[rear.cpp](rear.cpp) uses hypothetical straight rear departures shaped like sample 3608 of quick, yaw zero, Y = −4587, Z = 6475 − v, forward speed −v. For each integer n from 51 through 60, choose v = 321.97589111328125 + n so exactly n unit losses would leave the original magnitude. Test X from −7536 to −5178 in half-unit increments. Of 47,170 static trials, 10,290 reach the designated update in the filter. None exits 1044 with negative speed at that update. The nearest surviving XZ is still 1648.63 away. This discrete sample covers neither continuous positioning nor arbitrary motion.

## Replay

Use the [guide](../../docs/guide.md) variables from the workspace root.

```powershell
& $python -B "$pss/instrumentation/into-1044/verify.py" $movie
& $python -B "$pss/instrumentation/into-1044/budget.py"
& $python -B "$pss/instrumentation/into-1044/reverse.py" build/pss-tyler/corner-study/surfaces $pss
```

Append `--stock build/pss-tyler/into1044` to the verifier to check the three US logs from the [observer](../../hsg/observe-hsg.lua). For the surface dump see [the search instructions](../late-1042/search/README.md). Compile `angles.cpp` and `rear.cpp` separately using C++17, `-O3 -ffp-contract=off` and the decomp include path. Run them in the directory containing `surfaces`. Keep the local game data, input movies and emulator logs outside Git.
