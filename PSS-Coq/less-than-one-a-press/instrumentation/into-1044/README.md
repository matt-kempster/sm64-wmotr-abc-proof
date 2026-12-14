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

## Separate JP tests with supplied motion

Starting with the two closest controller arrivals and A inherited, change only the indicated fields once after the completed 1044 sample. The [observations](observations.csv) separate these trials from the controller runs.

* Speed alone sends Mario to 1183 on update 4. Facing alone gets 1186 and 1041 on updates 3 and 7 and 1189 on update 11 (exact44) or 10 (near44). Both miss the pair through update 13.
* Supply both speed and facing. Mario turns on 1186, 1041 and 1189 at +3, +6 and +9. At +13 he leaves the road at X = 921.369080 with both 903 and 1034 pushes on the first quarter, speed +308.975891 and facing −14055. He lands on 1033 two updates later. The target box breaks 61 updates after launch, its own star appears at +70 and becomes Mario's used object at +173 in action 0x1904.
* At that supplied speed, test every integer yaw −11693 through −11683. Both positions give the pair at +13 for −11692 through −11684. The two outside tests miss. With fixed finish inputs per run, all nine collect on exact44 and the last five collect on near44. On near44 the other four reach the pair but fail to break the box during the finish. A pure sequence of reflections of the form `2 * wallYaw - yaw` modulo 65536 preserves parity. A start at yaw zero therefore excludes the odd −11687 under that rule, yet five even yaws work on exact44.

The [long test](long.csv) supplies XYZ, speed +336.975891 and yaw −20289 once on the earlier [near](../alternate-1042/README.md) route after 3672. It then runs neutral for 28 updates. The turns are 1050 → 890 → 1048 → **1185** → 1044 → 1186 → 1041 → 1189 every three updates. At 3687 it reproduces the requested 1044 departure exactly. At 3700 it launches and completes the pickup on the same event schedule. Each finish replaces the first inputs of the alternate near finish with the corresponding CSV in this directory. No controller route to that earlier preparation is known.

## Replay

Use the [guide](../../docs/guide.md) variables from the workspace root.

```powershell
& $python -B "$pss/instrumentation/into-1044/verify.py" $movie
& $python -B "$pss/instrumentation/into-1044/budget.py"
& $python -B "$pss/instrumentation/into-1044/reverse.py" build/pss-tyler/corner-study/surfaces $pss
```

Keep the local game data, input movies and emulator logs outside Git.
