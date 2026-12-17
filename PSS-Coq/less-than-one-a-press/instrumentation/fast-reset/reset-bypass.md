# From the rear reset to a pickup with two supplied headings

**All 24 prepared launches collected the box’s child star in JP with inherited A.** All 24 A-up controls landed on 1033 and missed the box. The game computes every position and speed on these lines. Each successful test supplies facing after samples **3629 and 3674**. There is still no controller-only solution for either change.

The [JP checks](reset-bypass.py) use the prepared castle approach, ordinary window warp, Kieran’s opening and the floor 982 charge. nim identified T11. A stays held from before entry or up throughout, with no A press in PSS. The 24 tests cross six [controller prefixes](bend-inputs.md) with +1129 or +1130 at 3629 and −7408 or −7394 at 3674. They are related cases that can share movement table entries. On each prefix, supplying neither change, only +1130 or only −7408 misses the pair through 3680.

## Row 5057

Apply the checked [charge inputs](../east-charge/README.md) through 3584. These are the subsequent raw sticks for 5057. Only the indicated button is added to the A policy.

| Sample | Stick | Added button |
| --- | --- | --- |
| 3585 | (−15, −120) | |
| 3586–3590 | (−15, −119) | |
| 3591–3594 | (−16, −120) | |
| 3595–3597 | (−17, −127) | |
| 3598 | (−17, −121) | |
| 3599 | (−18, −128) | |
| 3600–3601 | (0, −117) | |
| 3602 | (−25, −121) | |
| 3603 | (−28, −117) | |
| 3604 | (−6, −5) | |
| 3605 | (−7, −3) | |
| 3606 | (−4, −6) | |
| 3607 | (11, −47) | C-up |
| 3608 | (0, −120) | |
| 3609–3680 | Center | |
| 3681–3726 | First 46 pairs of [TAIL](twice.py) below | |
| 3727–3738 | (−109, −11) | |
| 3739 | Center | Z |
| 3740–3854 | Center | |

The 46 pairs in order are

```text
(82,74) (78,78) (27,-107) (91,-61) (88,-66) (97,-52) (102,-42)
(70,-85) (110,-5) (109,-16) (61,91) (16,109) (21,108) (-21,108)
(-21,108) (-47,99) (-61,91) (-57,94) (-85,70) (-91,61) (-97,52)
(-104,37) (-78,78) (-70,85) (-70,85) (-74,82) (-70,85) (-74,82)
(-78,78) (-74,82) (-82,74) (-82,74) (-88,66) (-85,70) (-94,57)
(-91,61) (-85,70) (-82,74) (-102,42) (-52,-97) (-57,-94) (-52,-97)
(-57,-94) (-52,-97) (-47,-99) (-82,-74)
```

### Two comparison points

- After 3629, Mario is on 1410 at (−5895, −4053.18505859375, −1575.138916015625), speed −361.78070068359375, yaw 0. There are four pushes on 770. Supply **+1130**.
- After 3674, Mario is on 1512 at (1580.274169921875, −2264.933349609375, −5380.41162109375), speed −316.78070068359375, yaw −32044. There are no wall pushes. Supply **−7408**.

Both are in deceleration, with input 0x10 and camera request 0x2000 active. The first change is 6.21°, the second 135.33°. The observations between them depend on supplying the first.

| Sample | Turn or event | Speed | Facing |
| ---: | --- | ---: | ---: |
| 3637 | 1135 after 1136 pushes | +353.780701 | +14384 |
| 3651 | 1009 after seven 997 pushes | −339.780701 | +2662 |
| 3654 | 1205 | +336.780701 | +16906 |
| 3657 | 1014 | −333.780701 | +8076 |
| 3661 | 1201 | +329.780701 | +19774 |
| 3671 | 1191 after 1192 | −319.780701 | −32044 |
| 3676 | 1189 after 1190 | +314.780701 | −14242 |
| 3680 | 903 → 1034 and airborne | +310.780701 | −14242 |

There is no 1041 or 1045 contact from 3629 through launch. Mario lands on 1033 on 3682. The box breaks on 3741, spawns its child on 3750, and Mario uses that child in pickup action 0x1904 on 3853.

## Input and model coverage

Without supplying the respective facing, compare constant pads over 3629–3632 and separately 3673–3676. The second window starts after supplying +1130 on 3629. In each window and A history all 2,304 trials matched center on every update for XYZ, speed, yaw, floor, action, ordered pushes and the two bits. The pads cross all subsets of B, Z, L, R and four C buttons with each stick axis −100, 0 or +100. This leaves changing inputs and other states open.

The [ground model](reset-bypass.cpp) retains rear X in [−5973,−5767] at speed ≤−383.3 and no turn or unsupported step through 3629. It tests +1000 through +1274 inclusive at 3629–3631. It filters for the ordered turn dates above, allowing corresponding neighboring faces, discards 1041 and 1045 contacts, and tries 33 second angles near −7408 on 3674 within 30 horizontal units of (1579,−5380). Launch requires turning on 1189 on 3676 and an airborne pair on 3680 with corrected X ≥919. The check is finite and outside Rocq.

| Batch | Retained | First trials | Through 3674 | Second trials | Launches |
| --- | ---: | ---: | ---: | ---: | ---: |
| starts | 3207 | 2645775 | 14315 | 253572 | 24 |
| exact | 234 | 193050 | 1114 | 21846 | 0 |

The six successful starts are 3441, 5057, 7751, 14229, 14925 and 35181. Each uses 3629. The alternative +1129 reaches 1191 at −32045. The alternative −7394 leaves 1189 at −14256.

## Reproduction

Use the [guide variables](../../docs/guide.md) in PowerShell.

```powershell
& $python -B "$pss/instrumentation/fast-reset/reset-bypass.py" $movie --inputs
```

Use the [two bend batches](bend-inputs.md) and existing surface table in Ubuntu-24.04.

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/reset-bypass
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
  "$study/reset-bypass.cpp" -o build/pss-tyler/reset-bypass/check
cd build/pss-tyler/corner-study
export OMP_NUM_THREADS=2
../reset-bypass/check ../bend-inputs/starts
../reset-bypass/check ../bend-inputs/exact
```
