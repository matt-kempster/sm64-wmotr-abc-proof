# A later turn into nim’s T11

**The 1191 line can finish from a single prepared state two updates after the turn.** It has no known controller connection yet. The new pickups use 903 → **1038** as well as the familiar 903 → 1034. A search requiring 1034 discards successful launches. nim identified the overlap. Kieran made the reference movies.

## The target after 1191

The [JP comparison](late-join.py) follows [the early release from floor 982](late-controls.md) through the ordinary 1192 → 1038 → 1191 return. It uses only controller inputs inside PSS through sample 3679, including two neutral updates after turning on 1191. The castle approach is prepared. At the end of 3679, supply the four fields below together. Leave height, action, camera and all other state alone.

| Field | Controller | Prepared pickup |
| --- | ---: | ---: |
| X | 1487.3436279296875 | 1294.105224609375 |
| Z | −5613.98974609375 | −5689.0205078125 |
| Signed speed | −306.556365966796875 | +315.683746337890625 |
| Facing yaw | +29856 | −13952 |

This needs **193.238 farther west and 75.031 less downhill** than the current 1191 line at the same update, plus a sign change, 9.127380 more speed magnitude and a new facing. Center through 3681, then play the recorded stick sequence. The 903 → 1038 launch has speed +313.683746 and position (919.40155, −2369.53687, −5597.84473). Mario lands on 1033 at 3683, breaks the box at 3742 and uses its own child in pickup action 0x1904 at 3854. The child is identified at 3751 by its behavior and parent.

With A held across entry there is no fresh press. With A up the same preparation lands but the box stays intact. All 15 proper subsets of the four field changes miss 903 at 3681 under each A history. This tests only the listed values and timing. On the 1190 line, supplying the analogous four fields at 3679 gives the same launch position and speed as the working two-stage preparation below. It also lands on 1033 but misses the box with the same sticks even with A held. The approach history can matter after the landing.

## What the controller and geometry tests found

- [JP inputs](late-controls.md) preserved the fast neutral paths in 38,400 trials and 12 pause tests. First-person deceleration stays active. The [intro cutscene clear](../fast-reset/flags.md#the-intro-cutscene-clear) requires its own action path.
- [Neutral continuations and a separate heading sweep](late-branches.md) find no later quarter-wall contact with ≥306 on the fast neutral returns. The slower returns can turn west again. Granting one heading change at the fast turn or one update later yields no pair before the speed budget expires in the tested model.
- [Ordinary wall angles](late-planes.md) leave very few options for a direct 1510 approach. The [Rocq travel bound](late-controls.md#what-rocq-checks) also needs at least four updates from the fast exits under its displacement assumption. Its speed consequence requires the stated losses and the 1510 grade with 903 → 1034. The new finishes start the launch quarter on **1511**, which has a different grade.

## Two changes from the actual exit positions

Keep each controller position, action and camera at the end of 3677. Supply positive speed and the first facing together. Center for two updates, change only facing after 3679, then center twice more. From the launch onward use only controller inputs. All four rows below break the box and collect its child on the same schedule with inherited A. They give local working values, without a minimum claim.

| Last turn | Actual speed and yaw | Supplied speed | First yaw → second yaw | Speed at 3681 | Contacts |
| --- | --- | ---: | --- | ---: | --- |
| [1190](late-finish90.py) | −308.985321, +20476 | +320.203125 | −6512 → −13824 | +316.203125 | 903 → 1034 |
| [1191](late-finish91.md) | −308.556366, +29856 | +318.091552734375 | −6416 → −13936 | +314.091553 | 903 → 1034 |
| [1190](late-neighbor.py) | −308.985321, +20476 | +319.0357666015625 | −6576 → −13744 | +315.035767 | 903 → 1038 |
| [1191](late-neighbor.py) | −308.556366, +29856 | +317.683746337890625 | −6432 → −13952 | +313.683746 | 903 → 1038 |

The last two rows need 10.050446 and 9.127380 more magnitude respectively. The second direction changes are 39.38° and 41.31°. An ordinary non-glancing ground reversal changes the physical direction by at least 60°. Simply moving that reversal to the second update cannot supply either exact turn. At each of these two speeds, reversing the speed sign and adding half a turn to both yaws gives the same launch position, then a landing and no box break with these inputs. With A up the positive runs also land and miss.

### Why both triangles count

1034 and 1038 have the same normal and plane offset. They differ in their projected triangle edges. The [neighbor comparison](late-neighbor.py) verifies consecutive pushes from the frame log, freefall, the 1033 landing and the actual pickup. At the first two facing pairs in the table, subtracting one binary32 step (1/32768) at the split changes only the identity of the second wall in the contact sequence. **Both sides collect.**

| Turn | 903 → 1034 | Adjacent 903 → 1038 | Lower working 1038 sample at these yaws |
| --- | ---: | ---: | ---: |
| 1190 | +320.1990966796875 | +320.199066162109375 | +320.051116943359375 |
| 1191 | +318.091552734375 | +318.091522216796875 | +318.077545166015625 |

For the last column and the two lower-speed 1038 examples in the preceding table, one step lower misses 903 at 3681. The comparisons are local. They do not assume monotonicity between samples.

## Search and reproduction

The [two-heading model](late-aim.cpp) runs up to five updates. It tries the second heading one, two or three updates after the first, stopping at a drop, unsupported motion or a turn. For the actual negative speeds, it scans first yaws 0 through 32768 and second yaws 16000 through 21504 every 16 units, pruning first legs beyond Z = −5400 or west of X = 900. The trials cover deceleration throughout, braking after the second heading, and braking throughout on 1506–1511. **None of 5,831,880 trials produced either pair.** The braking changes are grants in a static model.

For the extra-speed search, vary magnitude from 310 to 323 every 1/128. Use negative speed with first facing 16512 through 32752 every 16. From X ≥ 993 and Z ≤ −5614 aim roughly within 128 yaw units of (919, −5600.55), restricted to 17840–20272. Reverse sign and facing for the positive JP tests. The model counts airborne results with corrected X ≥ 919 separately. Each trial is a choice of first leg and second heading. Counts are before replay and can include duplicate endpoints.

| Turn | Trials | Air with either pair | 1034 with X ≥ 919 | 1038 with X ≥ 919 |
| --- | ---: | ---: | ---: | ---: |
| 1190 | 4,063,395 | 3,766 | 1,951 | 841 |
| 1191 | 4,056,219 | 5,203 | 2,276 | 296 |

Use the [guide variables](../../docs/guide.md) in PowerShell at the workspace root.

```powershell
$study = "$pss/instrumentation/bypass-1192"
& $python -B "$study/late-finish90.py" $movie
& $python -B "$study/late-finish91.py" $movie
& $python -B "$study/late-neighbor.py" $movie
& $python -B "$study/late-join.py" $movie
```

With the [local surface dump](../late-1042/search/README.md) available, run the optional static search in Ubuntu-24.04 from the workspace root.

```bash
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/bypass-1192
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
    "$study/late-aim.cpp" -o build/pss-tyler/corner-study/late-aim
cd build/pss-tyler/corner-study
OMP_NUM_THREADS=4 ./late-aim > late-aim.txt
```
