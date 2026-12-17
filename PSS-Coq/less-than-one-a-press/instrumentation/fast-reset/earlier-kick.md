# Crossing above 357.692 with the walking angle intact

**A longer aimed walk reaches −359.684 at the chute, keeping the exact facing −1637.** It also works at −1725 and −358.811. Both faster lines turn on 1062 and head back. Aiming at −1884 instead carries the extra speed through 1055 and 1189. The earlier jump kick itself reaches −367.426 but loses the selected angle.

The [JP checks](earlier-kick.py) start from the ordinary PSS warp after a prepared castle approach, using Kieran’s opening and the floor 982 charge. There is no new A press. The following five walking examples reproduce all recorded post-crossing positions, actions, floors, speeds and facings both with A inherited and with A up. No upper 903 → 1034 or 1038 pair occurs from the first update after the mouth until the earlier of leaving deceleration and sample 3711. The full pickup via nim’s T11 remains open.

## Aiming without the kick

Use the [fork](fork-kick.md) through 3606 with (−12, −83) on 3602. Take 16 walking steps with the intended yaw about −8192 relative to the current facing each time, saturating the −2048 turn. Mario reaches X −7536 facing zero. Turn gradually east along the flat wall by holding a camera-adjusted world target for four to six more walking updates. Tap C-up on the final aimed walk, then (0, −120) on the mouth update and center thereafter. All headings are facing, with nominal travel opposite at negative speed. The replay prints raw sticks.

| Target while walking along the side | Extra control | Last walking sample and raw stick | At mouth, speed and facing | Later turn, speed and facing |
| --- | --- | --- | --- | --- |
| −3520 for 5 | C-left on 3612 | 3628 (10, −55) | −359.684, −1637 | 1062 at −331.684, −411 |
| −3500 for 5 | Use `via1139` through 3606 instead, C-left on 3612 | 3628 (10, −61) | −358.811, −1725 | 1062 at −330.811, −499 |
| −3500 for 5 | None | 3628 (−44, −126) | −359.684, −1884 | 1055 at −323.684, −12862 |
| −2850 for 6 | None | 3629 (−23, −124) | −358.584, −1209 | 1189 at +294.584, −4095 |
| −4425 for 4 | None | 3627 (−64, −115) | −360.784, −2765 | 1055 at −309.784, −4687 |

The [357.692230 threshold](lip-walk.md#what-rocq-checks) is a necessary speed under specified corridor, excess travel and finish assumptions. Crossing faster does not guarantee that Mario follows that route. The two exact-angle cases above turn on 1139 → 1062 → 1212 → 1062 → 1139. The slower [exact-position kick](lip-walk.md) went from 1139 to 1061 instead.

On the **−1884** line, Mario crosses onto 778 at X −6770.657, Z 3789.716 on 3629. He turns on 1139 → 1061 → 1209 → 1055 → 1014 → 1200 → 1190 → 1042 → 1189 → 1042 → 1190. His facing at 1055 is 247 units from −12615.

| Sample | Wall | X | Z | Speed | Facing |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3665 | 1055 | −3286.805 | −3342.656 | −323.684 | −12862 |
| 3690 | 1190 | 1755.699 | −6045.488 | +298.684 | −6902 |
| 3696 | 1189 | 1935.954 | −5740.131 | +292.684 | −10344 |
| 3702 | 1190 | 1826.552 | −5925.459 | +286.684 | −13786 |
| 3706 | 1034 | 810.314 | −5770.713 | −282.684 | +3362 |

The last 1190 angle is only 247 units from −14033. The turn is still 123.448 XZ units from the [6249 comparison](../bypass-1192/road-west.md) and 26.008 short of its demonstrated speed. The **−1209** line instead reaches 1189 at X 1891.015, Z −5816.258, just 3.360 away with a 9,938-unit facing error. These are separate routes. The [new pickup test](lip-turns.md#a-second-position-with-a-verified-pickup) uses the actual 1190 position with +328.399414 and −12784 supplied.

## Steering in midair at the mouth

The [airborne check](mouth-kick.py) keeps the 3624 kick timing of the flat-lip example and changes the walk angle. It crosses the chute **in the kick**. To reproduce it, use fast44 through 3606 and 17 maximum turns in the negative direction to yaw −2048. With A inherited use B and C-up at (35, 106) on 3624 followed by (26, 109), (16, 111), (6, 112), (−4, 112), (−14, 111), (−23, 110), (−32, 107). At 3631 Mario is at (−6801.390, −4539, 3974.079) over 778, speed **−359.373352**. With A up the same pads give moving punch at −358.184 on 3624 and −302.184 on 3631.

| Stick on 3632 | Landing speed | X velocity | Z velocity |
| --- | ---: | ---: | ---: |
| (47, 102) | −358.111 | +76.616 | −349.887 |
| (−39, 105) | −358.522 | +70.290 | −351.565 |
| (−102, 47) | −358.056 | +62.740 | −352.591 |

The three landings retain facing −2048. The stick changes sideways motion by 13.876 between the two extremes. At each landing try all 256 subsets of B, Z, L, R and the four C buttons with each of nine sticks from {−120, 0, 120}² on 3633. Center on 3634. **All 6,912** start a butt slide at magnitude ≥310 then drop below 310. This is brief steering. The earlier flat-landed kicks below address longer transport.

## What the earlier kick costs

The early attack test starts at 3606 on 15 distinct template states after grouping on position, speed and camera yaw. It uses 0–14 walks with up to one reversal of the turn direction, B + C-up, eleven kick polls aimed backward or 4096 yaw units to either side, three neutral landing updates and another walking turn. The last walk taps C-up. Subsequent polls use (0, −120) once, then center. The search keeps first-person deceleration at or above 357.692230224609375 magnitude, checking up to 15 updates for the crossing. Counts include repeated choices.

* Of 4,269 kick trials, 1,377 passed the flat landing checks.
* 53,477 final walking trials changed the facing. 40,949 gave fast first-person deceleration on the next update.
* 6,758 crossings met the speed condition. **Zero** kept the final walk facing at the crossing.
* On `fast44`, a kick on 3607 with inherited A leaves −374.426 after the aimed walk on 3621, facing +30720. The very next update resets the facing to zero. Mario crosses on 3628 at −367.426. A up gives moving punch and stops by 3628.

There is a specific speed conflict for **−1637 and −1725**. Start at yaw −32768, magnitude at most 384.884. Assume the only angle changes are ordinary walking turns of at most 2048 each. Fifteen turns leave at least 2048 units of distance from zero. Sixteen turns are necessary for either requested facing. Assuming losses of at least 1.0999 per flat backward walk, 0.8497 per ordinary airborne kick update, eleven kick updates, at least one one-unit deceleration and no other gains, this leaves at most **356.9389**. This conditional arithmetic leaves a shorter flight, a faster start or a separate action changing yaw open. See the [air steering bounds](../delayed-limit/README.md) and [walking analysis](../../docs/heading-control.md).

## Search and reproduction

The separate walking scan varies the turn targets and the raw C-up stick, keeping 2,636 trials with the final facing preserved into the mouth. It recorded 72 turns on 1055 and 61 positive turns on 1189. The two exact −1637 and −1725 examples use additional camera inputs outside this scan.

The [geometry screen](earlier-kick.cpp) supplies the final walking location on floor 1783 at Y −4587. Vary X from −6875 to −6850 and Z from 4135 to 4155 by one, facing −1637. At speed −356, 26 of 546 starts turn on 1061 and 1055. At −356.35 only eight do. For each magnitude 356.40–361 in steps of 0.05 there are 1,092 turns on 1062 and none on 1061 or 1055 per 546 starts. A second scan varies yaw by four on a coarser location grid at four speeds. It finds 1055 turns with other facings. These finite checks are outside Rocq.

Use the [guide variables](../../docs/guide.md) from the workspace. The first command checks fixed examples and the others run the optional scans.

```powershell
$study = "$pss/instrumentation/fast-reset/earlier-kick.py"
& $python -B $study $movie
& $python -B $study $movie kick
& $python -B $study $movie walk
& $python -B "$pss/instrumentation/fast-reset/mouth-kick.py" $movie
```

Use Ubuntu-24.04 with the existing [surface dump](../late-1042/search/README.md).

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/earlier-kick
g++ -O3 -fopenmp -ffp-contract=off -Ireference-sm64-decomp/include -std=c++17 \
    "$study/earlier-kick.cpp" -o build/pss-tyler/earlier-kick/grid
cd build/pss-tyler/corner-study
../earlier-kick/grid
```
