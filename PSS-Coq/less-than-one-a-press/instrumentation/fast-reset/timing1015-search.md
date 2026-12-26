# When can Mario reach 1015 with incoming yaw +19536?

**Sample 3683 is the earliest we observed.** Six rows get there together. A seventh starts one update later and takes the same 57 movements to 1015. All seven then take four moves to turn on 1201 facing +19402 and twelve more to fall beside 1191. The [fast comparison](launch1184.md) reaches 1015 on 3658 with the wrong facing, +18536. It saves 25 updates to 1015 and one more between 1015 and 1201.

| Rows | Last walk | Turn on 1015 | Turn on 1201 | Freefall | Speed at freefall |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 3626 | 3683 | 3687 | 3699 | +288.145 to +288.171 |
| 1 | 3627 | 3684 | 3688 | 3700 | +287.722 |

The [calculator](timing1015.cpp) counted the first 1015 reflection with positive incoming speed and facing +19536 on each row. Of 15,254,833 starts, 13 passed. Seven came from 1059 and gave the table above. Six came from 1205 on 3718 or 3719 and missed the continuation. The model follows uninterrupted first-person deceleration through sample 3750, stopping on air, an unsupported step or a movement starting below 255 speed magnitude. Rows can repeat and some final walks are projected. These observations cannot rule out an earlier approach.

We replayed all seven matching rows in JP with A already held and separately with A up throughout. Both histories agree. They use Kieran’s opening and the ordinary PSS warp after the castle setup. No state is supplied in PSS. The result ends in freefall moving east, away from nim’s T11.

## How early would be useful?

The clock here counts completed controller updates. The JP run has already stopped the HUD timer. From sample 3584 at the end of the 982 charge, 3683 is 99 updates (3.30 nominal seconds at 30 updates per second). The first push against 1015 and the turn occur during the same update. To check the facing before contact, look at the previous sample.

| Checkpoint | Faster comparison | Bypass |
| --- | --- | --- |
| Last walk | 3607, −383.784 | 3626, −361.171 |
| Before contact | 3657, +333.784, yaw +18536 | 3682, +305.171, yaw +19536 |
| Turn on 1015 | 3658, −332.784, yaw +9448 | 3683, −304.171, yaw +8448 |
| Turn on 1201 | 3661, +329.784, yaw +18402 | 3687, +300.171, yaw +19402 |
| Next | Hits 1026 | Misses 1026, falls on 3699 at +288.171 |

Use [306.0458984375](../../docs/t11-facing.md) as a **benchmark at the drop**. It comes from a prepared launch on 1510. The [subsequent drop study](threshold1191.md) puts the local minimum for leaving the road at 276.985260. No ordinary unturned flight from that exit gives the direct T11 contact under the checked conditions. The bypass loses one unit of magnitude per update. Out of 361.17120361328125 at the end of 3626, we can spend 55 units before falling short. Reserve 16 for the current continuation. That leaves 39 updates to hit 1015, so we need the incoming state by **3664** and the turn by **3665**. That's 18 updates earlier, or 0.60 nominal seconds. At the deadline, exact unit losses would leave 322.171 on 1015 and 306.171 in freefall. One update later leaves 305.171 at the drop. Matching the clock alone does nothing if the speed is already gone.

The budget changes with the last walking state and the cost after 1015. Keeping all 57 + 16 movements would instead require at least 379.0458984375 at the last walk. The fast line starts above that figure but gives a different angle. The bypass still needs a westward turn. On 3700 its two camera bits clear and Mario is moving east at +286.821.

## What Rocq rules out

[Timing1015.v](../../proofs/Timing1015.v) checks the JP and US geometry and ordinary wall directions, using the generated deceleration call and the existing wall-turn rules. For ordinary consecutive turns on 1015 and 1201 with unchanged facing between them, an exit facing +19402 requires incoming +19536 on 1015. The bounds below allow arbitrary intervening headings on the way to 1015, even if no controller could select them.

Start at the replay checkpoint in each row, with no more than its speed magnitude. Charge at least one unit before each movement. Let the movement's horizontal length be at most the remaining magnitude plus an allowance for pushes and rounding. The table gives the **total** such allowance for the whole leg to 1015. At each named wall the horizontal position can be anywhere within 120 of the projected triangle. The two road sections require crossing Z −3173 then X −4716 in the specified bands of the [road calculation](../../proofs/Transport1042.v).

| Checkpoint held fixed | Required path after it | Extra travel allowed | Cannot turn before |
| --- | --- | ---: | ---: |
| 3626 | Anywhere, even straight across the map | 120 | 3657 |
| 3626 | Both road sections | 49 | **3663** |
| 3626 | Both road sections after 770 → 779 → 770 → 779 | 200 | **3666** |
| 3626 | Via any part of 1135, even skipping other walls | 170 | **3666** |
| 3636 | Both road sections | 5 | **3666** |
| 3659 at 1135 | Anywhere | 100 | 3676 |
| 3671 at 1059 | Anywhere | 120 | 3682 |

For example, 39 movements cover at most 13,305.677 before extra travel. Visiting 1135 costs more than 13,479 even with wall padding. The four early rail visits followed by the two road sections cost more than 13,515. Each restriction separately misses the deadline. The [replay check](timing1015.py) measures 17,841.944 along completed-update chords to 1015. All observed chords fit their per-update speed budgets with zero extra. The two sections intersect 1420 and 1428. This is a replay observation, separate from the universal implications in Rocq.

**To pursue the 306.046 comparison, change the chute entry by sample 3636**, preferably at or before the last walk on 3626. With the same start and tail, the ordinary two-section case with at most 49 extra leaves samples 3663–3665 to investigate. It needs to avoid both the full early zigzag and 1135 under those conditions. No sample in that window is known to work. Other actions, larger pushes, a different initial speed, a shorter continuation or leaving the road can change these bounds. There is no global earliest arrival or global impossibility result here.

## Reproduction

Use the local inputs from [west1509](west1509.md#reproduction) and [sweep1184](sweep1184.md#reproduction). From the workspace root in Ubuntu-24.04 run

```sh
src=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/when1015
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$src/timing1015.cpp" -o build/pss-tyler/when1015/timing
cd build/pss-tyler/corner-study
OMP_NUM_THREADS=3 ../when1015/timing
```

A zero in the 1201 or drop column means the model missed that checkpoint. To replay both A histories, use the PowerShell variables from [west1509](west1509.md#reproduction) at the workspace root.

```powershell
& $py -B "$f/timing1015.py" $movie
foreach ($row in 100025,100462,101775,101973,103553) {
    & $py -B "$f/west1509.py" $movie --test $row 14339 3682 --test $row 14339 3683 --test $row 14339 3687 --test $row 14339 3699
}
& $py -B "$f/sweep1184.py" $movie --test 988 -105 -121 3683 --test 988 -105 -121 3687 --test 988 -105 -121 3699
& $py -B "$f/sweep1184.py" $movie --test 155 -88 -116 3684 --test 155 -88 -116 3688 --test 155 -88 -116 3700
```
