# Faster chute approaches to 997, 1198 and 1191

**A controller route leaves 1191 at −298.082123 via 1198, or −302.883850 via the adjacent 1197.** Both exceed the [earlier −295.376862](steering-window.md#the-1508-alternative-from-an-actual-controller-position). A separate controller line reaches a spot on 1508 where one simultaneous speed and facing change before 1189 gives a JP pickup with inherited A. Producing that change through controller input remains open.

The [JP replays](direct1198.py) use the ordinary warp after the prepared castle approach, Kieran's local opening, and the floor 982 charge. nim found T11. A stays held or up from entry. The first two routes use only pads inside PSS.

| Controller input | Sample 3627 at chute | 997 | Next wall | 1191 |
| --- | --- | --- | --- | --- |
| side, row 16012 of walk1205/other | −359.082123, yaw −5819 | 3670, −316.082123 | 1198 on 3680, +306.082123 | 3688, −298.082123, yaw −28955 |
| fast44, row 24415 of air1044/starts | −361.883850, yaw −5877 | 3669, −319.883850 | 1197 on 3679, +309.883850 | 3686, −302.883850, yaw −29013 |

* On side use (−17, −118) and (99, 113) on 3602–3603, then (−59, −116), C-up (−59, −128) and (0, −120) on 3625–3627. Center afterward. The first five turns are 770 → 779 → 770 → 1130 → 1139. Mario reaches 1508 on 3690 at (1702.975, −5785.960), speed −296.082123.
* On fast44 use (−78, −80) on 3621 and C-up (−36, −118) on 3626 followed by (0, −120) and center. The first five turns are 770 → 779 → 770 → 785 → 1140. On 3689 he reaches (1689.784, −5575.939) at −299.883850 on 1508. This is within 19 units of the [prepared three-movement return](short1191.md), but one update farther from 1191 and 15.897 speed short of its 1508 state.

For each leader the compared motion, wall pushes and actions match across A histories from 3627 through 3720 or first exit from deceleration. Neither produces the T11 pair in that window.

## One change on 1508 suffices in a prepared test

Use side row 12153 of walk1205/other. Use (31, 58) and (−85, 15) on 3602–3603, then (−52, −99), C-up (−58, −126) and (0, −120) on 3625–3627 and center. This gives −358.015350 at yaw −5800 on 3627. Turn on 1191 at 3689. The **controller** position after 3691 on 1508 is (1855.526367, −5659.180176), speed −294.015350, facing −28936.

Supply both **−315.780701 and −7408 after 3691**, leaving position unchanged. The extra magnitude is 21.765350. No further game state changes are supplied. On 3692 Mario turns on 1189 at (1899.705444, −5801.537109), +314.780701 and −14242. Play the 5057 finish 16 samples later with (72, 80) on 3699 and (69, 83) on 3704. Both A histories reach the pair on 3696 and land on 1033 on 3698. Only inherited A gives the box on 3757, the child star on 3766 and its pickup on 3869.

With the same following sticks, the controller case, direction-only change and the smaller supplied speed −315.576599 with −7408 all miss the pair. The last case reaches 1189 at +314.576599 but then hits 1034 alone. Changing speed before the wall affects position as well.

## The faster entry

On row 5057 Mario reaches the chute on 3614 at −376.780701 facing zero. **Supply −5504 after 3616**. This gives 997 on 3654 at −336.780701, 1198 on 3663 at +327.780701 and 1191 on 3671 at −319.780701. At 3673 Mario is on 1508 at X 1873.78943, Z −5660.89697, speed −317.780701 and yaw −28640. JP confirms the following two **supplied** changes after 3673 on both A histories.

| Facing supplied | 1189 exit on 3674 at +316.780701 | Result |
| --- | --- | --- |
| −7136 | (1899.43237, −5801.99902), yaw −14514 | 0.00437 from the rounded reference XZ but 1038 alone on 3677 |
| −7408 | (1903.34912, −5795.36475), yaw −14242 | Correct facing but 1034 alone on 3678 |

The [ground model](direct1198.cpp) tries every early facing −8192…+8192 after each completed sample 3614…3634 on this yaw-zero approach. Of 344,085 trials, 1,206 reach the order by 3677 including 1197 or 1192 as alternate faces. Of these 202 use exactly 997 → 1198 → 1191. After the last turn, try each of the next four steps before a further turn or unsupported movement, retaining floor 1508. At 1,387 such points try −7700…−7130. Among 93,073 immediate 1189/1190 exits within 50 of (1899.43042, −5802.00293), none gives adjacent upper pushes on 903 then 1034/1038 in one movement quarter over the next five updates.

## Other finite checks and reproduction

The table search takes 343,328 existing rows, possibly overlapping. It starts from the recorded state and runs up to 90 movements while starting each above 245 magnitude. Require a sign-changing turn on 997 leaving negative speed, then 1197/1198 and 1191/1192 as the next two turns. Only the first such sequence per row counts. There are 2,698 matches including sister faces, all with eight turns so far. Of these 758 use exactly 997 → 1198 → 1191, at starting yaw −5876…−5729. The two leaders above are maxima of these finite sets. For each arrival on 1508 two or three steps after 1191/1192 with no new turn, the assisted check supplies −7408 and either −315.780701 or −315.576599. It found 12 positive pair drops at X ≥ 919 after two steps and none after three. The first replay above with a supplied change uses the fastest 1191 departure among these candidates.

At the chute, also supply X −6819…−5895 by 28, Z 3667…4067 by 25, facing −8192…+8192 by 32 and the road height on 778/782. The same model gives the following for 279,072 starts per speed. All matches again use eight turns. No universal bound follows.

| Initial speed | Matches including adjacent faces | Exact order matches | Fastest exact order at 1191 |
| --- | ---: | ---: | ---: |
| −361.883850 | 1137 | 584 | −302.883850 |
| −376.783966 | 439 | 83 | −320.783966 |
| −380 | 1146 | 875 | −325 |
| −390 | 872 | 332 | −336 |

A focused check at X −6455, Z 3667…4067 by 1 and facing −5824…−5424 by 2 keeps exact matches on turns six through eight by movement 62. After two more steps without turning, supply −7700…−7130. At −376.783966 there are 2,461 orders, giving 1,405,231 nearby 1189/1190 exits, none producing the pair under the same five-update filter. These are prepared geometric tests, separate from the JP replays.

Run `direct1198.py` with the local Wafel Python, `-B` and the opening movie from the [guide](../../docs/guide.md). In Ubuntu-24.04 with the [local surface dump](../late-1042/search/README.md) run from the workspace.

```sh
f=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/direct1198
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
    "$f/direct1198.cpp" -o build/pss-tyler/direct1198/scan
cd build/pss-tyler/corner-study
../direct1198/scan
../direct1198/scan early
../direct1198/scan wide 376.783966
```

For the table pass, use `../direct1198/scan` with the same 34 arguments as the final command in [steering-window.md](steering-window.md#reproduce).
