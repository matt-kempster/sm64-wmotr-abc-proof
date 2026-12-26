# Changing the approach to 890

**A faster return reached both walls, then lost the road.** Four updates after turning on 890, Mario got the extra 1050 push that puts him in Rory Coughlan’s corner at +269.884. This improves on the previous +243.107 path by skipping 1188. The separate 1183 route still reaches the pair faster at +281.884. For this family, increasing the speed alone cannot make the pin hold.

## Controller inputs

Use Kieran’s opening from the PSS window and the standard floor 982 approach. Castle setup is outside the level. [Nine JP Wafel replays](rory890.py) use only controller inputs from the warp. Each results table entry matched with A held across the warp and with A up the entire way. No new A press was used.

* **Positive.** Use fast44 through 3625. On 3626 press C-up with (−23, −79). On 3627 use (0, −120) without C-up, then center. The last turns include 1187 → 1044 → 1185 → 1048 → 890. On 3715 Mario leaves 890 at X 2225, Z −3349.307, +273.884 and yaw −11132. On 3719 he touches 1050 six times, 894 and then 1050. His position is (1479.879, −1942.605, −2786.188) with +269.884. He is still decelerating and moving west at 236.437 and uphill at 130.134. On 3720 the first quarter leaves him at X 1421.280 in freefall.
* **Close.** Change fast44 on 3601 to (−126, 60) and on 3625 to (−39, 54). C-up with (−62, −112) on 3626, then the same ending. On 3720 Mario is at X 1479.997314, Z −2786.164062, less than 0.002 horizontally from the rounded reference (1479.9991, −2786.1646). Signed speed is −260.868, yaw +22369. He drops on 3721.
* **Faster turn.** Use fork with (34, −51) on 3603, C-up (−73, 64) on 3607, then (0, −120) and center. Mario leaves 890 on 3687 with −303.035 at Z −2834.092. By the time he crosses the road he is past the end face. He drops on 3691.
* **Opposite end.** On fast44 use C-up (−56, −124) on 3626 instead. On 3710 two pushes from 890 precede a turn on 881. Now Mario really is moving downhill with +278.884, but the turn sends him east. He drops on 3711 after touching 882 and 881.

Among the other checks, changing the approach before 890 gives +265.715 at yaw −10806. This yaw would permit an ordinary turn on 894 if it acted as the final upper wall. The actual contact leaves Mario in deceleration. An earlier contact at −275.784 gets both pushes but drops on that very update.

For each A history the [movement menu](controller_transitions.py) gave 810 comparisons near the final walk, of which 540 changed motion in the next eight updates. There were 74 observations in braking in those early windows. None of 1,200 late variations starting near the final turn, contact or drop changed motion through the drop. This comparison does not exhaust the inputs.

## Why a faster version still leaves the road

[Rory890.checked](../../proofs/Rory890.v) is part of the [PSS capstone](../../proofs/MainTheorem.v). The full audit passed with 65 modules and the six allowed foundations.

The generated JP and US maps give 890 and 1183 the same normal yaw, −16384. Take an ordinary sign-reversing turn passing the ground incidence guard. Keep its westward, uphill or level heading through the next step at the pin. Outgoing facing is in [−16384, −1] for positive speed or [16384, 32767] for negative speed. The guard restricts the actual signed sine table to slots 3072–3754 or 1024–1706 respectively. **At least 49.9% of the speed points west.**

Start the next ground quarter on 1541 at X 1478–1481 and Z −2787 to −2785. Use a speed magnitude of **204–420 after the speed update**. The proof uses the generated floor normal and CompCert binary32 velocity, division, multiplication and addition, allowing the rounding tolerance in Rail1177. Even at the low end of the range Mario moves over 25 units west. He has at most 25 units of road left. His intended X is strictly below 1456.

Could the walls push him back? At these heights the two static end faces are the only candidates under the local query bounds. The side of the rail ends at Z −2810 and the outer side opposite it is too low. The two end faces push only along Z. Even after both wall checks, the truncated X and Z admit no projected static floor above the void. This is the quarter where the tested routes fall off.

The projection assumptions allow horizontal displacement up to 80 between the query and projected triangle point, one unit on the retained coordinate for near-axis faces, and projected height from −1915 through −1880. Wall candidates have ten times the absolute Y component of their raw normal at most the sum of the other two absolute components. Each of the two queries allows zero, one or two contacts. On a pure end face the correction is along positive Z by up to 30 per face. The plane is at −2810, the first query Z is at least −2788 and the largest radius is 50. The lemma also excludes pre-step pushes from the starting box under the same query conditions. These local bounds, the floor, the continued action, and unchanged heading are conditions. A different entry, action, dynamic surface, or turn before the quarter could leave the family. This is no global exclusion of the pin.

## Search coverage

The [calculator](rory890.cpp) keeps the 16-bit facing on ordinary walks. For the three neutral landing updates followed by a rear-wall reset, it uses one stick per table bin. After a supported last walk it follows first-person deceleration through 3795 while the pre-update magnitude is at least 235. A drop or unsupported step stops that run. These tables overlap and the calculator does not replace replay checks.

| Input set | Projected starts | Reached 890 as a turn | Fastest grounded pair after last turn on 890 |
| --- | ---: | ---: | ---: |
| Archived bank | 112,728 | 23,747 | +269.884 |
| Neutral landings | 3,850,809 | 340,150 | None |
| Extra neutral landings | 1,495,510 | 865,982 | None |
| Earlier walk seeds | 1,248,369 | 94,447 | +269.884 |
| New walk seeds | 3,619,105 | 322,796 | +269.884 |

The new 10,421 distinct pre-walk rows vary last air inputs, camera taps and final walks. They give 3,551 grounded paired contacts with 890 last, including 602 after passing 1188. None stays on the road through one more modeled update.

From the workspace root with the existing [joint landing](../../docs/joint-landing.md) and [drop](../../docs/drop-direction.md) inputs, run the replays and optionally generate the new rows in PowerShell.

```powershell
$src = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset'
$py = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$movie = 'build/pss-tyler/into1044/fast44.m64'
& $py -B "$src/rory890.py" $movie
& $py -B "$src/rory890_seeds.py" $movie
```

In Ubuntu-24.04 from the workspace root run

```sh
src=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$src/rory890.cpp" -o build/pss-tyler/rory890/rory890
cd build/pss-tyler/corner-study
export OMP_NUM_THREADS=3
../rory890/rory890 ready ../bend1200/bank
../rory890/rory890 landing ../joint3603/landings
../rory890/rory890 landing ../joint3603/extra
../rory890/rory890 walk ../drop-direction/seeds
../rory890/rory890 walk ../rory890/seeds
```

Each output line reports metric, count, best score, prefix number, last raw X and Y (batch row and zero in ready mode), sample, preceding turn, first turn on 890 after 1188 if any, and ground result. The last two groups are the state on 890 (or the initial state if absent) and the reported state, each in X Y Z speed yaw floor order.
