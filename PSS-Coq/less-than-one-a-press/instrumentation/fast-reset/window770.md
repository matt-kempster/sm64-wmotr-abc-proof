# Where could a controller steer into 770?

**The first wall erases a substantial X difference.** In the [ground model](window770.cpp), row 48 can approach 770 from the other side of the chute as early as 3614. Either yaw −5720 or −5719 then leads to the same position and signed speed on 770 at 3619. Both reproduce the modeled T11 launch after the second supplied yaw −7344 on 3673. These are targets for a controller search. The [JP pickup](link1198.md) uses the original row 48 position and supplied −5720.

## Five equivalent starting windows

The model begins in first-person deceleration at floor height, after the indicated sample. Each row fixes Z and speed and varies X in steps of 1/32 from −6819 to −5895. The listed intervals include every successful grid point and no failed grid points for each of the two yaws. The checks do not address the unsampled X values.

| Sample | X interval at 1/32 spacing | Z | Signed speed | Matches per yaw |
| ---: | --- | ---: | ---: | ---: |
| 3614 | −6819 to −6670.125 | 3608.7763671875 | −375.393738 | 4,765 |
| 3615 | −6668.03125 to −6475.59375 | 3290.8818359375 | −374.393738 | 6,159 |
| 3616 | −6473.96875 to −6281.53125 | 2973.781982421875 | −373.393738 | 6,159 |
| 3617 | −6280.46875 to −6088 | 2657.553466796875 | −372.393738 | 6,160 |
| 3618 | −6087.46875 to −5895 | 2342.174560546875 | −371.393738 | 6,160 |

The speed values use the same fractional part as −371.39373779296875. A useful example at 3614 has X −6756 on floor 778. It advances to X −6561.463 on 782 and eventually reaches X −5980.896 on 1417 at 3618. This avoids the need to be exactly on floor 1410 before the turn. The 50-unit wall correction on the plane X −5845 gives X −5895 on 3619. The two yaws can differ by one unit in stored facing while matching the observed positions and speeds.

The check demands the eight sign-changing turns 770, 779, 770, 1130, 1139, 997, 1198 and 1191 on 3619, 3624, 3629, 3634, 3641, 3653, 3663 and 3671 respectively. After two more movements it requires 1508 and supplies −7344. This gives the 1189 exit and the same 903 → 1034 launch as row 48 at X 919.127319 and Z −5598.703613 with speed +311.393738. The model stops there. Matching these values leaves the camera, action history and eventual box pickup to verify in JP.

**One earlier wall can produce the heading.** At 3613, set Z 3927.818359375, speed **+376.393738** and yaw −27048 or −27049. Each of the 6,227 tested X values from −6819 to −6624.4375 in steps of 1/32 turns on 779 on the next movement. The resulting yaw is −5720 or −5719 at speed −375.393738. Both lead into the 3614 row above. The positive incoming speed is a substantial extra requirement compared with the negative-speed controller approaches.

## Sensitivity near 3618

Change one coordinate at a time from the original row 48 state. A candidate requires the timed turns above and an immediate 1189 turn after supplying the late facing. Within five more modeled ground movements require consecutive upper pushes 903 → 1034 or 1038 on the same quarter step and a drop at positive speed with X ≥ 919. For the sweeps the allowed launch coordinates can differ from the example.

* Of all 65,536 facings, 19 preserve the eight turn times. Seven yield a candidate with −7344 on 3673. These are −5720, −5719 and −5709 through −5705. Only the first two match the original launch position and speed. Testing the late yaw from −7680 to −7152 by 16 leaves the same seven initial facings.
* At fixed X −5895, yaw −5720 and original speed, vary Z by i/64 with i from −32768 to 32767. Only 266 yield a candidate. Their Z ranges are approximately 2338.706–2340.190, 2342.128–2343.612 and 2345.503–2346.643.
* Changing speed by i/4096 for the same i gives 201 candidates with the fixed late yaw and 738 with the late yaw grid. Thus the broad X tolerance coexists with much narrower restrictions on Z and speed.

## Earlier side entries

At X −6690 on 3614, vary Z from 3251 through 4067 by one and yaw from −5968 through −5408 by four. Keep the 114,915 starts on floor 778 or 782 at each speed and use the late yaw grid. Counts are initial states, counting each once even if several late headings succeed.

| Speed | Eight timed turns | Candidate drops |
| ---: | ---: | ---: |
| −360.783844 | 0 | 0 |
| −361.883850 | 0 | 0 |
| −365.393738 | 111 | 0 |
| −369.393738 | 4,370 | 0 |
| −371.393738 | 2,746 | 0 |
| −374.393738 | 1,951 | 186 |
| −375.393738 | 1,075 | 207 |
| −375.958862 | 369 | 79 |
| −376.783966 | 0 | 0 |

For example, Z 3594 at −374.393738, yaw −5756 yields a modeled drop with −7456 later. The highest tested magnitude misses the timing at this X. No speed minimum follows. Other timings and other wall orders remain open.

## Reproduction

Use Ubuntu-24.04 from the workspace with the existing [surface dump](../late-1042/search/README.md). These are finite checks outside Rocq.

```sh
f=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/window770
g++ -std=c++17 -O3 -ffp-contract=off -Ireference-sm64-decomp/include "$f/window770.cpp" -o build/pss-tyler/window770/window770
cd build/pss-tyler/corner-study
../window770/window770
```
