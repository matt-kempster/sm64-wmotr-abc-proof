# Floor 982 to Rory’s guardrail

**Controller inputs can produce 894 → 1050 at the corner, once.** With a C-right tap and aimed C-up walk, Mario finishes his last grounded update within 0.02 horizontal units of Rory Coughlan’s settled position at +281.884. He is in first-person deceleration and moving toward positive Z. On the next update he falls away. Rory’s continuing contact requires a different direction and action. Another approach reaches the corner with +296.838 but only touches 1050.

The reference pin for distance measurements here is X 1479.9991, Z −2786.1646. The supplied starting XZ is different, about (1998.170, −2315.462). Its ordinary integer floor query finds **1541 at Y −1895.611328125**, 0.046142578125 above the supplied Y. The distinction is relevant for reproducing an exact ground step. It does not exclude nearby entries.

## Replay from the floor 982 charge

Use Kieran’s opening and the standard window warp after the castle setup. Keep A held across entry or up throughout PSS. Use the normal [controller paths](../air-1044/starts.py) from 3585. The [six replays](rory_access.py) change pads only. Both A histories agree on the reported points.

For **camera**, select fast44 and tap C-right on 3604 keeping the original stick. Use C-up with (−47, −116) on 3626, then (−31, 53) with no C-up on 3627 and center. The [JP comparison](pin_return_inputs.md) also matched the earlier (0, −120) instruction through 3714. The order of speed reversals is 770 → 779 → 770 → 772 → 1212 → 1059 → 1007 → 1202 → 1010 → 1197 → 1187 → 1049 → 1183. The final three updates show the problem.

| Sample | X | Z | Action | Speed | Facing | Floor | Pushes |
| ---: | ---: | ---: | --- | ---: | ---: | ---: | --- |
| 3706 | 1587.634 | −2996.143 | Decelerating | +282.884 | −8901 | 1584 | None |
| 3707 | 1479.983 | −2786.155 | Decelerating | +281.884 | −8901 | 1541 | 1050 three times, 894, 1050 |
| 3708 | 1427.284 | −2740.272 | Freefall | +280.884 | −8901 | 1653 | None |

Matching Rory’s supplied +295.800 and yaw −24075 would require 13.916 more speed and a −15174 yaw change. That is about 83.35°. The request and first-person bits are still active on 3707 and 3708. They clear on 3709. The deceleration action ignores ordinary steering on 3708. Freefall steering on 3709 supplies lateral velocity around the fixed facing after leaving the road.

| Other line | Sample | Speed | Facing | Result |
| --- | ---: | ---: | ---: | --- |
| near44, (−33, 115) on 3603 and C-up (−62, −112) on 3626 | 3720 | −260.865 | +22369 | One 894 → 1050 pair at (1479.997, −2786.164), freefall next |
| 24777, fast44 with C-up (−27, −72) on 3626 | 3707 | +281.884 | −8863 | Pair and freefall within the same update |
| 2942, via1139 with (−39, −21) on 3602, C-up (−86, −46) on 3614 | 3689 | +296.838 | −4196 | 3.181 from pin on 1541, only 1050 pushes |
| 25077, quick with C-up (−97, 103) on 3607 | 3687 | +303.784 | +7978 | Opposite edge on 1541, contacts 881 → 890 |
| 34698, fork with (−122, −38) on 3602, C-up (13, −47) on 3607 | 3689 | −300.822 | +24790 | On 1541, 207.335 XZ from supplied start, traveling uphill |

Each line also got [30 movement alternatives](controller_transitions.py) at six timings, the C-up walk, the following poll and four polls from two before the listed sample through one after it. These include braking, B, delayed C-up, dive, neutral, slide, kick and camera changes. Each comparison ran for eight updates. The early windows test local transitions and end well before the corner. Across **1,080 trials per A history**, none recorded multiple 894 → 1050 pairs in one update, a braking pair, the monitored T11 pair, a box break or pickup.

## Calculator coverage

The [calculator](rory_access.cpp) recomputes the [drop survey starts](../../docs/drop-direction.md). It uses 133,342 archived starts and 1,248,369 projected flat last walks from held-A prefixes. It stops at a drop, unsupported ground result, sample 3795, or a starting magnitude below 240. The wall-pair check requires consecutive hits at the same radius within a single wall query. Results concern supported steps only.

* 236,073 starts ended at least one completed update on 1220 or 1541. Of those, 33,803 had at least one such update at magnitude ≥295.79998779296875.
* Across the 39,797 qualifying updates, add a half-turn for negative speed to express the direction of travel before sine-table rounding. The only values were −4196 (28,860), −7978 (8,991), +7978 (1,372) and −3376 (574). **All four point toward positive Z.** The smallest gap to the supplied −24075 is 16097 yaw units. These values describe velocity reconstructed from facing and sign. A wall push can change the net displacement.
* The 13,765 updates with consecutive 894 → 1050 pushes all had one pair at radius 24. Of these, 6,520 ended grounded on 1541 and 7,245 ended in freefall. The highest observed magnitude on either type was 281.883850. No stop condition establishes a global limit. Duplicate starts and shared prefixes remain in the count.

From the same workspace and prepared input tables as the drop survey, use Ubuntu-24.04 for the projection.

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/rory-access
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
  "$study/rory_access.cpp" -o build/pss-tyler/rory-access/pin
cd build/pss-tyler/corner-study
OMP_NUM_THREADS=3 ../rory-access/pin > ../rory-access/pins
```

From the workspace with the JP Wafel Python runtime, run `rory_access.py path/to/fast44.m64 --menu --summary build/pss-tyler/rory-access/pins`. Omit the summary option and file to run only the controller tests.
