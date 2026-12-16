# A late westward turn after 1192

**A single ordinary reflection at 1038 cannot supply the direct floor 1510 launch from 1192 in this model.** Mario would have to approach 1038 moving toward decreasing Z. The projected walls are separated by at least 469 units in the opposite direction. Adding a second reflection at 1189 produces a different problem. The outgoing line would need to start farther east on 1189 than the incoming line can reach.

nim identified T11. Kieran made the reference movies. These are JP controller replays and conditional finite calculations outside Rocq. The full controller route remains open.

## Controller checks

The three [fast bypasses](README.md) leave 1192 with negative speed and yaw +31702. In all three, four updates later Mario touches 1038, then 1037, then 1038 and keeps his yaw. One update later the last contact is 1037, the sign changes and Mario heads east at yaw +15626.

| Route | Sample at 1192 | Signed speed there | Speed five updates later |
| --- | ---: | ---: | ---: |
| high | 3672 | −318.163 | +313.163 |
| fast | 3671 | −317.189 | +312.189 |
| edge | 3671 | −315.994 | +310.994 |

[late-inputs.py](late-inputs.py) replays from the project's prepared castle approach through the normal window warp and floor 982 charge. For each route, it varies one controller poll from one before 1192 through five after, inclusive. It tries all 256 combinations of B, Z, L, R and the four C buttons with each stick axis chosen independently from −128, 0 and +127. It centers the stick and releases the non-A buttons on subsequent polls.

- **48,384 trials** keep inherited A held.
- **48,384 trials** release inherited A on the varied poll and leave it up.
- **48,384 trials** keep A up throughout.

All 145,152 trials preserved the baseline action, position, velocity, signed speed, facing and ordered list of wall pushes through the first 1037 reversal. None encountered the T11 pair during this interval. This covers single-poll changes after C-up on these prefixes. It does not cover earlier approach changes, multi-poll combinations, every stick value or a different action.

## What would the final turn require?

[late-west.py](late-west.py) uses the [JP angle and quarter-step calculation](../fast-reset/east-legs.py). Assume the launch starts at X ≥ 993 and Z ≤ −5614 on floor 1510. The raw quarter-step must reach X ≤ 919 and signed 903 plane distance ≥ −50 before any wall correction. These necessary tests deliberately omit other launch requirements. At speed magnitude ≤ 320 they leave **2,112 yaws per speed sign**.

| Probe speed sign | Facing range | Movement |
| --- | --- | --- |
| Positive | −14864 through −12753 | West, increasing Z |
| Negative | +17904 through +20015 | West, increasing Z |

The corresponding start lies inside X 993–999 and Z −5634 to −5614. Even full west speed misses from X = 999. The raw X must exceed 914, and the candidate headings allow less than 109 positive Z velocity. From Z = −5634 this misses the 903 plane even at X = 914.

In the calculations below each straight leg connects points in the X/Z projections of the turning walls, or ends at the launch start. A displacement equals a nonnegative multiple of the signed JP direction plus a bounded error in each coordinate. That allowance must absorb **all** wall offsets, pushes, rounding and other deviations on that leg. Turns use the usual angle test, reflected yaw and reversal of signed speed. No bound on such errors for arbitrary gameplay has been proved.

1. **One later turn.** Reflecting the launch headings backward through 1038 requires incoming unit Z at most −0.911. For 1037 it is at most −0.866 and the projected Z gap is at least 653. Neither can come straight from 1192 even granting 300 units of help per axis. More generally the script tests every one of 475 static walls with a vertex at Y ≤ 0. Requiring 1192 to be an ordinary turn with outward or tangent departure eliminates them all as a lone later turn under the same allowance.
2. **Measured 1192 departure.** Starting with negative speed and yaw +31702, permit any position in the 1192 projection. Grant 300 units per axis independently on each leg and allow the same 475 walls, even without requiring outward motion. The directional and rectangle tests retain 46 one-turn prefixes, 1,064 two-turn prefixes and 51,256 three-turn prefixes, including unlikely heights and repeated walls. None of those prefixes or the original departure admits a direct launch.

## Two turns with a different 1192 departure

Now grant either speed sign and any facing after 1192. Consider **1192 → 1038 or 1037 → 1189 → direct launch**. The paired triangles 1034/1038, 1037/1042, 1189/1190 and 1191/1192 share the relevant normals and projected segments.

Assume at most 319 speed magnitude after 1192, one unit lost per update, at most 318 units of tabulated travel per subsequent update and at most 150 error per axis per leg. Each leg takes at least two updates. From 1192 even the smaller Z gap leaves 469 − 150 = 319. From 1037 the X gap to 1189 leaves at least 253, larger than one update's eastward component for any candidate. From 1038 the gap is larger. The return west from 1189 needs at least 534. Including the launch update leaves at most **312**.

To check that the incoming and departing lines use the same point on 1189, work relative to (993, −5614). Let that point be (690 + u, −653 + t u), where t = 681/402. Let r₀ be westward travel per positive Z unit from 1192, r₁ the magnitude of negative Z per eastward unit toward 1189, and r₂ positive Z per westward unit on return. All are positive for the candidate headings. Write d = 150 and s = 342/287.

- On 1038 both coordinates are at most zero, so take p = 0. On 1037 the point is (p, s p). The first leg from 1192 bounds p above by the smaller of 287 and (690 + d − r₀(653 − d)) / (1 + s r₀).
- The second leg requires (t + r₁)u ≤ 653 − 690 r₁ + (s + r₁)p + d(1 + r₁).
- The final leg toward X ≥ 0, Z ≥ −20 requires (t + r₂)u ≥ 633 − 690 r₂ − d(1 + r₂).

The script evaluates the slopes using exact rational ratios of JP table values. The smallest discrepancies, across both signs and all remaining headings, are below. The X limits are for the heading giving the smallest gap in each row.

| First later turn | Furthest possible X reached on 1189 | Minimum X needed on 1189 for return | Gap |
| --- | ---: | ---: | ---: |
| 1038 | 1774.796 | 1812.563 | 37.767 |
| 1037 | 1804.267 | 1812.563 | 8.296 |

The 1037 branch has the narrower gap. A useful next test is to look for additional pushes that move the 1189 approach east, then measure the actual net correction on each leg. A trajectory with larger corrections falls outside this calculation. Other launch floors, changes of action, extra turns, and approaches with a different lower wall query also remain open.

## Reproduction

From the workspace root in PowerShell, with the existing local JP Wafel runtime, surface dump and floor 982 input prefix, run

```powershell
$py = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$dir = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/bypass-1192'
& $py -B "$dir/late-west.py"
& $py -B "$dir/late-inputs.py" build/pss-tyler/into1044/fast44.m64
```
