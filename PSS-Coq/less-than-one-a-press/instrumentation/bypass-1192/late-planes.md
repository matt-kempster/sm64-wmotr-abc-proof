# Changing direction after 1190 or 1191

**One more ordinary wall turn cannot give the direct floor 1510 launch from the observed exits.** From yaw +20476 or +26760 the required heading change is smaller than a non-glancing reversal can deliver. From +29856, a few wall angles work but all the matching walls lie too far west. These are finite and conditional results about the approach to nim’s T11. Kieran developed the reference movies.

The [calculation](late-planes.py) uses the local JP surface data and trigonometric tables. It is outside Rocq. It tests a direct, unassisted ground quarter starting at X ≥ 993 and Z ≤ −5614 on floor 1510 with speed magnitude ≤ 323. Other movement actions and other launch geometries remain open.

## The angle constraint

As in [the downhill limit](limit-downhill.md), the raw quarter must meet the 903 plane band and X ≤ 919. The necessary test leaves **2,432 headings per speed sign**. Representing motion with negative signed speed, these headings run from +17840 to +20271. Reversing the sign adds half a turn to the equivalent facing.

Let d be the absolute signed angle difference between Mario’s facing and a wall normal. A glancing contact with 10922 ≤ d ≤ 21845 keeps his heading. Otherwise the ordinary reflection mirrors the facing about the normal and flips speed sign. The change in effective direction is the absolute signed wrap of 2d + 32768. Enumerating all differences, even for hypothetical wall normals, gives a minimum change of **10,924 units**, just over 60 degrees.

| Exit and negative-speed facing | Largest change needed to any candidate | Can one turn supply it? |
| --- | ---: | --- |
| 1190 at +20476 | 2,636 | No, the required change is too small |
| 1191 at +26760 | 8,920 | No, the required change is too small |
| 1191 at +29856 | 12,016 | Some normals can, but the walls are out of position |

In fact, every negative-speed facing from +9348 to +28763 has the same small-change obstruction for one turn. This angle test alone says nothing about continuing straight, making a non-reflecting contact, or steering in a different action.

## Where could the extra wall be?

Starting on 1191 at −308.556366 and yaw +29856 leaves at most 307.557 after one additional update with unit loss. Even granting that speed at launch, only 935, 943, 1135 and 1136 give a candidate facing, −14342. Their largest X is −5790. Raising the speed cap to 323 adds 1022 and 1026, giving −14036. They end at X = −78. The final direction goes west, away from X ≥ 993.

A separate check **frees the departure yaw** on 1190 and 1191 and tests either speed sign. It only requires outward or tangent motion relative to the first wall. For this calculation a leg connects points inside the X/Z bounding rectangles of the projected triangles, or ends at the launch start. Grant a nonnegative multiple of the JP direction and 300 units of net correction independently in X and Z on each leg. This budget includes wall offsets, other pushes and rounding.

The final movement goes west with nonnegative Z. Of all 606 walls, only 42 have any point sufficiently far east and uphill for that last leg. Reflect each candidate launch direction backward through each of these walls. Every incoming direction that could get from the first wall to the extra wall under the displacement allowance points **into** the first wall. This excludes a single extra reversal under these assumptions even with a different approach before the first wall.

## Budget at the controller speeds

The [direct ground test](../../docs/t11-facing.md) needs at least 305.9593505859375 for the wall pair under its hypotheses. Each new turn takes a completed update. The launch follows on a later update. For first-person deceleration with one unit lost before each movement, two extra turns therefore cost at least three speed units.

* At −308.556366 on 1191 that would leave at most 305.557. The [slower +26760-facing route](angled-downhill.md) has already gone below the direct requirement.
* At −308.985321 on 1190 that would leave at most **305.986**. Even dropping the corrected-X requirement, only yaws +18272 through +18287 survive the direct test. Among all 606 × 606 ordered wall pairs at starting yaw +20476, there are eight angular matches. The possibilities are 959 or 960 followed by 849 or 852, and 1057 or 1059 followed by 1191 or 1192. All four first walls have X ≤ −1819. Starting at X 1662.978 would require more than 3,480 units of westward displacement by the next update. The ordinary travel plus even 300 units of correction cannot do that.

## Broadening the speed budget to 323

The multi-turn check grants either recorded 1191 heading and the recorded 1190 heading, each separately at any supported position in an enclosing rectangle on its wall. It keeps the initial speed sign negative. At most **17 updates** remain to launch, so there can be one through sixteen further completed reversals. It searches that entire range subject to these additional assumptions.

- Use the 475 static walls with at least one vertex at Y ≤ 0. A turn ends moving outward or tangent. For vertical walls, the tested projection coordinate lies in the projected vertex span before a shift of zero to 100 times the corresponding normal component. The resulting signed distance must be in [49, 51]. This models an isolated upper radius-50 correction. Wall 883 has a small nonzero vertical normal and uses its X/Z rectangle enlarged by 100 per side.
- At a turn the supported floor is a static triangle with ID below 1651 and normal Y ≥ 0.95. Its height range must overlap the wall’s vertex heights extended 170 below and 30 above, with one additional unit allowed for floor bounds. A floor must permit the three projected edge tests at the truncated coordinates. The code grants independent coordinates for each edge. It checks projection strips of width 24, then encloses surviving strips in a single rectangle. Of 475 walls, 146 remain, or 89 distinct combinations of bounds, plane and normal yaw.
- A full grounded update travels between 290 and 324 times the tabulated direction before corrections. This contains the range for grades 0.95 to 1 and speeds from 305.959 to 323. Each leg may receive an additional **150 units per axis in total** for pushes and other corrections. The final update may spend zero to three quarters moving before the launch quarter. That partial travel is bounded between 0 and 243.
- The end of each leg is enclosed in a rectangle without requiring the X and Z projections to use the same travel scalar. For each number of elapsed updates the launch direction must pass the speed-specific test at 323 minus that number. Large deviations, an inward exit after a simultaneous contact, motion on steeper floors, a speed gain or a different action can leave this model.

| Starting wall | Facing | Nonempty prefixes retained after distance pruning | Direct launch candidates |
| --- | ---: | ---: | ---: |
| 1190 | +20476 | 62,158 | 0 |
| 1191 | +26760 | 78,851 | 0 |
| 1191 | +29856 | 135,145 | 0 |

Counts include different allocations of updates between the same turns. A prefix is a geometric possibility in an enlarged model. It need not be a playable trajectory. The useful remaining direction change would come from steering in another action or from a collision sequence outside the displacement and support assumptions.

## Reproduction

From the workspace root in PowerShell, using the existing JP runtime and [surface dump](../late-1042/search/README.md), run

```powershell
$py = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
& $py -B reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/bypass-1192/late-planes.py
```
