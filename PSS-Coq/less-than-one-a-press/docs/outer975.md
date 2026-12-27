# Can Mario turn on the outside of the rail?

**He can reach 975 at negative speed with the controller. He is already falling when he gets there.** The [JP replay](../instrumentation/fast-reset/approach975.md) stays in freefall at −279.236176 with yaw −9206. The walls push Mario farther east. A dive briefly changes the sign of his velocity. The game replaces it before he moves west. We found no controller contact with 976, sustained return, launch at nim’s T11 or box-star pickup.

## Watch the two updates

Kieran supplied the opening. The castle approach is prepared, followed by the normal PSS window warp. Keep A inherited throughout for 0.5×. The separate A-up run gives the same contact. No position, angle or speed is supplied inside the level.

Follow [2728](../instrumentation/fast-reset/turn-drop1191.md) through 3626. On 3627 use C-up and (−51, −126), release C-up with (0, −120) on 3628 and center through 3701. The last ordinary turns are 1014 → 1201 → 1192 → 1038. The next two wall numbers on 3701 are 1190 and 1191. Mario goes over the edge at X 1692.616, Z −6271.267 and speed −280.086182.

| On sample 3702 | Pushes | Signed speed | X | On 3703, centered |
| --- | --- | ---: | ---: | --- |
| (−84, 127) | 974 → 975 | −279.236176 | 2010.316 | Freefall at −276.886169, X 2224.352 |
| Same stick with B | 974 → 975 | +264.236176 | 2003.898 | Backward air knockback at −16, X 2016.267 |
| Z, centered | None | 0 | — | Ground pound, later lands on 1176 at zero |

The lower air collision query sees those walls. Freefall tries a ledge grab and leaves the facing unchanged. The dive instead sets backward air knockback, which overwrites the brief reversal before the next movement. [All 9,216 follow-up tests](../instrumentation/fast-reset/approach975.md) on the two B lines kept that loss. A ground pound prevents the contact.

## What the two searches checked

In the [offline calculator](bidirectional.md) choose **Inspect 975 and 976**. In the new outer975 export select **outer-free-held** or **outer-aim-held** in the controller histories. The viewer includes 978 examples. The full [batch](join975.cjs) uses 2,960 histories including repeated prefixes, plus 1,020 alternatives. In the final turn field, a list means any one of the listed walls must supply the last ordinary reflection within the search window. The contact table also counts non-turning pushes. Missing preceding rows have unknown incoming speed.

* Backward from the assisted floor 1509 target, the required incoming facing at either outer wall is −7589…−7574. For a turn followed by two ordinary updates the input would be −319.587463, turning to +318.587463. Even the speed calculation alone requires −317.587463 for a turn on the very last update. The eight-update search with the stated bounds kept only turns with two or more updates remaining. These requirements depend on the timing and action.
* We tried each wall separately with up to three turns. The six-update search gave 63,528 position and speed comparisons per wall. The eight-update search with the final coast and approach direction checks gave 68,224 apiece. No comparison also matched yaw. The 293,024 recorded rows include 346 updates with a 975 push, 202 with a recorded negative speed on the preceding update and 136 missing a preceding row. None had a 975 turn or a 976 push. Counts across runs overlap.
* The closest eight-update request was 85 units on 3666. From the second walk at −324.587463, the proposed 1027 → 1355 → 975 or 976 needs −2497…−2482 instead of −2582. We replayed 24 requests including duplicates, each with the original pads and 30 alternatives. All 744 turned on 1184 on 3670 and reached floor 1503 at +316.587463 facing +8508 on 3674. The six contact controls tested separately include both A histories and both B choices. The [JP validator](../instrumentation/fast-reset/bidirectional_verify.py) reproduced those controls.
* The independent [ground projection](outer975.cjs) took 291,373 input-derived rows from overlapping tables for up to 160 updates, stopping at a drop or magnitude below 240. Across 22,091,241 updates no moving query pushed either outer face. For nearby negative approaches in the stated sampling window of the script, the closest upper query came within 89.467 horizontal units of the finite segment. At magnitude ≥317.58746 the closest remained 344.962 away. The fastest negative upper push on the inner pair began at −312.721741. On that line 1188 got the turn.
* The [JP continuation test](../instrumentation/fast-reset/drops975.py) reconstructed the 14 nearby negative drops with both A histories. It continued each for up to 120 updates on the original input and 30 replacements. Of 868 trials, 308 touched 975 in the air. None touched 976. On the first 974 → 975 query the [height check](../instrumentation/fast-reset/height975.py) put the original Y about 890.488 to 913.117 units above the top of triangle 976 at the same Z. Near this end the dividing line is Y = −3194 + (Z + 6338) × 1065 / 714. A query farther along the rail sees a higher boundary. This measurement applies only to those contacts.

## A push toward the road changes which wall decides the turn

An [isolated calculator probe](overlap975.cjs) puts Mario at X 1741, Z −6267 with feet at Y −2230. The upper query sees 975, 1189 and 1190 in that order and ends over 1507 with 1190 retained. One unit lower it sees 975 and 1190 and ends over 1176. Move just 0.1 east at the original height and only 975 pushes. The floor becomes the death plane at −8191. These probes have no controller history.

Of 2,624,980 probes including repeats, 2,460,884 touched either outer face. All 2,393,125 which kept 975 or 976 as the last upper wall had only the death plane below. The 10,561 with higher support kept 1189 or 1190. The sample deliberately concentrates on edges and excludes an intervening lower push from support comparisons.

## What Rocq excludes

[Outer975](../proofs/Outer975.v) checks both JP and US data and the 16 incoming angles. A radius-50 push from 975 or 976 alone leaves the horizontal position **more than 48 units** away from every qualifying static floor probe. This uses a finite binary32 query in X 500…3000, Z −7200…−4200 within the wall plane radius. Eligible upward static triangles have a high vertex above −8191 and a low vertex below 4608. The bound includes coordinate truncation.

The multiple-contact result is conditional. In the narrower range Z −6339…−5623, query Y −3199…−2124, only 1189 and 1190 can contribute an inward push among the surveyed nearby triangles. If the query is in range of both planes, a final position able to coast into the comparison rectangle must be more than 297 horizontal units from the original query. The proof allows distinct companion labels in any order under the following bounds.

* A companion must lie within its triangle bounds expanded by 5 vertically and 128 horizontally, tightened to 1 on X if |normal X| < 0.625 and on Z if |normal X| > 0.75. Outward corrections follow a nonnegative multiple of the raw normal with X shift at most 101. Inward ones require the same query to pass the inner radius test and use coefficient at most 101 along its unit normal. Allow another 40 horizontal units in total, including rounding.
* The destination has X 1212…1232, Z −5677…−5657. For displacement (dx, dz) from the supported turn to it, require dx − dz ≤ 50, dx + 3dz ≤ 100 and −2dx − 9dz ≤ 600. The [earlier coast result](before3668.md) derives these from the positive target direction and the same limits on the residual drift.

Under these conditions the outer push cannot leave Mario supported and able to coast to the destination, regardless of which wall is retained. The proof does not establish that every engine contact satisfies these bounds. The observed lower air pushes are outside this grounded result.

There is a separate problem with the exact destination. [Rail 1177](rail-1177.md) now covers direct-14485. Ten uninterrupted ordinary ground quarters into that narrow westbound target would require a drop of at least 108.130615, above the 100-unit limit. Two remaining proposed 1189/1190 seam contacts fail the height check. The separate horizontal calculation supplies that list. This leaves other approaches open.

**[Follow-up](exit1507.md).** We tested the [1189 departure on floor 1507](../instrumentation/fast-reset/exit1041.md) at +315.642700 facing −14322. It has its own assisted finish. The [late landing tests](../instrumentation/fast-reset/late1509.md) also checked the final ten ground quarters of the 1509 approach.

## Repeat the checks

First reproduce the [3668 archive](before3668.md) and [four JP input batches](../instrumentation/fast-reset/approach975.md). Keep the same PowerShell variables for the project, scripts, movie and interpreter. From the workspace run

```powershell
$d = 'build/pss-tyler/bidirectional/outer975'
node "$p/docs/outer975.cjs"
node "$p/docs/overlap975.cjs"
& $py -B "$f/drops975.py" $m
& $py -B "$f/height975.py" $m
node "$p/docs/join975.cjs"
& $py -B "$f/bidirectional_verify.py" $m --forward "$d/forward.json" --candidates "$d/candidates.json" --out "$d/verification.json"
python -B "$p/docs/bidirectional.py" --forward "$d/forward.json" --out $d --report
node "$p/docs/check-bidirectional.cjs" "$d/index.html"
```

The proof modules feed [pss_speed_boundary](../proofs/MainTheorem.v). The full audit passed with all 82 modules in the import closure. It reported six allowed foundations for the capstone and four each for the outer wall and rail contact results. Use Ubuntu WSL in the PSS project directory.

```sh
bash pipeline/discipline-check.sh --full-build --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.Outer975 outer975_checked PSS.Proofs.Rail1177Contacts rail1177_contacts_checked
```
