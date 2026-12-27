# Can Mario turn earlier and still reach 1509?

**He can take another aimed walk at full speed. The rear wall erases the turn on the next update.** A different stick even skips 1026 and keeps the old speed schedule. It turns Mario on 1022, which has exactly the same normal. Neither change produced a controller-only approach to nim’s T11 or the box star.

The original [direct approach](../instrumentation/fast-reset/front1191.md) comes from Kieran’s opening, with the castle setup prepared before the PSS warp. The [new JP tests](../instrumentation/fast-reset/steering3668.md) use only controller inputs in PSS. We prioritize inherited A and test A up separately. The comparison on 1509 uses +316.587463 at X 1221.522, Z −5667.026 and facing −14032…−14017. Only the earlier **assisted** finish supplies this last facing and collects with A held.

## What the player can change

* With the original landing, hold C-up on 3607. The [rear-wall census](../instrumentation/fast-reset/rear3668.py) tries all 65,536 raw stick pairs, then (0, −120) without C-up on 3608. For each A history 65,311 give −382.587463 at yaw zero and 225 stop. Among 239 outcomes grouped by action, yaw, speed and XYZ, we replayed one representative each to 3680. Of these, 197 turned on 1026, 28 on 1022 and 13 took a long detour through 1139. The last was the stop. Hidden state could still distinguish two sticks in one group. All saved representatives replayed from the serialized inputs.
* Compare the original (9, −31) on 3607 with (8, −17), route **rear-136-111-held**. The second turns on 1022 and reaches (−27.57, −6535.87) on 3668. Both have −322.587463 and yaw −2582 there. Both turn on 1184 the next update. On 3674 they reach 1509 at +316.587463 and yaw +8508. Taking 1139 instead changes yaw to −1856 by 3668 at the right speed, still more than 4,000 units west of the intended approach.
* For **walking-0174-held**, use (−11, −106) and (−74, −116) on 3602–03. Keep the original neutral polls through 3606, walk with (13, −90) on 3607, use C-up with (−120, 0) on 3608 and (0, −120) on 3609. The extra 0.100006 speed on landing pays for the second walk. It turns −2048, keeping −382.587463 on 3608. Yaw resets to zero on 3609. At 3668 speed is exactly right, but Mario reaches 1509 one movement late at +315.587463. Moving both walks earlier leaves Mario in his landing action on 3606.
* On the original 3607 walk, all 65,536 next sticks per A history either leave yaw zero with the original speed or stop. From 3609 through 3668 the 30 standard movement choices at every start leave motion unchanged to 3674. The [timing report](../instrumentation/fast-reset/steering3668.md) covers the full 6,248 timing and button trials, including the earlier changes.

## What Rocq actually rules out

[Last900.v](../proofs/Last900.v) checks the JP and US wall data, yaw tables and ordinary turn guards. It is part of [pss_speed_boundary](../proofs/MainTheorem.v). No proof assumes that the controller can set a desired yaw.

**Ordinary turns, independent of contact position.** Both 1022 and 1026 have normal −24858. The desired outgoing directions would yield glancing contacts. Even changing everything *before* those walls cannot fix either complete order without some subsequent steering.

| Continuation after 1022 or 1026 | Required yaw leaving the wall with no further steering | Best allowed departure | Minimum extra steering after the turn |
| --- | --- | ---: | ---: |
| 969 → 907 → 900 | −3053…−3038 | −3012 | 26 |
| 1184 → 1027 → 900 | −3131…−3116 | −3012 | 104 |

The recorded −2582 needs 456 or 534 respectively. If the last ordinary turn is 1184 or 1196, even its closest possible exit needs at least 4,851 additional yaw units. These statements concern the sixteen 1509 facings. A different chain, endpoint, change of action or later steering has separate requirements.

**Final turn and distance.** Take the larger finish rectangle X 1212…1232, Z −5677…−5657. Assume the last turn ends within 120 horizontal units of a point on its triangle with Y ≤ 0. The subsequent displacement must follow the positive target heading with total residual (dx,dz) satisfying dx − dz ≤ 50, dx + 3dz ≤ 100 and −2dx − 9dz ≤ 600. These are bounds on the entire coast including pushes and rounding. The only possible last triangles among 606 are **975, 976, 1189, 1190**. The turn must end at X ≥ 5282/3. The calculator gives incoming yaw −7589…−7574 on 975/976 or −7633…−7618 on 1189/1190. They are necessary conditions under this model. None of the four is a demonstrated connection.

If the speed magnitude drops by at least one each move and must finish at ≥316.587, a path from the direct sample through such a later turn requires more travel than the sum of post-update speed magnitudes. The theorem bounds the sum of allowed extra distances by necessity, with no limit on the number of intermediate bends.

| Completed direct sample | Starting conditions covered | Extra horizontal travel needed |
| --- | --- | ---: |
| 3667 | X ≤ −84, Z ≤ −6231, magnitude ≤323.588 | >196 |
| 3668 | X ≤ −7, Z ≤ −6534, magnitude ≤322.588 | >529 |
| 3669 | X ≤ 104, Z ≤ −6720, magnitude ≤321.588 | >797 |

This does not bound every possible push. The reverse search can test a proposed total allowance. A path with no later turn does not use this distance filter.

**Earlier candidates that looked close.** For a first contact within 120 of the triangle at Y ≤ 0 and a total horizontal correction of at most 80 on approach, the proof also checks two other directions.

* The two-walk line after 3666 needs only seven units of yaw for 907 → 1355 → 975. For the four endings 975/976/1189/1190, nonpositive signed travel along the required initial facing needs 3X + Z ≥ −6360. The actual value is about −6398. The original after 3665 also fails at about −6379. The later 22-unit suggestion through 907 fails too.
* The next request, 1027 → 1355 → 1189 or 1190, needs −2541…−2526 before 1027. At signed travel scale ≤−300 along that facing, X + 4Z must exceed −22711. The two-walk sample 3666 gives −22750.728. The 300 assumption is explicit. A sufficiently short movement needs another test.

## What the calculator found

The [combined run](join3668.cjs) contains 952 original records plus 478 rear representatives, 54 timing histories and 272 two-walk histories. The 1,756 records have overlapping prefixes. Including 1,020 movement alternatives gives 187,516 logged samples. The calculation splits the forward sample set into batches so that no search hits its comparison limit. The same reverse tree is reused conceptually for each batch. Both A histories are included.

| 1509 query, at most three turns | Reverse states per batch | Position and speed overlaps | Also matched yaw |
| --- | ---: | ---: | ---: |
| Original loose limits, six updates | 178,446 | 4,529,264 | 0 |
| Both optional filters, eight updates | 54,108 | 272,896 | 0 |
| Same with minimum travel 300 per leg ending at a turn | 44,380 | 156,736 | 0 |

The optional filters use the coast above with 120 extra travel in total and check 14 horizontal projections before each turn, allowing 80 correction per leg and 120 at each contact. Rocq certifies the named exclusions. The JS implementation and remaining search are finite experiments. None of the 16 targeted JP checks with the original continuation and 30 replacements each (496 trials) produced the requested order, a matched endpoint, or a pickup. Some checks revisit earlier inputs.

In a separate [static screen](screen3668.cjs) the same 291,373 input-derived rows used by [front1191](../instrumentation/fast-reset/front1191.md) were projected through at most 115 ordinary updates starting at magnitude ≥305. The tables overlap. Among 9,650 samples at 3668 with speed ≤−322.587463, none had the proposed −3053…−3038 yaw. There were 3,184 fast positive observations on 1509 at or above +316.587463, missing the working angle by at least 22,525. We saw 578 turns on 1189 and 728 on 1190, all with negative outgoing speed. No 975 or 976 turn was recorded. That is a property of these tables and this cutoff.

## How the wiki changes

Keep the 1184 return **reachable** and the pickup **conditional**. The new restrictions apply to particular continuations. The 1042 → 1189 correction from −6647 with only 3,584 extra yaw units is also [ruled out](bidirectional.md). None of the 27 broad families is exhausted. The percentages stay unchanged.

A separate calculator check inverts the 16-yaw bins containing −14033, −14096, −14322 and −13916 plus their opposite bins, as in the [exit study](wall-ranges.md). With ordinary turns only, none works through 1201 → 1026 → 1184 → 1189, 1191 → 1041 → 1189 or 1198 → 1191 → 1189. The shorter 1184 → 1189 and both eight-turn lines via 1183 or 1185 each admit angles in all eight bins. This finite angle check gives no guarantee of compatible speed, height or position.

**[Follow-up on 975 and 976](outer975.md).** We looked for a negative-speed approach that leaves one of the four surviving walls with positive speed. For two coast updates to the exact comparison, target −319.587463 before the turning update and +318.587463 after. The controller reached 975 only after leaving the road. The exact direct target also fails the new [ground check](rail-1177.md).

## Reproduction

From the workspace root build the [original forward catalogue and sweep](../instrumentation/fast-reset/bidirectional-forward.md) and [calculator model](bidirectional.md), then run the [timing and paired-walk tests](../instrumentation/fast-reset/steering3668.md). Use the same archived input tables as front1191 for the optional static screen. Run these commands in PowerShell.

```powershell
$p = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press'
$f = "$p/instrumentation/fast-reset"
$py = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$m = 'build/pss-tyler/into1044/fast44.m64'
$d = 'build/pss-tyler/bidirectional/rear3668'
& $py -B "$f/rear3668.py" $m
& $py -B "$f/rear3668.py" $m --follow
node "$p/docs/screen3668.cjs"
node "$p/docs/join3668.cjs"
& $py -B "$f/bidirectional_verify.py" $m --forward "$d/viewer.json" --candidates "$d/specific.json" --out "$d/specific-verify.json"
python -B "$p/docs/bidirectional.py" --forward "$d/viewer.json" --out "$d/demo" --only-search
& $py -B "$f/bidirectional_verify.py" $m --forward "$d/viewer.json" --candidates "$d/demo/candidates.json" --out "$d/demo/verification.json"
python -B "$p/docs/bidirectional.py" --forward "$d/viewer.json" --out "$d/demo" --report
node "$p/docs/check-bidirectional.cjs" "$d/demo/index.html"
```

The offline demo holds 958 histories, the original set plus three illustrative lines for each A history. The full combined figures are in `results.json`. In the demo open the target settings and enable both optional filters. Try eight updates, three turns and minimum travel 0, then 300. Compare **walking-0174-held** and **direct-14485-held** in the forward table. The PSS audit in Ubuntu uses `bash pipeline/discipline-check.sh --full-build PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.Last900 last900_checked`.
