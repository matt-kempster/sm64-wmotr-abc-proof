# Can we brake into the three extra corners?

The two upper charges need Mario to be moving east. We can bring him close in braking, but he is still moving west. The new [calculator](upper_cut.py) finds a barrier to turning this into an ordinary continuous brake from a dry, non-slippery start. The floor 982 return and the upper arch are both awkward approaches to the lower corner. **No tested controller path entered any of the three holds.** The results below leave other actions and approaches open.

## What the controller can reach

All runs use the JP PSS window warp after castle setup and keep A held throughout. Checkpoints branch from real inputs. Kieran’s fast44 opening supplies the lower approaches. The upper test starts walking independently from the warp. No state inside PSS is supplied.

* **840 and 852.** Of 1,080 walking schedules, 626 entered braking on the first C-up poll. During braking 462 reached floor 851 and 422 reached 855. The closest pass was **53.695** from the shared vertex, improving the [earlier 61.670](../fast-reset/upper-bends.md). Walk with (0, 127) on 34–69, (−20, 127) on 70–100, (0, 127) on 101–120 and (−55, 127) on 121–123. Hold centered C-up starting on 124. At 258 Mario is on 855 at (−5118.584, 4307.676, −4734.166), +122.468 and yaw −10951. The [charge](../../docs/charge-maxima.md) needs eastward travel and two consecutive lower pairs require more than 188. No braking observation within 200 moved east.
* **828 and 829.** No braking observation in this sweep reached 826 or 830. The nearest horizontal distance was 5,239.909. Both sets of upper walls can be touched in dive slide on earlier lines. None of the three ordinary ways to enter braking locally works while the dry slide bit is set. In the game’s `mario_actions_moving.c`, walking checks `should_begin_sliding` first. Turning around and crouch slide also test `INPUT_ABOVE_SLIDE` before the transition to braking. That leaves the question of bringing an existing brake into the corner.
* **1155 and 1195 from 982.** [The reverse-speed test](from982.py) takes 352 recorded fast walking states from [34 controller schedules](../fast-reset/brake303.py). Try Z and C-up immediately and after neutral deceleration where available, with 64 directions at each of two stick radii. In 52,864 trials, 6,651 had braking at magnitude at least 190 after one more centered input. We followed 6,051 distinct observed entries through the end of braking. None reached 1458, 1466 or 1467. None even started in the target yaw interval −25856 through −25169, or +6912 through +7599 with negative speed. The closest point was 3,065.533 away on 1424 at −318.991. It comes from the line called 13 on poll 3626 with Z and C-up at (102, −68) and 30 centered polls. The [much closer crossing](../fast-reset/lower-bend.md) uses deceleration, a different action.
* **1155 and 1195 from above.** [The walking search](walk.py) changes 462–479, the start of the final turn and the final stick before braking. Of the sampled walks, 6,107 finished within the lower heading interval, spanning 582 distinct yaws. Each tries centered C-up or Z and C-up with (0, 127). We keep the first braking result on that poll or one centered poll later, stopping the carry on a changed yaw outside the interval, lost support or action exit. A total of 5,398 and 4,462 respectively entered braking. Among these, 1,811 had out-of-range yaw, 7,717 exited to freefall and 332 entered backward ground knockback. None reached a target support in this test. Some landed in the left pillar hold instead. The fastest in-range reading was +128.515 on 1220 at yaw −25245. The new priority here would be a change of action or collision near [997 and 1009](../../docs/bend-entry.md) that permits a westward approach from the east side of the gap.

Search counts include duplicate outcomes unless specified. The floor 982 grouping uses the recorded pose, input, camera, action and slide fields. The 982 test follows up to 100 braking observations per entry. The arch test allows 2,300. Neither survey claims to enumerate controller histories.

## Why continuous braking fails on the upper approach under these assumptions

This is a calculator argument built on [BendSpeed](../../proofs/BendSpeed.v), [HoldApproach](../../proofs/HoldApproach.v) and the generated US and JP tables. **It has not been formalized in Rocq.** It tightens the earlier requirement of more than 500 westward correction by budgeting what the actual wall normals can supply.

Assume both of the relevant lower contacts satisfy the existing consecutive-pair model. The proved X projection for these two bends is at least +23.89 per paired quarter, with magnitude below 399.6 and floor normal Y at most one. Therefore the travel direction has eastward component at least 0.239. We check the corresponding 27,728 facings for each speed sign. This covers moving backward too, provided the sign stays fixed.

Consider an uninterrupted dry brake with that direction and speed sign from a non-slippery static floor. Allow the ordinary geometry queries before a movement as well as the lower and upper ground probes. Require the following.

* Each quarter is supported on a static non-death floor with X and Y within 2 and 15 units respectively of the triangle’s bounding intervals. Consecutive heights differ by at most 200. For the strip calculation use the same high road for the speed update and the movement whenever a whole poll is in the strip.
* For each quarter allow at most two radius-24 and two radius-50 queries. Each matching static wall contributes at most once per query. Its X extent is expanded by 75 and its maximum Y by 30 for the test. At steep X normals the radius-50 projection extends X by less than 71. Other walls test X directly. All probes in the strip are above Y 2610. Allow 0.1 total X error per quarter beyond the unrounded forward term and projected wall corrections.
* Use ordinary slope braking on the very slippery supports. Assume no sign reversal, support replacement outside these bounds, graphics-position retry, extra displacement or action change. A charge that restarts on a slippery support would need its own explanation.

**The crossing.** To arrive at either high bend, take the last passage west through X −2840 to −3450. Every high floor west of the first plane is slippery. Lower floors top out at −2027, high floors start at 2817 and the assumed step cannot bridge them. Thus the high path must cross the strip. Each quarter in this passage starts at X at least −3450 and ends at X at most −2840, with interior endpoints in the strip.

**The walls.** For one query a wall with negative normal X can give at most twice the radius times the absolute X component. Sum this even for mutually exclusive contacts. Starting from any query at X ≥ 0, all remaining westward corrections together cost less than 610, so such a query cannot occur in a crossing quarter. For X between −3480 and 0 the total west allowance is less than 9. Starting at X ≥ −3450 this keeps all queries above −3460. Ending at X ≤ −2840 places all of them below −2830. In that window only 823, 1106, 1108 and 1216 can push west. The allowance falls to **1.490035** including the 0.1 error. These estimates use the same running budget. Starting at X ≥ 0, even 610 west keeps the remaining queries above −3480. Starting at X ≥ −3450 and staying at negative X, even 9 west keeps them above −3480.

**The speed.** Both crossing roads have normal Y at least 0.95. At speed 30 or greater, the eastward travel alone exceeds 1.5 per quarter. Traversing 610 west needs at least **407 quarters below 30**. The strip’s supports lie on two separated high roads, Y 2817–3113 and 4608–6052. No step here can switch between them. With all allowed facings, the first road adds at least 0.366 to the speed magnitude per full poll, the second removes at least 1.589. Even allowing 0.01 more error and using only 0.35 monotone change, at most 86 whole polls can lie below 30. Add two partial polls at the ends. That gives **at most 352 quarters**, too few. A travel direction change or a fresh activation farther west is the most useful way around this particular exclusion.

## Reproduce

Run in PowerShell at the workspace root. The last command also uses the same prior local controller rows as the floor 982 search.

```powershell
$d = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/bend-access'
$jp = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$movie = 'build/pss-tyler/into1044/fast44.m64'
python -B "$d/upper_cut.py"
& $jp -B "$d/walk.py" $movie
& $jp -B "$d/from982.py" $movie
```
