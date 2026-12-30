# Movement techniques in Princess’s Secret Slide

**[Open the offline reference](guide.md#offline-movement-reference)** for the full searchable inventory. The comparison view separates the effect on facing, the actual travel and the speed left on the next update. Start with Fixed Camera, crouch slide into braking and the two-stick dive adjustment to compare three early turns that retain speed.

**[Stair punch into rising freefall](return-freefall.md).** Start a rollout just as the next quarter will catch the top step. Center and release inherited A, then punch over the side. The landing’s +26 survives into freefall and Z works. A held gives a jump kick. Both corners are too far from the waiting star for the ordinary return.

**[New steering comparisons](steering-390.md).** Test Fixed Camera with R before the last walk, the last air stick together with the first slide stick, and Z with C-up to brake after a crouch-slide turn. The paired dive inputs reach both ±512 endpoints with speed magnitude above 356 on rollout. For a first slide after a wall turn, use the stored slide yaw as well as the current facing and velocity.

**There are three separate questions.** Can the player choose a facing? Will Mario actually travel that way? Can he keep that movement until the next useful contact? The [1201 test](yaw1201.md) gives different answers to all three. Use the [route inventory](t11-routes.md) for the outcomes at nim’s T11, first identified by nim. Kieran provided the T11 and speed-building recordings that informed this work.

The route starts at the normal window warp after a possibly prepared castle approach. Keep A held from before entry for 0.5× or up for 0×. A release is permanent. Controller results below are JP replays. A supplied position, angle or action is a separate experiment. Only collecting the star spawned by the target box completes the task.

## What has been covered

The [source index](technique-index.md) accounts for **233 named action IDs across seven groups**, including all 229 distinct dispatcher labels. Two missing labels are the ordinary and holding begin-slide requests resolved in `mario.c:set_mario_action_moving`. The other two are `ACT_UNINITIALIZED` and `ACT_UNKNOWN_0002020E`. The index lists source locations for 75 direct facing-yaw writes, one whole facing-array write, two intended-yaw assignments, five slide-yaw assignments, angular and linear velocity changes, forward-speed calls and input tests. It includes conditional branches in 13 files. Follow callers as well as the listed function.

The PSS script, area 1 macro list and collision file narrow the plausible interactions. The area has the entrance warp, sign, blue coin switch, coins, extra lives, target box, timer surfaces and camera boundaries. The static surface groups cover ordinary geometry, death, timer start and stop and two camera behaviors. There is no placed shell, pole, swimming area, wind, lava, quicksand, hangable ceiling or enemy to supply the associated moves in the ordinary level. A fresh jump, wall kick or roll that requires a new A edge cannot be assumed. B can independently start a rollout. The static wall table excludes object collision and changes of action.

This is a source inventory and a set of tested combinations. The scan cannot enumerate effects through arbitrary aliases, all object behaviors, timing histories or combinations of movement and collision. A dispatcher label does not establish a way to enter it from the window. No completeness or global impossibility claim follows.

## Controller techniques to carry forward

The [speed and access reference](yaw-costs.md) classifies the direct writers, sets out conditional exclusions and explains when changing only the last airborne input is useful.

| Situation | Control and effect | Constraint or diagnostic |
| --- | --- | --- |
| [Ledge setup](../instrumentation/east-charge/README.md) | B rollout onto the beam, grab floor 895 by 1050 and climb slowly. Select backward stomach sliding by the angle relative to downhill. | A freefall return and a butt-slide return at the same position can charge differently. |
| [Floor 982](../instrumentation/oblique-982/README.md) | Repeat slide and airborne returns. Vary several sticks, the release cycle and lateral component. The oblique release reached +8.454833 sideways. | Track velocity components, speed fraction, action, floor and elapsed movements. A large prepared braking speed elsewhere does not show access from entry. |
| [Camera and walk](heading-control.md) | Change camera yaw with C-left or C-right before aiming. Use several walks, then the final raw stick. All 65,536 facings occur on charged backward walks in separate tests. | Available position and sample vary. A backward walk reverses nominal travel. A wall can consume all displacement. |
| [Neutral input](../instrumentation/fast-reset/flags.md) | At 3626, (7, 0) gives the neutral bit and a stop. (8, 0) retains walking at −362.884. | Inherited A does not suppress INPUT_UNKNOWN_5. The stick preserves a previous charge. It does not create that speed. |
| [Wall and braking](../instrumentation/controller-routing/README.md) | A sidestep can set wall-relative yaw and save it for braking. At 735 this can force zero. Change the approach or leave the walk before the store. | Releasing the stick or starting braking can restore a saved heading instead of the one currently displayed. |
| [C-up timing](../instrumentation/fast-reset/flags.md) | C-up while walking can start low-loss deceleration. A delayed poll allows slide steering. Z with C-up can start a crouch slide, then braking. B during braking can steer. | Distinguish camera request 0x2000, per-update INPUT_FIRST_PERSON, neutral input and INPUT_ABOVE_SLIDE. The slide and floor tests can select a different action even with a useful stick. |
| [Clearing control restrictions](../instrumentation/fast-reset/flags.md#the-intro-cutscene-clear) | Freefall and some attack transitions can clear the request. A moving punch with A up cleared it near −348. A stationary exit can clear it after slowing. | Clearing a bit does not prove immediate steering. The intro clear has a separate action argument. Pausing and releasing C-up did not free the tested moving lines. |
| [Kick, punch and repeat](../instrumentation/fast-reset/second-kick.md) | Before deceleration, B plus C-up with inherited A can give a jump kick. A up can give moving punch. Land flat, wait through the landing state, walk again or chain a further kick. | The launch facing can survive in air while the stick affects velocity. Test the landing and following movement. Wall 698 limited one fast kick to 29.596 travel. |
| [Slide speed and edges](../instrumentation/fast-reset/slide-corner.md) | The first slide movement can use the large velocity before the stored slide vector is capped near 100. Try an edge, an immediate attack or a rollout before another slide update. | A second slide can be near 97. The signed speed can still read above 300 when a wall has reduced the physical vector to 90. |
| [Air and recovery](../instrumentation/fast-reset/west-gap.md) | A sufficient drop and clearance can produce freefall. Try air sticks, B, Z, landing on a flatter surface and changing the first controllable landing update. | A dive, kick, knockback, ground pound or new automatic slide can erase the gain. Measure the next two movements. |
| [Late bounce on 1502](../instrumentation/fast-reset/flight1494.md) | Catch the western end in airborne butt slide. Incoming vertical velocity −48 becomes +24. Hold inherited A through 559 for +20 instead of +6. | This route launches from the outer rail facing out. The earlier +20 bounce does not cross the strict gravity threshold. |
| [Ride onto 1033](../instrumentation/fast-reset/approach1494.md) | Vary the landing on 1040. Keep sliding along 1039, 1036 and 1023 onto 1033, then take off again. No ground pound needed. | Even the +101.031 departure has negative Z velocity. A later change of direction via 1025 comes too low. |
| [Glances and turns](wall-orders.md) | Earlier sticks change which wall is last on a quarter-step. A push can change position without turning. A full ordinary turn reflects facing and flips speed sign. | Record all pushes, their order, speed sign, the full integer facing and the actual displacement. Ordinary turns preserve yaw parity. |
| [Overlap and finish](../instrumentation/contact-306/README.md) | Near X 919, Z −5600, walls 903 and 1034 can push in opposite directions on the same proposed quarter. Check the short air excursion, landing on 1033, slide rebound and timed Z. | In the [prepared A comparison](../instrumentation/bypass-1192/late-aim.md#why-holding-a-helps), holding A retained 195 units of rise against 53.625 with A up. A pair, a landing and the timer star are each insufficient. |

## Which changes invalidate a wall-only calculation?

Use these distinctions before rejecting a heading. Source references are relative to `src/game`. The [Rocq comparison](yaw1201.md#including-steering-anywhere-in-the-order) allows repeated ordinary walk and slide-facing adjustments around the same ordinary turns. Split the path at any other assignment or different kind of turn.

| Source path | What sets direction | Consequence for the search |
| --- | --- | --- |
| Idle to walk, stationary 47 and 90, moving 94–98 and 961–1011 | Nonzero analog on the eligible idle branch copies the intended yaw directly. The turnaround helper also copies it and sets a caller-selected speed. | An immediate copy can exceed a 2048-unit ordinary walk. The shown turnaround branches set speed to 8 or reverse a positive speed below 18. They cannot preserve 300 there. |
| Ordinary walking and sliding, moving 168–215 and 462 | Walking approaches the camera-relative stick angle. Sliding derives slide yaw from the updated vector, then adjusts facing relative to it. | A stick can change the vector and signed speed as well as facing. Test the next stored vector separately. |
| Slippery slide collision, moving 1385–1406 | For a wall with normal yaw n and incoming slide yaw s, the outgoing slide yaw is 2n − s + 32768 modulo 65536. The stored vector magnitude becomes the larger of 4 and 0.9 times its previous magnitude. | This turns the **slide vector**. Treating it as an ordinary facing reflection would predict the wrong yaw and speed. At magnitude 100 it gives 90. |
| Wall bonk, step 89–104 and airborne 388–400 | With a wall the helper reflects facing, then either negates speed or adds a half turn. The common positive-speed air-wall path adds another half turn after the helper. | Identify the caller, whether a wall is referenced, and the following air-hit or knockback action. Never infer the outgoing speed sign from contact alone. |
| Ledge climb down and grab, moving 127 and step 384 | Facing becomes wall normal plus 32768. | This overwrites the previous facing. Check the grab, drop and climb state before transporting speed. |
| Airborne butt slide, airborne 186–213 and 1435–1440 | Without wind and with analog input, the air-turn helper adds 512 × sin(intended yaw − facing) × intended magnitude / 32 to facing before integer conversion. | The [controller tests](air-butt-access.md) steer in air above 100 and reach 888 or 889 after a bounce. The ground-slide proof does not cover this float computation. |
| Dive, jump kick and backward rollout, airborne 215–249, 741, 1402 and 1649 | The air helper without turn adds lateral velocity using a coefficient of 10 and forward adjustment using 1.5. It preserves facing within that helper. | A stick can alter where the next wall is hit even with the same stored yaw. A later collision or action can still overwrite it. |
| Other direct writers | Initial spawn, side flip, damage, object alignment, pole, hang, swimming, flight, rotating platform and cutscene code have their own sources. | Check a concrete PSS trigger before assuming access. A change after collection cannot help reach the box. |

**Why B and inherited A interact.** In the walking dive-or-punch check (moving 484–498), B at signed speed at least 29 with stick magnitude above 48 selects a dive. Otherwise it requests a moving punch. A large negative speed still takes the second branch. After the slide check, the first moving-punch update tests **A down** (moving 839–847), so a pre-existing hold can produce a jump kick. With A up the negative-speed punch adds 8 toward zero before slope effects. In a crouch slide (moving 1452–1486), the above-slide test comes first, then B can request a slide kick at signed speed at least 10 or a moving punch below 10. This explains why the immediate B route works without requiring a fresh jump. C-up helps choose the preceding action and timing.

## Two more fast exits from a slide

**Dive slide to backward rollout.** From the row 14485 prefix, press B with (0, 127) on 3602. Keep that stick with B up on 3603. Steer (−124, 18) on 3604, then press B with (0, 127) on 3605. The dive slide changes −32768 to −32269 at −353.389. The backward rollout keeps −32269 and travels 352.536 at −352.535. This works with either A history. Pressing B on 3604 skips the steering update. In the straight timing comparison waiting until 3606 leaves only −97.148.

The [rollout sweep](../instrumentation/fast-reset/rollout20560.py) tested every raw stick on 3604 for each history. It found **101 distinct yaw offsets from −512 to +499**, with gaps. For every offset a selected stick gave at least 306 units of rollout travel. The continuation walks at +20560 facing on 3627 at −331.907. The next B plus C-up gives a kick at −328.346 or an A-up punch at −323.907. Wall 737 stops horizontal travel by 3630.

**Crouch slide to immediate B.** On the [west approach](../instrumentation/fast-reset/crouch20560.py) use Z plus C-up with (−97, −126) on 3626. The crouch slide stores about 100 horizontal speed while the signed reading is −355.342. Fresh B with the stick centered on 3627 gives a jump kick traveling 352.992 at −352.992 with inherited A. A up gives moving punch at −347.342. The kick lands on 3628 and the following butt slide loses speed.

On the other line Z plus C-up with (−100, −3) turns −1646 into −2158 at −347.102 on 3628. Centering gives braking at −345.702, still −320.575 at 3654. Wall 1139 stops the route. All 65,536 B sticks tested with inherited A on 3655 give a butt slide and at most 90.001 horizontal velocity. That last result is specific to one saved state.

## Neutral landing attack confirmed

Fresh neutral B after the backward rollout gives a jump kick with inherited A and a +10 stationary punch with A up. On a subsequent moving landing, neutral input preserves the last air vector instead of stopping Mario. See the [two landing comparisons](yaw-costs.md#neutral-input-can-preserve-or-destroy-a-charge) and stationary 839–901, object 146–169.

[Matched landing tests](neutral-position.md) give a 75-unit position choice at −371.040 with identical facing. Choose the lateral component on the last air poll, then stay below the analog threshold for the three moving landing updates. The fourth can accept a walking stick. Recheck position and camera heading before choosing it.

[Three arch tests](exceptional-ground.md) reproduce an early ground-step return that allows a turn even at glancing incidence. These examples require prepared height. Keep that branch distinct from an ordinary reflection.

## Candidates from source that still need a route

Line numbers below refer to `reference-sm64-decomp/src/game`. These are reasons to test a state, with no assumption that it is reachable at high speed.

* **Positive crouch slide to slide kick.** Check B while the signed speed meets the positive threshold of 10. The slide kick can retain forward speed, set vertical velocity to 12 and bounce on a first descent. See `mario_actions_moving.c` 1452–1486, `mario.c` 875–880 and `mario_actions_airborne.c` 1580–1628. The negative-speed kick above uses a different branch.
* **Ledge redirects.** The walk-off climb-down test uses signed speed below 10 and a drop exceeding 160. Large backward speed therefore merits a test. Fast climbing can also occur without pressing A if clearance and the floor behind the ledge qualify. Check `mario_actions_moving.c` 100–135 and `mario_actions_automatic.c` 543–595. Recheck speed after the grab.
* **[Sign alignment and object contact](sign-access.md).** Read with B while pushing from the front. The controller replay reads at +6. Supplying −350 before B keeps the speed through dialog and enables four different walking headings on exit. The fast approach is still open. The switch and box require separate object collision checks.
* **Slope reset.** The steep-floor push in `mario_step.c` 158–169 assigns a floor-relative facing with speed magnitude 16. It could prepare a later charge. It cannot retain a 300-speed approach on that branch.

## Repeating the checks

From the workspace, run `python -B reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset/techniques.py --check`. Omit `--check` to rebuild the source index. See [replay commands and proof scope](yaw1201.md#reproduction). The [controller calculator](wall-orders.md#automatic-movement-checks) now tries 30 input sequences per selected start, including three rollout and three crouch-slide variations. These are test inputs. The engine determines the action.
