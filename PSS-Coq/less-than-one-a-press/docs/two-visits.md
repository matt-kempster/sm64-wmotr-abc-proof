# Break the box, leave, come back

**We can break the box from the normal window entry. We can also collect its own star after supplying one flight on the way back. The trip uphill between those two results is open.** In particular, this is no complete 0.5× or 0× solution.

The [first replay](../instrumentation/fast-reset/first_visit.py) follows the established approach using Kieran’s opening and the existing castle setup outside PSS. From the window warp onward it uses the controller only. The [second replay](../instrumentation/fast-reset/second_visit.py) keeps that course and that box’s actual star. After sample 4470 it replaces Mario’s movement state once. No star is added, enabled or moved. The observer identifies the child by its box parent and checks that Mario takes that object.

[Compare the two visits with the two resets at nim’s T11](twin-replay.md#how-does-this-compare-with-breaking-the-box-and-coming-back). Both finish after a supplied flight. The two visits get farther with continuous controller input.

**[Can the climb lead back to T11?](t11-return.md)** Six supplied flights through T11 picked up the waiting star without Z. The climb also passes a position where changing just the action to freefall enables a ledge grab and a −401.114 charge with the star still there. The actual slide stays grounded, and the tested exits from the conditional charge miss the T11 launch.

## Visit one, from the stairs to the box

The [wall climb](uphill.md) branches after sample 4410, before the dive below. With inherited A, Mario glances off wall 1067 on 6700 and reflects again on 6701. He reaches floor 1412 on 6704 with the star waiting. All 65,536 raw stick pairs with A alone return him from this arrival to 1409 on 6705. The prepared second visit still uses the original dive branch.

On the 1190 → 1037 → 1190 route keep the [existing approach](near-finish.md) through sample 3959. Slow down, turn around on the platform, dive uphill with B on 4076 and let the slope reverse Mario. He slides backwards up the stairs. Use B again on 4238 and center the stick. See the [pad runs from 3585](../instrumentation/fast-reset/first_visit.csv) and [selected observations](../instrumentation/fast-reset/first_visit_trace.csv).

| Sample | Result |
| --- | --- |
| 4237 | Dive slide on the deck, Y −4484, speed −14.046 |
| 4242 | After five rollout movements his feet are at −4374, four units low |
| 4243 | X −6389.830, Y −4364, Z 5751.138, vertical speed +6 |
| 4245 | The box changes to its breaking action |
| 4254 | Its child star is present |
| 4356 | The star is tangible at (−6385, −4165, 5770) |
| 4375, 4435 | Walk down the stairs, then dive uphill |
| 4470 | Dive slide on 1585 at (−6388.326, −4482.439, 2967.672), speed +23.403 |
| 4488 | Continuing the ordinary exit reaches Z 2785.413 at +0.836 before slipping back |

The [timing scan](../instrumentation/fast-reset/first_visit_window.csv) varied the B poll from 4215 through 4255. Twenty consecutive polls, **4231 through 4250**, worked on each A history. The early miss at 4230 overlaps at −4356 while falling at −2. At 4231 Mario reaches −4358 while rising at +2. At 4251 he misses horizontally.

BBMaths suggested working backward from the pickup volume. For the break alone we use the following sufficient rectangular region within the radius-117 disk. Feet coordinates are taken before the hit response. In all tables the endpoints of the boxes are included.

| First contact | X | Y | Z | Vertical speed |
| --- | --- | --- | --- | --- |
| Long strip | −6418…−6352 | −4364…−4358 | 5658…5882 | +2…+6 |
| Centered square | −6467…−6303 | −4364…−4358 | 5688…5852 | +2…+6 |

All 20 hits are in the strip. The [Rocq proof](../proofs/TwoVisits.v) checks both regions with the rounded distance test from BoxStar. Under the ordinary +30 rollout with full gravity only movements six and seven have sufficient height and nonnegative stored velocity for a hit from below. This assumes a normal hitbox, an airborne action eligible for the attack, no intervening collision and no higher-priority attack. The actual break is replay evidence.

## Returning from the wall climb

**[The west record also leads to a second backward rollout](rollout-height.md).** In one continuous window replay Mario breaks the box, climbs to +680.066, rolls forward, dives back uphill and rolls backward. He turns around 32.416 higher on the second dive but again leaves the same deck, 31 units too low to reach the star.

**[The stair punch](return-freefall.md)** supplies the missing freefall and enough lift without a new A press, but starts too far away. Both sides of the stairs work. The new proof covers movement after an ordinary punch even if the heading can change every update. The closest tested qualifying Z start was 471.472 from the center. The older roll directly under the star is still a different route.

**The climb gets Mario back underneath his star, and he can do a second rollout. The rollout is 31 units too low.** We used BBMaths's exposed-star cuboid, with feet X −6467…−6303, Y −4325…−4115 and Z 5688…5852. We also checked the game's larger rounded radius-117 disk at (−6385, 5770). The spawned child was tangible at (−6385, −4165, 5770) throughout the returns. No run reached the pickup volume.

The [JP replay](../instrumentation/fast-reset/return1412.py) plays Kieran's opening, the box break and the climb with inherited A. The external castle setup is the same as before. The [raw return inputs](../instrumentation/fast-reset/return1412.csv) continue from 6704 on the [1412 route](uphill.md), except for the forward rollout, which branches from the earlier stomach slide on 6569. The [selected trace](../instrumentation/fast-reset/return1412_trace.csv) records the action and tests the horizontal square, complete cuboid and full overlap separately.

| Return | Sample | Feet X, Y, Z | Horizontal distance | Short of the lower face |
| --- | ---: | --- | ---: | ---: |
| Slide directly from 1412 | 6840 | −6369.991, −4484, 5795.749 | 29.804 | 159 |
| Backward rollout after 1412 | 7100 | −6384.927, −4356, 5770.478 | 0.484 | 31 |
| Forward rollout from the 1409 stomach slide | 6719 | −6382.820, −4356, 5767.164 | 3.577 | 31 |

On **1412** Mario is on his butt. B does nothing useful during that slide. To roll again, steer down the tunnel and slow down on the deck, walk back up the slope, press B to dive on 6926, let the dive slide reverse and press B again on 7093. Mario is over the target and high enough for a hypothetical Z startup by 7094 (Y −4428). He is already in the rollout, which has no Z transition. The negative result persists at its peak. On the **stomach-slide** climb we can use B directly on the deck at 6712. The two branches have independent sample clocks after 4410.

Single-update B tests on 6835–6842 of the direct return and individual Z tests on the 15 polls following each rollout start left action, position and velocity unchanged. The relevant game functions are `common_slide_action_with_jump`, `stomach_slide_action` and `act_dive_slide` in `mario_actions_moving.c` and both rollout handlers in `mario_actions_airborne.c`. The dry slope sets `INPUT_ABOVE_SLIDE`, which blocks the B rollout even in the stomach and dive slides.

### Can the rollout turn into a ground pound?

**Neither ordinary rollout has a way to hand its height to freefall.** On the backward route, pause after sample 7100. Mario is at (−6384.927, −4356, 5770.478). His feet are 31 units below direct contact, but 79 units above the lowest possible [ground-pound start for the waiting star](pickup-windows.md). The next input is sample 7101. The missing condition is an action that reads Z.

The [JP and US check](../proofs/RolloutExit.v) follows both airborne handlers. It checks generated Clight dispatch, the input fields, calls, direct writes and switch arms. It proves a statement about **every finite sequence of ordinary air-step results** in that projection.

* While Mario stays airborne, neither rollout tests the input field. The falling animation still runs under the rollout action. A normal wall hit calls the horizontal speed setter with zero. Neither event requests a new action.
* The common airborne check reads the squash bit. Rocq checks that setting the bits for Z pressed and off floor cannot change that test. Being more than 100 units above the floor is enough for the off-floor flag. That flag alone does nothing here.
* The first direct change must occur on landing. The handler requests `ACT_FREEFALL_LAND_STOP` and returns false. This is a stationary action. At a **later** input check, losing support can reach `ACT_FREEFALL` through the landing checks. Freefall can start a pound with fresh Z and no fresh B. These code paths are distinct.
* A local landing loses the required height even if we grant an immediate choice of the next action. Within the full exposed-star disk we have Z > 5653. Allow up to 1536 extra positive Z from the landing. Its support then has Z > 4117. On either map, a projected live static floor there at Y ≤ −3200 has Y ≤ −4484. Even granting 48 units of lift gives at best −4436. The start needs at least −4435. The allowances are hypotheses, not engine limits.

The proof uses the ordinary +30 arc with full gravity for timing. Movements 2–14 give at least 49 units of rise. Movements 5–11 clear 100. It assumes no overriding interaction, common cancel, or unmodelled action change through a helper. Air-step results 0–5 exclude the lava-wall case. The static PSS surface groups do not include lava or vertical wind. The exit theorem concerns direct requests in the generated code. It does not execute the whole game. A dynamic high support, an outside interruption or a separate source of lift would require its own argument.

The [replay check](../instrumentation/fast-reset/rollout_exit.py) uses each recorded controller prefix with inherited A. At each height it tries fresh Z on the following sample, with 64 combinations of B, R and the four C buttons and nine raw stick positions. Each trial starts again from that prefix. These are 26 sets of single-input alternatives, not 14,976 independent routes.

| Rollout | Z samples | Starts in the inner square / full disk at sufficient height | Z registered | Off floor | Changed action |
| --- | --- | ---: | ---: | ---: | ---: |
| Backward | 7095–7107 | 13 / 13 | 7,488 | 4,032 | 0 |
| Forward | 6714–6726 | 4 / 6 | 7,488 | 4,032 | 0 |

The [per-sample results](../instrumentation/fast-reset/rollout_exit.csv) distinguish the position before the press from the action afterward. These are JP game-model checks. The remaining useful targets are a flight already in a Z-capable action at Y ≥ −4435, or a separate bounce into the direct pickup region.

### Both 1585 rebound regions are reachable on the ground

| Branch | Sample | Position | Signed speed | Vertical velocity |
| --- | ---: | --- | ---: | ---: |
| Center of 1585 | 6808 | −6384.317, −4479.604, 2937.725 | −100.929 | 0 |
| Western wall of 1585 | 6807 | −6819, −4450.779785, 2632.163086 | −97.811 | 0 |
| Supplied return after its bounce | 29 | Same western X, Y and Z, bit for bit | +214.004 | +37.5 |

The center arrival is inside the position bounds of the straight return below. The west arrival matches the successful position exactly. The positive-speed airborne action and upward impulse are absent in both controller arrivals. On the west line we then played the **same 16 raw inputs** as movements 30 through 45 of the successful example. At the expected overlap time (6822), Mario was still sliding at Z 4055.130, Y −4585.853. His star stayed behind. This separates reaching a floor from rebounding on it.

Independent JP emulator replays matched the model and opening reference for all 7,082 polls on the backward rollout and 6,795 on the west return, from sample 34 onward, comparing position, action, facing and signed speed. Both capture commands returned exit code 1 after their last requested sample. Both logs record the ROM closing and both traces contained every expected sample. The object, floor and controller variations above were checked in the JP model.

### What the new exclusions cover

[TwoVisits.v](../proofs/TwoVisits.v) connects the existing rollout arc, [full star contact test](pickup-windows.md) and generated JP and US collision data. The selected audit including RolloutExit passed the build, proof-hole, link, assumption and integration checks (188/188 modules).

* **Ordinary rollout.** At most 128 units of rise from +30, so takeoff must be at Y −4453 or higher. On the deck the best possible feet height is −4356. No change of timing or horizontal direction on that ordinary arc can compensate.
* **Elevated takeoff.** Every upward static triangle at a projected height strictly between −4484 and −3057 passes the steepness comparison for sliding. The exact level data leave no intermediate flat ledge. This statement concerns correctly matched static floors. It does not assert that every movement action applies the slope check.
* **Travel from this height.** Give Mario any projected live static launch with Y at most −3938, slightly above the controller peak. Even granting an uninterrupted rollout on a slope, direct pickup is excluded if net Z gain is at most 220 per movement on average plus 150 total. For a fresh zero-lift flight with at most one rebound the corresponding bound is 190 plus 150 total. The latter uses the existing vertical envelope with a generous floor snap. Both bounds allow two units of vertical error. They follow from a map check of 10Y + Z ≤ −41425 between the deck and that ceiling, and a separate height bound for lower supports.
* **Starting a ground pound.** The same one-bounce model also falls short of the lower Z-start height (−4435) at up to 149 net Z per movement plus 150 total. At or below deck height this additionally requires reducing the vertical envelope by 40 units, limiting the assumed snap. Extra lift, renewed launches, exceptional corrections and other action sequences are outside these results.

The [rail calculator](../instrumentation/fast-reset/return_rails.py) separately checks a single grounded step into the nearby charging rails. For projected origins at or below −3938 with each horizontal coordinate changing by at most 80, the height gaps to 981/982 and 1131/1133 are at least 91.59 and 84.78 respectively. Both exceed ordinary 78-unit floor admission, even allowing two units of slack. This is a rational clipping calculation, separate from Rocq. It does not exclude a launch with lift or a longer displacement.

The missing ingredient at 1585 is an incoming **fall**. At the deck, target an approach already in freefall while high enough for Z, or a separate source of lift. The local rollout itself cannot provide that transition. The working pillar return remains a separate route.

## Visit two, from a supplied descent to a real pickup

The first exit passes through the **position** of the old straight rebound. It has no fall and no fresh airborne action. Playing the same 47 return pads from the unchanged exit leaves Mario on 1658 at speed −17.550 with the child still present. The successful test instead supplies the following incoming box over the void just before the pillar.

| Coordinate | Values in the JP grid | Central example |
| --- | --- | --- |
| X | −4674…−4666 by 2 | −4670 |
| Y | −2994, −2990, −2986 | −2990 |
| Z | −3362…−3354 by 2 | −3358 |
| Speed | +257, +257.5, +258 | +257.5 |
| Facing and slide yaw | −10272, −10240, −10208 | −10240 |

Mario is in airborne butt slide, first rebound spent, vertical velocity −75, timer 29. The check on the next update still lets him slide. He lands before he needs a floor within 500 units. The supplied state also sets velocity components, floor, previous action, peak height and displayed position as recorded in the script. No controller path to this state has been shown. Timer 29 is a test choice, not a proven requirement.

The [47 saved pads with inherited A](../instrumentation/fast-reset/second_visit.csv) use the stick only. Land while aiming forward. Keep going as Mario slips off, turn right relative to facing on air movements 4–23, pull back on 24–29, turn right on 30–32 and then aim forward. The relative angles are translated to raw sticks using the camera, then replayed unchanged across the grid.

| Return movement | X | Y | Z | Speed | Facing | Event |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| −1 | −4884.229 | −3057 | −3214.857 | +257.650 | −10240 | Land in grounded butt slide on 1393 |
| 0 | −4937.786 | −3057 | −3179.072 | +257.650 | −10242 | Leave the edge with a fresh timer and unused bounce |
| 29 | −6819 | −4450.780 | 2632.163 | +214.004 | −2 | Rebound on 1585 at +37.5 vertically |
| 44 | −6390.457 | −4308.280 | 5766.944 | +211.754 | +1535 | In the exposed star’s hitbox |
| 45 | | | | | | The game records the box child as the collected object |

**All 675 supplied starts collected with inherited A. None collected with A released.** Both histories hit the same bounce. One movement later [the released replay](../instrumentation/fast-reset/second_visit_released.csv) has +9.375 upward speed instead of +33.5. In mario_step.c, should_strengthen_gravity_for_jump_ascent checks the movement flag, action, A input and vertical velocity. When it applies, apply_gravity quarters +37.5 instead of subtracting four. At movement 44 the released examples are back on the deck. This comparison concerns these inputs and flag history.

The [held bounds](../instrumentation/fast-reset/second_visit_bounds.csv) and [released bounds](../instrumentation/fast-reset/second_visit_bounds_released.csv) enclose the tested states. The [held grid](../instrumentation/fast-reset/second_visit_grid.csv) and [released grid](../instrumentation/fast-reset/second_visit_grid_released.csv) record the finite comparison. Correlations matter. The enclosing cuboids do not certify every real or floating-point start between the grid points.

### The return cuboid verified in Rocq

For the waiting star the center square above works with feet Y **−4325…−4115**, a normal hitbox and a tangible, collectible star. The western rebound lemma covers a smaller neighborhood of the example, not all 675 tests.

* Take X −6820…−6815, Y −4453…−4445, Z 2610…2660 on the rebound. From zero vertical speed at −3057, after 28 complete ordinary air movements Mario is at −4416. On movement 29 the first quarter is above this height band and the second has reached or passed it. The floor must actually be selected there.
* A +37.5 rebound under full gravity adds 142.5 in 15 movements. Grant an error of one in height. If net travel is 355…510 east and 3080…3190 downhill, the endpoint is inside the centered pickup cuboid. The proof checks the resulting contact. It assumes that displacement and an uninterrupted arc. The JP example supplies the evidence about the movement, timer and star award.

## How we found the pillar

The [backward calculator](../instrumentation/fast-reset/two_visits.py) began with the [older straight target](pickup-windows.md). It encloses the +188 edge example and the +197…201 interior by X −6425…−6345, Y −4486…−4477, Z 2920…3005, speed +188…201 and facing within 64 of zero. The Rocq return_leg lemma checks the interior geometry after 14 movements, given the stated bounds on actual travel.

1. For this straight target a fresh zero-lift slide needs at least 19 air movements for the full rebound. Rocq checks all 1,126 static triangle records in each of JP and US. A supported start must be above Y −3500. An uninterrupted slide must rebound by movement 42. The late exclusion inspects the floor thirteen movements before landing, where the automatic freefall check would already apply on a flight lasting 43 or more.
2. These bounds assume ordinary gravity, a projected live static floor, up to 81 units of combined upward snap and height slack, positive speed, at most 2.86 loss per update and up to 150 extra net Z over the relevant leg. The late test allows the queried floor up to 80 above Mario and the ordinary 500 below. The exact inequalities are in approach and clock. Interrupted movements, remote starts and larger corrections require separate checks.
3. The calculator clipped 465 live floor triangles against the height bands for lengths 19–42. It checked 180 horizontal directions, bounding mean forward and sideways stick together with 64 lateral bins, yaw truncation and a 150-unit correction allowance along each direction. It allows every movement its own best bounds. This leaves [18 floor and time pairs](../instrumentation/fast-reset/two_visits.csv). The numerical clipping is separate from Rocq.
4. With 150 extra units of total path length, a normal entry at X at most −5845 by Z −1778 costs too much travel for six cases on 986, 995, 996 and 998. Requiring the previous full position to be at least the impact height minus two removes eight later arrivals. Four movement-29 cases remain, the triangles of a single flat pillar at Y −3057. These additional hypotheses exclude neither a wall crossing nor a large upward snap.

The [downhill edge sweep](../instrumentation/fast-reset/return_pillar.cpp) gave no 1585 landing on movement 29 in 4,400,935 trials. The [western rim sweep](../instrumentation/fast-reset/return_rim.cpp) gave 110,716 such landings from 1,629,320 plans. Straight continuation missed every time. Trying zero through six movements of rightward steering after the bounce gave 93,457 geometric contacts, counting different continuations separately. None intersected the original narrow rebound target. The [calculator example](../instrumentation/fast-reset/return_rim.csv) led to the new JP test. The working route uses the wall at X −6819, more speed and an earlier rebound. **The restrictions for the old straight target do not rule out other launch floors for this new finish.**

## What to test next

Work backward from the actual landing on 1393. The most useful measurable target is a grounded butt slide at Y −3057 with speed near +257.65 and yaw near −10240. It may be easier to reach that state via a different preceding action than by duplicating the supplied descent. The first exit still needs about 1,425 units of height just to reach the pillar, plus a way to restore speed. Look for a way to climb or recharge after the break before optimizing the last 47 inputs.

## Reproduce

Run the PSS pipeline in Ubuntu with the usual cap to check the main boundary and both return results.

```bash
OCAMLRUNPARAM=o=35 bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.TwoVisits two_visits_checked PSS.Proofs.RolloutExit rollout_exit_checked
```

From the PSS project on Windows with the existing local JP runtime and movie, use the following PowerShell commands.

```powershell
$py = '../../SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$movie = '../../../build/pss-tyler/into1044/fast44.m64'
$src = 'instrumentation/fast-reset'
& $py -B "$src/first_visit.py" $movie
& $py -B "$src/first_visit_window.py" $movie
& $py -B "$src/second_visit.py" $movie --grid
& $py -B "$src/return1412.py" $movie
& $py -B "$src/rollout_exit.py" $movie
& $py -B "$src/return_rails.py" ../../../build/pss-tyler/corner-study/surfaces
python -B "$src/two_visits.py"
```

For the static sweeps use the existing surface and trigonometry tables in Ubuntu-24.04.

```bash
set -e
p=$PWD
for f in return_pillar return_rim; do
  g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include "instrumentation/fast-reset/$f.cpp" -o "build/$f"
  (cd ../../../build/pss-tyler/corner-study && "$p/build/$f" > "$p/build/$f.csv")
done
cmp build/return_rim.csv instrumentation/fast-reset/return_rim.csv
```
