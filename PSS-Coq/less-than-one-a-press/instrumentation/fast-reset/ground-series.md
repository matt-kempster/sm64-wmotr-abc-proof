# A second takeoff after skipping Rory’s pin

**Mario can land on 1024, leave 1021 at +88.830 and spend eleven straight airborne updates moving west and downhill.** The same raw sticks work in JP with inherited A and with A up throughout. His next landing, on 1481, ends that flight. We have no controller pickup or global impossibility proof.

These runs use the normal PSS opening from Kieran’s fast44 inputs, then controls from the upper arch. Credit Rory Coughlan for the pin that motivated the bypass. No Mario position, heading, speed or collision was supplied. Sample numbers use the local JP replay convention. West means negative X. Downhill here means positive Z toward the finish. Speed is signed forward speed. The velocity columns show actual movement components.

## How close is this to a box-star route?

The 1021 turn solves a steering problem. There is no demonstrated continuation from 1481 to the box, and this line never performs nim’s T11 launch. From 565 to 577 Mario gains 197.109 along Z. At touchdown he is at X −1110.952, Z −5510.063. The box is at X −6385, Z +5770, still about 12,452 horizontal units away.

Apply the [one-bounce bound](../../proofs/SkipDistance.v) below to this particular takeoff at Y −2547.570068359375, Z −5707.171875 and speed +88.82971954345703. Even granting full downhill movement, a bounce and 500 extra Z units, the calculator gives Z at most +767.688 while meeting the stated height and flight conditions. That leaves over 4,632 units to the Z 5400 approach line. The actual landing ends this calculation. A viable continuation must explain what Mario gains on the ground or through another action, and how he then gets high enough to break the box and collect its star. The 1–3% estimate covers the whole bypass family.

[The height follow-up](height1021.md) measures how much time a higher launch buys and checks when Mario loses airborne butt-slide steering. It rules out the uninterrupted direct flight over the lower road under the stated conditions.

## Where the useful turn happens

[Replay both A histories](return1021.py) with the short command below. On 565 look at Z velocity. Mario is almost exactly sideways. One update later he begins making progress toward the finish.

| Sample | What the controller run does | Speed | X velocity | Z velocity |
| --- | --- | ---: | ---: | ---: |
| 524 | Clears the post on the +118 line | +118.478 | +3.998 | −118.411 |
| 561 | Lands on 1024 | +83.642 | −81.610 | −18.326 |
| 564 | Slides across 1021 | +87.123 | −86.998 | −4.659 |
| 565 | Leaves 1021 at yaw −16637 | +88.830 | −88.828 | −0.487 |
| 566 | First airborne update gaining Z | +88.540 | −88.537 | +0.815 |
| 576 | Eleventh, still in the air | +85.653 | −80.240 | +29.966 |
| 577 | Lands on 1481 | +85.371 | −78.922 | +32.549 |

Compare the [eight updates from 1025](skip-pin.md). Starting from this new 561 landing, a 64 by 64 grid of ground and airborne stick aims produced 1,633 westward, downhill contacts among 4,096 flights. All landed on 1477, 1478 or 1480–1484. None bounced. The best airborne Z velocity was +37.573 at speed +77.706. Requiring at least +85 left +30.136 on this grid. These are sampled tradeoffs. The quantified drop result below concerns the ground **after** that landing.

## Which landings give Mario another flight?

The [earlier search](early_skip.py) keeps the same clean approach through 524. The [calculator](early_skip_family.py) groups earlier landings, keeping extremes in each group. The [return test](early_skip_returns.py) tries 32 two-stage stick schedules and 30 movement alternatives for up to 18 updates from each controller checkpoint, then four airborne aims per fresh takeoff. The numbers count programs, which can overlap or reach identical states. They are not odds.

* With **no bounce before landing**, 3,204 first contacts across 29 floors gave 165 representative histories with inherited A. Of 10,230 programs, 2,852 lifted off. All launches came from lines that first landed on 1023, 1024, 1025, 1028, 1029, 1032, 1033 or 1036. The other 21 first floors gave no new flight in this test.
* **After a bounce**, 152 selected histories on 19 floors, held or released on the first post-bounce poll, gave 992 takeoffs in 9,424 programs. Only landings on 1029, 1032 and 1033 led to another flight. Their best launch speeds by final ground floor were +55.328, +50.419 and +47.841. Of 3,968 airborne continuations, 630 turned west and downhill, 884 landed moving that way and none bounced. Peak Z velocity while moving that way in the air was +6.542.
* **On the western road**, the [previous 1028 approach](fresh_ground.py) gave 4,096 first contacts on 1477, 1478, 1482, 1484, 1485 and 1487. Across 31 representatives, all 5,952 steering and 4,960 movement tests stayed in grounded butt slide for 54 more updates. All 2,560 later interventions near 1202 also stayed grounded for their 16-update windows. Three longer lines remained grounded 140 updates after contact with either A history.

Here are the results for the first group. The launch floor is the last grounded sample. Mario can cross a seam between touchdown and takeoff. Turn counts are out of four airborne continuations per takeoff. They require at least one later airborne sample going west and gaining Z. A maximum speed and a turn in the same row may come from different runs.

| Launch floor | Fresh takeoffs | Fastest observed | Continuations with a turn |
| --- | ---: | ---: | ---: |
| 1021 | 65 | +88.830 | 130 |
| 1024 | 107 | +89.427 | 214 |
| 1025 | 812 | +95.053 | 1,320 |
| 1028 | 144 | +87.080 | 275 |
| 1029 | 721 | +98.221 | 558 |
| 1023 | 25 | +104.032 | 0 |
| 1032 | 73 | +97.094 | 0 |
| 1033 | 428 | +102.276 | 0 |
| 1036 | 477 | +101.987 | 0 |

The fastest departure, from 1023, moved **−94.897 along Z**. Only the 1036 departures yielded bounces in this table, in 451 airborne continuations. Across all nine floors, 23 takeoffs already pointed west and downhill and 2,497 continuations achieved that direction later in air. The separate [1173 case](flight1494.md) also gives fresh air around +95 but initially points out over the void.

## Why the next ordinary drop fails

[SkipGround.v](../../proofs/SkipGround.v) checks every starting triangle from 1404 through 1518, including 1476, 1481 and 1493. Take one grounded quarter-step. If both support points lie on their triangles, the next support is an upward static floor above the death planes and **neither X nor Z changes by more than 200**, the projected drop is strictly less than 98. Add at most two units of combined height error in the direction increasing the drop. Mario still cannot satisfy the game’s strict greater-than-100 test in `perform_ground_quarter_step`.

The [integer calculator](fresh_ground_bound.py) compares 115 origins with 465 ordinary destination faces, or 53,475 pairs. Coordinate and height checks leave 928. Eleven linear combinations of X, Z and height separate the remaining triangles. Rocq checks the certificate on both JP and US initializers. All wall displacements must fit in the per-axis bound. A gap in floor coverage, a death floor, a different action, an exceptional floor query or a larger displacement needs a separate argument. The proof does not cover a new step after leaving this band.

## Which walls can beat 30?

The [wall ledger](walls_skip.py) distinguishes each push from the sum within a query, an update or an entire airborne leg. The old allowance measured the **net** difference from accumulated motion at first contact, up to 30 on each axis. A large push can cancel later.

| Where | Observed displacement | What happened |
| --- | --- | --- |
| 898 and 900 | Individual pushes above 30 in 32 and 132 programs respectively. A 900 push gave (−42.915, +36.804). | Earlier 903 approach. Fourteen programs also had a linked 900 and 903 query above 30. |
| 903, 900, 905, 1358, 898, 904 | Totals from each wall exceeded 30 in 1,335, 899, 324, 136, 32 and 14 of the large-net cases respectively. | In the [3,072 programs](walls_skip_903.py), 1,999 exceeded 30 between the branch and action change. None of those returned directly to grounded butt slide. Wall counts overlap. |
| 1050 and 1048 | +40.508 X and +40.144 X across repeated contacts on individual air legs | These occur before the later takeoffs. |
| 1193 | Eight pushes on 563–565 sum to (−14.991, +120.389) | After the 1502 bounce, held A lands on 1173 at +96.311. A up on the same pads meets 1194 and enters backward knockback. |
| 1037 and 1038 | One linked query totals (+55.069, −67.802) | Grounded corner on 569. |
| 1201 and 1202 | +33.842 X on 588 at 1201 and +30.871 X on 589 across both walls | Mario has already landed on 1478. |

The [five-approach survey](walls_skip_grid.py) saw **zero** movement wall pushes between takeoff and first contact in 20,480 flights. Of these, 12,288 started inside the original launch test. The other 8,192 came from two direct rail approaches outside it. The greatest measured per-axis residual at landing was below 0.010. None bounced.

[SkipCorrection.v](../../proofs/SkipCorrection.v) gives a stronger conditional rejection. For the revised joint launch test in [skip_pin.py](skip_pin.py), an ordinary first bounce remains impossible with **any net horizontal residual of length at most 105**. This includes one ideal radius-50 wall correction of length up to 100 plus a residual of length up to five. More generally the net residual (u, w) may be up to 220 on either axis, with 11w − 4u ≤ 1230 and u + w ≥ −150. These bounds apply together over the whole flight. They include query and rounding differences. They do not guarantee that an actual sequence of pushes fits.

The proof keeps the [earlier flight assumptions](skip-pin.md), including the landing slope calculation and steering limits. It uses tighter height bounds and a new plane through the western road. The calculator checked the new initial inequalities for all 5,048 sampled takeoffs through 1028 and all 196,608 raw final-stick choices on three fixed prefixes. The narrowest projected slack in the 5,048 was 40.790285 in the scaled plane test. The new 1021 launch lies outside those starting conditions.

## What an earlier launch buys

Across 12,288 inherited-A schedules, 6,896 fresh early launches (5,278 distinct starting tuples) fell outside the previous launch range. They came from 1023, 1033, 1036, 1039, 1040, 1043, 1046 and 1047. There were 973 first bounces on eight floors, including 358 on 1039 and 226 on 1502.

**Release timing can change the landing.** Of the 973 bounce schedules, 827 had distinct raw input histories through the bounce. Four stick choices per history give 3,308 comparisons per A timing. Holding A gave 1,748 grounded landings and 25 west-and-downhill turns within the four updates after landing. Releasing on the first poll after the bounce gave 1,887 and 157. Releasing on polls two, three or four gave the held counts. The runs share the same stick sequence within each comparison. This measures a direction change, not a pickup.

[Replay the +22 bounce](early_skip_release.py). Leave 1036 on 548 at +102.062, bounce on 1502 on 559 at +95.156, then release inherited A on 560. The existing [gravity test](flight1494.md) cuts vertical velocity to +5.5. Holding it one more update gives +18 and loses the opportunity. The early release lands on 1493 on 566, turns at 1194 on 567 with velocity (−63.892, +30.459), then reaches 1476 on 592 at +101.750. Waiting one poll sends Mario to 1193 and backward knockback by 571. All 256 tested continuations of the early turn stayed grounded through 610. A separate first-poll release at 559 on another approach gave signed speed −93.972 on 1494 with velocity (−69.092, +63.696).

**Can the early flight itself reach the box area?** [SkipDistance.v](../../proofs/SkipDistance.v) grants full movement along positive Z every update, including the landing updates, and 500 extra total Z units. Start at zero vertical velocity and positive speed V ≥ 40. Assume the checked airborne update relation, ordinary gravity down to −75, at most one rebound up to +37.5, at most 80 units of vertical allowance per leg, no intervening ground action and no extra lift. Require the endpoint to be at or above Y −4587. For launch coordinates y and z, even this generous upper bound is

~~~text
t = (y + 7315) / 75
Z ≤ z + 500 + Vt + 0.08t(t + 1)
~~~

The target line Z 5400 is 370 units before the box center at Z 5770. Among all 6,896 starts the greatest upper bound was **4030.754**, leaving at least 1,369.246 units to that line up to rounding. At fixed positions the smallest additional speed required to escape this bound was 19.305, on a 1047 example. This is a necessary increase for that calculation, with no guarantee of steering or contact. The same test rejected the 2,852 and 992 fresh departures above when applied anew from each takeoff. Replays and exact rational input checks are separate from the theorem. There is no claim that all launches or actions satisfy it.

**Research decision.** Keep skipping the pin first at a subjective 1–3%. Test whether a group of grounded arrivals can change action or build speed before leaving the road. Include 1481 from 1021 and the 1493 and 1494 returns from 1502. Varying a final stick in search of another ordinary drop within the proved road band has little value. The new direction and speed examples make no claim about access to nim’s T11 or the star.

## Reproduce

Use the local JP replay environment and [workspace variables](../../docs/guide.md). The first two commands after setup reproduce the two main witnesses. No raw movie or emulator logs are stored in the proof repository.

~~~powershell
$fast = "$pss/instrumentation/fast-reset"
$movie = "build/pss-tyler/into1044/fast44.m64"
$out = "build/pss-tyler/ground-series"
New-Item -ItemType Directory -Force $out
& $python -B "$fast/return1021.py" $movie grid
& $python -B "$fast/early_skip_release.py" $movie
& $python -B "$fast/early_skip_family.py" $movie $out
& $python -B "$fast/early_skip_verify.py" $movie "$out/clean.json" "$out/pads.json"
& $python -B "$fast/early_skip_returns.py" $movie $out
& $python -B "$fast/early_skip_returns.py" $movie $out direct
& $python -B "$fast/fresh_ground_bound.py" reference-sm64-decomp/levels/pss/areas/1/collision.inc.c
& $python -B "$fast/fresh_ground.py" $movie "$out/control.json"
& $python -B "$fast/fresh_ground.py" $movie "$out/menu.json" menu
& $python -B "$fast/fresh_ground.py" $movie contacts
& $python -B "$fast/fresh_ground.py" $movie verify
& $python -B "$fast/walls_skip.py" $movie
& $python -B "$fast/walls_skip_903.py" $movie
& $python -B "$fast/walls_skip_grid.py" $movie
& $python -B "$fast/skip_pin.py" build/pss-tyler/launch1028/launches.csv --wide
& $python -B "$fast/stick1028.py" $movie --wide
~~~

For the CSV, use [the 1028 search](skip-pin.md#reproduce). The selected discipline audit passed with all 101 modules connected to the main theorem. Run from the PSS proof directory in Ubuntu WSL.

~~~bash
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.SkipPin skip_pin_checked PSS.Proofs.SkipGround skip_ground_checked PSS.Proofs.SkipCorrection skip_correction_checked PSS.Proofs.SkipDistance skip_distance_checked
~~~
