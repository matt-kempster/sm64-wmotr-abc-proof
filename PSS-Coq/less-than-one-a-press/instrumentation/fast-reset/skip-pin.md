# Can skipping Rory’s pin buy a second flight?

**Mario can reach 1476, but he gets there on the ground.** Watch the first contact after he leaves the rail. On the new JP replay, 1478 catches him on sample 576. By the time he reaches the flatter triangle on 584, he has already been sliding for eight updates. His bounce requires a landing while still in airborne butt slide.

The [first-landing proof](../../proofs/SkipPin.v) rules out a much larger family than that one miss. For launches meeting the joint conditions below, no non-death static floor in either version can give him that first bounce during the specified flight. Changing the stick after takeoff cannot rescue those flights while the conditions hold. This leaves a later launch from the ground, a larger wall correction, a different action and other launches open. There is no box-star pickup here.

## The two controller routes

Use Kieran’s opening and the [upper bypass](carry544.md#exact-inputs) through 524. Both lines use real JP inputs from the PSS window warp after the castle setup. They skip Rory Coughlan’s guardrail pin. In each pair of replays the same raw inputs from 525 gave the same motion with A already held or up throughout. No position, speed, facing or action was supplied.

| Sample | What to watch on the western route | Signed speed |
| ---: | --- | ---: |
| 560 | The flight from 1039 comes down on 1028, two updates later than the earlier approach | +79.003 |
| 562–563 | Mario crosses to 1025 and slides along the rail | |
| 564 | He lifts off at X 129.259, Y −2491.050, Z −5780.739, facing −18258 | +85.644 |
| 576 | He lands on 1478 and starts a grounded butt slide | +76.859 |
| 584 | He reaches 1476 at X −1347.624, Z −5371.507 | +84.118 |
| 590 | He is still on 1476 and gets four pushes on 1202 | +89.109 |

On a second route, keep the same approach through 560. Aim the stick at an offset of 7168 through takeoff, then 15360 through 576. **Eight consecutive airborne updates** have negative X and positive Z velocity, from 568 through 575. The [previous line](approach1494.md#how-early-can-mario-turn-from-1025) had six. The new one lands on 1477 at +71.183. The offsets tell the controller how to aim. They do not overwrite Mario’s heading.

## How the calculator rejects a launch

A floor can be near Mario on the map and still be too high by the time he gets there. Work forward from takeoff and backward from the shape of every floor. Compare where the two regions can overlap. The calculation lets the stick change **every** update. There is no fixed sequence of walls or stick angles.

* [SkipPinData.v](../../proofs/SkipPinData.v) reads the JP and US collision initializers. It checks all 1,126 triangles in each, first using coordinate and height bounds, then testing the slope where needed. It checks the relevant signed headings against the actual direction tables. The [landing branch](../../proofs/Landing1494.v) uses a floor normal Y of at least 0.9848077. The slope calculation assumes a correctly rounded single-precision square root.
* [SkipPin.v](../../proofs/SkipPin.v) combines those checks with the [air steering bounds](../../proofs/RorySteering.v). At high positive speeds each qualifying update can add at most 0.16 speed and turn at most 513 yaw units. Below 36 the proof generously allows any nonnegative result up to 40 within the same turn budget. It also permits a fractional last update.
* Use the end of the takeoff update, with vertical velocity zero. Over the next `j` full updates ordinary gravity loses `2j(j−1)` units of height through 19 updates, then `75j−741`. Include at least the first quarter of the landing update. Grant 80 units vertically for the floor query and residual error. Allow up to **30 units per horizontal axis in total** between the accumulated projected travel and the selected point on the floor triangle, including corrections and rounding. This is a net bound over the flight, not an allowance per wall.
* The initial range is X 110–406, Y at most −2422, Z −5831 to −5777, yaw −22507 to −17970 and signed speed +40 to +95. **The ranges alone are insufficient.** The [exact rational calculator](skip_pin.py) also evaluates four joint inequalities from `SkipPin.eligible`. It keeps the actual speed and yaw of each launch together.
* Near the western road, the useful direction is measured by `11Z − 4X`. Negative X helps, but Mario also needs to gain enough Z. Up to 16 updates we can exclude western contacts with that measure alone. From 17 onward we include the height lost on the way. A separate bound on X + Z handles the outer rail near 1170. Eastward alternatives fail because the permitted headings still point west in the relevant time window.

The theorem concerns the first contact during one airborne action, on an upward static triangle above the death planes. It assumes the stated steering and speed updates, lookup, gravity and query bounds. It does not prove that every game execution follows this model, that later ground motion cannot help, or that every launch is in range. The JP controller data and the Python test of the initial inequalities are separate from the Rocq theorem. The PSS audit included both new modules in the main theorem, with 98 of 98 modules connected.

## What the searches actually covered

The [controller search](launch1028.py) varied the approach starting at sample 525. Of 14,000 plans with inherited A, 5,048 observed a grounded 1028 before the tracked takeoff. They gave 4,713 distinct motion tuples. All 5,048 pass the launch inequalities. The tightest remaining margin is 2.580732 in the X + Z test. That value is a margin in a projection, not a physical distance to the star.

| First road landing | Approaches through 1028 | Separate 64 × 64 grid from 560 |
| ---: | ---: | ---: |
| 1477 | 1,074 | 178 |
| 1478 | 206 | 50 |
| 1482 | 3,455 | 2,689 |
| 1484 | 236 | 636 |
| 1485 | 77 | 347 |
| 1487 | 0 | 196 |

In the grid, 1,057 runs had both useful velocity signs in the air. All 4,096 landed in grounded slide. For each A history, 160 movement alternatives at each of 32 starts from 559 through 590 gave 5,120 comparisons of 21 updates each. On 4,101 of those continuations Mario was on 1476 in grounded slide at least once, including tests that began after the first landing. No bounce, linked T11 pair, box break or pickup appeared in those windows. Counts can include repeated histories.

## Can the last stick change the answer?

[Every raw stick pair](stick1028.py) was tried on one specific poll of each JP replay with inherited A and no other buttons. Each test starts from the controller state reached immediately before that poll.

| Prefix | Last grounded sample | Changed poll | Different (position, facing, speed) tuples | Inside the launch conditions |
| --- | ---: | ---: | ---: | ---: |
| Western | 563 on 1025 | 564 | 16,305 | 65,536 of 65,536 |
| Fast | 561 on 1025 | 562 | 16,325 | 65,536 of 65,536 |
| Lift | 560 on 1028 | 561 | 16,325 | 65,536 of 65,536 |

All 196,608 took off in airborne butt slide with zero vertical speed. This finite JP input test covers the last stick. Rocq handles later steering under its assumptions. Neither step assumes that the sampled earlier approaches exhaust controller play.

**Search decision.** Stop trying to rescue these launches by changing the stick alone. Screen new takeoffs with the joint test. Keep a trajectory if it leaves the launch conditions, changes action, exceeds the allowed correction or lands and takes off again. In particular a grounded visit to 1476 could matter as a way into a fresh flight. The result only closes the first bounce.

## What happened when we tried those exceptions?

[The follow-up report](ground-series.md) checks the 1202 corner, larger corrections and earlier departures. The original 30-unit result above still applies. A separate proof accepts a net shift of length 105 for launches meeting the revised joint conditions. All three fixed approaches pass both screens. A fresh launch from 1021 now produces eleven westward, downhill airborne updates.

## Reproduce

Use the [workspace variables](../../docs/guide.md) and an existing local output directory. The joint conditions use exact rational values recovered from round-trip launch coordinates and speeds.

~~~powershell
$fast = "$pss/instrumentation/fast-reset"
$movie = "build/pss-tyler/into1044/fast44.m64"
$out = "build/pss-tyler/launch1028"
New-Item -ItemType Directory -Force $out
& $python -B "$fast/launch1028.py" $movie 14000 "$out/pilot.json" "$out/launches.csv"
& $python -B "$fast/skip_pin.py" "$out/launches.csv"
& $python -B "$fast/launch1028.py" $movie menu
& $python -B "$fast/launch1028.py" $movie sweep
& $python -B "$fast/stick1028.py" $movie
~~~

In the PSS project directory under Ubuntu WSL, run the existing pipeline.

~~~bash
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.SkipPin skip_pin_checked
~~~
