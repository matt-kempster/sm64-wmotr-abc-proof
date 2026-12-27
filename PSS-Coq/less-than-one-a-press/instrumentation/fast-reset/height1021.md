# What more height would buy on 1021

**More clearance can buy Mario time to turn. A higher takeoff can actually give him less time.** On the way to 1481 an earlier launch raised his position by 18.432 units, but the road rose by more. He touched down sooner. The most useful change in our tests was moving the landing onto lower ground.

We checked the [upper bypass](ground-series.md) from Kieran’s opening, skipping Rory Coughlan’s pin. These JP runs begin from the same 1024 landing on sample 561. Every change after that is a controller input. The three selected refinements gave identical movement through contact with A inherited and with A up throughout. There is no box hit or pickup on these segments.

## The actual controller runs

A game update has four movement quarters, Q1 through Q4. The contact column shows the quarter that put Mario back on the ground. None of these attempts gave him upward velocity on takeoff.

| Run | Takeoff | Starting Y | Clearance then | Next landing | Speed at landing |
| --- | --- | ---: | ---: | --- | ---: |
| Original | 565 on 1021 | −2547.570 | 107.043 | 577 Q3 on 1481 | +85.371 |
| Highest position sampled in the variable aim search | 564 on 1024 | −2529.138 | 106.307 | 575 Q2 on 1477 | +69.252 |
| Retain speed | 565 on 1021 | −2547.910 | 106.925 | 577 Q3 on 1480 | +86.903 |
| Closest to clearing the last quarter | 565 on 1021 | −2547.563 | 107.043 | 577 Q4 on 1481 | +80.578 |
| Retain speed on the later landing | 565 on 1021 | −2547.563 | 107.043 | 577 Q4 on 1481 | +81.704 |

The last three lines all preserve the eleven westward and downhill updates on 566–576. The +81.704 run gains about 48.75 Z units by touchdown compared with the original and gives up 3.67 speed. A later landing did not buy a full additional steering input.

For the closest run, Mario is 25.033 above the floor at the end of 576. During 577 he descends 44 units. At the fourth quarter his unsnapped Y would be −2811.5625 and the floor is at −2805.419189. **The shortfall is 6.143311 units** at that horizontal position. This is a diagnostic for the last quarter only. Raising the actual path changes which floors and walls the game sees.

The [first search](height1021.py) tried 1,974 action interventions per A history, including B, Z and C-up around takeoff and touchdown. None caused a positive vertical velocity, another action outside the two butt slides or another takeoff after the western landing through 596. With A inherited, 16,384 pairs of sustained aims landed after nine to twelve updates. Another 12,000 variable schedules reached the last quarter of update twelve. The [raw stick search](clearance1021.py) made 54,508 trials including repeat checks, requiring westward and downhill travel on 566–576. No trial meeting those conditions reached update thirteen in the air. These are finite searches.

## How much height would be enough to fly directly?

Use Z 5400, still 370 units before the center of the box. Give Mario 500 extra units of net Z progress, and let him finish as low as Y −4587. Ignore the X requirement and whether he can strike the box. Those choices favor the proposed flight.

1. **Horizontal travel needs at least 118 airborne updates** from the original +88.829720, yaw −16637 departure. The [proof](../../proofs/Lift1021.v) grants as much as +0.16 speed per update and up to 513 yaw units of steering. The first 30 updates lose at least 896 units of Z progress compared with instant, perfect aiming. Even at update 117 the [calculator](height_budget1021.py) gives at most Z 5393.656. This only gives a lower limit on time.
2. **Ignoring the freefall transition, the exact minimum starting Y in the relaxed 118-update vertical calculation is +1536.** That would be 4,083.570 above this takeoff. The model even permits an intermediate bounce at Y +932 on update 20 followed by 98 more updates. This arithmetic example assumes a suitable surface wherever it wants one, and grants 80 vertical units per leg. It provides no input route. An ordinary rebound alone can give at most 195 units of actual rise with starting vertical speed +37.5.
3. **The action has an additional restriction.** In both generated versions of `act_butt_slide_air`, if the incremented action timer exceeds 30 and Mario is more than 500 above his floor, the game switches to freefall before the airborne slide turn. Freefall has different steering. The usual `update_air_without_turn` offers a sideways velocity component without the slide’s repeated facing changes. The real replay lands well before that test matters.
4. **The lower road cannot sustain this direct flight.** At the end of the first 30 updates, the checked Z range puts every possible upward static support in one of two height bands. At or below −1387, passing the timer check leaves Mario at Y −885 or lower, even granting two units of clearance error. From there the generous remaining fall and rebound budget permits at most **115 total updates**. The other band begins at Y +3584 and would already require Mario at Y +3504 or higher, allowing 80 for the floor query. With ordinary gravity from rest that requires launch Y at least +5013 if no bounce has occurred, or at least +3229 even allowing the full earlier rebound. Neither is a demonstrated way to launch from 1021.

The 115-update obstruction applies to the wider family starting at Z ≤ −5700, speed +40 through +90 and angular distance at least 16000 from positive Z. That family needs at least 116 updates. The 118-update bound uses Z ≤ −5707, speed at most +88.83 and distance at least 16600. The +89.784 launch for the later, faster landing falls in the wider family.

## Proof boundary and decision

[Height1021.v](../../proofs/Height1021.v) checks the timer branch in the generated JP and US functions, the static floor split for Z ≤ −2400 and the slide-terrain slope test on 1404–1518. All 115 triangles pass the slippery test. The low-speed stop in the movement code uses the separate slope test. On slide terrain it has the same 0.9998477 threshold, so the game still counts those floors as slopes. A grounded butt-slide jump needs a new A press. The [earlier road proof](../../proofs/SkipGround.v) restricts ordinary drops on this band as well.

[Lift1021.v](../../proofs/Lift1021.v) uses the generated direction tables through the [steering bounds](../../proofs/RorySteering.v). It assumes the [air update relation](../../proofs/SkipPin.v), an uninterrupted action and timer, static projected support at the timer check, and the stated position bounds. The vertical calculations use ordinary gravity, at most one rebound and the [distance proof’s](../../proofs/SkipDistance.v) query allowances. After 30 updates the calculation even allows restarting a fall from rest with a rebound, or restarting at +37.5 if the rebound was already used. The controller checks and the proof hypotheses remain separate. The result does not cover freefall, a new action, arbitrary extra impulses, exceptional floor selection or another ground segment.

**Decision.** Set aside adding a little launch height to the 1021 flight as a way to reach the box directly. A higher starting point alone cannot close the distance on the lower road under these conditions. A promising new approach would have to show what action changes, where momentum is rebuilt or how Mario gets a different support. The overall bypass remains open.

## Reproduce

Use the [workspace variables](../../docs/guide.md) in PowerShell.

~~~powershell
$fast = "$pss/instrumentation/fast-reset"
$movie = "build/pss-tyler/into1044/fast44.m64"
& $python -B "$fast/height1021.py" $movie menu
& $python -B "$fast/height1021.py" $movie flight
& $python -B "$fast/height1021.py" $movie optimize
& $python -B "$fast/clearance1021.py" $movie
& $python -B "$fast/height_budget1021.py"
~~~

The selected audit passed with 103 of 103 modules connected. In Ubuntu WSL from the PSS proof directory, run

~~~bash
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.Lift1021 lift_1021_checked PSS.Proofs.SkipDistance skip_distance_checked
~~~
