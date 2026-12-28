# Can floor 982 feed an airborne butt slide above +303?

**[Follow-up at 1187 and 1188](turn1187.md)** Going via 1198 changes the facing enough for the downhill selector, but the request persists and the first slide would still be on the road. On the faster 1193 path, 985 controller approaches cover the full 60-yaw window for the stated target. Every one turns on 1063 instead of 1008/1009.

**No controller example yet.** The floor 982 charge supplies speed. The problem on this return is getting the first slide to coincide with an edge while Mario faces the right way. The fastest departures we replayed started ordinary freefall. Even if we grant an airborne butt slide at those edges, the best headings in the high-altitude grid leave too much turning for the speed available.

The reference is [nim’s T11 and the two-reset pickup](timer-routes.md), with Kieran’s opening inputs. The castle setup precedes the PSS window warp. From the warp onward the new JP tests use controller inputs alone, inheriting A and never pressing it again. The reference landing on 1510 at **+307.640472 and yaw −14216** leads to the demonstrated assisted pickup. Other pickups could have different requirements.

## What actually happens on the return

Follow `fast1205/starts` row 789 (zero-based). At sample 3685, Mario has +305.383942 on 1584, facing −4196. One update later, he is over the death plane, floor 1653, at **+304.383942 in freefall**. The first-person input still blocks the transition out of deceleration. Even clearing that input on this poll would leave him facing away from downhill (−32768). The normal slide selector would choose stomach slide, which also leaves the ground in freefall.

There is a useful slower comparison on **1190 → 1037 → 1190**. The last three turns in `walk1205/other` row 9430 occur on 3704, 3707 and 3710. At 3713 Mario reaches 1510 at X 1055.751, Y −2364.905, Z −5642.310 with +274.205231 and yaw −12130. This time the facing qualifies. The first-person input still blocks sliding, and 3714 ends in freefall at +273.205231.

The [JP replay](../instrumentation/fast-reset/return303.py) checks the position after the two pre-action wall queries. For each history it tries 30 short input sequences starting on each of the last ten polls through departure, then 2,048 final-poll choices across camera buttons, B, Z and eight stick positions. They include neutral, the stick dead-zone boundary, crouch, braking and dive inputs. The 11,740 trials on five fast histories and 7,044 on three slower ones all retained first-person input and followed their own original motion through the tested poll. None executed butt slide.

| Archive and row | Completed poll | Starting support | Best modeled takeoff in this row | Actual next JP action and speed |
|---|---:|---:|---:|---|
| fast1205/starts 789 | 3685 | 1584 | +304.239, facing fails | Freefall +304.384 |
| angled-downhill/gen.starts 160 | 3710 | 1541 | +279.575, facing passes | Freefall +277.884 |
| walk1205/other 9430 | 3713 | 1510 | +274.833, facing passes | Freefall +273.205 |
| walk1205/other 3551 | 3713 | 1510 | +274.631, facing passes | Decelerating −273.006 on 1511 |

## How early can a first slide leave the ground?

The [calculator](../instrumentation/fast-reset/return303.cpp) follows 402,571 archived starting rows with the static ground deceleration model. It tests completed updates after each starting row and before 3750, stopping at a drop, unsupported step or speed cutoff. Each visit counts separately, including shared prefixes. The first test uses positive speed at least 292. The lower comparison uses at least 209. Both grant removal of first-person input on the chosen poll. They require a live slide slope with normal Y below 0.9998477 and a wrapped downhill facing difference strictly below 16384 in magnitude.

The slide starts with the vector from deceleration. The stick grid is neutral and 64 relative directions at each of one-third, two-thirds and full intended magnitude. The steering, slope and drag calculation feeds up to four ground quarter-steps with the static floor, ceiling and wall checks. Intended directions can include inputs the controller cannot realize. The model omits the rest of the action dispatcher and dynamic game state.

| Test | Slope and facing pass | Movements tested | Above cutoff | Takeoffs above cutoff |
|---|---:|---:|---:|---:|
| Above +303 | 1,454,631 visits | 280,743,783 | 179,598,074 | **0** |
| Above +220 | 2,788,162 visits | 538,115,266 | 538,097,204 | 121,206 |

The lower comparison produced departures at 968 archive visits. The earliest followed **3710** on floor 1541 after wall 881. The fastest there reached +279.574829 heading east. The 1510 departures followed 3713 and topped out at +274.832672. The other starting floors were 1263, 1482 and 1483. These are finite grid results. Granting the transition helps isolate the geometric problem but cannot demonstrate access.

### What if a different action could force butt slide?

For a second screen we grant the action regardless of slope or facing at starting heights Y ≥ −2400, using neutral and 64 directions at half and full magnitude. Of 161,871,135 movements, 27,037,950 exceeded +303. The 143,051 takeoffs came from 15,285 visits.

| Start → last supported floor | Takeoffs | Passed normal selection |
|---|---:|---:|
| 1584 → 1541 | 136,899 | 0 |
| 1584 → 1220 | 1,125 | 0 |
| 1541 → 1541 | 5,027 | 0 |

All departed over 1653. None regained live support in the two-movement neutral forecast. Their speeds peaked at +304.238953 and their facings ranged from −4522 to +8042. The closest facing was **9,694** yaw units from the reference. A separate coarse all-height check with neutral and eight full directions found 24,542 departures above +303, including 9,257 below Y −2400. The high-grid heading conclusion applies only to the high group.

## Two other ways to start the slide

* **[Land from freefall and immediately slide off again](../instrumentation/fast-reset/fall303.md).** The slower controller control lands on 984 and launches at +225.541351, then steers ±512 on the next poll. Of 8,728 distinct modeled positive freefalls above +303, every one points away from the 1510 area on at least one axis under the fixed-facing test. Across 35 verified fast starts, 10,115 JP flight schedules yielded 6,670 backward knockbacks and 3,445 still falling at cutoff. No landing. A wall correction or different movement could change this conclusion.
* **[Restore the slide vector through braking and press B](../instrumentation/fast-reset/brake303.md).** On 12,731 actual first butt-slide movements, 11,779 retained horizontal magnitude above 303 after contact. All 12,731 had negative signed speed and stayed on the ground. The next neutral movement peaked at 97.281 in horizontal magnitude. No takeoff appeared among 57,047,611 modeled stick choices at these same dispatches.

## What Rocq excludes

[SlideCarry](../proofs/SlideCarry.v) checks the cap stores in the generated JP and US code. Given finite pre-cap components each within ±512 and magnitude above 100, the stored vector has magnitude between 99 and 101. Starting an ordinary second slide directly from those components gives magnitude **below 118** before sign assignment. The normalized stick magnitude and lateral term must each be within ±1, the slope additions within ±11 per axis and the drag multiplier between 0 and 1.001. A velocity rebuild or intervening action needs its own calculation. This explains why the first movement matters even if the displayed speed is still high.

[ReturnAir](../proofs/ReturnAir.v) uses the [JP and US stick cost bound](../proofs/RorySteering.v). Let D be the decrease in circular yaw distance to −14216 over n ordinary airborne butt-slide movements. Changing stick every poll is allowed.

~~~text
finish speed + D / 256 ≤ launch speed + 1.16 × n
~~~

At a launch speed of at most +304.25, reaching +307.640472412109375 in at most 30 movements allows **at most 8,040** units of net progress toward that heading. Even accepting a final error of 512, the closest high-grid launch needs 9,182. That leaves a shortfall of **1,142 yaw units**. The proof excludes the entire initial yaw interval −5400 through +9000 under these hypotheses. The replay script separately checks that every high-grid departure falls within the speed and yaw bounds.

This applies to the ordinary no-wind recurrence with positive starting speeds per step in [36, 512] and the stated yaw rounding bounds. Thirty is a comparison window. The game checks both timer and height above the floor. A longer flight, a fresh landing, an action change or a collision that alters the heading needs separate evaluation. The calculator’s **Speed and turn together** column applies the combined bound before checking stored yaw. The offline test checks both sides of the 8040/8041 boundary.

## What to change next

Look for a **different last grounded turn before the 1187/1188 departure**, or an intermediate landing that changes the facing. A useful search filter for a single 30-update flight starting at +304.25 or less is a launch within 8,552 yaw units of −14216, even allowing 512 final error. Then check for actual slide access and live ground. Repeating final stick changes at the sampled edges cannot fix all three problems. The controller-only box star and any global impossibility claim remain open.

## Reproduce the checks

Use the archived input rows and JP geometry already in the workspace. Start in the workspace root in Ubuntu-24.04.

~~~bash
p=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press
g++ -std=c++17 -O3 -fopenmp -ffp-contract=off -Ireference-sm64-decomp/include "$p/instrumentation/fast-reset/return303.cpp" -o "$p/build/return303"
cd build/pss-tyler/corner-study
out="../../../$p/build"
export OMP_NUM_THREADS=3
"$out/return303" 64 3 0 "$out/return303_64_3_0.txt"
"$out/return303" 64 3 0 "$out/return303_compare.txt" 220
"$out/return303" 64 2 2 "$out/return303_64_2_2.txt"
"$out/return303" 8 1 1 "$out/return303_8_1_1.txt"
~~~

Run the JP comparisons from the workspace root in PowerShell. The linked braking and freefall reports give their own commands.

~~~powershell
$p = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press'
$jp = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
& $jp -B "$p/instrumentation/fast-reset/return303.py" build/pss-tyler/into1044/fast44.m64 "$p/build/return303_64_2_2.txt" "$p/build/return303_compare.txt"
~~~

The PSS discipline audit passed with all 127 modules linked, no holes and only permitted foundations. From the PSS project directory in Ubuntu run

~~~bash
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.SlideCarry slide_carry_checked PSS.Proofs.ReturnAir return_air_checked
~~~

The audit covers the formal statements and their dependencies. The C++ enumerations and JP observations are separate finite evidence.
