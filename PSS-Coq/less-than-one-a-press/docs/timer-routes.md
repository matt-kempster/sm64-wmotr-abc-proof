# Can the first ground movement take Mario through nim’s T11?

**[Follow-up on earlier launches from floor 982](return303.md)** The calculator now checks the combined cost of steering and retaining speed during ordinary flight. The new comparison includes 1190 → 1037 → 1190 and two verified limits on the slide transitions.

**The best fresh controller landing on floor 1510 in this search was +120.584633. The fast floor 982 return reached the same triangle at +313.283905 in deceleration. Neither approach delivered the first grounded butt-slide movement that the pickup needs.** The complete controller-only route remains open. Credit goes to nim for the spot and Kieran for the reference work and opening inputs.

## How to use the updated calculator

Open `build/pss-tyler/bidirectional/timers/index.html` in the workspace. Keep **0.5× · inherited** selected and choose the fresh landing or the immediate reset. The first table works back from the requested landing speed. The next table shows Mario at the moment the game actually runs a first butt-slide movement. A slide can start and end in a single update. The action at the end would hide it.

For example, select `timer-cross-refined-held` to see a fresh landing, `timer-chain-held` for the actual 985 reset, `timer-rebuild-held` for crouch slide followed by braking and B, and `timer-freefall-984-held` for the brief ground movement on 3744. The last two show different ways to start a butt slide. The former spends an earlier crouch slide. The latter starts in freefall landing and never completes an air-slide landing in that transition. Neither counts as an immediate airborne butt-slide reset.

The calculator follows each [JP input history](../instrumentation/fast-reset/timer_routes.py) from the PSS window entry after castle setup. The [observer](../instrumentation/fast-reset/slide_trace.py) keeps the current velocity and the separately stored slide velocity, facing, stored slide yaw, timer, rebound state and action sequence. For a reset, the incoming airborne butt slide must land, clear timer and state, then execute the grounded slide and immediately leave the ground with both counters zero on the next update. A bounce in one airborne action does not qualify. The T11 reset preset also requires consecutive 903 and 1034 corrections in the first quarter at the same query position and height.

The [search](wall-join.js) uses recorded transitions for these action changes. A measured turn, brake or relaunch stays with its actual controller prefix. The [JP validation](../instrumentation/fast-reset/bidirectional_verify.py) tries the finish controls even on misses. Matching the comparison fields alone never certifies a pickup.

## Work backward from an actual pickup

The [assisted reference](incoming1510.md) uses corrected yaw −14216 and an initial airborne age of 12. The [separate regression test](../instrumentation/fast-reset/timer_reference.py) matched both presets, relaunched on updates 0 and +3, broke the box on +62, found its child on +71 and collected it on +174. The unchanged comparison missed both checkpoints and the box. The assisted state never enters the forward archive.

| Moment | Floor | X, Y, Z | Speed | Facing and stored yaw | Stored slide X, Z |
|---|---:|---|---:|---:|---|
| Fresh landing | 1510 | 993.000122, −2369.000244, −5614.000488 | +307.640472 | −14216 | −301.067413, +63.254082 |
| First movement, stick (9, 60) | 1653 underneath | 919.082275, −2369.000244, −5597.662109 | +306.167755 | −14480 | −98.331429, +18.191551 |

These are two particular successful comparison points. Different entries can work. Coordinates use 0.001 horizontal and vertical tolerances, speed uses 0.00001, and the additional slide conditions are exact. The displayed inputs depend on the camera. The full game replay still matters.

[The seven linked T11 cuboids](twin-cuboids.md) describe a sufficient set around the two relaunches. Of 39,996 incoming X/Z pairs that give both resets, 50 match the later comparison points exactly in the calculator.

[The last quarter before landing](twin1510.md) separates the descent from above and the case where Mario approaches from beneath the road. It also explains why a speed comparison alone can miss the obstruction.

### How much speed would an earlier airborne start need?

[Rocq](../proofs/FreshAir.v) and the calculator agree on the following inverse results for a final speed of at least +307.640472412109375. Each row optimizes speed alone over the ordinary JP airborne calculation. The adjacent smaller binary32 input tops out at +307.64044189453125 in each case.

| Air updates | Exact minimum start | Maximum end from the sample-524 crossing |
|---:|---:|---:|
| 25 | +303.890625 | +122.22843170166016 |
| 30 | +303.140655517578125 | +122.97843933105469 |

The proof assumes the [ordinary speed path](../proofs/AirMaximum.v). Each incoming speed is finite and in [36, 512], with the JP angle table, normalized stick magnitude in [0, 1] and the speed and turn equations of [RorySteering.tick](../proofs/RorySteering.v). These minima have speed witnesses, without a required yaw, position, time remaining in the action or realizable stick sequence. They do not establish a global T11 minimum.

For each of 1–30 future air updates the calculator reverses the rounded speed operations, checks the next timer expiry against actual height above the floor, then screens facing at up to 513 units per ordinary update and checks stored yaw. Later floor heights and action changes need replay. Thirty is a search horizon. On the next update after the timer reaches 30, the game can keep sliding if Mario is no more than 500 above the floor. A relaunch begins a separate flight.

Of 1,218 inherited-A airborne observations in the speed domain, 1,217 passed the next timer check. The fastest was +274.229401. None passed even the 30-movement speed test for this landing. The fixed rail crossing at 524 has +118.478394. Its [best fresh landing](../instrumentation/fast-reset/early_fresh.md) is only 1.643799 below the 25-update speed ceiling. The trial at +120.584633 landed 198.212 horizontal units from the reference. The [closest fresh landing](../instrumentation/fast-reset/timer_lip.py) in the separate search missed by 127.692 at +112.987419. Of 5,199 distinct requested flight schedules, 2,619 reached the local test area. None of 15,714 first movements there relaunched. All 65,536 raw sticks on each of three selected arrivals with A held alone also stayed grounded. The earlier right-pillar position within 1/1024 of the goal has already spent grounded slide movements.

### Can the faster floor 982 return switch actions locally?

[FreshSlide.v](../proofs/FreshSlide.v) checks the generated JP and US downhill test, the automatic action selection and the two final clock stores in the action setter. At the measured floor angle −24864 the signed eligible facings are −32768 through −8481 and +24289 through +32767. The minimum change from +15626 is **8,663 units (47.59°)** just to qualify. The final stores preserve the chosen action, speed, facing and slide components. Earlier parts of the action can change them. The proof does not assert that the camera lets Mario start the action.

On both [fast crossings](../instrumentation/fast-reset/fresh_slide.md), facing +31702 on 1511 qualifies. Plan 6828 carries only −32.244 in X and +312.625 in Z there. A poll later he is going east on 1510. Removing the first-person restriction at that point would select stomach slide.

The [calculator extension](../instrumentation/fast-reset/late_entry.cpp) also grants an immediate automatic slide wherever the facing would permit one in the 402,571-row deceleration archive. It keeps completed ground movements at speed magnitude ≥300 near the target, applies the next pre-action corrections, and tests neutral plus 128 relative angles at four magnitudes. It reconstructs the signed velocity from deceleration and uses the very slippery floor calculation and four static ground quarters. These are sampled intended inputs with the camera restriction relaxed. Shared visits count again. They do not establish controller access.

| Floor | Visits | Eligible facing | First movements tested | Left ground |
|---|---:|---:|---:|---:|
| 1507 | 67,705 | 59,999 | 30,779,487 | 0 |
| 1508 | 57,734 | 44,498 | 22,827,474 | 0 |
| 1509 | 71,864 | 2,360 | 1,210,680 | 0 |
| 1510 | 8,503 | 0 | 0 | — |
| 1511 | 22,061 | 18,887 | 9,689,031 | 0 |

None of the 64,506,672 simulated movements obtained the 903 → 1034 or 903 → 1038 pair. **Only 1507 supplied positive speed with eligible facing.** All 5,893 such visits came from 1189 at −5792. The fastest had +300.313934. Even the westernmost quarter in that subset ended at X 1693.771. On three [JP approaches](../instrumentation/fast-reset/late_entry.py), 810 menu trials and 12,288 held-input trials kept both first-person indicators and left the observed motion unchanged.

## What was replayed

The detailed archive uses the original 56 baseline routes plus 23 inherited-A histories. The 896 optional older 3626 sweep histories are separate. Each action alternative is attached to one route and one time. Counts can share a landing or a repeated starting state.

| A history | Routes | Alternatives | Logged updates | Reset observations | Finish attempts | Pickup |
|---|---:|---:|---:|---:|---:|---:|
| Inherited | 51 | 1,380 | 10,243 | 124 | 310 | 0 |
| Released | 28 | 510 | 5,314 | 0 | 186 | 0 |

The 155 inherited-A first movements within 300 horizontal and 100 vertical units of the goal came from five fresh arrivals, each with its original input and 30 alternatives. None started at speed magnitude 300 or higher. No logged action produced the first-quarter T11 pair. The validator used 16 near-miss histories with 31 input tests each, including runs that left the course. Another 124 trials checked four known controller transitions. Seven matches were to those controls alone. Neither comparison preset matched a controller history.

**Research decision.** Set aside additional steering tweaks to the fixed 524 flight and simple camera-clear attempts on these 982 returns. For this particular double reset, prioritize generating a new pre-landing state with both a fast westward vector and a fresh action. A launch with at least +303.140655517578125 is a useful screen for an uninterrupted positive flight of up to 30 updates to this benchmark. Keep earlier wall corrections, negative-speed movement, different landings and lower-cost finishes separate.

## Reproduce from the workspace

Use the existing JP runtime, movie, mesh and archived inputs. The timer reference command alone uses the assisted fixture.

~~~powershell
$p = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press'
$f = "$p/instrumentation/fast-reset"
$jp = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$m = 'build/pss-tyler/into1044/fast44.m64'
$o = 'build/pss-tyler/bidirectional/timers'
& $jp -B "$f/late_entry.py" $m
& $jp -B "$f/timer_lip.py" $m 5200 "$p/build/timer_lip.json"
& $jp -B "$f/timer_routes.py" $m --lip "$p/build/timer_lip.json" --out "$o/forward.json"
python -B "$p/docs/bidirectional.py" --timers --only-search --ticks 4 --turns 0 --forward "$o/forward.json" --out $o
& $jp -B "$f/bidirectional_verify.py" $m --forward "$o/forward.json" --candidates "$o/candidates.json" --out "$o/verification.json"
& $jp -B "$f/timer_reference.py" "$o/search.json"
python -B "$p/docs/bidirectional.py" --timers --report --forward "$o/forward.json" --out $o
node "$p/docs/check-bidirectional.cjs" "$o/index.html"
~~~

In Ubuntu-24.04 from the workspace, omit `--all` to isolate the positive 1507 group.

~~~bash
p=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press
g++ -std=c++17 -O3 -ffp-contract=off -Ireference-sm64-decomp/include "$p/instrumentation/fast-reset/late_entry.cpp" -o "$p/build/late_entry"
cd build/pss-tyler/corner-study
"../../../$p/build/late_entry" --all
~~~

The PSS pipeline in Ubuntu passed with all 125 modules linked, no proof holes and only the permitted foundations for the three checks. Run from the PSS project directory.

~~~bash
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.FreshSlide fresh_slide_checked PSS.Proofs.FreshAir fresh_air_checked
~~~
