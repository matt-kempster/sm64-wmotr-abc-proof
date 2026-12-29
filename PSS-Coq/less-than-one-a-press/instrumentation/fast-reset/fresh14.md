# Can a fresh timer reset feed one of the fourteen rebounds?

**The ordinary fresh takeoff fails for every one of the 4,353 supplied continuations back to 1541.** The failure happens before Mario gets his new upward velocity. He would need to leave the road in a direction that disagrees with the first few airborne movements, or launch where there is no suitable edge.

A rebound and a fresh launch do different things. On all fourteen triangles the normal is flat enough that a descending airborne butt slide with its first bounce available usually rebounds. To land in grounded butt slide on one of them Mario must have used that bounce already. Leaving the floor on the next grounded sliding update would then start a new air timer and restore the bounce. The [calculator](fresh14.cpp) checks what that could accomplish, granting the initial landing.

## Working backward from every successful continuation in the grid

The [continuation calculator](back14.cpp) produced 4,353 flights with geometric overlap at the box. Several steering choices used the same rebound state. I checked the 4,225 distinct states, including both signs of yaw and all four possible landing quarters. The table counts a state whenever any quarter survives the test.

| Rebound floor | Distinct states | Possible drop over 100 | Also has a nearby support | Support allows movement toward decreasing Z |
|---|---:|---:|---:|---:|
| 1601 | 389 | 71 | 0 | 0 |
| 1602 | 332 | 241 | 7 | 0 |
| 1606 | 3,504 | 2,692 | 753 | 0 |
| Total | 4,225 | 3,004 | 760 | 0 |

For the last 760, the only supports are on the wrong side of the drop. Getting off the road would require Mario to increase Z on the last ground quarter **before** wall pushes. By the time he reaches the rebound he is moving toward decreasing Z. Is there enough steering time to make the turn?

The calculator lets the facing change by up to 512 units on each of the one to three air movements. It then grants **another 8,192 yaw units (45°)** of difference between the slide velocity and the facing as Mario leaves the ground. For all 760 states, every resulting trigonometric bin still points toward decreasing Z. The check wraps the angle through the signed boundary. At the last supported position, I allow 130 intended units per axis in either direction, and undo both ground wall passes independently of the heading.

This is a finite calculator result. A source that gives more than 45° of velocity and facing separation, a different starting vertical speed, a canceled quarter or a different continuation needs a separate test. The bounds below apply to this check too. On a third air movement the vertical speed is −8.

## Neighborhoods around the three examples

The [continuation search](back14.cpp) produced examples on 1601, 1602 and 1606. I tested whole neighborhoods of three examples, varying the rebound quarter from one to four.

| Rebound floor | Air update | X | Z | Incoming speed | Incoming yaw | Surviving quarters |
|---|---:|---:|---:|---:|---:|---:|
| 1601 | 1 | 4867…4887 | 5772…5792 | 298…301 | −31500…−31400 | 0 |
| 1602 | 2 | 4445…4465 | 6145…6165 | 314…317 | −31680…−31580 | 0 |
| 1606 | 2 | 4319…4339 | 6067…6087 | 320…323 | −32424…−32324 | 0 |

* **1601.** Reversing the first airborne movement puts Mario back over 1601 itself. Leaving the road needs a gap greater than 100. The widest gap in the four quarter cases is under 20. This remains true when allowing the game to choose any applicable static wall push.
* **1602 and 1606.** Very low positions could have the death plane beneath Mario. At those heights, reversing the two final ground wall checks and allowing 130 units of intended travel on each axis still finds no matching support for the previous ground quarter. It would be inconsistent to use a low Y to get off the road and a higher Y for the preceding ground contact. Checking those heights together matters.

The reverse calculation splits each 20-by-20 region into closed five-unit tiles and also checks a single six-unit square at each center. It includes every projected integer contact cell on the named floor. The height before snapping is allowed from 79.02 below that floor through 0.01 above it. The new air action begins at vertical speed zero, then uses −4 on update two. Each earlier air movement allows 512 units of turn and speed from 0.16 less to 2.86 more. The [inverse wall queries](pin_turn_geometry.cpp) include simultaneous corrections and no push. Each reversed airborne quarter has 0.002 position margin. The calculator tests the selected floor under the departure at every possible truncated X, Y and Z, then grants a unit of vertical tolerance on the previous support. It assumes ordinary completed quarters, no canceled motion, no impulse or other angle reset and a grounded launch whose last supported Y agrees with the floor. These are calculator exclusions for the stated neighborhoods. Other positions on those faces remain open.

## What if Mario lands on an elevated floor first and launches again?

I also used the [static edge survey](relaunch_mesh.cpp) at density 2. Each supplied point passed the start and ceiling checks. Incoming velocity was aligned with facing. I tried speeds 282, 286, 291, 300, 310, 330, 350 and 376, all 256 headings spaced by 256 yaw units, and a full-strength first slide stick along stored slide yaw.

Across **4,425,728** trials, 776,523 left the ground immediately with at least +281.3526. All fourteen floors allowed a departure. Every departure went out over a death plane. In 50,346 cases the additional local descent test could reach the supplied start from a single neutral airborne update with a spent bounce. That test grants its own starting position and velocity.

For the next eight air updates I tried five constant full-strength directions relative to facing, −16384, −8192, 0, +8192 and +16384. There were 8,000 first rebounds. Each was compared with the [earlier inverse landing ranges](pin_feed_inverse.md), including timing, floor, position, speed and remaining turn. I also checked launches that could transfer to freefall without a rebound.

| Launch floor | After a rebound, stay in slide | After a rebound, transfer to freefall | Transfer without rebounding |
|---|---:|---:|---:|
| 1597 | 38 | 84 | 24 |
| 1599 | 15 | 17 | 0 |
| 1601 | 30 | 23 | 0 |
| Other eleven combined | 0 | 0 | 0 |

These counts are **unresolved interval comparisons**. None is a flight to 1541. The first two columns count launch and steering trials. The last counts launches. The same start can occur more than once. The calculation removes forced second landings and propagates a broad box of possible positions, intersecting the initial and final speed and heading limits at every update. On the transfer branch it even allows sideways movement before the switch. Keeping every possible wall correction can make those boxes very loose.

The aligned survivors all rebounded on 1597. A typical one left 1599 toward the east at yaw +27157, then bounced on 1597 facing +26645. The flight still needs to turn west. The three demonstrated continuations use different rebound positions and headings. A first airborne update over a death plane is also no assurance of sustained control.

## Tightening the remaining launches

The [combined report](../../docs/rebound14.md) uses the `tight` run. The default run above is useful for measuring how much the earlier screen missed.

* Check forward speed and yaw together. For each angular weight w the calculator bounds the stick contribution by the length of (1.5, w), with 0.00301 speed and 1.01 yaw units of slack per update. Intersect the forward and backward speed intervals in each heading bin. The [proof](../../proofs/Rebound14.v) separately certifies the two bounds using weight 7/8 with slightly looser constants.
* Try every remaining time for transfer to freefall. Only the earlier slide movements can turn. Recheck timer clearance at the body position, reject compulsory intervening landings, then intersect the forward position intervals with the reverse wall calculation from the landing. Boxes too large for the integer-cell test are kept.
* At each quarter allow the best possible velocity toward the landing, even if that requires incompatible choices on different quarters. Comparing the resulting sums with the target rectangle gives a necessary net push in X and in 16 projected directions. A zero bound leaves the route undecided. The counts below are for the same density-2 trial grid.

| Screen | Rebound then slide | Rebound then freefall | Freefall without rebound |
|---|---:|---:|---:|
| Original | 83 | 124 | 24 |
| Coupled speed and turn (`joint`) | 28 | 51 | 24 |
| Also reverse walls (`both`) | 27 | 51 | 24 |
| Also check floor, clock and transfer timing (`tight`) | 24 | 48 | 24 |
| No required net correction detected | 0 | 1 | 6 |

The `fine` mode further subdivides wall queries around possible contacts. It gave the same surviving counts as `tight` on this grid. In all modes the inputs are ideal relative controls. The first three columns count different kinds of comparison and can overlap.

[Entry1597](entry1597.cpp) replays the seven `unforced` starts. For each one it tests a supplied spent-bounce descent, then also starts at an earlier supplied bounce on a selected floor. A straight full-strength movement after that bounce gives the desired entry on the first quarter in all seven cases, for each rebound age 1 through 19. The earlier air trajectory is not implied. The `crest` pass checks ordinary departures one to six air movements before these seven specific first-quarter positions, with the same assumptions as above. The signed-yaw check is applied only where support survives.

[Prior1597](prior1597.cpp) considers a broader question. Where could the spent bounce before the grounded entry have happened? It allows 19 rebound-speed cases including the capped one, 0–165 complete movements after the bounce, and four contact quarters. The first movement can still be rising. The last 37 movements of the longest cases already miss, and the retained suffix has identical velocity and timer tests for later cases. The earlier [height and duration screen](pin_feed_inverse.md) explains the cutoff. Intermediate positions must allow an airborne quarter above some selected floor. Large boxes are retained. Possible floor counts can overlap.

The separate freefall check in Entry1597 tries two successive constant full-strength air steering angles, spaced by 1024 and 512 yaw units, switching after 0–30 movements. Upon transfer it tries five full-strength directions from 13312 through 19456 in steps of 1536 for up to 17 movements. It stops on earlier landings, wall knockback, ceiling conflicts or a drop below the landing. It doesn't model new actions, ledge grabs or object interactions. It doesn't test every possible control sequence.

## Reproduction

Use the existing PSS mesh and the two calculator logs generated by the [wide and extended runs](pin_feed_inverse.md). In Ubuntu-24.04 from the PSS proof directory, run

```bash
p=$PWD/build
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/fresh14.cpp -o "$p/fresh14"
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/back14.cpp -o "$p/back14"
cd ../../../build/pss-tyler/corner-study
"$p/back14" all > "$p/back14all.log"
"$p/fresh14" "$p/back14all.log"
"$p/pin_feed_inverse" wide > "$p/pin_feed_inverse_wide.log"
"$p/pin_feed_inverse" extended > "$p/pin_feed_inverse_extended.log"
"$p/fresh14" "$p/pin_feed_inverse_wide.log" "$p/pin_feed_inverse_extended.log" 2
"$p/fresh14" "$p/pin_feed_inverse_wide.log" "$p/pin_feed_inverse_extended.log" 2 tight > "$p/fresh14tight2.log"
cd "$p/.."
for job in entry1597 prior1597; do
  g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include "instrumentation/fast-reset/$job.cpp" -o "$p/$job"
done
cd ../../../build/pss-tyler/corner-study
"$p/entry1597" "$p/fresh14tight2.log" > "$p/entry1597.log"
"$p/prior1597" "$p/fresh14tight2.log"
"$p/fresh14" "$p/entry1597.log" crest
```

In the all-contacts run, each `family` line groups by floor, air age and yaw sign. The first four numbers count distinct states, in the same order as the first table, then the four counts repeat with duplicate inputs included. The two masks on `residual` lines record the quarters with a matching support before and after the direction check, with bit zero for quarter one. The neighborhood rows print the gap and surviving tile counts. In the forward table, `suffixA`, `suffixT` and `suffixN` give the three unresolved columns above.
