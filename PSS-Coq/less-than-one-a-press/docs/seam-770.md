# Can the uphill slide turn into freefall before wall 784?

**Neither controller line takes off.** Mario can climb from the broken box to the right spot in two different actions. Wall 770 ends here, but the road underneath him continues. The ordinary way out of the stomach slide needs the road to drop by more than 100 units in a single quarter-step. The [new proof](../proofs/Seam770.v) rules that out on the straight and across this seam under the conditions below.

## What happens on the controller

The [JP game-model replay](../instrumentation/fast-reset/seam770.py) starts with Kieran’s opening and the existing setup outside PSS. From level entry it uses controller inputs only. The rollout breaks the yellow box on 4245. Its own star stays active during the climb. The two baseline runs keep A held. The comparisons also allow releasing A once. No branch presses it again.

| Event | Butt slide | Stomach slide |
| --- | ---: | ---: |
| First uphill sliding sample | 4458 | 4459 |
| Last sample against wall 770 alone | 6379 | 6384 |
| First contact with 784 | 6380 | 6385 |
| First recorded position where the next quarter could reach 982 **if already in freefall** | 6381 | 6386 |

At the crossing the four ground quarters touch 770, 784, 784, 784. Mario goes from Y −4034.189 to −4033.872. His feet stay on the ground and his vertical velocity stays zero. The [trace](../instrumentation/fast-reset/seam770_trace.csv) includes both approaches and the box and star events.

| Changes made from the two replays | Trials | Result |
| --- | ---: | --- |
| Vary B, Z, C-up and whether A stays held at every poll from the start of each slide until the crossing | 57,720 | Same observed motion and action as the corresponding baseline |
| Every raw stick pair on the last 770 poll and the crossing poll, independently | 262,144 | All stay on 1410 or 1389, respectively |
| Four consecutive polls with different button timings, A release timings and twelve stick choices around the seam | 27,072 | Both slides stay grounded throughout |
| Hold or repeatedly tap the buttons over 197 updates, keeping the original sticks | 96 | All 48 runs per line stay grounded and finish at the same position as their baseline |
| Reverse the stick from (−70, 0) to (70, 0) at the crossing, including all pairs of the eight button masks and three A histories | 384 | Both slides finish on 1389 with zero clearance |

The long comparisons start from sample 6203 on the butt slide and 6208 on the stomach slide. Both start near Z −1248, more than 530 units short of the bend. They cover the full distance allowed for the +30 arc below. These counts describe separate checks, some of which overlap. A single-poll test always starts from that poll’s original history. The checks do not cover all combinations of inputs across the climb.

## Why the buttons do so little here

On this dry part of the slide, the slippery floor sets `INPUT_ABOVE_SLIDE`. The [moving actions](../../../../reference-sm64-decomp/src/game/mario_actions_moving.c) then have three relevant restrictions.

* The stomach slide checks for A or B to roll out only when the flag is clear. Sliding off a sufficiently large drop would give freefall directly.
* The butt slide needs a fresh A press to jump. Sliding off a drop would give airborne butt slide, which lacks the immediate ledge check.
* Slowing down on this slope does not trigger the normal slide stop. A slippery wall hit reflects the slide velocity. It does not give the ordinary ground bonk.

The [ground step](../../../../reference-sm64-decomp/src/game/mario_step.c) also treats a missing floor as a wall stop. Finding a hole in one floor test alone would not give freefall. See [the previous action and ledge checks](rail-783.md) for the generated-code evidence. The action explanation is a source reading supported by the replays. The new theorem concerns the floor tests and flight bounds.

## What Rocq excludes

[Seam770](../proofs/Seam770.v) checks both the Japanese and US collision data. X and Z here are the integer floor queries after wall correction. The straight adds **5,978,412** cells to the 79,135 cells of the [earlier bend proof](../proofs/RailApproach.v).

| Region | X | Z |
| --- | --- | --- |
| Straight | −6868 to −5846 | −1777 to 4066 |
| East side of the bend | −5940 to −5846 | −2610 to −1778 |

**No ordinary takeoff through a ground drop.** Start in the road height band. Allow up to 600 integer cells uphill or 878 downhill in one quarter, with the next query in either region. The theorem exhibits an accepted floor and constrains every accepted static floor of at least its priority. The result is slippery, remains in the road band and fails the strict 100-unit drop test in binary32. The bound can be reused on the following quarter. It assumes the game uses the checked static faces and priority. It does not prove every input stays in these rectangles or model the entire engine.

**No level or descending shortcut from the straight.** Even if an action allowed freefall without a drop, the highest possible feet on the straight under the proven bound are at Y −4034.086. The nearby 982 probe at X ≤ −5744, at least one integer cell downhill of the corrected road query, requires road Z ≤ −1779. The bend road there is at least Y −4034.016. Mario would already be at least 0.070 below it. Steering and more horizontal speed cannot repair that height difference on their own.

**An earlier launch with lift has a limited reach.** Use integer upward velocity, ordinary gravity of four per update with terminal velocity −75, up to eight cells of net uphill progress per quarter, and two extra units each of height and travel. If the feet clear the bend road, the following are necessary limits. The starting Z values are for a destination at Z −1780.

| Initial upward velocity | Maximum net uphill Z distance under this bound | Must start at Z at most |
| --- | ---: | ---: |
| 0 to +20 | 306 | −1474 |
| 0 to +25 | 386 | −1394 |
| 0 to +30 | 466 | −1314 |

This permits arbitrary horizontal steering within that distance budget. It explains why the opening jump kick cannot simply be extended to reach the bend. On sample 4457 the butt-slide line is still at Z +4009.302. The target is nearly 5,790 units farther uphill. The [stair punch that retains +26](return-freefall.md) takes place outside these road rectangles. To use that idea here we would need a new way to store or regain height much closer to 784. A second lift, a higher starting surface or a different gravity schedule would need a separate argument.

## What a different action would need to do

The [calculator](../instrumentation/fast-reset/seam770.cpp) separates the geometry from the controller question. It keeps the recorded position, facing and speed. It **assumes** freefall and tries 4,096 full-stick direction bins at each of 114 positions with vertical velocities 0, −1, −2 and −4. It requires a lower hit on 784 without an upper hit, a qualifying push, clearance above 1389, a ledge probe onto 982 and floor 982 beneath the projected end of the climb.

Across both [sets of results](../instrumentation/fast-reset/seam770_quarters.csv), no starting point up to and including the crossing passed. The next 21 recorded points per line have directions at 0 and −1. None passed at −2 or −4. At 6386 on the stomach slide, 1,173 bins work at −1, with just 0.005859375 of clearance. At 6400 that rises to 0.134033.

The two-stick reversal is a second, distinct test. From the last 770 position the measured directions relative to the original facing are +16384 then −16496. The second differs from a perfect reversal by 112 units. Hold the original facing, assume freefall steering, and vary the initial vertical velocity from 0 to +4 in steps of 1/256. The calculator follows four rising quarters, subtracts four from vertical velocity, then tries to grab on quarter five. Both positions pass at the same 552 grid values, **+1.56640625 through +3.71875**. At +2 there is 0.542725 of clearance. At +4 Mario is too high for the ledge to be more than 100 above his feet. These are sampled results for one direction pair. The model assumes overhead clearance and does not simulate the camera, the complete climb or the subsequent charge.

On the real input sequence, the same stick reversal keeps Mario sliding and takes him away from the wall. **No source of that lift and freefall has been demonstrated here.** I would set aside further stick tuning on these two slides. The useful next question is whether a different floor or a forced action can interrupt the slide near the bend, especially in the part of the bend west of X −5940 outside this proof. A grab would still leave the charge and the return to the exposed star to demonstrate.

## Reproduce

Use the [existing JP replay environment](uphill.md#reproduce) in PowerShell from the PSS project directory.

```powershell
$py = '../../SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
& $py -B instrumentation/fast-reset/seam770.py ../../../build/pss-tyler/into1044/fast44.m64 --buttons --sequence --grid --reversal --extended
```

Run the calculator in Ubuntu-24.04. The reversal and backward height checks go to standard error. The latter also prints the first passing travel intervals at two target cells, ignoring intervening collisions.

```bash
g++ -std=c++17 -O2 -ffp-contract=off -I../../../reference-sm64-decomp/include \
  instrumentation/fast-reset/seam770.cpp -o build/seam770
project="$PWD"
(cd ../../../build/pss-tyler/corner-study && \
  "$project/build/seam770" "$project/instrumentation/fast-reset/seam770_trace.csv") > build/seam770.csv
diff -u instrumentation/fast-reset/seam770_quarters.csv build/seam770.csv
```

Run the project pipeline in Ubuntu with the existing memory cap. The first build and the first project-wide assumption check exhausted memory with different garbage collection settings. The commands below keep the cap and change how OCaml allocates and reclaims memory.

```bash
OCAMLRUNPARAM=o=18 bash pipeline/build.sh audit-build AUDIT_VO_TARGETS=proofs/MainTheorem.vo
OCAMLRUNPARAM=o=27,i=2097152 bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 \
  PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.RailApproach rail_approach_checked \
  PSS.Proofs.Seam770 seam770_checked
```

The selected audit passed on Coq 8.16.1 and CompCert 3.15. All 196 modules were in the main theorem’s import closure. The main theorem used six allowed foundations. The two local theorems each used four. This checks the proof boundary and integration. It does not certify an entire playthrough.
