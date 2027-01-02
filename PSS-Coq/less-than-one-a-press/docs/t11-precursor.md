# Can a sliding Mario arrive at the freefall switch?

**No box remains after six earlier airborne slide movements.** This is the second half of the [1033 midair calculation](t11-midair.md). The first half allows Mario to be at the right place over the death plane when the timer expires. Here he has to get there at speed, having just finished an airborne slide movement. He can still turn during that slide.

The [calculator](../instrumentation/fast-reset/t11_precursor.cpp) starts from the positions **before** the two body probes of the transfer update. Those probes are already counted in the freefall calculation. On the slide side, each earlier movement can turn the facing up to 513 angle units and change positive forward speed by −2.86 to +0.16. The final slide movement already has the transfer heading. The two components of travel may even use different values in the interval when we reverse the geometry. This overestimates how much Mario can steer.

| Preceding slide movements examined when the last box vanishes | First 61 velocities | Additional 137 velocities | Remaining rows |
| --- | ---: | ---: | ---: |
| Before the check | | | 3,108 |
| 1 | 556 | 1,268 | 1,284 |
| 2 | 173 | 313 | 798 |
| 3 | 76 | 205 | 517 |
| 4 | 140 | 268 | 109 |
| 5 | 43 | 49 | 17 |
| 6 | 6 | 11 | **0** |

The [results by timing](../instrumentation/fast-reset/t11-precursor.csv) give velocity, freefall duration, landing quarter, starting depth of the landing band and number of distinct boxes passed to the slide check. A row disappears only when every permitted history and every box in the row has disappeared. A later disappearance does not imply a closer controller attempt.

## Keeping the earlier rebound in the calculation

The [clock analysis](t11-midair-clock.md) gives 198 possible vertical speeds. A single speed can come from different histories. For example, reaching terminal descent can mean that Mario never bounced or that he bounced long ago. The calculator enumerates rebound time, elapsed movements since the rebound and the optional A release while rising. It keeps histories with different recent bounce timings separate. Within a timing it grants the entire velocity range at each previous movement and only requires the floor checks that even the youngest compatible timer would have encountered.

One completed slide movement has four quarters unless it is the first rebound. For a rebound we require a sufficiently flat support tile at the same position, allow a snap up to 79.02 and try landing on each of the four quarters. Otherwise the four corrected quarters must remain airborne. If the previous timer check already exceeded 30, the ground had to be close enough to avoid an earlier switch. We grant any plausible nearby floor for that earlier check even if another surface could have taken precedence. Every reverse movement also accounts for the two body pushes before steering.

The last 17 rows all required a rising transfer. Their vertical speeds were +9.5, +13.5 and +17.5 for the first group or +5.375 and +9.375 for the second. They required 12, 13, 14 or 16 freefall movements.

[Reversing one more movement](../instrumentation/fast-reset/t11-lastsix.txt) explains the last 17 failures.

* Fourteen rows would need P above 10550 within the first two quarters of reversing that movement.
* Two rows at +17.5 require a rebound there, but no sufficiently flat tile overlaps the required location.
* The other row, +5.375 with 12 freefall movements, lands in quarter two with a 14–50 depth. It allows two different histories. Five slide movements after a rebound would need support where none is available. Two movements after a rebound would require P at least 10570.703125 after reversing the sixth movement and its body probes. Either way that row disappears.

The trace has 18 lines because of that last ambiguity. The bounce index counts full slide movements between the rebound and the switch. The age is the youngest allowed at the switch. The reverse quarter count starts at the end of the sixth earlier movement.

## Why a more distant approach cannot rescue these rows

At the required angle Mario is moving west and slightly toward positive Z. We keep track of that direction with **P = 2X − Z**. Going backward, Mario would usually need larger X and more negative Z. An earlier wall can change this. That is why the calculation covers every possible ordered set of wall pushes within a probe.

* For the switch and nine earlier movement boundaries, the feet and wall probes stay inside the tested height band. We allow the entire rise from a +37.5 rebound, a 79.02 floor snap, and as many as 39 complete earlier movements at terminal descent. The wall probes span Y −3200 to +3500. Live support tiles are checked in the wider band −3700 to +3500.
* Every nonempty wall query in this band ends at P ≤ 10550. All relevant live support tiles have P ≤ 10015. The last ground quarter may move as much as 130 units per horizontal component, including allowances for its preceding pushes and for truncation. This gives at most 390 extra P after a body correction.
* To bound the prior 30 slide movements we charge each quarter using the same angle and speed for both components. The calculation checks every sine bin at the allowable turning distance, both speed endpoints, every possible suffix back to the latest wall push, and the effect of omitting up to three quarters once on a rebound. Even the weakest full approach from the launch costs more than 1,299 P, exceeding 390. Any shorter portion since the latest wall correction still costs positive P.
* If the slide began more than 30 movements earlier, there was a prior expired-timer poll that still had to see a nearby floor. That poll anchors the same argument. For the most recent nine movements every single quarter has positive cost, so the 10550 limit holds between movement boundaries too. Earlier corrected positions are explicitly kept when the wall query permits them.

This is a conditional spatial bound on the uninterrupted slide. It assumes normal gravity and a zero-vertical-speed takeoff, at most one first rebound, no timer wrap and no outside change to position, action or velocity. The calculation grants an arbitrary ground heading and uses the high positive speed branch for the last movements. The pre-step speed bounds and 130-per-component launch allowance must hold. As with the freefall calculation, ceilings, aborted quarters and dynamic collision corrections require separate treatment.

## Checking the implementation

The [summary](../instrumentation/fast-reset/t11-precursor.txt) includes two positive controls. Reversing the archived upper arch approach six movements from sample 2133 still contains its recorded sample 2127. Reversing the archived wall 779 and floor 1585 rebound from sample 2084 contains sample 2083. The controls use recorded coordinates only in the calculator. They do not supply Mario with a new game state or demonstrate access to the 1033 patch.

Run `bash pipeline/check-t11-midair.sh` from the PSS proof project. The separate Python check verifies the clock inventory, coverage of every generated timing and the correspondence between the freefall and slide tables. It does not independently verify the C++ geometry.

For this investigation we ran the component calculations separately, then ran the combined script with `--check-tables project` against those completed tables in `build/t11-midair/project`. Both calculators rebuilt, the final 17 cases reproduced, the per-duration counts matched both summaries and all 14,696 incoming boxes passed the independent vertical check. This follow-up reused the earlier tables. For a cold calculation omit the flag. Once it finishes, `--check-tables` alone checks the outputs in the default directory.
