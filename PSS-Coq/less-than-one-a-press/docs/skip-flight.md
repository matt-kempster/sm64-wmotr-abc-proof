# Skipping Rory’s pin by changing the airborne action

Can Mario get to the box by giving up the airborne butt slide for freefall? The four ordinary bypass launches below run out of distance even with **instant control of direction**. The fast charge against the arch is a separate question. The earlier controller records are the starting data here. All new calculations use the offline calculator and Rocq.

## A speed test that works for both actions

Give Mario a generous goal. His X only has to get to −6000 or farther west, his Z to 5400 or farther downhill, and his Y to −4587 or higher. That still leaves room to miss the box by hundreds of units. Give him another 500 units of help in each horizontal direction. Any collision pushes, partial-step corrections outside the velocity sum and accumulated position rounding have to fit that allowance.

The first two speed columns are **strict lower bounds** checked in [SkipFlight](../proofs/SkipFlight.v). Each row starts just after the specified sample. The clock counts subsequent updates. We round the starting coordinates in Mario’s favor. The 1040 and 1021 rows describe different continuations.

| Recorded state | Recorded speed | Must exceed without a rebound | Must exceed with up to one rebound | Updates available, zero or one rebound | Updates needed at recorded speed |
| --- | ---: | ---: | ---: | ---: | ---: |
| [1220, sample 521](../instrumentation/fast-reset/carry544.md) | +118.555 | 211.10 | 134.03 | 47 or 72 | ≥81 |
| Past rail 894, sample 524 | +118.478 | 217.40 | 140.27 | 47 or 71 | ≥83 |
| After 1040, sample 546 | +120.973 | 272.46 | 172.66 | 44 or 68 | ≥94 |
| [After 1021, sample 565](../instrumentation/fast-reset/height1021.md) | +88.830 | 300.54 | 182.43 | 39 or 63 | ≥120 |

The update counts on the right come from the [calculator](skip_flight.py). If you kept the speed on the 524 line, even the rebound calculation would need at least 834 more units in its vertical budget. On 1021 it would need at least 4,233. A small extra lift near 1481 would buy steering time, but it could not make this direct flight long enough.

**Why switching earlier costs so much.** The ordinary butt-slide rebound can start at up to +37.5 vertical speed. Freefall that lands before this rebound ends the flight. If the switch comes after the rebound we let Mario keep its entire benefit. Releasing inherited A can shorten the real rebound. The bounds allow both A histories and the more favorable height throughout.

[Drift](../proofs/Drift.v) checks the high-positive forward-speed calculation for freefall and the generated JP and US direction tables. At normalized stick magnitude up to one, each modeled fast update gains at most 0.16 and freefall side drift is at most 10. The side drift is perpendicular to facing. In particular, adding 10 sideways to 100 forward gives about 100.50 of travel, even if the stick could supply both at once. The proof allows both maxima together, switches between the two actions in any order and a fresh facing on every update. The real freefall action keeps its facing in ordinary flight.

**Scope.** The speed calculation uses the ordinary high positive branch from 36 through 512. The path model also admits any slower output of magnitude at most 40, with at most 10 sideways. It grants any fraction of each step from zero to one. The vertical model grants a start from rest, normal gravity to −75, up to 80 units at each ending query, and the stated optional rebound. These are local source checks and conditional mathematical results. They do not establish execution from the level entrance. A larger correction, extra upward velocity, a restart on the ground or a different action calls for another calculation.

## How long would the fast arch flight have to keep turning?

The left-post charge is fast. On the [recorded B release](../instrumentation/fast-reset/rory-arch.md), Mario leaves at +273.629425, facing −24602. His X is 1429.005 and Z is −1694.741. That leaves him **266 units worse off** than the generous starting line X + Z = 0 used below.

The trouble is the first part of the turn. Mario spends speed going west before he can start gaining Z. In the first 30 updates, every allowed heading has a negative sum of its X and Z components. Even if his forward speed falls as quickly as the ordinary air update allows, he travels too far west. Ordinary freefall keeps the facing that Mario had at the switch. Side drift alone cannot bring him back in time.

Give Mario a target extending west to X −6800 and starting at Z 5400. At that target X + Z must be at least −1400. The last column gives the minimum correction beyond the sum of the full intended movement vectors. It can include wall pushes, movement lost to partial updates, rounding and other position corrections. If a wall changes the heading it can instead take the whole flight outside the model.

| Initial speed range | Last update allowed to turn | Required correction to X + Z |
| --- | ---: | ---: |
| 160–274 | 30 | ≥1,013.23250 |
| 180–274 | 31 | ≥1,424.75620 |
| 200–274 | 32 | ≥1,138.74100 |
| 230–274 | 33 | ≥1,138.17508 |
| 260–274 | 34 | ≥1,156.87948 |

These are separate tests. The initial speed range changes on each row. With at most 500 help in each axis, none of these flights can make the approach. The 35-update row for speeds 260–274 needs about 396 in the [same calculator](arch_budget.py). That weaker bound leaves the case undecided. It does not identify a successful switch.

[ArchBins](../proofs/ArchBins.v) checks the directions in the generated JP and US tables. [ArchBudget](../proofs/ArchBudget.v) sums the largest possible change at each update. [ArchExit](../proofs/ArchExit.v) connects these to the two local binary32 air updates and derives the correction requirement. It allows up to 513 yaw units per steering update, speed losses up to 2.86 or gains up to 0.16 and even credits the largest possible freefall drift throughout. It uses the release yaw interval −25080 through −24069, X + Z ≤ 0, Z ≤ −1200, Y ≤ −1820, the ordinary high positive branch throughout, no facing change after the stated cutoff and the one-rebound height allowance. The proof limits positive Z correction to 500 and proves the required sum of corrections. It does not bound what a particular wall actually supplies. All contact residuals must be counted, particularly any unused movement on the bounce. A new landing and another ground launch are separate routes.

Run `python -B docs/arch_budget.py` to reproduce the table. When controller testing resumes, check the timing and residuals first on the 1394, 1395 and 1585 flights. Count steering updates after release, record any change of facing from a collision and split the unused quarters from the wall pushes.

### Counting each speed change only once

The earlier 35-turn case was undecided because the old estimate could give Mario the lowest speed on every unfavorable move and the highest on every favorable one. Real speed carries over. If Mario slows down to lose less ground early, he has to recover that speed before he can use it later. [BendFlight](../proofs/BendFlight.v) and [the linked calculation](turn_budget.py) now give these stronger results.

| Initial speed | Last possible turn tested | Minimum combined X and Z correction |
| --- | ---: | ---: |
| +200 to +274 | 32 | 1,600.12696 |
| +230 to +274 | 34 | 1,272.27052 |
| +260 to +274 | 35 | 1,195.67182 |
| +270 to +274, yaw −24602, X + Z ≤ −265 | 37 | 1,342.34006 |

Use the same full-move, height and correction assumptions as above. The last row narrows the yaw and starting line to include the recorded (0, 120) B release. At most 500 per axis rules out all four rows. That release needs a turn on move 38 or later, or a change outside the model. The [later road bend](brake-holds.md#even-a-fast-exit-needs-a-turn) also fails this direct-flight test at its modeled release.

## Can Mario skip the rebound?

**Keep the rebound if taking the direct arch flight.** A switch to ordinary freefall before the first bounce gives it up. Even unlimited turning time within the flight, at 513 yaw units per update, cannot compensate. The speed that would give Mario enough downhill travel would send him too far west.

[FirstArch](../proofs/FirstArch.v) proves the following conditions from the JP and US tables. Both rows aim for X ≥ −6800, Z ≥ 5400, Y ≥ −4587. Allow 500 units of favorable displacement on each horizontal axis beyond full movement vectors. Keep the ordinary positive air updates and allow speed at release anywhere from 0 to +512. Below the fast branch the model allows a final slow section starting at speed at most 40, with instant reorientation, any fraction of each step and the [slow flight allowance](../proofs/SkipFlight.v). The same conditions apply to both A histories. The proof does not establish a transition into each action.

| Starting conditions | Necessary moves | Necessary Y for a launch from rest without a rebound |
| --- | ---: | ---: |
| Yaw −25080 to −24069, X + Z ≤ 0, Z ≤ −1200 | ≥52 | ≥−1583 |
| Yaw −24602, X + Z ≤ −265, Z ≤ −1694 | ≥55 | ≥−1358 |

At Y ≤ −1820 the ordinary no-rebound model allows **at most 48** moves. Even the first row would need at least 237 more units of starting height. That is a necessary gain, with no guarantee it would suffice.

For the first row, consider any flight of at most 51 moves. On the ordinary fast branch a release at or below +270 can gain at most 6049.34672 in Z. It needs 6100. Above +270, on moves 35 through 51, X + Z has fallen by at least 2564.70214. Mario can spend only 2400 there. The [calculator](turn_budget.py) checks earlier moves separately. If speed falls to 40 early enough to start the slow part, he could have started at no more than +195 in the entire 54-move comparison. Even with up to 47 per remaining move he still runs short.

This test leaves room for another landing, an actual change of heading at a collision, leaving from a different spot, a new upward impulse, or larger position corrections. Check how late steering can continue **after** the rebound. Do not count a visit to the room as a pickup.

## What restarts the airborne clock?

An ordinary first rebound changes the rebound flag to 1. The timer keeps counting. For example, bouncing on move 29 leaves one more move before clearance over 500 can force freefall. A landing that changes the action to grounded butt slide clears **both** fields. Leaving the ground from that slide can start a fresh airborne sequence. The 1024 landing and the subsequent departure from 1021 illustrate why that distinction matters.

[BounceClock](../proofs/BounceClock.v) checks the JP and US generated code for the timer write, the rebound flag, the action setter and the paths into freefall, grounded slide, wall knockback and a new airborne slide. This air step requests neither ledge grabs nor hanging. None of the six static collision groups is lava. The proof also checks for direct timer writes in the steering, air step, quarter-step and gravity routines.

In the local counting model the timer equals the number of completed moves through one rebound. With the ordinary height bound, launch at or below Y 7100 and arrival at or above −4587, the entire segment has at most 192 moves. There is no 16-bit wrap there. This is a source check and a conditional counting result. It does not verify every call, alias, moving object or different action. Look for a real landing and immediate launch, or a separate action change, before counting a second steering window.

## Tests to keep for later

* Check the action, timer, vertical speed and whether the rebound has been spent before comparing a new release to a row. Preserve the exact sequence of controller inputs. Keep inherited A, releasing inherited A and A up throughout separate.
* On an early switch record the first ground contact and first subsequent action. An immediate new airborne launch or collision that changes facing matters more than a few extra units of speed.
* Treat a candidate as a route only when the whole normal-entry input history hits the yellow box and collects its star. Kieran’s opening, nim’s T11 and Rory Coughlan’s pin are distinct contributions.

Run `python -B docs/skip_flight.py` from the PSS proof directory to reproduce the arithmetic. It also finds the largest hundredth still strictly short, which is up to 0.01 tighter than the conservative constants used in the theorem.
