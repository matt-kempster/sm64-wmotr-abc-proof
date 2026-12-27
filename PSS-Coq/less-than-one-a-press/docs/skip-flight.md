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

## Tests to keep for later

* Check the action, timer, vertical speed and whether the rebound has been spent before comparing a new release to a row. Preserve the exact sequence of controller inputs. Keep inherited A, releasing inherited A and A up throughout separate.
* On an early switch record the first ground contact and first subsequent action. An immediate new airborne launch or collision that changes facing matters more than a few extra units of speed.
* Treat a candidate as a route only when the whole normal-entry input history hits the yellow box and collects its star. Kieran’s opening, nim’s T11 and Rory Coughlan’s pin are distinct contributions.

Run `python -B docs/skip_flight.py` from the PSS proof directory to reproduce the arithmetic. It also finds the largest hundredth still strictly short, which is up to 0.01 tighter than the conservative constants used in the theorem.
