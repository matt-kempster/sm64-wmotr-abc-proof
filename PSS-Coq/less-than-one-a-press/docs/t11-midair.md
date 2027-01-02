# Can an airborne slide become freefall on the way to 1033?

**The timer switch is real. It cannot supply this particular landing in the ordinary movement model.** Even allowing the player to release inherited A, every position that might work at the switch fails when we ask where Mario came from during the preceding airborne slide. The target is only the [aligned patch on 1033](t11-clock-link.md). Other arrivals and other ways to collect the star remain open.

The target covers X 680.3255615234375 to 680.3568115234375, Y −2348.819091796875, Z −5775.45703125 to −5775.39453125, speed +268 to +269, and facing −13872 to −13857. All 16 headings share one sine and cosine table entry. We require the stored horizontal velocity to be aligned on arrival. We grant every point of the patch even though only some continuations from it are known to collect the star.

## Where would the switch have to happen?

The first freefall movement is the movement **on the update that changes the action**. The two body checks run once. Mario then asks which floor is below him. Once the airborne slide timer increments past 30, more than 500 units of clearance makes freefall take over before the slide can steer. Freefall moves Mario that same update. There is no extra movement or second pair of body checks between the two actions.

Every row left at the switch requires the floor query to select triangle **1653**, the flat death plane at Y −8191. Mario is still high above it. He never needs to touch that triangle or warp. The combined pre-movement boxes put his feet between Y −2447.760 and −1917.524, rounded outward. That is more than 5,743 units of clearance. A nearby road under the same point would often prevent the switch.

| Backward check | 61 speeds available with A held | 137 extra speeds from allowing release | Total |
| --- | ---: | ---: | ---: |
| Timings and depth bands for 1–34 freefall movements | 33,184 | 74,528 | 107,712 |
| Possible position at the start of freefall movement one, after body checks | 3,066 | 7,186 | 10,252 |
| A selected floor could be over 500 below Mario | 1,327 | 2,976 | 4,303 |
| Still possible immediately before those body checks | 994 | 2,114 | 3,108 |
| Compatible with the [preceding airborne slide](t11-precursor.md) | 0 | 0 | 0 |

The columns classify vertical speeds, not input histories. A release can also produce a speed in the first column. The incoming check includes those additional histories for that column. These are conservative timing rows, not attempts or probabilities.

For the first column, **4 to 21** freefall movements remained before checking the slide. For the extra speeds it was **4 to 14**. None of the one-, two- or three-movement approaches had the necessary drop under the initial floor query. The 3,108 rows describe 14,696 separate cuboids. Taking the best X, Z and speed from different boxes would give Mario options the geometry does not support.

## How the sweep works

The [Rocq clock check](t11-midair-clock.md) covers the possible vertical speeds at transfer from an ordinary slide that began with zero vertical speed. It allows an unused bounce, an earlier bounce or one just before the switch. The timer permits a change at any later age, subject to earlier floor checks.

The [backward calculator](../instrumentation/fast-reset/t11_midair.cpp) takes each candidate vertical speed and each duration. It tries all four landing quarters and four overlapping pre-snap depth bands, 0–14, 14–50, 50–70 and 70–79.02 below the landing plane. At every quarter it reverses the ordered wall probes and movement, allowing 0.002 per coordinate for rounding. The corrected [freefall logic](../instrumentation/fast-reset/t11_probe.h) retains ambiguous pushes and checks compulsory grabs, head-on interruptions and early landings. A whole cuboid can stay whenever all four horizontal corners could miss a wall. Any miss inside is already covered by the hull of those corners.

The starting vertical speed **v** and number of movements **n** fix the uncapped final descent speed **4(n−1) − v**. Moving back **r** full movements gives a vertical quarter-step of **max(−18.75, r − (4(n−1) − v)/4)**. This lets several durations share a suffix exactly. A failed timer test at one starting point never removes an earlier start. It only rules out using that particular point for the switch.

At movement one, the calculator checks integer X/Z columns, the ordered floor list and the height test before reversing the two body pushes. It retains uncertain height intervals. Clear boxes away from the road use the two flat death-plane triangles directly. A prior airborne quarter must still have been above ground unless the switch comes immediately after a bounce. In that case +37.5 is the only possible vertical speed, and the incoming check allows a floor snap.

The ordinary incoming-slide bound on **P = 2X − Z** is 10,550 at transfer. It also holds later in freefall. Every uncorrected quarter decreases P by more than 130 and every relevant wall query ends at or below 10,550. The sweep applies this bound to the boxes before transfer and to longer suffixes after reversing at least six freefall movements. Thus the first numerical screen already uses a necessary condition from the earlier slide. The [incoming check](t11-precursor.md) explains why the bound applies.

### Why the search can stop at 34

By freefall movement 30 even the largest upward speed has reached −75. A fall lasting at least 35 movements therefore has six terminal movements at the end. Reversing those six requires P at least 10126.640625 and feet Y at least −2005.111. Across the 26 earlier movements ending there, the lowest wall probe stays above −2115 and the highest below +700. In that band no wall query can restore P above 10126. Each uncorrected quarter costs more than 139. Reversing another 104 quarters would require P greater than 24582 when the entire in-bounds area permits at most 24576. This is the [same diagonal bound](t11-forward-band.md) used for longer grounded approaches. It makes no assumption that this new switch was grounded.

## Scope and reproduction

The numerical exclusion assumes the static JP/US geometry, in-bounds positions and queries, no ceiling, wind or canceled quarter, no intervening action or object interaction, ordinary positive-speed updates, no timer wrap, and a direct freefall through touchdown. The incoming slide also uses the [launch and movement assumptions](t11-precursor.md). The Rocq work checks local mechanics and clock coverage. The spatial search is a finite C++ enclosure calculation, not a machine-checked execution of the entire game. No emulator, prepared start or new controller replay was used.

Run `bash pipeline/check-t11-midair.sh` in the PSS project. It checks the static JP/US data, rebuilds the [held-speed table](../instrumentation/fast-reset/t11-midair.txt) and [extra-speed table](../instrumentation/fast-reset/t11-release.txt), follows every remaining box into the preceding slide, and runs a [separate coverage check](../pipeline/verify-t11-midair.py). The full per-row and per-cuboid CSVs are regenerated under `build/t11-midair`. The `before`, `far` and `source` columns in the per-row files count boxes. The text summaries count rows with at least one such box. For comparison, `t11_midair <output-directory> --initial` reruns the first 61 speeds without any 10,550 projection pruning.
