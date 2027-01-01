# Can the first rebound deliver Mario to floors 1506 or 1509?

**Neither floor works as the intermediate landing in the ordinary two-flight search from the group near yaw −9600.** Even when we let a wall push Mario off a different landing and change the slope before he slides, the calculator never selects either floor. The starting region encloses the 85 headings retained by the [earlier one-bounce calculation](rail-wide.md). It does not enclose every possible way of starting two flights.

The goal is to join nim’s T11 finish at its second reset on rail 1033. Kieran developed the original recordings. BBMaths suggested using cuboids. This study uses the existing projected regions and static collision tables. It creates no game states and uses no emulator. A position in a surviving cuboid still needs a continuous controller history from the window warp.

## Why the short approaches disappeared

Mario leaves the ground, bounces once, then lands. He has one ground slide update in which to gain speed and leave again. After a second bounce he must land on 1033 ready to launch. We count the airborne updates separately from that one ground update.

The [previous calculation](rail-link.md) checked the slide and the second flight in detail. It let the first flight continue past earlier floor contacts. In one attractive example Mario was supposed to land on 1509 on air update seven, get pushed onto slope 1506 and leave on quarter four. **The problem is getting to 1509 in the first place.**

* The first rebound in the short approaches can occur only on air updates 1–3, on 1514 or 1516. For the subsequent landing through update 13, the only floors left are 1514, 1516, 1517 and 1518. A body push can also put Mario over 1653. Even the most favorable Z bound for a landing is above −5035. The nearest vertex of 1509 is at Z −5309.
* The old short table contained 62 examples around the measured landing and 173 for the whole rail. They share 43 combinations of first duration, landing tile, landing floor, selected slope, facing group and takeoff quarter. Of the 62 measured examples, 49 used 1506 for acceleration, including 16 landing on 1509.
* Rewinding those tiles through the wall checks left 17 measured rows and 36 whole-rail rows that still overlapped a first rebound. Running forward and requiring each intervening quarter to stay in the air left **zero** at the requested landing. The backwards envelopes allowed extra movement.
* Allowing any other landing and slope on those schedules also failed. Even before requiring a usable edge, the best speed allowance fell short by **1.491** for the measured rows and **1.310** for the whole rail. These are differences between model bounds, in forward speed units, for those rows only.

### How far off was the heading?

For each of the eleven combinations of arrival time and facing, restrict the velocity on every update by the turn still possible from launch **and** the turn still available to reach the requested facing. Eight groups have no landing at their assigned time. The other three land well away from the saved tiles. The required Z column includes a generous outer endpoint. Distances below are rounded down.

| Air updates to first landing | Facing at that landing | Lowest Z allowed by the calculation | Required Z at most | Gap along Z |
|---|---|---:|---:|---:|
| 7 | −11264…−10241 | −4850.782 | −5536 | 685.21 |
| 8 | −12288…−11265 | −4909.792 | −5584 | 674.20 |
| 9 | −13312…−12289 | −4966.016 | −5648 | 681.98 |

### What Rocq checks

[RailFirst.v](../proofs/RailFirst.v) checks the generated JP and US landing decision on a fresh descent and the classification of [27 slopes](rail-first-proof.md). Mario bounces on 1514 or 1516 at half his downward speed. His horizontal fields and air timer survive. On 1506 or 1509 the code instead reaches the call for a grounded butt slide.

[RailSeven.v](../proofs/RailSeven.v) gives an independent obstruction for the **seven-update example**. The [two archived departure bounds](../instrumentation/fast-reset/rail1033_wide.txt) have a displayed minimum Y of −2238.074. Take Y at least −2238.08, zero initial vertical speed, ordinary gravity and one ordinary bounce. All six earlier bounce updates and four quarters for each contact give 96 timings. The biggest possible descent before rounding is 57 units. The proof allows upward snaps and bounds the cumulative downward rounding error by 28/1900. This leaves Y at least −2295.094737, while **all 256 floor heights are below −2295.10** on 1509 at truncated X 1488–1503, Z −5552…−5537. No horizontal wall correction alone can remove that gap.

The height proof assumes the stated vertical schedule and bounded intermediate heights. It checks the binary32 quarters and the two generated collision initializers. The broader calculator allows starts as low as −2239. The proof does not certify the calculator, a controller input or the entire route.

## What about longer flights?

The first rebound appears on updates 1–3 or 18–22 in this cover. The intervening landing never selects 1506 or 1509 in 30 air updates, including the extra body pushes. We applied the first-flight test to all 118,967 earlier timing and second-floor rows, including landings elsewhere.

| What overlaps | Measured 1033 landing | Whole 1033 rail |
|---|---:|---:|
| Starting table | 41,615 | 77,352 |
| Same acceleration and edge in the earlier test | 29,717 | 57,861 |
| Also survive the new first-flight and local slide check | **8,899** | **20,520** |
| Among those, use at least +300.586 for the whole rail | 8,899 | 19,454 |
| Earliest total air updates before checking the flight after the slide | 22 | 19 |

The targets overlap. The measured one surrounds the recorded +301.093201 landing at yaw −13872…−13857. The wider one asks for at least +300.5 anywhere on 1033 at yaw −14322…−13298. Each row describes timing, a second rebound surface and a target. Rows can share the same first landing. The numbers count necessary conditions, and the search has no new pickup.

### Where 1504 fits

![Top view of seven adjoining collision triangles, with 1504 to the west and 1506 and 1509 to the east](pss-1504-map.png)

Floor numbers label triangles in the collision data. Floors 1504, 1506 and 1509 meet at X 1142, Y −2369, Z −5755. Floor 1503 shares a separate edge with each of 1504 and 1506. Floor 1511 connects 1504 to rail 1033. The map shows which edges touch. Mario need not visit every triangle.

Of the 87 earliest local fits (58 measured through 26 air updates and 29 wide through 21), the first saved example for 56 lands on 1504 and slides on it. Another 11 land on 1511 and receive a push onto 1504. All 87 first landings occur on update 17, 18 or 19. These are examples chosen by search order. A single row can have thousands of other possible release boxes.

First, grant the direction at the intermediate slide and follow the outbound velocity and wall pushes. This permits apparent matches on 1033 for 40 measured rows and all 29 wide rows. The 22-update measured example with a second bounce on 1502 fails to reach 1033 in 3,530 release tests. At 23 updates two examples still overlap the measured landing.

Then require the first flight to supply the direction. For all these rows there are at most 26 air movements. Bound speed on movement j below by 285.8 + 0.16j, rounding in Mario’s favor from 300.5 − 10.5 − 0.16(26 − j). Bound it above by 297.62 + 0.16j. Reuse the full first-bounce cover, then constrain each velocity by the remaining turn. These results apply to the short schedules under the stated speed conditions.

| Intermediate landing update | What the calculator excludes |
|---|---|
| 17 and 18 | All landings at yaw −15360 or greater |
| 19 | Landings at or above Y −2620 at yaw −14336 or greater. Lower contacts are still possible in the calculation. |

This time test **every matching release** in each row. Of 268,373 measured and 82,674 wide row and release combinations, just 24 measured ones remain. They split evenly between two rows. Both land on slope 1505 on update 19 and need to bounce on 1502 either two or three air updates later. Neither row reaches that bounce even in the more generous second-flight test. Rechecking all 24 with floor selection on each quarter also gives zero. [See the 87 checks](../instrumentation/fast-reset/rail1033_first_later.csv). Counts of releases include repeats across rows.

### What remained after the first check

**Follow-up.** The [joint test of the relaunch and next rebound](rail1516.md) supersedes the counts of unchecked timings below. It closes the early landings on 1516 and 1514 for this launch group.

After these exclusions **8,841 measured and 20,491 wide rows remain untested in the last comparison**. The first such timings are 27 and 22 air movements respectively, plus one ground movement. Those are conditional lower bounds. The earliest wide timing uses the +300.5 threshold. Neither time is a demonstrated flight.

At 27 movements the measured target has 649 local matches. The first example saved for 452 lands on 1516 and slides there, and another 162 land on 1514 before a push puts Mario on 1516. At 22 movements the wide target has 905 local matches, 873 with 1516 as the selected slope. These counts reflect the search order. Test the first landing, steering into the next slide and immediate drop on 1516 together, then check the longer second flight.

![Horizontal separation of 1516 from rail 1033 and the measured landing](pss-1516-map.png)

The nearest point of 1516 in plan view is X 1280, Z −5272. Project it onto the edge of 1033 from (919, −5544) to (993, −5614). The perpendicular ends at (973.730, −5595.771), **445.68** units away. The nearest corner of the measured landing box around (691.2, −5777.9) is **776.22** units away. The 452 saved 1516 landing tiles start farther back. Their padded horizontal distances to this box span approximately **994–1,112** units before the next ground movement. This measures X/Z separation only. The triangles are continuous here. In-game floor lookup also truncates coordinates.

The selected PSS pipeline audit passed with 242 of 242 modules linked. It reported six allowed foundations for the capstone and the landing decision and four for the seven-update exclusion. The [proof note](rail-first-proof.md) gives the command and assumptions.

## Reproduction and limits

Use the [previous calculation](rail-link.md#reproduce) to generate the three input tables in the PSS project. The [new calculator](../instrumentation/fast-reset/rail1033_first.cpp) reuses that code for landing tiles, the first grounded movement, the second flight and the steering costs. Choose new CSV output names. The [cross-check](../instrumentation/fast-reset/rail1033_first.py) matches rows by target, first duration, second duration before and after the bounce, and second rebound floor. See [the run summary](../instrumentation/fast-reset/rail1033_first.txt) and [the 235 short checks](../instrumentation/fast-reset/rail1033_first.csv).

```bash
f=instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" \
  "$f/rail1033_first.cpp" -o build/t11-static/rail1033_first
(cd build/t11-static && ./rail1033_first ../near.csv ../edge-short.csv ../first-short.csv ../first-all.csv)
(cd build/t11-static && ./rail1033_first ../edge-short.csv)
(cd build/t11-static && ./rail1033_first ../near.csv ../first-next.csv)
(cd build/t11-static && ./rail1033_first --directed)
(cd build/t11-static && ./rail1033_first ../near.csv ../first-verified.csv --filter)
python3 -B "$f/rail1033_first.py" build/near.csv build/edge.csv build/edge-short.csv \
  build/first-short.csv build/first-all.csv build/first-next.csv build/first-verified.csv
```

* Start within X 1330–1623, Y −2239…−2221, Z −5034…−4886 and facing −9716…−9581 before the first ground turn. Require a possible drop on a selected static floor. Use positive forward speed up to +297.616 there. Keep both air actions within 30 updates each and allow one immediate ground movement between them. Allow up to 512 yaw on each ground turn and 513 per air movement. The first flight gets +280 to +303. The lower endpoint follows from 300.5 − 60 × 0.16 − 10.5 = 280.4. The upper endpoint exceeds 297.616 + 30 × 0.16. The separate heading check tightens the upper endpoint to 297.62 + 0.16 per elapsed update.
* Rewind every saved landing tile to the first bounce. Use all contact quarters, reverse each body and air wall query in order, and bound X and Z velocity together using the facing range at that update. At the same first-bounce time ask whether height alone and then all coordinates meet an admissible contact. The short CSV counts overlapping bounce times, then forward landing and post-push matches. Its last column checks all local alternatives at that timing.
* In the forward sweep partition X/Z by 16-unit tiles. Carry height and the steering range for the current time. Run both body queries once per update and both airborne wall queries per quarter in game order. Use the ordered floor list and its integer height bands to separate possible contact from possible continued flight. The first bounce needs a sufficiently flat selected floor. Keep each first contact time separate through the next landing. Check both that landing surface and the one selected after the next body pushes. Join the acceleration, wall corrections and takeoff edge in the [same ground movement](rail-link.md).
* For the search toward 1033, keep landings down to Y −3000. An earlier first rebound below −3277 cannot feed them. At most 195 units of rise from half of 75 with gravity 4, an 81-unit floor snap and one unit of slack suffice. After the landing, three supported quarters, two snaps and one rebound give less than 601 units even with slack. The low end of the rail is near −2357.
* These are outer bounds. The 16-unit cells can still merge wall outcomes, positions, velocities and contact quarters. A facing range can admit incompatible stick choices at successive steps. The search grants headroom, assumes ordinary gravity and completed in-bounds quarters, and excludes canceled movements, changes to other actions, dynamic or stale floors and extra lift. It does not cover every departure among the original 27,125,855 projections. Neither reaching 1033 somewhere nor overlapping its target proves a pickup.
