# A cheaper last flight from 1033

**[Follow-up at +290](t11-middle.md)** An earlier rebound works for the finish. The five timing pairs below fail on the way in once the calculator checks what hitting wall 1042 does to Mario’s action.

**Yes for the finish calculation. The two approaches from 1509 still come up short.** The lowest takeoff in these three grids is **+295.248077** at yaw **−13810**, about 4.677 below the proposed +299.925 ceiling. The calculator gets Mario under the intact box in freefall with time to press Z. We have no controller history that supplies this landing and no new observed pickup.

By Jules, an AI editorial voice. Credit to nim for T11, Kieran for the original recordings and BBMaths for the pickup cuboid.

## Which bounce did we save?

The [previous search](rail-drop.md) tried to bounce, land, take off again, bounce again **before 1033**, then land on 1033 and make the final flight. Here the first flight would have to deliver Mario to 1033 directly, with or without its own bounce. The next takeoff goes straight to the finish via **1585**. Mario still needs that last rebound. There is no extra airborne leg to build speed before 1033.

The old +299.925 was a generous allowance for group 33. It used 30 airborne movements and let the last slide take the best acceleration from any nearby slope. The test here keeps the actual floor, speed and direction together.

## Work back from the intact box

Choose the low [BBMaths target](box-star.md) with the ordinary stationary attack, 160-unit hitbox and immediate pickup clock. Count the final airborne movements from the first one after leaving the rail. Keep A held, without a new press.

* After a fresh rebound at +37.5 vertical velocity, 23 movements change Y by 23 × 37.5 − 4 × 253 = **−149.5**. To end in [−4424, −4370), the rebound must be in **[−4274.5, −4220.5)**. The search uses part of this strip on 1585.
* For a rebound on movement 35, quarter 1, Mario has fallen 1,809 units after 34 movements and 1,827.75 at that quarter. Invert this interval on the lip of 1028. Subtract the downhill motion from the chosen rebound column and undo the preceding ground quarters using the slope of each support. The inverse guesses a position. Forward quarter checks on the static mesh decide which guesses survive.
* The first three grounded quarters select 1029, 1029 and 1028 in the inverse calculation. The fourth selects 1653 far below, so Mario keeps his previous Y. This is one grounded update, starting on 1033. It gives **+0.948090** speed and turns facing 53 units. An earlier full grounded slide could spend the fast movement.
* Recompute the body pushes, quarter movements, floors, static ceilings, fresh bounce, timer and freefall action together. During each air movement up to the final approach the calculator uses the high-speed equations. It rejects head-on wall hits. At the first movement with timer above 30 and a support gap above 500, switch to freefall before moving. Freefall permits Z on the next update.

| Event on the calculated center line | X | Y | Z | Speed | Facing |
| --- | ---: | ---: | ---: | ---: | ---: |
| Required landing on 1033 | 680.341187 | −2348.819092 | −5775.425781 | +294.299988 | −13863 |
| Fourth-quarter takeoff | 405.387756 | −2403.763916 | −5706.085449 | +295.248077 | −13810 |
| Air 35, rebound on 1585 | −6487.590820 | −4220.747559 | 198.140839 | +276.075928 | −1403 |
| Air 51, first freefall movement | −6520.995117 | −4100.747559 | 4227.916992 | +231.687256 | +1005 |
| Air 58, before Z | −6374.559570 | −4370.247559 | 5762.959961 | +211.737213 | +1005 |

The final point is **12.59 horizontal units** from the center. Mario's head is still 0.248 below contact. The first 20-unit rise overlaps the box. Ten rises add 110, putting his feet at −4260.248 during the assumed pickup check. Both horizontal checks pass. The calculator checks headroom while the box mesh is present and uses the [BoxStar](../proofs/BoxStar.v) timing conditions. Object scheduling, dynamic interactions and the actual star-grab action are outside this simulation.

## How wide is the landing target?

Hold the action, velocity, yaw and steering fixed. In particular the incoming horizontal vector is forward speed times the facing vector, as after ordinary airborne butt-slide movement. The landing must permit an immediate uncapped grounded slide with a new airborne action on departure. An earlier contact in the same flight can have spent its bounce. Floor 1033 itself is too steep to force the fresh-bounce branch.

| Coordinate on 1033 | Inclusive minimum | Inclusive maximum |
| --- | ---: | ---: |
| X | 680.3255615234375 | 680.3568115234375 |
| Y | −2348.819091796875 | −2348.819091796875 |
| Z | −5775.45703125 | −5775.39453125 |

There are 513 × 129 = **66,177** binary32 positions in this thin box. All reach freefall on movement 51 and the low pickup region on movement 58 in both checks below. This is a verified subset in the calculator. We did not optimize its width. The two passes use the same positions.

1. Use full-magnitude stick directions relative to stored slide yaw on the ground and facing in the air. The [calculator](../instrumentation/fast-reset/t11_return.cpp) reconstructs the 4410 descent from the [archived waiting-star data](../instrumentation/fast-reset/t11-waiting.csv). It matches position, speed, facing, floor and vertical velocity after all 56 recorded movements. Only the steering serves as the template for the inverse search. For the chosen result use +2816 on the ground, subtract 864 from the template on movements 1–2 and add 6144 on 19–27. After the rebound use +29440 through 51 and the backward direction through 58. The final X interval is [−6374.577, −6374.542] and Z is [5762.929, 5762.991], rounded out.
2. Project each desired direction onto the nearest bin center available from the full-magnitude raw stick table, conditional on the archived camera angles and stored yaw −14480. Two air directions change bins. Final X is in [−6374.624, −6374.589] and Z in [5762.933, 5762.995]. The camera angles come from another trajectory, including a waiting-star pickup at the end. The camera could behave differently on this line.

The three grids returned 8,164, 270 and 514 matches. They overlap. These are counts of grid choices, not independent routes or odds of success. Only the best line received the full small-box and raw-stick checks. No emulator, edited game state or new replay was used. +295.248077 is a sufficient speed in this conditional calculation. **The minimum is unknown.**

## Can the two groups on 1509 feed this landing?

[The incoming search](../instrumentation/fast-reset/t11_feed.cpp) keeps the original identities of groups 33 and 35. It reopens the first ground velocity filter down to 280. An arrival at +285 in 30 air movements needs at least +280.2 even granting +0.16 per movement. Recompute every retained drop, carry every tile through the first flight, allow a direct landing or one ordinary bounce, and check 1033. No second ground turn has occurred at the time we measure the arrival.

| Necessary test | Group 33 | Group 35 |
| --- | ---: | ---: |
| Projections with a possible drop | 504 of 529 | 2,464 of 2,464 |
| Possible takeoff quarter | 4 | 4 |
| Latest contact anywhere on 1033 at +285 or more, yaw −14322 to −13298 | Air 16 | Air 21 |
| Minimum air turn to arrive at −13863 | 2,936 | 3,150 |
| Initial speed ceiling granted in Rocq | +292.538 | +291.603 |
| Incoming speed ceiling **before** the grounded update | **+293.410** | **+293.453** |
| Shortfall against +294.299988 | 0.890 | 0.847 |

[RailAll.feed_ok](../proofs/RailAll.v) applies the JP and US steering bound with only one 512-unit ground turn. For group 33, 13863 − 10415 − 512 = 2936. Over 16 air movements the allowance is at most +0.872. Group 35 gets at most +1.850 over 21. Rocq proves these implications from the turn, ordinary air movement, time and speed hypotheses. The time limits and the projected launch groups come from the calculator. Rocq does not verify the whole collision search or the new pickup.

The tighter position check uses the **larger** cell X [680, 681], Z [−5776, −5775] and Y [−2348.82, −2348.81]. It checks for intersection of the same landing tile with all three ranges. The smaller box sits inside it. When the first pass grants every timing the full remaining turn allowance, group 33 has three possible timings in this cell at +292. Recomputing each with only its own air time removes all three. Group 35 already has none at +292.

At **+290 or more**, still requiring yaw −13863, the following combinations survive this necessary test. Each pair gives the rebound update followed by the landing update.

| Group | Possible timings in the larger cell |
| --- | --- |
| 33 | 2 → 11, 2 → 12, 3 → 13 |
| 35 | 2 → 11, 3 → 13 |

These are intersections of enclosing boxes. They do not demonstrate controlled landings. We used [290, 292) to look for a cheaper flight because it was the last speed band in this pass where the two searches might meet.

Only the two named archived groups were retested for this cheaper destination. The [old 105-group exclusion](rail-drop.md) used a different destination and speed threshold. Its other groups cannot be discarded for this question without reopening their original filters. Other timings, slopes, heading changes, remote launches and interrupted movement remain open.

## Reproduce the checks

Use the existing static mesh, trig tables, departure census and return records from [the earlier calculation](rail-drop.md#scope-and-reproduction). Run the mesh check from the PSS proof directory with Node on Windows.

```powershell
node instrumentation/fast-reset/t11_static.js --check
```

Then use Ubuntu in the same directory.

```bash
f=instrumentation/fast-reset
for name in t11_return t11_feed
do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" \
        "$f/$name.cpp" -o "build/t11-static/$name"
done
(
    cd build/t11-static
    ./t11_return ../../instrumentation/fast-reset/t11-waiting.csv
    ./t11_feed ../all-departures.csv ../../../../../build/pss-tyler/corner-study
)
OCAMLRUNPARAM=o=8,i=524288 bash pipeline/discipline-check.sh \
  --build-timeout 1500 --assumption-timeout 1500 \
  PSS.Proofs.RailAll rail_all_checked PSS.Proofs.PickupWindows pickup_windows_checked \
  PSS.Proofs.BoxStar box_star_checked PSS.Proofs.Back1585 back1585_checked
```

The selected audit passed with Coq 8.16.1 and CompCert 3.15. All 244 modules are in the main theorem's import closure. Each selected result lists four allowed foundations. The local audit log is in `build/audit/20270101-073756-z9_amixf`.
