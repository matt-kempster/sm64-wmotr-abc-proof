# Faster crossings at the end of Rory’s rail

**Keeping the walk on 502 improved the road-side crossing from +61.538 to +72.083.** The [turn instead of walking](early544.md) subsequently gave a substantially faster crossing. Mario can also pass outside the rail at +73.455, but all four tested continuations there end below the road in freefall. The faster route back onto the slide got near the [working position on 1509](front1191.md) with only about one third of its speed.

The [JP replays](fast544.py) use Kieran’s opening through the ordinary window warp, then controller inputs alone. Rory Coughlan supplied the original pin example. Neither crossing uses the pin. The tested winning sequences worked with inherited A and with A up throughout. West means decreasing X and downhill here means decreasing Z.

## A common opening with two exits

Follow Kieran’s fast44 through 479. Use (−120, −6) on 480–501 with B only on 480. Walk with (−110, 127) on 502. Tap C-up with center on 503, then center without buttons until the release. This changes the rollout stick and releases one update earlier than the [544 route](pinBypass.md).

| Poll | Back onto the road | Outside the rail |
| --- | --- | --- |
| 543 | B (99, 68) | B (2, 122) |
| 544 | (63, 107) | (−38, 120) |
| 545 | (64, 107) | (−38, 120) |
| 546 | (64, 106) | (−34, 122) |
| 547 | (64, 105) | (−37, 118) |
| 548 | (63, 102) | (−39, 118) |
| 549 | (64, 104) | (−40, 122) |
| 550 | (12, 121) | (−8, 122) |
| 551 | (10, 121) | (−1, 122) |
| 552 | (8, 121) | (−1, 116) |

We score the first completed airborne butt-slide update past Z −2810 and reject any contact with 894 from the release through the crossing. The winning prefixes were checked for 894 starting at the rollout. Road side means X at least 1456 and outside means X below 1405. This is a speed comparison at a specific line, independent of where the slide first goes airborne.

**Road side.** Mario leaves the edge at +71.785019, turns east by 547 and rebounds from 1220 on 550 with vertical speed +14. On 552 wall 1050 pushes once. He is over 1584 at (1507.912, −1910.524, −2850.010), with +72.083130 speed, yaw +32222 and vertical speed +6. This is 10.545 faster than the old crossing. Following the facing with (−9, 121), (−7, 121) and then (0, 121) through 563 gives a grounded butt slide on 1584 at +73.733086. Recalculating a forward stick each update after that gets him to 1507 on 589 with +100.738670.

**Outside.** The first airborne update reaches +72.428162. By 552 he is at (1296.480, −2026.740, −2849.841), speed +73.455147, yaw −30617 and vertical speed −36. The road is already above him. With a forward stick he enters freefall at +76.755150 on 574. Forward, center and both quarter turns all took him below Y −4670 over the void on 591. In the same comparison on the road side, Mario landed on 562 or 563 and stayed in a grounded butt slide through the cutoff on 672.

## How far can the road crossing take him?

For 260 continuations per A history, aim between −16384 and +16384 relative to facing in increments of 512 for 6, 11, 24 or 44 updates, then follow facing. We watched up to 60 updates after 552, stopping before Y below −2700 or leaving PSS. Of these, 116 had floor 1509 under Mario and 58 passed within 100 horizontal units of the reference (1221.521851, −5667.025879). None recorded the 903 → 1034 or 1038 pair associated with nim’s T11. The +3072 angle for 24 updates got within 9.077 units on 587.

A second pass made 500 edits to that stick schedule. On 587, Mario can reach **(1221.494873, −2347.378418, −5667.117188)** on 1509. The horizontal error is just **0.095211**. The controller sequence replays in both A histories. Here are the no-button sticks from 553 through 587, five consecutive polls per row.

```text
553  (-42,115) (-39,116) (-37,117) (-38,116) (-37,117)
558  (-40,116) (-41,116) (-41,116) (-41,115) (-47,113)
563  (-40,116) (-46,114) (-49,113) (-47,113) (-44,114)
568  (-44,114) (-45,114) (-51,112) (-52,111) (-54,111)
573  (-59,108) (-60,107) (-62,107) (-64,106) (-34,118)
578  (-22,120) (-19,120) (-16,121) (-15,121) (-14,121)
583  (-12,121) (-16,121) (-15,121) (0,121)   (-7,121)
```

He is sliding on the ground at +101.624062 and facing −29665, with velocity (−29.834, −97.146) in XZ. The direct comparison had +316.587463 in deceleration and needed a supplied yaw of −14032 through −14017 to finish. Its speed exceeds this one by 214.963401. This is a difference between two particular examples. The other finish’s yaw range and speed have not been established as requirements for the sliding action.

We tried the 30 standard movement sequences and 65 sticks each with and without B from the next poll. All 160 trials per A history stayed in butt slide on 588. With the remaining sequence followed by center for ten polls total, none entered the air, triggered the T11 pair or hit the box.

## Reproduction and limits

Run the project Wafel Python from the workspace root with the [script path](fast544.py), `build/pss-tyler/into1044/fast44.m64`, and one mode per invocation. Use `coarse`, `wide`, `fine`, `walk`, then `winner`, `onward` and `refine`. The local results go in `build/pss-tyler/fast544`.

The four inherited-A screens sample rollout time and stick, walking stick, centered C-up braking, B release time and stick, and relative air steering. They group repeated initial braking positions, speeds and facings within each screen, then test releases near the edge. They include overlapping trials. The totals were 6,636 approach trials, 4,240 releases and 12,068 steering schedules. Across the three initial grids we retained the best by crossing side and rollout time. We made 512 deterministic small stick variations on each of five road and two outside candidates. The fourth grid varies walking controls as a comparison. All figures are sample results, not a speed ceiling. No new A press or in-course state assignment is used.
