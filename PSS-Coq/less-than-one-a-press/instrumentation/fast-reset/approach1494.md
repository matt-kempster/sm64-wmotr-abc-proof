# Reaching 1033 directly from the upper bypass

**Mario can slide straight onto the rail that the prepared T11 finish uses.** The new run goes along 1040 → 1039 → 1036 → 1023 → 1033. At sample 553 he is on 1033 just **0.039152 horizontal units** from (919, −5600). He can launch again with steering. He skips 1191 entirely.

There is an important catch. He reaches the reference from above with +92.819 signed speed. His velocity points west and toward *decreasing* Z. In the [prepared comparison](early-1033.md) the 1510 drop reaches this rail at +343.650 going west and toward *increasing* Z. Merely getting onto the rail leaves a very different flight. No replay here breaks the box or picks up its star. The reference measures X and Z only. It is neither a distance to the box nor proof of nim’s paired push.

## Watching the direct route

The workspace recording in `build/pss-tyler/direct1033-film` follows the **close** replay. The JP emulator’s level selector starts PSS with A already held. All movement inside PSS uses controller inputs. The capture needs no position changes. Both real-time MP4s include the game’s own stereo output. `PSS-1033-Gameplay` is the uninterrupted game view and `PSS-1033-Direct` adds the controller and movement readings alongside it. `PSS-1033-Slow` runs samples 519–578 at one eighth speed with the sound slowed to match.

| Sample | Real time | Slow replay | What to look for |
| ---: | ---: | ---: | --- |
| 545 | 18.43 s | 6.93 s | Touch down on 1040 and stay grounded. |
| 547 | 18.50 s | 7.47 s | Cross 1039. |
| 548 | 18.53 s | 7.73 s | Cross 1036. |
| 550 | 18.60 s | 8.27 s | Slide onto 1023. |
| 553 | 18.70 s | 9.07 s | Reach 1033 at +92.819 with stick (−120, 19). |
| 556 | 18.80 s | 9.87 s | Leave the rail in airborne butt slide. |
| 567 | 19.17 s | 12.80 s | Land on 1490. |

All 633 pictures matched the expected emulator ticks. The 591 samples from 34 to 624 agreed with the JP reference replay on action, facing yaw, position, forward speed and recorded floor height. The controller replay log supplies surface IDs and wall pushes. There were no pushes on 545–555. The result is a controller landing on the rail. The run continues down the slide without the star.

## The two approaches across the top

Use [Kieran’s opening and the +118.478 bypass](carry544.md#exact-inputs) through 524. The [JP search and replays](approach1494.py) change only the controller from that point. The castle setup precedes the normal PSS window warp. A stays held from before entry in the main run and stays up throughout the separate comparison.

| Replay | Sample | What happens | X | Y | Z | Signed speed | X, Z velocity |
| --- | ---: | --- | ---: | ---: | ---: | ---: | --- |
| close | 545 | Land on 1040 | 1340.772 | −2135.058 | −5007.011 | +96.131 | −40.166, −87.338 |
| close | 552 | Slide on 1023 | 982.571 | −2255.969 | −5535.636 | +91.909 | −61.405, −68.386 |
| close | 553 | Slide on 1033 | 918.963 | −2277.194 | −5600.013 | +92.819 | −65.238, −66.027 |
| close | 556 | Airborne over 1511 | 767.464 | −2322.438 | −5743.771 | +98.607 | −69.780, −69.672 |
| launch | 555 | Last update on 1033 | 716.917 | −2340.217 | −5761.950 | +100.061 | −78.371, −62.211 |
| launch | 556 | Airborne over 1511 | 697.066 | −2340.217 | −5776.350 | +101.031 | −81.781, −59.323 |
| fly | 567 | Still airborne over 1490 | −281.968 | −2565.771 | −6302.630 | +97.379 | −92.832, −29.409 |

The close replay stays on 1040 for two updates instead of leaving immediately. The launch replay first reaches 1033 at 552 and returns to the road on 1491 at 567. The separate fly replay lands on 1491 at 568. Watch the final Z velocity. It has yet to turn positive in all three airborne examples in the table.

## A longer flight over the outside

The **fast** replay lands on 1039 at 544 then flies outside above 1653. Mario gets back onto the rail at 1028 on 558, slides onto 1025 on 561 and lifts off on 562. This time he does get both velocity signs right before landing.

| Sample | Surface below | Signed speed | X, Z velocity | Action |
| ---: | ---: | ---: | --- | --- |
| 561 | 1025 | +88.007 | −83.968, −26.355 | Butt slide |
| 562 | 1496 | +89.063 | −86.270, −22.129 | Airborne butt slide |
| 573 | 1482 | +81.998 | −80.681, +14.638 | Airborne butt slide |
| 574 | 1482 | +82.148 | −80.828, +14.665 | Butt slide |

The successful turn happens too late to carry this flight to the box. On 574 Mario is back on the road at (−769.454, −2709.349, −5832.476). A different departure, **lift**, leaves 1028 directly with X velocity −86.496 and Z velocity −36.094 on 561.

## How early can Mario turn from 1025?

The first run with the right velocity signs, `fast`, already has positive Z on 569. Sample 573 above is its **last** airborne update. [Changing the approach to 1025](wing1025.py) advances the turn one update to **568**. With the `clear` sticks, Mario leaves 1025 on 562 with (−85.891, −21.265) velocity. By 568 he is moving at (−82.119, +1.260), **131.531** units above 1485. He has both signs for six airborne updates, then lands on 1482 at +75.800 on 574. The `turn` replay has Z velocity +20.016 on 573 and also lands on 1482. Each replay matched from 525 through 620 with inherited A and A up, without a box event or linked pair.

Starting on 1028 at 558, we tried 64 initial stick angles, held for 1 through 5 updates, then 21 angles, all relative to facing. Of 6,720 inherited-A schedules, 3,419 reached positive Z while airborne. All landed in butt slide. The counts were 5,505 on 1482, 1,085 on 1484 and 130 on 1485. None of these three floors passes the [slope test for a bounce](flight1494.md). In a separate movement comparison from `clear`, vary one of 559, 561, 562, 567, 568, 570, 573 or 574 using the 160 alternatives, then go back to the planned relative aiming for the rest of 17 updates. On 574 all 1,280 per A history were already sliding on 1482 or 1484. No pair, box break, child or pickup was seen in those tests. These are bounded controller searches, not a proof of the earliest possible turn.

The [follow-up on 1476](skip-pin.md) reaches that floor on the ground. The first touchdown is on 1478. A separate takeoff keeps both useful velocity signs for eight updates. The proof now covers all non-death bounce floors for a family of launches, including every final stick on the fast, lift and western approaches, subject to the flight and correction bounds.

~~~powershell
& $python -B "$pss/instrumentation/fast-reset/wing1025.py" build/pss-tyler/into1044/fast44.m64
& $python -B "$pss/instrumentation/fast-reset/wing1025.py" build/pss-tyler/into1044/fast44.m64 verify
~~~

## Wall 903 on its own

The **outside** replay gets 900 → 903 on 548 in airborne butt slide at +118.059. It ends that update at (899.000, −2317.470, −5490.414) over the death floor. The inner wall never pushes him back. He is below Y −4000 by 572. The separate **over** replay passes within 0.096 horizontal units of (919, −5600) while airborne at Y −2201.694 on 551. That is about 75.5 units *above* the grounded close pass.

## Scope and reproduction

Use the [workspace variables](../../docs/guide.md) and the JP Wafel Python.

~~~powershell
$script = "$pss/instrumentation/fast-reset/approach1494.py"
$movie = "build/pss-tyler/into1044/fast44.m64"
& $python -B $script $movie 12000
& $python -B $script $movie 12000 refine
& $python -B $script $movie 8500 ride
& $python -B $script $movie verify menu
& $python -B $script $movie finish
~~~

Each integer in the schedules is a desired stick angle relative to Mario’s current facing, converted by `aim` to raw X and Y using the live camera. It never sets his facing. The first scheduled input is on 525. In `verify` the listed schedule ends with the slice or final entry shown in the script. Subsequent inputs aim forward relative to facing. The second run uses exactly the same raw inputs as the first. Both histories agree on the recorded actions, floors, positions, velocities, signed speeds, facings and ordered wall pushes in all nine selected replays from 525 through 624, or through 572 on the outside fall.

* In the first 12,000 trials, 3,680 recorded a push by 903 and 2,729 a grounded or rising observation on 1033. The second 12,000 trials recorded 5,223 grounded passes on 1033. The final 8,500 trials recorded 3,185 grounded observations on 1028 and 1,972 on 1025, counting each trial at most once per floor. Windows and early stops differ between the three searches. They reuse selected candidates and can repeat schedules. No linked 903 → 1034 or 903 → 1038 was observed in those windows.
* For close, launch and lift, the movement comparison tried 30 action sequences and 65 stick positions each with and without B starting on each of samples 549–562. That made 2,240 branches per replay per A history. Following each variation, the scheduled inputs resumed for the rest of a 15-update comparison. All first updates were grounded or airborne butt slides. None reached 903, a linked pair or the box.
* The [5057 controller suffix](controller_starts.py) was also tried starting from its inputs for 3680, 3681, 3682 and 3683, followed by neutral after the suffix. We joined after 553–555 on close, 552–555 on launch and 560–561 on fast. This used just the pads from the other route. Over 400 updates per test, none of the 36 starts per A history hit the box. The smallest horizontal miss to (−6385, 5770) was 730.976 at sample 915 on floor 1789 with +4.034 speed, after nearly the entire ordinary descent.

These are finite controller comparisons. Other approaches to the rail, earlier turns and different landing actions remain open.
