# Rory Coughlan’s guardrail pin on Princess’s Secret Slide

**[Can floor 982 supply the landing velocity?](pin-feed.md)** The direct flight needs at least 21 quarter-steps to cross the road from above and has room for at most 17 under the stated heading, speed and correction conditions. The longer flights that survive the calculator require an elevated approach. No saved return supplies both height and speed in the tested model. Both +291 lines pass [BBMaths’ pickup target](box-star.md) from supplied landings.

**[Earlier contact by landing farther downhill](pin-shift.md)** The calculator gets both walls on quarter one at +57.394 from a modified arch approach. The second catch keeps Mario on the road. Rocq bounds that approach and verifies local launches down to a supplied +30.57. A separate +291.016 line reaches the box geometrically from 576 integer positions. Controller access and the pickup remain open.

**[Late turn above 1541](pin-late.md)** Eight JP controller sequences reproduce the exact X, Y, Z and landing action of the closest prepared pickup. The fastest of these lands at +54.160 and yaw −28708. Of 65,536 launch sticks, all that touched both walls stayed grounded. A separate arch turn lands on 1541 facing −24368 at +30.747. Rocq bounds the first wall contact and rules out the screened late turns under explicit movement and correction bounds. The box star remains open from normal entry.

**[Freefall into the corner](pin-landing.md)** A JP replay from a supplied fall lands on 1220 at X 1464, Z −2786, +301.628540 and yaw −24368. Mario uses the automatic slide, catches 894 and 1050 once, takes off on the second quarter and collects the box star with inherited A. This skips all 43 braking updates of Approach B. Rocq checks the local landing and launch, and shows how to aim the launch stick for any stored slide yaw. Finding the incoming flight from normal entry remains open.

**[The final collision before Rory’s pin](pin-last-wall.md)** From X 1464, Z −2782 on 1220, a single braking update at +315.107086 and yaw −24075 matches Rory’s pre-B motion. From X 1460 at the same Z, +301.628540 and yaw −24368 match the alternate release after 43 updates. These are supplied starting conditions. Rocq checks the local wall and floor arithmetic in both editions and rules out a single upper turn followed by straight travel to either start under the stated bounds. The first upper pair needs to happen during braking on these lines. Controller access and collection from normal entry remain open.

**[The approach before wall 1050](before1050.md)** The controller route through 1188 reaches the corner at +296.886, facing −4196. It would need an immediate brake and at least 109.06° of turning to sustain the tested charge from that position. A different calculation produced 2,283 isolated turns at 894 with positive speed and both velocity components negative. All 2,283 lost the road on the very next quarter-step, even granting immediate braking. The new proof explains the failure for that class of exits. Neither result establishes access to the pin.

**[The local sustained minimum](pin-sustain.md)** The calculator excludes every slower first paired contact than +281.6334228515625 for one uninterrupted, fixed-facing positive brake that stays in the corner. The prepared line reaches +315.200012. The unrestricted gameplay problem remains open.

**[Can the +281.884 return turn into a brake?](pin-return-tests.md)** Mario is already moving uphill when he reaches the corner. Rocq excludes an immediate repeat of the pair at yaw −8901 for forward speeds through +512 on the ordinary road step. The exact geometric repeat thresholds over all headings are +135.286621 after a lower pair and +281.848022 after an upper pair. A slower approach can still miss contacts. The global minimum remains open.

**[A slower entry that charges past +315](pin-entry.md)** At X 1652, Z −2614 and yaw −24544, a prepared brake at +281.507232666015625 reaches both walls at +281.6334228515625. It takes until update 9 to settle into four pairs per update. All 73 Float32 speeds in the first working interval reached +315.1 in JP. Rory’s original follow-up inputs missed the box on this line. The +288 prepared approach below remains a separate pickup.

**[A faster controller hit](../instrumentation/pin-access/README.md)** Mario reaches the 894/1050 pair in braking at +118.177994 with either A history. The contact lasts one update. Trying every B stick right after the push gives grounded butt slide. The separate +305.221619 flight still starts from the prepared approach.

**[How long can the corner hold?](charge-maxima.md)** Rocq confirms that with the movie’s +295.8 start and the ordinary 50-then-24 contact pattern, +401.168793 at the original yaw and +418.456848 allowing any final yaw are the last qualifying readings. The next braking update in each case is too fast. Controller entry and the fastest usable exit remain open.

**[Skipping the pin can put Mario straight onto the top of 1033](../instrumentation/fast-reset/approach1494.md).** Change the stick after the +118.478 crossing. He rides the inner rail from 1040 through 1023 and reaches 1033 on sample 553 at +92.819 with either A history. He still travels the wrong way along Z. A separate flight turns in time to reach 1482, well short of the finish. No tested join to the pickup worked.

[The longer western flight](../instrumentation/fast-reset/west1494.md) lands on 1494 with no bounce. [Catching the end of 1502 first](../instrumentation/fast-reset/flight1494.md) gives +24 vertical speed. Keep inherited A through 559 and Mario can ride onto the outer rail on 1173. Releasing one update too early costs 56 units of height by 563. The best tested second takeoff has +100.945 and carries Mario over the void. [The west-side return from 1493](../instrumentation/fast-reset/east1493.md) reaches 1038 without the earlier 903 push. The next useful test is to bring the turn toward positive Z earlier on the inner rail.

**[Moving the second bounce on 1502](../instrumentation/fast-reset/turn1502.md) gets Mario closer to nim’s T11.** Kieran’s opening and the guardrail bypass still work with either A history. Landing on 1501 while rising lets Mario make a grounded turn at 1191. The new line reaches the corner on 1510 at −88.362. Wall 1037 then pushes him into 1038. The wanted first wall is 903. [Changing the earlier flight](../instrumentation/fast-reset/bend1502.md) also brings Mario back to the inner railing. The [local proof](../proofs/Return1502.v) and two complete last-stick tests make an ordinary late turn a poor bet. Look for a different landing or a push that carries him west before the wall check. Neither route uses Rory’s pin or collects the star.

**[After the +118.478 bypass, the fastest tested 1040 landing gives +122.136353 at takeoff](../instrumentation/fast-reset/departure1040.md).** All three measured landings have exact local Rocq maxima. With the specified 21 airborne updates and ordinary slide bounds, even changing the landing gives less than +123.19. The [research ranking](route-priorities.md) now favors an earlier diagonal braking entry into the pin over this bypass. The original return uses a [second bounce on 1502](../instrumentation/fast-reset/exit1040.md). It lets Mario turn at 1191 and reach 1038, still missing the paired push. A [separate pass](../instrumentation/fast-reset/lip1040.md) matches the 1509 reference to within 0.001381 horizontally while 157.276 above the road. Neither collected the star. Both A histories work from the window.

**[A grounded turn at the right post works, even after a full charge](../instrumentation/fast-reset/right-ground.md).** Stay on 1541 until the side wall 1662 reverses the slide. Past Rory’s rail on the road Mario has +99.682 after an early release or +92.592 after the full charge. Turn off the edge and switch to airborne steering instead and he can bounce on 1584 at either charge length. The best charged airborne crossing was +79.784. [B before charging](../instrumentation/fast-reset/right-entry.md) gives +86.921 in the air. Both A histories work. These runs reach the road and the 1509 area without completing the pickup. The direct +118.478 bypass remains the speed leader.

The [fast airborne launch](../instrumentation/fast-reset/right-release.md) at +273.701 still goes east. [The new Rocq results](../instrumentation/fast-reset/right-window.md) restrict its first wall contacts after geometry correction and bound separate slower flights at +130.5 to +144 during updates 2–30. Neither restriction covers the grounded turn.

**[Skipping the pin now works at +118.478394](../instrumentation/fast-reset/carry544.md) past 894, up from +61.537708.** A one-poll turn on 502 saves the rollout speed. C-up on 503 and B on 521 put Mario in the air. He clears the rail on the road side on 524, bounces on 1584 and can take off again from 1040. Both A histories work from the window. One continuation [flies over the 1509 reference](../instrumentation/fast-reset/air1509.md) within 0.060 horizontal units with six more airborne steering updates. No pickup yet. For the [arch charge](../instrumentation/fast-reset/arch544.md), Rocq shows that joining the road-side launch area within 14 ordinary airborne slide updates at +90 or above needs 135 extra units east under the stated starting and travel bounds. Other collisions and landings remain open.

**The corner is reachable in braking from normal PSS entry. The fast approach remains open.** Rory Coughlan’s JP recording starts with Mario already braking at +295.799988. It demonstrates a box-star pickup by a different route from nim’s T11. I also got the star from a prepared +288 braking start and from a prepared freefall without braking or B. Neither setup has a controller-only prefix from the castle window.

**[An upper arch now gives a real charge](../instrumentation/fast-reset/rory-arch.md).** From the ordinary PSS warp, Mario can hold the corner of 1687/1688 and 1689 on floor 1220 from 535 through 2102, then launch an airborne butt slide at +273.629425 using B and (0, 120). Both A histories reach the launch. It is 1,142 units uphill of Rory’s corner and leaves Mario traveling west off the road. [B on 2090](../instrumentation/fast-reset/rory-arch.md#two-flights-from-the-arch) instead gets Mario to the finish room through a +234.207 bounce on 1585, but the gap reaches only 449.839. B on 2100 gives a +248.535 bounce on platform 1394 and freefall with height to spare on the wrong side of wall 765. Neither gets the star.

**[Releasing A after the platform bounce gets under the roof](../instrumentation/fast-reset/rory1394.md).** B with (100, 67) on 2068 leads to a rebound on 1395 at +223.560486. Let go of inherited A on 2096. On 2108 Mario is inside the tunnel in freefall at +219.521896 and yaw −9931. Keeping A held leaves him 289.5 units higher against 765. A up throughout reproduces the crossing. Every no-button stick on 2109 hits 772 in the JP check, then a centered input gives −16. The same stick sweep with B or B + Z also ends at −16. Z alone stops Mario for a ground pound at the entrance. A dive from the original 1394 rebound gets through at +37.398. Both crossings still lack a way down the tunnel at useful speed. The new [platform proof](../proofs/RoryPlatform.v) explains why Mario loses steering. Within the documented bounds, he leaves every support that could keep him in airborne butt slide before he can face −8192.

**[The two rails near the tunnel](../instrumentation/fast-reset/rory-rail.md)** give different problems. From the upper arch, the controller reaches 1131 at +247.028 and 1133 at +240.108. Both rebounds give freefall over the void. [Rocq](../proofs/RoryRail.v) excludes landing on 981 or 982 on a terminal fall from Y −3650 to −3635 with the specified floor, yaw, steering, speed and net motion limits. It leaves earlier steering changes and larger pushes open.

**[Going around the rail](../instrumentation/fast-reset/pinBypass.md)** works at low speed. B on 544 gives a +69.658 airborne butt slide. Mario clears 894, gets a single 1050 push and returns to the road on 1584 at +49.390 with either A history. That is a different flight from the supplied +301.118 launch. From the faster floor 982 returns, the new +229.610 airborne slide starts on 1131 about 1,925 units below the rail.

**[Two downhill turns on the east side](../instrumentation/fast-reset/pinReturn.md)** work from floor 982 via 1191. All 17 selected 1701 and 1663 drops reproduced with JP controller inputs, but none of the 2,601 continuations per A history landed on 1541. [Rocq](../proofs/PinReturn.v) shows those ordinary reflections cannot turn eastward travel west. The direct approach under the stated bounds needs at least 353 extra units westward during the subsequent fall. All 1,539,580 projected drops with speed magnitude at least 295.79 and Y ≥ −2024 were instead uphill of the target and moving farther uphill. I would look for a fast, downhill **and westward** approach on the road side before freefall begins. No controller-only box-star pickup is known.

## Where to aim

The target is the corner at the downhill end of **floor 1541**, where the short end face of the rail (wall 894) meets its long side (1050). They meet at X 1456, Z −2810. The game pushes Mario back to about **(1480, −1942.605, −2786.16)**. The supplied starting position is roughly 700 horizontal units away.

| Approach | Forward speed | Facing | What happens |
| --- | ---: | ---: | --- |
| [Downhill from entry](../instrumentation/fast-reset/rory-downhill.md), 546 | +71.400 | −31412 | Braking, both walls once, then floor 1584 |
| [Camera change after charging on 982](../instrumentation/fast-reset/rory-access.md), 3707 | +281.884 | −8901 | Both walls in deceleration, then freefall |
| [Fast approach from 982](../instrumentation/fast-reset/rory-access.md), 3689 | +296.838 | −4196 | Within 3.181 units, only 1050 |
| Rory’s edited state | +295.800 | −24075 | Already braking downhill, stays at the corner, collects |
| Alternate prepared braking start | +288.000 | −24368 | Stays, launches at +301.060, collects |
| Prepared freefall above 1541 | +306.581 | −24368 | Lands at the corner, leaves on the next update, collects |

### How to reach it from normal entry

Use Kieran’s opening through sample 479 after the standard castle window warp. The castle approach itself can be prepared. Keep A held across the warp, or leave A up throughout PSS for the access test. Press B with (−86, 60) on 480 to roll out of the dive slide. Keep that stick without B through 501. Use (−110, 127) on 502 for one walking update, centered C-up on 503 and center without C-up thereafter. Mario enters braking on the flatter road 1231 at +47.600. On 546, he reaches both walls **0.039 XZ units** from the pin. On 547, only 1050 pushes him. Even allowing any of the 4,096 sine-table directions on that next quarter-step, he moves about 17.79 units before corrections. The X gap to the end face alone is almost 24.

In the other direction, the [982 camera route](../instrumentation/fast-reset/rory-access.md) reaches both walls within 0.020 units of the pin. Its velocity points uphill. First-person deceleration ignores the stick through the drop. In the calculator’s 1,381,711 starts, all 39,797 supported ground observations at magnitude at least 295.8 (game float) on 1220 or 1541 pointed uphill. These are repeated observations from a restricted family. They do not exhaust the controller paths.

The [braking checks](../instrumentation/fast-reset/rory-brake.md) explain why a last-moment C-up tap does not fix the problem. On 1541, walking, turning around and crouch sliding check for a slide before entering braking. First-person input can keep an existing brake going. It also locks in existing deceleration, which has different wall behavior. The tested alternatives include neutral timing, delayed C-up, jump kick, Z plus C-up, dive, rollout, braking B, slide steering and camera changes. The closest approaches still lack a sustained fast pin. With B on 546, the downhill approach can go straight into airborne butt slide at +72.149, but the fastest example enters knockback one update later.

## Can a fixed braking angle get in and stay?

**[Rocq rules out a direct three-pair approach from the flat road](../proofs/RoryArch.v)** under the conditions below. The 546 controller hit and the long charge at the upper arch can both be genuine. Starting far enough to the right to hit the arch on a diagonal is possible. The same angle at Rory’s corner would need more road to the right.

* The proof checks the 1,126 static triangles in each build. Take the beginning of the braking leg on a positive-normal triangle above the death plane, at projected Z ≥ −3000 and with the game’s single-precision normal Y passing the flat threshold 0.9998477f. Allow one unit of uncertainty in X and Z. For this three-pair statement exclude the **tops** of the arch, triangles 1697 and 1698. The remaining starts satisfy X − 0.48 Z ≤ 2739.68.
* A paired incoming query is at X 1405 through 1456.05 and Z from −2810 minus the radius minus 0.05 through −2809.95. After it, assume a reset within 0.4 unit of X = 1456 + radius and Z between −2810 + radius − 0.7 and −2810 + radius + 0.05. Radius is 24 or 50. These are explicit contact hypotheses. A different combination of pushes can fall outside them.
* A fixed direction with at least 0.48 units west per unit downhill cannot reach even the first query with at most 14 units of net increase in X − 0.48 Z beyond its intended travel. A shallower direction can make a repeat only by moving from a 24 query to a 50 query. It cannot do that twice in a row. This part allows 0.2 units of net decrease in the same expression beyond the intended motion between contacts.
* `ordinary` derives those error budgets for up to 9,686 ordinary ground quarters to the first pair and 138 between each pair, at a fixed facing and speed sign. It uses the binary32 step with the floor grade in [0, 1], direction components in [−1, 1], speed magnitude at most 512, positions in the standard coordinate range and at most 1/4096 additional discrepancy per axis per quarter. Speed and floor grade may change. The separate `triple` theorem permits any number of segments and other corrections within the net budgets.
* Even allowing the **roof**, `barred` checks the generated direction tables for every positive-speed yaw from −25600 through −22529, including Rory’s −24075. At those angles the first pair is impossible within 7,900 ordinary quarters under the same step assumptions.

These are local geometric exclusions. They leave changes in facing or action, larger intermediate wall effects, landings, a different kind of contact and a route that only needs one hit open. The proof uses the flat-floor test as a premise. It does not establish from full game execution that every possible start of braking satisfies it.

## Why the corner works

In the JP movement code, `act_braking` applies `apply_slope_decel` before the ground step. On this very slippery slope, braking subtracts 2 × 0.2, then the downhill term adds about 5.3 × 0.099282. The observed gain is **+0.126190 per update**. The corner cancels most travel while the game keeps that speed.

The [local strip calculation](../instrumentation/fast-reset/rory_strip.cpp) reproduces the following steady cycle. The coordinates are the proposed XZ before wall resolution on the fourth braking update.

| Quarter | X | Z | Pushes in order | Radius |
| --- | ---: | ---: | --- | ---: |
| 1 | 1425.459 | −2835.749 | 894 then 1050 | 50 |
| 2 | 1451.311 | −2810.046 | 894 then 1050 | 24 |
| 3 | 1425.459 | −2835.749 | 894 then 1050 | 50 |
| 4 | 1451.311 | −2810.046 | 894 then 1050 | 24 |

The last quarter ends with lower-body corrections. The upper wall check does not report a final bonk that would end braking. The JP replay also records the four pairs. Touching both walls once is a much weaker condition.

**The quoted speeds are specific to Rory’s line.** At the original X, Y, Z and yaw, a sweep of 3,142 starting speeds (1.0 through 315.1 in steps of 0.1) found 118 values, +295.7 through +307.4, that reached +315.1 in the corner band. The calculator stops outside the two road triangles or on unsupported movement. It models downhill braking and does not include ceilings or general actions.

Two adjacent single-precision inputs show the sensitivity of the third braking update. The calculator gives the proposed fourth-quarter Z and JP replays confirm the outcomes.

| Start | Proposed Z | Result |
| ---: | ---: | --- |
| +295.651184082 | −2809.999756 | Misses 1050 and falls off |
| +295.651214600 | −2810.000000 | Catches 1050, charges and collects after 155 total braking updates |

This is a local boundary. A prepared +200 start at the original yaw stays in braking through +260.704 and falls out one update later. Changing the approach to (1950.092, −1895.611, −2315.490) and yaw −24528 lets **+283** reach +315.178 after 255 braking updates. I have no pickup from that setup. Holding the original +295.8 line without B reaches **+401.168793** on braking update 835 and falls off at +401.294983 on 836. No pickup was verified from that late departure. None of these checks is a global minimum or maximum proof.

**[A slow start at the pin](../instrumentation/fast-reset/rory-archive/README.md)** can stay much longer than the +71.4 controller approach suggests. With position, braking and yaw −24544 supplied, +46.900002 reached +282.513031 after 1,867 updates in JP. Mario fell off one update later. In the separate calculator grid, +281.9 was the lowest sampled start to reach +315.1 at this position. No controller approach to either prepared start or pickup from them was established.

## How much speed can the pin hold?

**+418.456848 is the highest confirmed braking reading in this test.** That requires supplying Mario already at the corner with a different facing. Rory’s own starting pose holds to +401.168793. The fastest successful release I found from his pose was much earlier, at **+316.242798**. These are separate prepared JP tests with inherited A. None starts with a controller route into the high-speed pin.

| Prepared start at +295.799988 | Yaw | Last braking update | Still pinned | Next update in freefall | Speed after B instead |
| --- | ---: | ---: | ---: | ---: | ---: |
| Rory’s incoming position | −24075 | 835 | +401.168793 | +401.294983 | +386.637878 |
| Same position, changed facing | −24128 | 848 | +402.809265 | +402.935455 | +388.166473 |
| Already at the corner | −24544 | 972 | +418.456848 | +418.583038 | +403.039520 |

The [braking calculator](../instrumentation/fast-reset/rory_speed.cpp) tries one yaw per sine-table bin at each position. It ranks at least two consecutive updates with both pushes in all four quarters, ending in the band on 1541. Four bins qualify from the incoming position and 58 from the [prepared corner](../instrumentation/fast-reset/rory-archive/README.md#at-the-original-pin). JP Wafel reproduced the two best holds. Pressing B on the next input instead of continuing to brake gives the last column with Rory’s stick. All three late departures go into knockback before the road bounce.

**Why the speed eventually runs out.** In the ordinary cycle a radius-24 correction leaves X in [1479.6, 1480.05] and Z in [−2786.7, −2785.95]. To catch both walls with radius 50, take the next proposed X ≤ 1456.05 and Z ≤ −2809.95. The static planes require Z ≥ −2860.05 at 894 and then X ≥ 1405.60 at 1050, allowing 0.01 distance error. That leaves at most 74.45 X and 74.10 Z movement. With 0.001 more per axis for position arithmetic, floor normal Y ≥ 0.995 and direction length ≥ 0.99999, the quarter’s speed is below **422.286**. This is a local calculator bound for a direct 24-to-50 pair on 1541. It excludes neither different contact patterns nor larger corrections. The global maximum is unknown.

## Does waiting longer help the pickup?

The [release replay](../instrumentation/fast-reset/rory_release.py) tests every hold from braking update 3 through 835 on Rory’s prepared line. It shifts the entire recorded tail with B. The movie labels from 154 onward stay relative to that input. **Five of 833 holds collect** with the recorded sticks, updates 153 through 157 inclusive. All five break the box, spawn its star and collect it.

| Braking updates | Speed before B | What happens |
| ---: | ---: | --- |
| 152 | +314.980896 | The gap at movie label 210 is 499.775, below the freefall requirement. |
| 153 | +315.107086 | The gap is 500.062. Mario collects. |
| 154 | +315.233276 | Rory’s timing. The gap is 500.350. Mario collects. |
| 157 | +315.611847 | The gap is 500.925. Mario collects after launching at +305.310. |
| 158 | +315.738037 | Wall 767 gives backward air knockback at label 188. |
| 192 | +320.028503 | Wall 766 gives knockback. |
| 270 | +329.871338 | B leaves Mario in grounded butt slide. |

A second test varies only the B stick on 19 selected later holds. Of 2,432 combinations, 1,512 go straight into airborne butt slide. Five of those reach freefall on the reference label 211 and collect. **Hold for 162 total braking updates, then press B with (−127, −61)** and use Rory’s inputs from label 155 onward. Speed goes from +316.242798 to +305.221619 at yaw −23616. The clearance is 500.542. This buys eight extra charging updates compared with the movie, while keeping the launch near +305. Other follow-ups may allow a wider range.

The +401 to +418 speeds cannot be assigned to the [upper arch](../instrumentation/fast-reset/rory-arch.md) or the [985 relaunch](../instrumentation/fast-reset/rebound1585.md). They occur at different walls. The unresolved part of Rory’s line is entering and holding the corner at useful speed. The prepared +288 pickup already shows that getting all the way to +401 is unnecessary.

## How Rory gets the star

The raw state gives X 1998.169678, Y −1895.657471, Z −2315.461914, speed +295.799988 and facing −24075. Its cached floor height is −4075.867188, while the static terrain query gives 1541 at −1895.611328, only 0.046143 above Mario. The first native observation, sample 0, is already one movement update later. This is why the recorded 153 centered C-up inputs correspond to 154 braking updates from the edited pose.

| Movie sample | Observation in the native JP replay |
| --- | --- |
| 2 | Both walls catch Mario at +296.178558. |
| 152–153 | Speed goes from +315.107086 to +315.233276. |
| 154 | Release C-up, press B with (−117, −49). Airborne butt slide begins at +304.948914 and yaw −23604. |
| 155 | The camera request clears. |
| 194 | Bounce on 1585 with vertical speed +37.5. |
| 210–211 | The height above 778 exceeds 500. Freefall begins at +254.592270. |
| 220 | Press Z near (−6481.162, −4400.400, 5815.878) for ground pound. |
| 224, 233, 336 | Box breaks, its star appears and the same object is collected. The star count goes from eight to nine. |

B enters moving punch. The slide test runs before the inherited-A jump-kick test. Facing downhill selects butt slide. Its first movement uses the high velocity before the stored slide vector is capped. Mario leaves the ground on that update, and `update_air_with_turn` allows up to 512 yaw units of turn per update. The bounce redirects vertical speed. After 30 updates, `act_butt_slide_air` tests whether the height over the current floor is **strictly greater than 500** before moving. The reference JP simulation has 500.350 units at the end of 210. Freefall then allows Z.

**A matters at the bounce.** The original recording begins with previous buttons clear and registers A plus C-up on sample 1. In a separate native control, only the previous A state was set to held before the first input. Sample 1 then registers C-up alone. All 457 logged records match the original outside the button columns, including the pickup. This demonstrates compatibility with inherited A from the supplied situation. The edited clip alone cannot certify a half-press route from entry.

With A removed, the first difference outside the button columns occurs at 195. The ascent check in `mario_step.c` quarters +37.5 to +9.375 instead of applying ordinary gravity to +33.5. By 211 Mario is 386 units lower, still in airborne butt slide. Z on 220 misses the ground pound. This does not exclude a different zero-press finish.

## Two ways to change the finish

### Lower braking entry

The [JP comparison](../instrumentation/fast-reset/rory_pin.py) supplies a braking pose and camera request once per branch in a separate game context. It then uses controller inputs. Sample numbers from B onward are aligned to Rory’s release, even when the hold duration changes.

* Releasing one update earlier at +315.107086 works. Starting at +295.7 with the original timing also works.
* From (1974.769, −1895.611, −2315.963), yaw −24272 and +290, hold centered C-up for 154 braking updates. B with (−127, 12) followed by (−120, −40) and the recorded tail collects.
* From **(1966.603, −1895.512, −2314.601), yaw −24368 and +288**, brake for 151 updates to +307.054718. Use B with (−127, −12), then (−127, 0). The flight turns toward +1150 with the camera-relative stick choices in the script. Launch speed is +301.060486. The gap reaches 500.1875, enough for freefall and the pickup.
* Reversing Rory’s speed and turning around by 32768 gives **−295.8 at yaw +8693**. The same pin reaches −315.233276. Facing uphill selects stomach slide when released. Among 66 B inputs, 58 stay in stomach slide and eight reach ordinary freefall. Rory’s B stick gives freefall at −307.398. None starts the steerable airborne butt slide. The [negative-speed test](../instrumentation/fast-reset/rory_landing.py) concerns these releases only.

### Skip braking by landing directly

The [landing test](../instrumentation/fast-reset/rory_landing.py) starts in prepared freefall at **(2199.199, −1863, −2095.079), +306.58091, yaw −24368, vertical speed −20**. A is already down. Four updates over the road lead to a landing on 1541 without either wall. The first landing cancel in `common_landing_cancels` takes the slope slide before the ordinary landing slowdown. No B or C-up is used. These sample labels align the launch with Rory’s 154.

| Relative sample | Raw stick | Result |
| --- | --- | --- |
| 150–152 | (−89, 86), (−96, 77), (−103, 68) | Freefall, gap closes to 2.218 units |
| 153 | (−108, 58) | Land at (1480.003, −1942.605, −2786.195) at +307.180878 |
| 154 | (−43, −115) | Airborne butt slide at +301.118103 after pushes 894, 1050, 894, 894 |
| 194–211 | Steer through the bounce | Gap reaches 500.282, then freefall |
| 220 | Center plus Z | Ground pound, followed by pickup at 336 |

The script converts the +288 finish’s intended directions to raw stick positions for the current camera. It then restores the prepared start and replays the selected raw inputs unchanged. Holding A works. Removing A with those same inputs misses.

Varying initial X and Z independently from −48 to +48 in steps of six gives 289 prepared starts. **Seven** collect with the identical raw sequence. **63** collect when recalculating stick directions for the camera. Both checks require the scheduled landing at 153, airborne slide at 154, freefall at 211 and box by 228. They do not exclude later successes. These are samples on a grid, not a continuous tolerance or a probability.

## What can actually get into that freefall?

**The [upper-road replay](../instrumentation/fast-reset/rory_upper.md) gets the landing action from normal entry.** It touches down at sample 537 just 8.960 horizontal units from the example above, at +52.533 and facing −28708. On 538, 11,911 of 65,536 raw stick positions put Mario into the airborne butt slide. Each gets two pushes from 894. On the specific (−127, −30) launch, every stick on 539 gives backward knockback. These checks used no extra buttons and agreed with A held and A up. Some successful prepared launches also get only two 894 pushes. The pushes alone cannot diagnose success or failure.

**The [fast floor 982 route](../instrumentation/fast-reset/rory_approach.md) misses in the other direction.** It drops at +304.311, 78.280 horizontal units from the pin. Mario is moving uphill. Even the best inherited-A stick on the next update adds another 301.408 units of distance. Starting controller variations around 1193 and 1188 also left the motion unchanged. At 351,761 sampled drops with sufficient height, a simplified first-air simulation including wall corrections produced no landing on 1541 in 5,979,937 trials.

**[Rocq narrows the approach](../proofs/RoryApproach.v).** The working freefall starts too far east for an ordinary five-update fall in the verified westward heading and speed ranges. This excludes that approach to all 289 prepared starts. It leaves alternative touchdowns open.

**A [short catch](../instrumentation/fast-reset/rory-origin.md) trades the long fall for two other problems.** Supply an already decelerating +290 start at the corner and Mario drops at +289, gets pushed back onto 1541 on his first air quarter and can launch at +286.419. He can bounce on 1585, but the best tested clearance after the bounce was only 474.877. Rocq shows why extra steering alone is insufficient on that face under the stated motion bounds. A bounce with travel bounded by starting at 247 and gaining 0.16 per update stays strictly below 500. The new start itself still needs controller access.

**[The return through 890](../instrumentation/fast-reset/rory890.md).** The controller brings +269.884 through 890 into both walls. Rocq excludes ground support on the next quarter after the ordinary 890 or 1183 turn for an unchanged westward uphill heading, a next movement magnitude of 204–420, the small contact box on 1541 and the stated wall bounds. The other end of the road, 881, can turn Mario downhill but the observed +278.884 exit falls east. A different way to start braking on the way down now matters more than another faster uphill return.

## Different departures and a different bounce

**[The arch’s road bounce has a steering limit](../instrumentation/fast-reset/rory-arch.md#could-better-stick-choices-save-the-1585-bounce).** The JP replay reaches the finish room from the upper arch through 1585. Every B-only release stick at polls 2090, 2100 and 2103 that gave an airborne butt slide fell inside the tested launch bounds for each A history. [Rocq](../proofs/RoryFlight.v) rules out more than 500 clearance after the ordinary road rebound from this launch family, even with arbitrary stick changes each update. This closes one proposed way to regain freefall. The platform at 1394 is higher and gets freefall in the actual game. It needs a different direction through the opening into the finish straight.

* [Before 1193](../instrumentation/fast-reset/west1193_rory.md), the 3602 stick (−23, −118) improves the controller drop to +304.364. Its Z velocity is still +279.928. Ordinary turns on 1193 and 1188 always have that uphill sign for the tested incoming quadrant and reflection rules. The angles work on 894, 1690 and 881. The last of those needs additional eastward movement to get within reach. No such third turn is confirmed.
* [After 1188](../instrumentation/fast-reset/third-turn.md), both A histories can reach 894 and 1690 through extra turns ending on 890. At 894, one run stays on 1541 at +243.107 within 0.071 horizontal units of the pin, then drops. At 1690, two pushes leave Mario moving uphill at −249.784 in freefall. No downhill reflection or pickup followed. [Rocq](../proofs/RoryThird.v) shows why a lone push in the specified strip needs X exactly 1456 to keep ground support. Other simultaneous pushes can change X.
* [From the upper road](../instrumentation/fast-reset/upperfast.md), the controller landing on 1541 improves from +52.533 to +68.083. It stays grounded on the tested follow-ups. Earlier B on 505 and Z on 518 start freefall at +95.234, overshoot the corner and land on 895. A detour reaches 1023 at +102.335.
* [Floor 1417 and the higher rails](../instrumentation/fast-reset/rory-bounces.md) were tested from two supplied launches. 1417 shares the exact plane of 1585. All 1,648 tested follow-ups crossed to 1585 immediately. The higher rails allowed freefall over the void or caused knockback. Rocq now bounds the extra drop from switching to another static floor by 2905/4825 units at the same Z. For the first 29 updates, ordinary rise and the +248 travel bound keep the gap below 499.760. With the +259 speed allowance, starting yaw −16384 to −6500 and turns up to 512 per update, it stays below 500 under the stated displacement and height limits. These results include bounces starting on 1410, 1417 or 1585 in JP and US.

## Reproduction

The supplied JP movie and edited state belong to Rory Coughlan. Kieran’s opening supplies the ordinary PSS inputs. The user’s recordings, game data and native traces stay local. Mupen64-RR warned about the C.EQ.S comparison setting. The native runs reached the recorded pickup with A and wrote all 457 observations. The separate JP Wafel runs check the actions and events in a different game context. Their positions can differ slightly, for example by about 0.10 horizontal units at the reference ground pound. The alternate finishes are Wafel results.

Run from the workspace in PowerShell with local copies of the inputs. The optional `--native` argument to `rory_pin.py` checks the three existing CSV logs in the specified folder. The scripts do not generate those logs.

```powershell
$study = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset'
$py = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$base = 'build/pss-tyler'
$opening = "$base/into1044/fast44.m64"
& $py -B "$study/rory_downhill.py" $opening
& $py -B "$study/rory_pin.py" "$base/rory/pin.st" "$base/rory/pin.m64" $opening --native "$base/rory-emu"
& $py -B "$study/rory_release.py" "$base/rory/pin.st" "$base/rory/pin.m64" $opening
& $py -B "$study/rory_landing.py" "$base/rory/pin.st" "$base/rory/pin.m64" $opening
```

With the existing JP surface table and Ubuntu-24.04, run the local projection from the workspace.

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$study/rory_strip.cpp" -o build/pss-tyler/rory/pin
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$study/rory_speed.cpp" -o build/pss-tyler/rory/rory_speed
cd build/pss-tyler/corner-study
../rory/pin
../rory/rory_speed
```
