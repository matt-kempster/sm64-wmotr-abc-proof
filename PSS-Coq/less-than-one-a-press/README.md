# Princess’s Secret Slide · Box-star route study

Can Mario break the box and take its star with less than one A press?

## Speed available for the route

The [speed report](docs/speed.md) records four controller-reached charging spots, seven working prepared landings and the [Coq limits](proofs/MainTheorem.v) for ten surveyed cases. The strongest freefall release in the verified runs is −401.375183 on floor 1131. A dive reaches +373.625092 for one update. A different route keeps positive speed for four updates starting at +358.924561. The global speed maximum and minimum approach speeds are open. See the [build and replay guide](docs/guide.md).

## Route status

**Mario can reach both rail entrances at Z ≈ −2760 from normal PSS entry, charge to about 200 speed, and hit wall 1044 at the exact reference position from the east side. Kieran’s lower buildup gives a separate route to 1044 in the correct action. Neither tested approach has the required motion to reach nim’s T11 spot without changing the game state. The controller-only box-star route remains open.**

## Two more upper charging spots and a direct entry at wall 1044

**From above.** Mario can chain the previous crossbeam charge into a second charge at wall 881. He reaches −200.853, then the side wall pushes him onto the road. On sample 4677 with A released he hits 1044 at (1480.072998, −2142.602295, −4360.922852). All three coordinates match the eight-reflection line at single precision. He leaves in a stomach slide at −83.586, yaw 8950. At the other rail entrance, wall 894, Mario can charge independently through 1,936 cycles and fly past the 1044 area at −193.527. Both upper spots fall well short of the known +360.845 start.

**From below.** A controller-only approach with A released reflects off 1044, 1186 and 1041, then goes to 1188. With A inherited the closest hit in first-person deceleration comes within 0.003 units of the target at −212.426, yaw −17064. Another approach has +311.413 one update before 1044. Of all 65,536 supplied yaws there, 913 give the four scheduled reflections through 1189 and none gives both T11 contacts at the scheduled time.

**Conditional finishes.** With A held from before entry, supplying −345.845 and yaw −11826 just after the lower return hits 1044 leads to both T11 contacts on 2168 and collection of the box’s own star on 2340. The upper route also needs the deceleration action and first-person camera mode supplied. It then reaches T11 on 4690 and collects the star on 4862. Both US and JP reproduced both finishes. The same controls without the changes left the box intact.

nim identified T11. Kieran developed the reference recordings. [Results and replay guide](hsg/upper-alternatives/README.md) · [East rail](hsg/upper-alternatives/rail.md) · [Lower return](hsg/upper-alternatives/west.md) · [Geometry screen](hsg/upper-alternatives/mesh.md)

## Charging on the upper rail

Kieran’s approach can stop on the crossbeam at Y = −1370. Walk toward its right end, face uphill and crouch-slide off. Mario lands backward on floor 1541 at −9.252. Alternating between the edge and freefall for 1,312 cycles, then leaving the edge once more, gives −200.874. The US game and Wafel JP reproduced this from normal PSS entry with A released or held from before entry.

At 200 speed toward −Z, an airborne quarter-step covers the full 50 units to the side of the barrier. Of 65,536 next sticks with all buttons released, 8,420 returned to the narrow edge. The fastest return had −199.999527. A different return let Mario reach −200.967 on the next departure. On the path to the eight reflections the side wall pushes him to X = 2225. His speed briefly reaches −201.014, then falls to −98.982 as the slide uses its capped velocity.

Keeping the controller-reached position and supplying the deceleration action, first-person camera mode, +360.845 speed and yaw −19498 once yields all eight reflections and both T11 pushes. In JP, omitting any of the four changes misses the scheduled sequence. With A already held, the supplied launch leads to the box break on sample 3308 and collection of its child star on 3423 in both US and JP. The same inputs without the change leave the box intact. With A released the supplied launch still reaches T11 in JP, but a later rebound loses height and the tested finish misses the box.

nim identified T11. Kieran developed the reference recordings. [Upper-rail inputs, measurements and controls](hsg/upper-charge/README.md) · [Where the quarter-step limit comes from](hsg/upper-charge/charge.md)

## One update before wall 1186

**Normal-entry runs.** With A released, Mario approached 1186 at −248.925 and yaw −14663. The US game recorded 1186 on sample 2144, 1041 on 2148 and the neighboring wall 1188 on 2152. A faster approach arrived at −294.923 but traveled toward +Z. With A held from before entry, Mario reached (2050.06567, −2173.18115, −4647.67236) at −260.024 and yaw −21971 on sample 2114. He hit 1186 on the next update and went to 1048.

**Changing direction alone.** From that held-A position at the reached speed, 2,537 of the 65,536 possible starting yaws sent Mario through 1186, 1041 and 1189 in order. The three reflections came on updates 1, 5 and 9. None of these neutral-stick continuations reached the paired T11 push by update 20.

**Supplying speed and direction together.** Keeping the controller-reached position and action, a single change to speed and facing at 2114 gave the three reflections on updates 1, 4 and 7. Both T11 faces pushed Mario in quarter-step four of sample 2124. Stick (30, −37) landed him on 2125. He broke the box on 2181, its child appeared on 2190, and he collected that same star on 2296. The identical-input control left the box intact. The stock US game and JP replay agree. Both carried A into PSS with no new press.

**Where the speed goes.** Following the measured road sections in uninterrupted deceleration, with no extra net travel from wall pushes, requires at least 384.845 speed at the finish-room exit. Kieran’s recording has 377.082 there. A prepared upper-road approach generates the desired −343.845 and −11826 through a reflection on 1044, then continues to the three requested walls and both T11 contacts. Reaching that approach from the normal spawn remains open.

nim identified the T11 overlap. Kieran developed the reference finish and the speed-buildup recordings. [Controller inputs, full replay and search scope](hsg/pre-1186/README.md) · [Speed and road length](hsg/pre-1186/budget.md) · [Eight reflections on the upper road](hsg/pre-1186/geometry.md)

## One update before wall 1189

| Approach | Distance¹ | X velocity | Z velocity | Signed speed |
| :--- | ---: | ---: | ---: | ---: |
| Kieran’s reference | 0 | +228.415 | −248.930 | −337.845 |
| A held, closest position | 8.32 | +78.270 | +281.153 | −291.844 |
| A released, backward approach | 106.56 | +199.187 | −172.354 | −263.403 |
| A released, forward approach | 68.17 | +207.112 | −194.180 | +283.904 |

¹ 3D distance in game units from Kieran’s sample 5 at (1804.984, −2263.715, −5673.717). A negative signed speed means Mario is moving backward relative to his facing.

**Which runs hit 1189?** Both A-released approaches in the table hit wall 1189 on the very next update. The forward approach bounced just 0.22 units from Kieran’s reflection point. Neither went on to hit both rails at T11. The closest held-A approach was already traveling toward +Z when it passed Kieran’s position.

**What happens with the incoming motion supplied?** On stock US sample 2098, Mario reached (1797.874, −2264.104, −5669.424) by controller input with A held from before PSS entry. I supplied signed speed −337.845001 and facing yaw −7734 once, keeping his reached position and action. On 2099 he bounced off 1189 at +336.845. On 2102 he hit rails 903 and 1034 in the fourth quarter-step. Stick (36, −51) landed him back on the slide on 2103. He broke the box on 2159, its star appeared on 2168, and he grabbed that same star on 2274. The box was its parent and Mario’s used-object field identified that child. The same controller inputs without the two supplied values left the box intact in PSS. No new A press occurred in either run.

**Where can Mario generate the velocity himself?** With A released, Mario matched both velocity components bit-for-bit on a wall-free update at the sloped entrance to the chute from the finish room. On sample 2049 his position changed by (+227.638, −248.082) in X/Z as he climbed onto the slope. The next update switched him from walking backward to sliding, and two updates after the match his signed speed was −97.316. All 200 tested combinations of stick position and B, Z and C-up also entered the slide on the next update. A second exact match beside finish-room wall 733 produced zero X displacement. Both runs show where the incoming velocity can be generated, still far from wall 1189.

**Connecting 1186 to 1189.** A prepared start at (2050, −2173.18, −4647.67), signed speed −343.845 and facing yaw −11826, feeds walls 1186, 1041 and 1189 in order. Six updates in, Mario matches both incoming velocity components at Kieran’s position to within 0.00013 units. Both T11 contacts and the following landing were reproduced on US and JP. The [1186 experiment](hsg/pre-1186/README.md) tests how closely controller inputs can reproduce this start.

nim identified the T11 overlap. Kieran developed the T11 reference and the separate speed-buildup recording. [Replays, controls and scope](hsg/pre-1189/README.md) · [Open questions on the private site](https://pss-box-star-notes.tra38.chatgpt.site/questions.html#before-wall-1189)

## Turning west on the uphill return

An earlier uphill reflection sends Mario west at more than 333 speed with zero new A presses. Wall 1204 turns him east again before T11. A separate zero-A line reaches Kieran’s successful reflection point on wall 1189 within 0.0072 units, at +262.475. A continuous controller-only route from the buildup through T11 to the box star remains open.

**An earlier reflection is reachable.** With A released, Mario hit wall 1007 on stock US sample 2059, at (−987.05, −2971.69, −3917.73). His signed speed was −334.505 and his actual horizontal velocity was (−263.390, −206.202). He was traveling west but also toward −Z, 51.59° from Kieran’s working T11 heading. Three updates later wall 1204 turned him east at +331.505. His closest end-of-update position on that run was 175.84 units from the working corner, at +309.505 moving east. A separate held-A run reached the same wall sequence at −334.405 and +331.405 with zero fresh A presses in PSS.

**The wall that feeds T11.** In Kieran’s successful reference, Mario approaches the east wall on sample 5 at (1804.98, −2263.72, −5673.72), signed speed −337.845 and horizontal velocity (+228.415, −248.930). On sample 6, wall 1189 reflects him at (1881.90771, −2254.76538, −5831.68701) to +336.845, with velocity (−327.490, +78.836). Three updates later he contacts both T11 faces, then lands on the following update. nim identified T11 earlier. Kieran developed the reference recording and the separate speed-buildup recording.

**Reaching that wall from the normal spawn.** A stock US controller-only run with A released reaches (1881.91101, −2254.76538, −5831.68066) at sample 2122, just 0.0072 units from the successful reflection. The outgoing speed is +262.475, 74.370 below the reference, and the heading is 6.50° away. In a JP replay, substituting just the reference speed or just the reference yaw misses the paired contact on the next four updates. Supplying both at that reached position gives both contacts three updates later. Kieran’s next stick (104, −56) lands Mario back on the slide with A released. The US cartridge replay confirmed the paired contact on sample 2125 and the landing on 2126 after supplying both values. This isolates the remaining incoming speed and heading for this version of the route.

The search aimed specifically at wall 1189 and retained 41,941 different controller-generated returns. None produced the paired T11 contact in the tested continuation. From the measured +262.475 reflection, one starting yaw in each of the game’s 4,096 direction bins also missed the pair over seven neutral updates. These finite checks leave faster approaches and later input changes open.

A second stock US test starts one wall earlier, at a controller-reached position (1701.54, −2276.40, −5715.23), where Mario naturally has +293.182 speed. Supplying +362.417 and facing yaw 24290 produces a wall-1189 reflection followed by both T11 contacts on the fourth update at −358.417. The following update lands on the slide at −356.067 with A released. This gives a different incoming line with a verified landing. A bounded JP search of 17,000 continuations from ten nearby prepared landings found no box break. [Incoming-line verifier](hsg/earlier-reflection/verify-incoming-reflection.py)

**Passes near the corner.** Another zero-A return came within 59.56 units of the verified corner at −315.592 but traveled 70.58° across the reference departure. A held-A variation passed within 48.00 units at +311.986 heading east. Six updates later its heading was within 8.88° at −305.986, 301.20 units away. None of these controller-only runs broke the box.

[The one-update-earlier test](hsg/pre-1189/README.md) now includes a complete conditional box-star finish.

[Questions to investigate further](https://pss-box-star-notes.tra38.chatgpt.site/questions.html) · [US observations](hsg/earlier-reflection/us-milestones.csv) · [Zero-A controller suffixes](hsg/earlier-reflection/zero-a-suffixes.csv) · [JP replay and reflection controls](hsg/earlier-reflection/replay-reflections.py) · [Held-A replays](hsg/earlier-reflection/held-reflections.md)

## How Kieran builds speed inside the slide

**The lower rail.** The US recording enters PSS at its normal spawn with zero horizontal speed. After a dive, rollout, second dive and ledge climb, Mario slides backward against the lower outer rail before the finish straight. At (−6972, −3926.24, −1828) he alternates between stomach slide and freefall. Each landing and departure adds about 0.53 speed in magnitude over two updates while Mario stays nearly still. All 2,173 recorded controller polls have A released.

**Where the speed goes.** Mario first passes 333 in magnitude on sample 1727, in freefall at −333.087494, facing toward −Z and moving toward +Z. He peaks at −401.375183 on sample 1987. Upon release he crosses the finish room, turns at its back wall and travels uphill in the decelerating action. A wall reflection puts him at +356.082489 on sample 2038. At +333.082489 on sample 2061 he is at (−1097.43, −2760.86, −5694.51). His closest quarter-step to the working corner is later, at speed −323.082489, about 700 horizontal units away and traveling 124° from the required direction. The box stays intact.

**Changing the finish-room turn.** A controller-only variation reached (1021.26, −2365.86, −5617.65) on US sample 2078, 24.0 units in 3D from the verified corner. Mario was grounded and decelerating at −291.32, traveling 70.6° from Kieran’s successful T11 departure heading. Another turn reached (1035.33, −2369.22, −5655.11) on US sample 2109, within 52.9 units and 3.8° of that departure heading. Mario was still decelerating backward at −283.18 there. The verified +333 butt-slide finish begins facing the direction of travel. Across 45,550 distinct returning states tested in the JP simulation by changing the rail release and finish-room controls, the search recorded no paired T11 contact. It detected the paired contact on the known working line.

**Carrying A into the slide.** Simply holding A over the original inputs makes Mario jump-kick at the opening B press. A revised opening, a Z input farther down the course and different steering at the rail preserve the inherited hold. The US replay reaches −401.168, and one changed stick input during the release gives +355.512 uphill and −322.512 at the T11 bend, with zero new A presses in PSS. The US check initialized the previous A-button bit in the castle state. The JP simulation carried A through the ordinary warp from a prepared position outside the castle window.

**Other places to charge.** On the opposite edge of the lower slide, around (−5742, −3925, −1828), a JP test started Mario in a prepared backward landing at −100. Alternating slide and freefall built to −401.06, and Mario reached the finish-room floor at (−5806.94, −4587, 6122.52) at −357.91. He reached the back wall about 1,080 units to the right of Kieran’s line. A small search from that prepared charge passed within 232.5 units of the working corner at +272.10. In 12,000 controller variations from his original lower descent, the closest sampled position to this second source was 182.15 units away and 100.18 units below it. At a separate upper rail, ordinary US inputs reached (2275.875, −1826.06836, −1618) in a forward butt slide at +4.35. A prepared backward landing 0.125 unit away built from −100 to −200.97 over 1,609 updates before leaving the rail. A second input sequence, confirmed on the US game, landed at (2275.96167, −1826.06836, −1618), just 0.087 from a prepared −100 landing, on the same floor at +99.91 and with almost the same travel vector. Mario faced the opposite way, departed in an airborne butt slide on the next update and hit the wall one update later. A controller-only route into either alternative charging cycle remains open.

![Kieran’s US replay. The first panel plots speed against movie sample. The second maps the uphill return and the working T11 corner.](hsg/kieran-speed-and-return.png)

[US replay and reproduction notes](hsg/README.md) · [US measurements](hsg/original-us-milestones.csv) · [US return variations](hsg/us-return-variations.csv) · [Held-A buildup replay](hsg/replay-held-buildup.py)

## Building speed and bringing it to T11

**The working corner.** Starting at the slide entrance, 656 controller updates put Mario in butt slide at (997.48450, −2369.03833, −5618.12109). His facing and slide yaw both read 51505. His forward speed was +40.926998. In the stock Japanese ROM, changing only the magnitude of his horizontal motion to +333 and using raw stick (−85, +82) produced +333.824188 on the first movement update. Mario contacted the outer and inner T11 walls, became airborne, and landed on the following update. A was already held before entry. After the western bounce he reached the box, hit it on controller poll 172, and collected its own child star on poll 263. The child spawned on 181. These counts include the separate timed star’s cutscene. An independent +357 trial also collected the box star. The unmodified-speed control stayed grounded at T11 and left the box intact. nim identified T11 earlier, and Kieran developed the original US movie and savestate.

**A target before the corner.** In the JP simulation an incoming airborne butt slide also completed the route. Mario started about 418 horizontal units upstream, at (1404.51209, −2290.03833, −5711.49285), with +335.7 forward speed, −64 vertical speed, the same facing, and A held. Two neutral-stick updates landed him at the working corner at +333. Stick (−80, +85) then produced the two-wall departure and the same box-star finish. This test supplied the incoming airborne state. It gives a specific place, direction and vertical speed to target from farther up the course.

**One reachable speed source.** A run from the normal stage spawn reached +131.335876 before the first tunnel bend on the stock JP ROM. The stick aimed Mario across the entrance and a single C-up press with neutral stick started braking just before the slope. Gravity kept accelerating him downhill. At the bend a wall reflected his speed to −131.736053 and the next knockback update cut it to −32.805939. The regular butt-slide update scales the stored sliding vector back to 100 when it exceeds 100. An airborne approach or a different action matters for carrying high speed over several updates.

**A surface that generates enough speed.** The game treats the nearly vertical triangle on source line 868 as a floor. It advances a braking Mario horizontally by only about 5.6% of his speed per update while adding about 4.89 speed. On the stock JP ROM, a prepared +35 braking state passed +333.387573 in 61 updates in both tested directions. A B press at one departure carried +355.647095 into a steerable airborne butt slide. The setup supplied the position, support, facing and speed while braking was already active. A JP simulation of an ordinary freefall landing there returned Mario to freefall one update later, even with C-up active. Across 7,000 controller branches from the upper tunnel road, the closest sampled approach remained about 506 units from the face. Two separate searches totaling 46,000 branches from prepared high-speed states on or leaving that face found no onward landing within their stated limits.

**What an uphill return can do.** From the ordinary finish-room floor, a controller sequence reached C-up decelerating at +8.162. Replacing that speed with +466 in a JP simulation carried Mario uphill through the lower bends. On update 45, quarter two, the same outer and inner T11 walls registered at signed speed −421. Mario continued into empty space on the next update. This gives a separate test of speed preservation from the bottom and shows why the outbound direction at the walls matters. The ordinary castle-window warp also cleared both horizontal movement vectors in JP trials seeded at +400, −400 and +1000 on the final castle update.

**Where lower speed helps.** A different controller sequence reached (993.07983, −2369.00024, −5614.91357) at +66.471. Supplying +307 there let 1,824 of the 65,536 next raw stick pairs contact both T11 faces in the JP simulation. All raw sticks missed the paired contact at the tested +305 and +306. The +307 test establishes entry. The +333 corner above also has a verified finish.

[Stock JP measurements](normal-entry/aligned-gate-jp-retail.csv) · [Corner and incoming-flight replay](rail-entry/aligned-box.py) · [New corner inputs and finish](rail-entry/aligned-box-inputs.csv) · [Braking setups and stock ROM checks](braking-speed/README.md) · [Earlier reflections and normal approach](rail-entry/upstream-approach.md) · [Other corner entries](rail-entry/approaches.py) · [Finish-room return](rail-entry/finish-return.py) · [Steep triangle 868](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/levels/pss/areas/1/collision.inc.c#L868) · [Slope acceleration](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L314) · [Slide speed storage](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L225)

## T11 in the reference movie

nim found this Tyler spot earlier. Kieran developed the supplied movie and savestate demonstrating the high-speed route. A replay on the US N64 game confirmed the joint between the outer rail triangle on collision source line 903 and the inner rail triangle on line 1034.

The recording starts in the bend at +342.845 forward speed, decelerating with C-up active. At sample 8 Mario has +334.845. Three grounded quarter-steps later his feet are at (998.38812, −2368.90259, −5618.99902). The fourth aims at (918.58240, −2368.90259, −5599.78760) at +333.845. The upper wall check hits both faces in that order and Mario enters freefall above the death plane. On the next update the inner face alone pushes him back over the slide and he lands. The box reacts to the hit at sample 66 and spawns its star at 75. At 181 Mario collects that same star.

The original recording presses A after the rail event. Releasing A throughout preserved the rail event and missed the box. In a separate US replay, initializing only the prior controller A bit to held and then holding A reproduced the original gameplay observations through collection with zero new A edges. That validates the finish conditional on reaching the prepared state with A already held.

With position and heading fixed immediately before the fourth quarter-step, +332.6138916015625 still collected the box star. At +332.613861083984375, the very next lower speed the game can store, Mario missed. Both speeds produced the same airborne position on sample 9 after contacting triangles 903 and 1034. The faster replay landed on sample 10, hit the box on 66, spawned its star on 75 and collected it on 181. The slower replay landed on sample 11 and left the box intact through the final sample, 299. Both outcomes were reproduced twice using Kieran’s recorded inputs.

As a separate check, a descending sweep in 1/16-unit steps collected the star at every tested speed from +333.8125 down to +332.625. Every step from +332.5625 down to +332.0000 left the box intact. The adjacent-speed tests locate the local cutoff inside that gap.

The two-wall contact itself requires less speed on this exact line. At +332.097930908203125 the intended X rounds to 919, at the end of the outer face, and both walls register. One speed increment lower, +332.097900390625, the intended X is 919.000061 and only the inner wall registers. A mesh check covering all 1,610,556 distinct intended X/Z positions produced by nonnegative game speeds through 400 found a single two-wall contact interval, ending at +345.135009765625. The US game reproduced the adjacent hit and miss at both ends.

Reducing speed from sample 0 changes the approach before Mario reaches the corner. From Kieran’s saved position and heading, +342.744354248046875 still produced collection on sample 181. One speed increment lower, +342.74432373046875, Mario hit only the inner face, stayed grounded on sample 9 and left the box intact through 299. The original savestate starts at +342.845001220703125. Both experiments start inside the slide with prepared speed.

[Final quarter-step endpoints](rail-entry/speed-cutoff.csv) · [Descending speed sweep](rail-entry/speed-grid.csv) · [Savestate speed endpoints](rail-entry/start-speed-cutoff.csv)

## Two approaches from the slide entrance

On the road, analog input alone put Mario at (998.37341, −2368.90259, −5618.99805) with +64.693 speed in butt slide. This is 0.01474 horizontal units from Kieran’s last grounded quarter-step, at the same height. The velocity headings differ by 0.128°. With neutral input Mario next travels 15.81 horizontal units before wall resolution. The near inner wall, triangle 1038, pushes him roadward. Kieran’s working quarter-step travels 82.09 units before wall resolution. All 65,536 raw stick pairs with buttons released from the reproduced checkpoint contacted only 1038 and finished that update grounded in the JP simulation.

On the rail, press B to dive before the first slope. Remain in dive slide through the long bends. Press B again on the flatter straight before the lower bend to roll out. Aim for the inner railing at the end of the rollout. Our line lands on its top near (1365, −1904, −3304), slides off it, and lands again farther along the railing. It reaches (918.57184, −2277.01465, −5599.79590) at +81.175 in butt slide, supported by the rail-top triangle on line 1033. That is 0.01343 horizontal units from the recorded fourth quarter-step’s intended point and 91.888 units above its feet. At that height the game sees the rail as a floor.

Both independent sequences replayed on the stock Japanese cartridge image in Mupen64Plus from the level-select entrance. They also replayed in Wafel JP through the castle’s actual slide-window warp, starting from a prepared position in the castle. The controller records below begin after Mario lands and stands still in the starting room. Both routes worked with A released throughout and reached the same endpoints in a separate simulation with A continuously held from the castle, with zero new A edges in the slide. All in-stage movement came from controller input.

## A slow contact from underneath

In a separate JP game simulation, an explicitly supplied freefall state starts Mario at (1105.822, −2636.317, −5481.200), about 302 units below the track overhead, with velocity (−46.047, +45.922, −28.651). Horizontal speed is 54.233. With the controller neutral, the two historical wall faces are the first wall contact, on update 5. Mario lands on a downstream rail top on update 18. The approach uses an upward air step and has a different return from the movie’s grounded departure and next-update landing. A normal-entry way to reach that rising state is unknown.

Ground-pound startup can lift Mario, but all 360 stationary ground pounds tested from below the pre-input contact band were pushed outward before the first lift. In a separate static-mesh search, 292,527 modeled launches from the railing top with up to two changes of horizontal velocity produced no paired contact. A controller-only search also tried 18,000 continuations from seven dive-slide landings on the upstream railing, including 716 attempts to start a ground pound from freefall near the bend. None contacted both historical faces on the same update. Other trajectories remain open.

[Outer wall](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/levels/pss/areas/1/collision.inc.c#L903) · [Rail top and both inner-wall triangles](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/levels/pss/areas/1/collision.inc.c#L1033)

Run `normal-entry/replay.py --all-sticks` with the repository’s Wafel JP pilot Python. Add `--carry-a` to test the held-A setup. The two controller files use run lengths in game updates, N64 button bits, and raw analog stick axes. Each begins at the stationary starting-room state. The quarter-step CSV records the separate level-select cartridge replay. The original reference movie and savestate were used locally.

[Road corner inputs](normal-entry/corner-inputs.csv) · [Rail-top inputs](normal-entry/rail-top-inputs.csv) · [Road quarter-steps](normal-entry/corner-quarters.csv) · [US replay observer](rail-entry/README.md) · [Under-road test](rail-entry/under-road.py)

## The one-unit difference

The finish platform is at Y = −4484. We placed Mario in freefall 85 units east of the intact box, at X = −6300, Z = 5770, with zero horizontal velocity and vertical velocity −16. We pressed Z once. The two runs below differed only in starting Y.

| Feet above platform | Starting Y | Box | Box star |
| --- | --- | --- | --- |
| 60 units | −4424 | Broke | Collected on tick 157 |
| 59 units | −4425 | Broke | Missed through tick 190 |

Ground-pound startup lifts Mario by up to 110 units and briefly holds him there. At +60 the star’s appearance froze him during that pause. His feet were still at −4314 when the star’s hitbox turned on. At +59 the box broke one update later. On the first tangible frame Mario had already dropped 50 units to −4365, 40 below collection height. This one-unit comparison applies to the recorded pose, inputs and timing.

We checked that the spawned star’s parent was the box and that Mario used that same object when the star count went from zero to one. The separate under-21-seconds reward comes from the finish timer.

## Why the normal recovery stops short

The box is centered at (−6385, −4200, 5770). A B-button recovery from a dive slide starts with 30 upward speed. On level ground its eight positive vertical steps add to 128. Mario’s full-height 160-unit hitbox can therefore reach 288 above the platform. The active box begins at +274, giving 14 units of clearance for a rising hit from below. The settled star begins at +319, leaving a 31-unit gap. Its overlap requires Mario’s feet at least at −4325 and at most at −4115, with horizontal distance strictly below 117 for his standard hitbox.

The star stays over the box and becomes tangible after its appearance cutscene. A rollout has no Z transition into ground pound. Holding A from before entry can produce a jump kick from a punch, but the ordinary kick gains 60 units and also has no Z transition. Reaching the one-Z finish requires the right action as well as the right height. Here 0x means no A use and 0.5x allows an A hold carried from before entry with no fresh A press in the stage.

## What to explore next

1. **Try an earlier turnaround or a shortcut from Kieran’s lower charge.** Both [additional upper spots](hsg/upper-alternatives/README.md) stall near 200 in the tested cycle. The lower return already supplies the correct action at wall 1044. Under the [distance assumptions](hsg/upper-alternatives/west.md#search-scope-and-the-distance-problem), the approach one update before 1044 requires at least 386.845 at the chute mouth or 371.845 at the first bend. Kieran’s recording has 377.082 at the mouth. Look for a way to skip a road section or gain speed between the mouth and 1044.

2. **Score any reachable exit against both finishes.** A high line can be checked against the two-Z finish from above. A lower line is worth keeping if it reaches the intact box in a ground-pound-capable action. The demonstrated one-Z finish began 85 units east of the box, 60 above the platform, with downward speed 16 and zero horizontal speed. That gives the search another target. It does not establish a lower required speed at the Tyler spot.

3. **Test stored vertical speed only with a route back toward the box.** A rising dive recovery can store upward speed on landing. In other courses a punch off a drop can release that speed into ordinary freefall, where Z works. The finish platform is 103 above the surrounding floor, but its nearest outer edge is 319 horizontally from the star center. The central 200-unit neighborhood is solid, level platform. Even from the closest lip Mario must cover over 202 units inward to enter the 117-unit radius, after first leaving the lip. A stored +26 would still be at least 60 above launch height only on air frames 3–11 in a clean arc. A recording with inward momentum or a different release point would make this worth testing.

4. **Keep a slide-kick bounce as a fallback after a box break.** A no-A slide kick can turn half its downward speed into a rebound on its first landing. On the platform a post-gravity landing speed of −48 gives +156 of rise, three short of the full-height pickup requirement. At −50 it gives +169, ten to spare. For an unobstructed kick starting at +12 with gravity 2, the latter requires a drop greater than 510 units before the first landing. The 103-unit platform edge cannot supply it. The route needs a legal return after breaking the box, clearance for the airborne action and the right horizontal position during the rebound. A reachable pass high above the finish would justify testing this fallback.

## An alternative finish from above

A second pair of Japanese-ROM tests placed Mario in freefall on the box centerline at Y = −3950 with downward speed 16. Z landed him on the solid top at −4096. The box broke, but neutral input let him fall away. Pressing Z again on tick 62, as the support disappeared, collected the child star on tick 181. This is a second conditional finish for a route that already reaches the top. The exterior room roof has an upward-facing floor above the star. A direct descent through the middle encounters that roof.

## Evidence and scope

The source comparison uses the stock n64decomp revision 9921382. The four finish tests used the checksum-matched Japanese N64 ROM in Mupen64Plus, its level-select option, and a single scripted placement of Mario per test. The game recomputed the finish floor on the next update. After placement the probe supplied controller input and recorded game state. The box and star followed their normal behaviors. The missing evidence for the box star is a complete input-only route from stage entry. No Coq theorem was added.

[ABC team’s route sheet](https://docs.google.com/spreadsheets/d/1wVD60DYcPPjWmfObqwV-1Kb0ic478dsL9znCMqM2X4M/edit) · [Pannen’s one-A box star](https://www.youtube.com/watch?v=pbKr26RY6B0) · [Pannen’s zero-A timed star](https://www.youtube.com/watch?v=vCdU6RJK1j4) · [Star Heights](https://www.youtube.com/watch?v=xE7hrQ8sHhU) · [Ground Pounding a Post in an ABC Setting](https://www.youtube.com/watch?v=RFDrynfTfQM) · [Community account of the earlier speed attempt](https://www.reddit.com/r/speedrun/comments/1y363n3/comment/19t1yve33s078/) · [Box placement](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/levels/pss/areas/1/macro.inc.c#L43) · [Finish platform](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/levels/pss/areas/1/collision.inc.c#L1805) · [Box behavior](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/behaviors/exclamation_box.inc.c#L78) · [Star behavior](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/behaviors/sparkle_spawn_star.inc.c#L67) · [Overlap](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/object_collision.c#L25) · [Recovery](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_airborne.c#L1353) · [Ground pound](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_airborne.c#L918) · [Slide-kick rebound](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_airborne.c#L1580)

The four archived CSVs are in [evidence](evidence/). Run `python3 verify.py` from this directory to check them. In Ubuntu-24.04, `bash replay.sh /path/to/baserom.jp.z64 /path/to/new-output-directory` repeats all four tests with Mupen64Plus, its debugger headers, Rice video, the HLE RSP plugin and Xvfb. The script checks the ROM checksum first.
