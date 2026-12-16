# Princess’s Secret Slide · Routes to nim’s T11

**Open from normal entry.** Several prepared approaches carry Mario through T11 and into the box star without a new A press. No recorded controller-only run from the PSS window warp completes that connection. No proof rules out every route. nim found the overlap. Kieran made the T11 and high-speed reference recordings.

**[What the controller can change](../instrumentation/controller-routing/README.md)** — The flight into the finish room affects how much speed survives. Camera timing and the last walking step set the direction before first-person deceleration. In the tested 982 return a single C button changes heading at fixed speed magnitude. A later stick sweep after 1008 gave identical movement. The [angle and distance checks](../instrumentation/controller-routing/README.md#which-reflections-can-change-the-result) give two conditional limits on short turn sequences.

**[Changing the walk before C-up](../instrumentation/rear-walk/README.md)** — The 982 rear sidestep gives −376.783966 with yaw zero. The angled west and east returns cross at −361.883850 and −354.183807. Camera yaw can separate two otherwise matching walking motions. One line passes within 1.93 horizontal units of the 3695 setup and goes back to 1041. The [Rocq bound](../instrumentation/rear-walk/README.md#what-rocq-checks) limits turns without a facing reset to 364.671 under the stated movement conditions. The two tested 1186 departures need at least 364.760315 and 365.696167 under the road conditions.

**[The fast sidestep and wall 1135](../instrumentation/fast-reset/README.md)** — Changing the 3607 stick can select 1139 as the first turning wall while keeping −376.783966 at the mouth. All 242 alternate sticks touch 1135 before turning. The route is still more than 3,500 units west of the direct launch setup as the speed runs out. No tested input after the reset changed the moving line before this bend. [CompCert execution](../instrumentation/fast-reset/README.md#what-rocq-checks) confirms which action choices are skipped with the first-person bit set. [Freefall restores control](../instrumentation/fast-reset/flags.md) on the usual 1135 line at 3689. All 65,536 unbuttoned sticks tested then move Mario toward positive X and Z, away from T11. [Earlier freefall](../instrumentation/fast-reset/early-ground.md) requires leaving the ordinary road under the verified conditions. An angled controller route skips 1135 and regains control after 1140 with up to +319.014435 in the tested inputs. It falls below the launch and moves away along Z.

**Best lead for the even-yaw finish** — [reach the 1044 exit with decreasing Z](#6-enter-at-1044-or-1186). Twelve controller runs reach usable positions there. Supplying speed and yaw gives five exact pre-1186 targets and a full pickup on each run. The shifted approach at X = 1802 fails the ordinary ground check on rail 888. The [air and landing tests](#6-enter-at-1044-or-1186) lose the required motion. A grounded approach at a different X remains open. **Best lead for a route exclusion** — [the 1185 approach](#5-the-new-1185-approach). Its remaining alternatives can be stated as specific changes to the usual road, turn and speed assumptions.

This inventory groups variants by the wall sequence or movement that brings Mario to T11. The same finish can have multiple starting points. The numbers below describe particular replays unless explicitly identified as bounds. A slower successful replay supersedes a proposed minimum, but never invalidates a measured cutoff on a different fixed line.

## Five investigation priorities

All five have controller tests. The remaining question is how to join a fast, reachable departure to a successful approach with the correct direction, action and position on the same update.

| Investigation | What the evidence settles | Remaining gap |
| --- | --- | --- |
| [Camera and walking before C-up](../instrumentation/rear-walk/README.md#a-controller-comparison) | The 3625 stick changes the next heading with the same −361.883850 speed. Both A histories have a full single-poll stick sweep. | Continuing a representative of each group leaves other input histories open. |
| [Other rear departures](../instrumentation/rear-walk/README.md#timing-and-returns) | Angled west and east exits work. The [fast sidestep](../instrumentation/fast-reset/README.md) can keep −376.783966 and select a different first turn. | The fast alternatives still reset facing to zero. The conditional ordinary-turn bound leaves wall-induced heading changes open. |
| [Even-yaw +309.211 finish](../instrumentation/even-1189/README.md) | 255 prepared starts give 255 inherited-A pickups. The controller reaches −314.211304 before 1189. | At 3670 the heading is 91.21° off. Supplying yaw −7554 alone clips 1038. Also moving Z by +1 gives a pickup with inherited A. |
| [Regaining control before 1008](../instrumentation/fast-reset/early-ground.md#controller-alternatives) | The fast straight return stays grounded to the first bend. Three angled or delayed returns bypass 1135 and eventually regain control. [Delayed C-up](../instrumentation/fast-reset/flags.md#grounded-steering-after-the-982-charge) gives grounded steering above 350 speed. | [Controller exits at 1136](../instrumentation/fast-reset/west-gap.md) reach freefall at −326.084 and −308.384. All first unbuttoned air sticks still move west. On the +318.883850 freefall, steering returns 653 units below the direct launch, moving toward increasing Z. |
| [Braking on 868](../braking-speed/access-and-transfer.md#earlier-airborne-approaches) | A prepared exit reaches +617.100464. The controller launches land on 853. | Entering 868 in braking and transporting useful speed are separate open problems. |

**[Steering off an edge](../instrumentation/fast-reset/slide-corner.md)** now reaches wall 779 on the first fast slide. Two other controller approaches carry braking to the 1129/1136 corner. The closest pre-push miss is 8.608 units on the fourth quarter-step. Both prefixes stay grounded for every raw stick with B, across both A histories. The reflected velocity has magnitude 90. Rocq gives a conditional bound on the missing westward movement.

**Second turn after 1140.** The [1000 and 1002 returns](../instrumentation/fast-reset/second-turn.md) move Mario both east and uphill. One 1000 departure gives (+228.950, −228.950). A different approach avoids turning on 1019 and reaches 1193 at +308.784. From that far uphill, [Rocq](../proofs/SecondTurn.v) requires over 704 extra units of Z movement under the direct-launch and unit-loss assumptions. The closest sampled pass is 24.01 units from the prepared start at only −298.784, moving east.

**Next controller test.** Change the position and timing at the 1018/1010 bend before the trip to 1193. Look for an earlier turn or a transition out of deceleration that keeps eastward progress and permits a westward approach near T11. The two [west gap exits](../instrumentation/fast-reset/west-gap.md) restore input near 1136 but send Mario away from T11.

## How to read the evidence

- **Controller** means inputs alone inside PSS after an ordinary window entry and idle spawn. The castle approach can be prepared. A separate stage-select replay checks movement from the spawn only. For 0× keep A up. For 0.5× inherit a hold from before entry. Record the previous A bit and all polls so a release followed by a new press cannot slip in.
- **Assisted pickup** means an in-stage position, movement field, camera, action or other state was supplied before a verified continuation. For some experiments that supplied state is the starting point itself. The working suffix still needs a legal prefix.
- **Pair**, **landing** and **pickup** are different observations. At nim’s T11 overlap near X = 919, Z = −5600, the same intended quarter-step point can hit outer 903 and inner 1034. Their pushes nearly cancel. The useful ground launch then leaves the road briefly and lands back with usable speed. Some working lines take two updates to land. Count the pickup only if the star is the target box’s child and Mario uses that same object. The timer star does not count.
- **Speeds** are signed forward speed at the named checkpoint unless otherwise specified. Negative means backwards relative to facing. Compare actual X/Z velocity, not just magnitude. In these deceleration lines the magnitude drops by one per update. A number at 1189 can be three or four units higher than at T11. Sample numbers are local to each movie. Wall numbers refer to collision-source triangles, usually the last push on the sign-changing update.

## The route map

| Route or join | What has worked with supplied state | What the controller is missing |
| --- | --- | --- |
| [1 · Last turn](#1-the-last-turn-before-1189) | One heading change gives +309.473. All 255 prepared even-yaw starts give +309.211 and pickup | The −314.211304 controller run has yaw −24158 and misses even if granted −7554 alone |
| [2 · Short 1189 returns](#2-short-returns-to-1189) | Several reached 1189 positions support pickups, including +309.211 at T11 | Leave 1189 fast enough and pointing west with the right Z component |
| [3 · Eight through 1183](#3-eight-reflections-through-1183) | 1050 → 890 → 1048 → 1183 → 1044 → 1186 → 1041 → 1189 → T11 at +333.845 or +309.696167 | Obtain the upper-road action and speed or join later |
| [4 · Lower-speed eight](#4-eight-reflections-through-1185) | Replace 1183 with 1185 for +309.211 or +308.976 at T11 | A high-speed approach to the upper road or a shorter entry |
| [5 · Enter at 1185](#5-the-new-1185-approach) | +324.841644 at 1185 gives +308.841644 at T11 | Arrive earlier and toward decreasing Z |
| [6 · Enter at 1044 or 1186](#6-enter-at-1044-or-1186) | Controller positions give assisted pickups on both walls. The faster 1186 approach arrives at +290.112274 | Leave 1186 at +319.696167 and yaw −20519, or use the lower +318.760315 exit at yaw −20422 |
| [7 · Enter at 1041](#7-enter-at-1041) | 890 prepared approaches through 1186 and two positions reached without 1008 support +309.211 | Reach 1186 in the right direction or change the bypass earlier |
| [8 · Direct 1042](#8-uninterrupted-1042-to-1189) | 1042 → 1189 gives +329.107, +329.474 and +329.896 | Transport more speed or find a cheaper uninterrupted turn |
| [9 · Change after 1042](#9-change-motion-after-1042) | Three late changes give +308.730 to +308.976 | A mechanism for the required acceleration and redirection |
| [10 · Via 1192](#10-the-1192-bypass) | Direct corner gives +316.469 without 1041 or 1189. Other returns rejoin 1189 | Retain westward velocity around 1038 |
| [11 · Direct corner](#11-direct-ground-entry-on-1510) | +306.045898 with a second-update landing | Reach the exact quarter-step setup in the right action |
| [12 · Butt slide](#12-grounded-or-airborne-butt-slide) | Grounded and airborne setups give pickups, including +328.270 and +333.824 | Carry speed on the road or land with it just before launch |
| [13 · Other approaches](#13-contact-landing-and-near-misses) | Rising from below, reverse motion and a very fast uphill return reach at most contact or landing in the listed tests | A legal approach and a continuation that actually reaches the box |

**Verdict key** — Rows 1–12 each contain a working continuation from a supplied state. None has an input-only connection from the warp. Some individual tests in these families end at contact or landing. Row 13 also includes paths that have no demonstrated pickup from the tested launch. A result that excludes a particular starting region, movement or timing leaves the route family open.

The [interactive comparison script](t11-map.py) plots the two eight-wall families, the late 1185 entry and the controller route through the last four walls. From this directory, run `python t11-map.py` and open the generated `build/pss-tyler/t11-routes.html` under the workspace root. It reads only the guide and checked-in CSVs.

The [charging options](#where-the-speed-can-come-from) are inputs to these routes. A successful charge at one end of the course and a successful finish at the other do not by themselves form a route.

## 1. The last turn before 1189

**Controller path** — 982 → rear turn → 1135 → 1008 → 1199 → 1194. On `turn`, sample 3670, Mario is at (1815.069, −2261.496, −5656.777) with −314.472595 and yaw −24158. He is heading toward positive Z and hits 1187. Keep every field except facing and supply −7553. The result is 1189 at +313.473, T11 at +309.473, landing two updates later and pickup with inherited A.

**To connect it**, generate the negative-Z approach by controller. Only −7553 of 65,536 facings worked at that state in the five-update neutral test. Starting from yaw zero, reflections of the form twice wall yaw minus old yaw preserve even parity. Ordinary first-person deceleration also prevents normal stick steering. This excludes that exact yaw under those rules. The slower `near` branch comes close to the even-yaw position at −281.019 but has the original facing. The `angle` branch reaches 1189 at a more useful angle but hits 1038 and 1034 without 903.

**To rule out the family**, cover neighboring states too. At −314.2113 and even yaw −7554 there is a prepared launch for every integer X from 1686 through 1940, with individual adjustments of up to 0.411 to Z ≈ −5602.562 − (X − 1720) × 402 / 681. [All 255 preparations now collect](../instrumentation/even-1189/README.md) with the same inherited-A continuation. The A-up tests all land and miss the box. The discrete X/Z pairs do not fit the ordinary final wall and eight unpushed quarters in the conditional reverse calculation. Nearby fractional coordinates do work.

**Exact-speed controller run** — Two stick changes give −314.211304 at (1811.275391, −2262.014404, −5658.002930) on 3670 with either A history, 1.124839 horizontally from the nearest of the 255. Mario faces −24158. Granting −7554 alone clips 1038. Granting both that yaw and +1 Z gives the pickup. None of 53,121,035 hypothetical yaw-zero rear departures or 4,128,768 single facing changes gives the requested five-update finish in the static model. The faster attempt to leave 1008 at −333.211304 instead ends on 1007. The model’s X interval for 1008 is blocked by wall 1650 at the tested earlier checkpoint.

**[Why one different wall is insufficient](../instrumentation/controller-routing/README.md#which-reflections-can-change-the-result)** — From yaw zero, substituting any one of the four sign-changing walls with any of 606 static wall triangles never gives −7554. After 1135, under the stated movement and wall-position bounds, the even approach needs at least five further reflections or another way of changing heading.

[Controller, facing sweep and position search](../instrumentation/incoming-1189/README.md) · [Even-yaw pickup](../instrumentation/lower-t11/README.md)

## 2. Short returns to 1189

**Working entries** include both a fast three-update finish and a slower four-update finish. At the slower `matched` point (1891.897, −2253.747, −5814.765), changing +297.537, yaw −5792 to +313.211, yaw −14096 gives the pair at +309.211. A faster controller reading of −307.537 elsewhere on 1189 has just 97.81 units of westward velocity. Another positive arrival gives +300.315 at the wrong angle.

**Earlier east turns** avoid 1135. The line 1140 → 1001 → 1198 → 1189 leaves at −302.689 on `bypass` and −302.884 on the [revised controller approach](../instrumentation/fast-reset/east-turn.md). [Rocq](../proofs/EastTurn.v) excludes the direct 1510 launch along those four ordinary reflections for the specified negative-speed approach and final magnitude up to 496. The [1000/1002 alternative](../instrumentation/fast-reset/second-turn.md) solves the low eastward speed at 1001. Any one ordinary intermediate turn between 1000/1002 and 1189/1190 still misses the direct probe under the corresponding Rocq conditions. Other returns use 1128 or 1129. At the reached `bypass` and `close` positions, supplying +343.125 at −14502 or +336.875 at −13895 gives pickups. The separate `single` position takes +338.125 at −14016. These are wall departures, not T11 speeds.

**Kieran’s line** uses −337.845 and yaw −7734 one update before 1189. The velocity is (+228.415, −248.930). It reflects to +336.845 at yaw −13916. The west buildup reproduced those incoming components elsewhere at the chute but lost speed two updates later. Another controller run reached the wall within 0.0072 at +262.475. A separate early westward reflection off 1007 gives −334.505, but 1204 turns Mario east again at +331.505 three updates later. That line needs a different second turn.

**To connect or exclude**, compare the set of reachable positions, speed signs, headings and timing on both sides of 1189 with the set that can return after 903/1034. Cover the neighboring coplanar 1190 and multiple pushes. Ruling out one exact bounce point leaves the other departure points and both landing timings open.

[Lower-speed variants](../instrumentation/lower-t11/README.md) · [Early east](../instrumentation/early-east/README.md) · [West approach](../hsg/pre-1189/README.md) · [Older reflections](../hsg/earlier-reflection/us-milestones.csv)

## 3. Eight reflections through 1183

**[A new eight-turn pickup](../instrumentation/before-1190/README.md#bypassing-the-obstruction)** starts from a prepared +335.696167 at yaw −19727 before 1050. The line through 890, 1048, 1183, 1044, 1186 and 1041 gives −314.696167 at yaw −7505 on sample 3695, about 13.18 horizontal units from the 30480 target. Mario turns on 1189 and 1190, reaches nim’s T11 at 3700, lands on 1033 without Z and collects at 3873 with inherited A. The [controller position on 1050](../instrumentation/exit-1186/README.md#joining-earlier) from start 16633 supports the +309.696167 T11 launch after supplying −334.696167 at yaw −12919. Its actual motion is −245.212799 at yaw −17322.

**1050 → 890 → 1048 → 1183 → 1044 → 1186 → 1041 → 1189 → T11.** Begin in first-person deceleration on 1541 with +360.845 and yaw −19498. Each reflection takes three updates. The pair occurs on update 27 and the landing on 28. A controller exit from the upper charge comes within 0.00779 units of that start, moving at (+0.605, −87.554) in X/Z. The working first movement is (−343.866, −106.041). The held-A upper-charge preparation verifies pickup after supplying action, camera, speed and facing. The separate released-A geometry run verifies landing. Kieran’s supplied recording starts later, with +342.845 at yaw −20290, before 1041. The original movie presses A after the rail event. A separate held-history replay verifies the finish without a new A edge.

| Wall just left | Original signed speed | Facing on this line | Example of controller access |
| --- | ---: | ---: | --- |
| 1050 | −357.845 | −13148 | Upper rails are accessible but the required fast deceleration start is missing |
| 890 | +354.845 | −19620 | Reached on a different return with different motion |
| 1048 | −351.845 | −13026 | Reached after 1185 on the wrong trajectory |
| 1183 | +348.845 | −19742 | Neighboring 1185 also supports different working trajectories |
| 1044 | −345.845 | −11826 | `contact` reaches −212.426 within 0.000122 of the reference |
| 1186 | +342.845 | −20290 | `right` reaches +237.541 |
| 1041 | −339.845 | −7734 | `left` reaches −226.386 |
| 1189 | +336.845 | −13916 | `close` reaches −236.396 and has an assisted pickup at yaw −13900 |

**To connect**, produce the upper state or any later compatible state. Supplying motion at each of the four lower positions above already gives separate pickups. On `chain` the controller reaches all four walls in order at −207.064, +203.064, −198.064 and +193.064, with gaps of 4, 5 and 5 updates. On `timed` the first gap is three but the next wall is 1045.

**To exclude**, bound all viable joins, including arrivals between walls. A travel calculation for the fixed original sequence gives required mouth magnitudes of 385.845, 383.845, 378.845 and 377.845 at the last four wall exits under the stated road and loss assumptions. The mouth calculation still leaves two possible joins **after 1189** at ticks 25 and 26. Following the actual fast rear replay through sample 3634 leaves no pre-launch checkpoint in reach at its original speed, assuming unit loss and no extra displacement. These are conditional calculations for this timing. The successful lower-speed sequence below demonstrates why they cannot close every route.

[Eight-wall trace](../hsg/pre-1186/geometry.md) · [Prepared pickup](../hsg/upper-charge/README.md) · [Controller joins and travel table](../instrumentation/sequence-entry/README.md) · [Reference movie](../README.md#t11-in-the-reference-movie)

## 4. Eight reflections through 1185

**1050 → 890 → 1048 → 1185 → 1044 → 1186 → 1041 → 1189 → T11.** The fourth turn can touch 1183 before finishing on 1185. Two full prepared sequences collect the box star with inherited A.

| Upper start, speed and yaw | 1185 | 1044 | 1186 | 1041 | 1189 | T11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| +337.2113, −20330 | +325.211 | −322.211 | +319.211 | −316.211 | +313.211 | +309.211 |
| +336.975891, −20289 | +324.976 | −321.976 | +318.976 | −315.976 | +312.976 | +308.976 |

**To connect**, reach the upper setup or cut into an equivalent later state. The second line gives a particularly useful exact XYZ at 1044. The still slower +308.841644 finish in the next section has only been demonstrated starting later.

**To exclude**, cover other upper speed sources and shorter joins. With the nine ordinary road crossings, unit losses and mouth magnitude ≤376.808, Rocq requires more than 1599 extra horizontal units to enter the specified earlier 1050/1048 region at the tested speeds, or over 606 for the specified 890/1183 region. Neither bound applies to a start already on the upper road.

[First eight-wall variant](../instrumentation/incoming-1189/README.md#getting-the-right-direction-from-1041) · [Second variant and bounds](../instrumentation/into-1044/README.md) · [Rocq](../proofs/Transport1044.v)

## 5. The new 1185 approach

**1185 → 1044 → 1186 → 1041 → 1189 → T11.** Supply (1928.389410, −2086.941614, −3948.240949), −325.841644 and yaw −12230 one update before the turn. Mario leaves 1185 at (2224.043945, −2102.030518, −4072.885254), speed +324.841644, yaw −19886. His next speeds are −321.841644, +318.841644, −315.841644, +312.841644 and +308.841644. The headings are even throughout. With inherited A he lands on 1033 at launch +2, breaks the box at +61, spawns its star at +70 and uses it at +173. The tested A-up continuation lands but misses the box.

**Controller** — `late` takes 1135 and 1007 and detours via 1189 and 1045. It leaves 1185 at +292.308228 and yaw −9884, 33 updates late for this target. `side` avoids 1007 and 1008 and leaves at +286.884. Both go toward **+Z and 1048**. The goal is **−Z and 1044**. Even allowing one arbitrary facing change on the tested fast return gave at best +319.784, still pointed the wrong way.

**To connect**, try an earlier, shallower eastward turn with X + Z > −10187. Target a chute-mouth magnitude of at least 371.841644 if retaining the nine road crossings and unit loss without extra travel. A screen of 606 walls leaves 1048 and 1050 as possible preceding turns three updates earlier under its limited approach conditions. Neither condition guarantees success.

**What is excluded** — From the fast `quick` state after 3637 the three-crossing calculation needs more than 97 extra units of horizontal travel to the broad 1185 area. A second Rocq result starts at Z ≥ 6092 with next speed magnitude ≤381.808. It allows variable turn time, X + Z ≤ −10187, six road crossings, unit losses and a combined 0.4 ΔX + ΔZ ≤ 1 for the final two movements. It requires over 15 extra units to reach X ≥ 2180, Z ≥ −4104, or over 60 to reach X ≥ 2224, Z ≥ −4073. The 1135 and 1139 bends meet the turn condition. To exclude the whole approach, prove those travel restrictions for all candidate paths or cover shallower turns, skipped crossings, altered losses and different final pushes separately.

[1185 trials, trace and precise hypotheses](../instrumentation/into-1185/README.md) · [Rocq](../proofs/Direct1185.v)

## 6. Enter at 1044 or 1186

**[The 1186 departure](../instrumentation/exit-1186/README.md)** — Controller input from 982 reaches (2201.919922, −2187.041504, −4782.699707) at +290.112274 and yaw −13765. Mario turns back to 1044. Supplying +319.696167 and yaw −20519 once sends him through 1041, 1189 and T11 to the box star at 3880 with inherited A. Another assisted exit works at +318.760315 and yaw −20422. These are sufficient examples.

**[Earlier controller positions](../instrumentation/exit-1186/README.md#joining-earlier)** — Changing motion once yields 100 pickups from 1044, three from 1183, 47 from 1048, five from 890 and four from 1050. The fast return through 1135 would need over 547 extra units of travel to join at 1048 under the [Rocq conditions](../instrumentation/exit-1186/README.md#what-rocq-checks). An entry between 1183 and 1044 remains open. On the fast 25131 loss schedule the following 3686 motion would need to occur by 3667.

**[Joining at 3686](../instrumentation/before-1190/README.md#bypassing-the-obstruction)** — Start 1630 reaches (1487.043213, −2126.255615, −4239.213379) at −301.388733 and yaw 29856. Supplying +323.696167 at yaw −19971 gives 1044 at −322.696167, 1186 at +319.696167 and yaw −20519, then 1041 at −316.696167 and yaw −7505. The signed speed and heading match the requested sample 3695 motion 13.172 horizontal units from the original point. The route collects the star at 3873 with inherited A.

**1044 → 1186 → 1041 → 1189 → T11.** The `exact44` controller replay reaches (1477.923218, −2147.737793, −4398.461914) at −278.016602 and yaw −23795. It comes from 1188 toward increasing Z. At precisely that XYZ, supplying −321.975891 with each yaw −11692 through −11684 gives nine pickups. The slower −321.841644 with yaw −11683 through −11681 also works. The smaller observed speed gap is 43.825043. `near44` is one X float step away at −284.619263. Of the first nine yaws all reach the pair there but only five collect with the tested inputs. `fast44` reaches −290.884 about 72 units away.

**1186 → 1041 → 1189 → T11.** The shorter prepared approach uses −319.975891 and yaw −11687 **one update before** 1186. The older faster version uses −343.845 and yaw −11826 there. Distinguish these from the positive departures after the bounce. A held-A controller approach to 1186 reaches −260.024 at yaw −21971 and then goes to 1048. Another reaches −294.923 heading toward increasing Z. The east rail reaches the original 1044 XYZ at −83.586 in stomach slide. The west rail passes it airborne at −193.527. A lower return leaves 1044 at −251.925 and gets through 1186 and 1041 before hitting 1188. Another reaches +302.927 at 1044 heading toward increasing Z.

**[The 890 targets before 1186](../instrumentation/pre-1186-890/README.md)** — Twelve controller routes reach 1044 at sample 3699. The fastest arrives at (1478.744629, −2145.845947, −4384.119141) with −285.559570 and yaw −23756. Supplying only yaw −11646 leads to the right walls but reaches 1189 one update late. Supplying only −322.211304 leads to 1183. Both together produce five distinct exact pre-1186 positions at −320.211304 and yaw −11646 across the twelve runs. All twelve collect with inherited A. Neither field is supplied on the separate controller tests. The `coast` route has the exact pre-1186 speed 2367.960 units away and `near` gets within 38.144 units at −276.450684.

**[Different bends before 1008](../instrumentation/bend-1802/README.md)** — Three routes through 1135, 1136 or 1139 reach +324.211304 over 2,800 units away. A faster nearby route reaches X = 1788.114, Z = −4153.678 at −308.486664 toward increasing Z. A slower one passes within 9.35 units of the target at +206.761810. Five actual positions each support a pickup after changing speed and facing once. None works with the controller motion.

**The final turn into X = 1802** — At the actual deck height, 891 consecutive prepared Z values work with +324.211304 and yaw −19922 two moves before 1044. All 891 collect with inherited A. Reversing seven grounded quarters leads to a 105.522-unit drop from rail 888 that forces freefall under the tested assumptions. Even the last quarter in the required direction leaves the fast `dash` route 122.440 units short after the 1008/1007 turn. The separate prepared approach through 1185 reaches X = 1921.786 without the drop. Under the ordered crossing and unit-loss assumptions, dash is already 74.052 units short of the tested pre-1185 inputs when it turns on 1135.

**[Airborne and action changes](../instrumentation/air-1044/README.md)** — From a prepared 888 drop Mario sails over 1044. A third-update dive hits 1044 at yaw −11646 but gives −48.75 followed by −16. Landing in freefall at the exact X = 1802 state triggers a butt slide, capping stored speed at 100 before the turn. Of 2,736 supplied descent variants, 195 land on the first 1044/1049 contact quarter. None gives a fast eastward return. With controller inputs alone, a new line leaves 1044 at −242.072, goes through 1186 and 1041 and turns on 1188. Late B, Z, shoulder and camera controls did not change the tested ground movements.

**[The even-yaw alternative](../instrumentation/controller-routing/README.md#which-reflections-can-change-the-result)** — At sample 3652 on 1007, the fast `dash` replay has the correct fractional speed for +323.211304 fifteen updates later. A single ordinary turn cannot generate the target yaw −19922 from +9468. Even three such turns would need over 3,290 extra units of travel under the stated bounds. Change the approach earlier or use a different action.

**To connect**, retain speed and come from the correct direction, possibly without 1185. Under the nine-crossing unit-loss model with no extra travel the 1044 targets require at least 366.975891 and 366.841644 at the chute mouth. The fast rear return clears both. The `exact44` and `fast44` mouths of 351.017 and 361.884 do not.

**To exclude**, bound the joint position, speed, action and direction of all arrivals at 1044 and 1186. Include different reflection times and successful intervals on either side of the known values. Excluding one odd yaw or the recorded 1185 path is insufficient.

[Exact 1044 and nearby starts](../instrumentation/into-1044/README.md) · [Slower 1186 entry](../instrumentation/transfer-1042/README.md) · [Original 1186 entry](../hsg/pre-1186/README.md) · [Upper approaches](../hsg/upper-alternatives/README.md)

## 7. Enter at 1041

**[Controller position after 1041](../instrumentation/air-1190/README.md#other-working-approaches)** — Start 22450 turns on 1041 at 3700 with −283.619263 and yaw −17962. At that exact position, supplying −316.366486 and yaw −7538 gives 1189/1190 three updates later, T11 at +309.366486, a 1033 landing at +307.393890 and the box star at 3880 with inherited A.

**1041 → 1189 → T11.** Via 1008 → 1198 → 1188, `approach` and `retimed` reach the positions at sample 3694 with +288.130 and +288.096 at yaw −9467. They next hit 1045. At those same positions, supplying +317.211304 or +317.126923 respectively, yaw −20470, gives 1041 at −316.211 or −316.127 and yaw −7554. Each reaches 1189 three updates later, then T11 four updates later at +309.211 or +309.127 and completes the pickup. A different preparation at +316.975891, yaw −20438 gives +308.976.

**Controller** — One line actually hits 1041 at −291.651. The earlier return via 1009 → 1200 → 1192 → 1037 → 1188 also touched 1008 and reaches 1041 at +306.150. Neither produces the working departure. A separate fast 1008 state has −333.126923, leaving 17 updates to the retimed 1041 target. The all-facing neutral test from that fixed start takes at least 20 to hit 1041.

**Even-yaw target** — [896 consecutive binary32 Z values](../instrumentation/even-1189/README.md#a-more-useful-target-before-1041) from −5041.17431640625 to −5040.7373046875 work at X = 1622.335449, Y = −2234.055420 with +317.211304, yaw −20470 and the approach camera. The reached Z is one of them. Its assisted rebound produces (1769.071655, −5631.665527) with exactly −314.211304 and −7554 before 1189. The new exact-speed return is already 100.701 horizontal units short on 1008 under the six-crossing and seven-clear-quarter assumptions.

**[Bypassing 1008](../instrumentation/skip-1008/README.md)** — Six controller returns avoid all 1008 pushes in both A histories. Via 1009, `west` arrives one update before 1041 at −308.211304, yaw 21556. It leaves 1041 at +307.211304, yaw 15956 and goes to 1187. Another route via 1007 skips 1009 as well and leaves 1041 at −289.211304, yaw −17863. Two other 1007 routes reach positions outside the 896 that give the box star with inherited A when supplied **both** +317.211304 and yaw −20470. The faster arrives at +286.838867, yaw −11076. The separate +317.211304 controller example is 4748.642 units away.

**Why change the target** — For the original 896, reversing an ordinary two-update approach from 1186 places Mario about 4.55 units inside the 50-unit push radius. The JP check pushes him west before movement. On the prepared upper route, 890 consecutive starting Z values before 1186 give 889 distinct positions near X = 1617.82 before 1041. All collect at launch +173. This is a different set of working positions with the same target motion.

**To connect or exclude**, address the [missing motion at 1044](#6-enter-at-1044-or-1186) or a different preceding turn. The ordinary approach through 1186 has a usable exit on the 1044/1049 plane two updates before the pre-1186 checkpoint. On `west` the ordinary travel bound for the original 896 with seven clear final quarters fails on 3656, one update before 1009. Change the movement into 3656 or earlier, or look for extra displacement. The bounds leave open other pushes, actions, routes and target positions.

[Feeding 1041](../instrumentation/feed-1041/README.md) · [Other entry times](../instrumentation/transfer-1042/README.md)

## 8. Uninterrupted 1042 to 1189

**1042 → 1189 → T11.** A single prepared start at +336.107208, yaw −9790 gives −335.107208 at 1042, yaw −8418, then +332.107 at 1189 and +329.107 at T11. The `1508` variant replaces −291.789 with +337.474121 at yaw −9823 and launches at +329.474. The earlier +336.896 start gives +329.896. A controller trajectory comes within 0.000782 of an older departure position at −287.258, yaw −8029 versus −335.896, yaw −8306.

**To connect**, bring more speed to 1042, travel a shorter way or find a less expensive uninterrupted turn. The nine-crossing proof needs at least 378.107 at the mouth for the +336.107 setup without extra travel. At most 376.808 instead requires over 478 extra horizontal units. The older line needs 378.896 at the mouth for the approach, or 376.896 for the specified exit alone.

**To exclude**, close the remaining speed and path ranges. A separate projection theorem excludes a positive launch ≤310 under the specified direct 1510 approach, wall geometry, timing and displacement limits. It leaves intermediate speeds, different final surfaces, negative speeds, extra turns and changed actions open. The +306.046 corner cannot simply be substituted into this model.

[Uninterrupted turns](../instrumentation/direct-1042/README.md) · [Controller approaches](../instrumentation/into-1042/README.md) · [Travel and projection hypotheses](transport-1042.md)

## 9. Change motion after 1042

**[Why the exact 30480 target fails by ordinary ground movement](../instrumentation/before-1190/README.md)** — Reversing the last nine ground quarters at yaw −7505 gives a drop from 1040 to 1516 of at least 108.3259 units across the 4,552 working speeds. The static test excludes the remaining simultaneous pushes under its listed assumptions. Rocq checks the drop comparison, last-wall projection and conditional speed schedule. A [shifted approach through 1041](#6-enter-at-1044-or-1186) still works with prepared motion.

**[Earlier takeoff through 1190 and 1189](../instrumentation/air-1190/README.md)** — Start 30480 reaches (1781.313110, −2262.933350, −5630.579590) at sample 3695 with −293.660492 and yaw −11479. Centered inputs already give the same wall order as the assisted pickup but send Mario back to 1041. At yaw −7505 every binary32 speed from −314.835052490234375 to −314.6961669921875 gives the paired launch on 3700, a 1033 landing without Z on 3702 and pickup with inherited A on 3873. The slow endpoint needs **21.035675 more speed magnitude and 3974 yaw units (21.830°)**. Relative to `near`, the speed gap shrinks and the angular gap grows. The local sweep gives no global minimum.

**1042 → changed motion → 1189 → T11.** Older assisted lines give +330.120 and +330.440. The later `low`, `near` and `first` experiments supply motion one or two updates after the reflection and finish at +308.740, +308.976 and +308.730 respectively. These are separate from an uninterrupted two-wall turn.

**To connect**, explain the motion change with controller inputs. At `near` sample 3695, the difference between reached −292.392120 at yaw −11471 and supplied −313.975891 at yaw −7586 is **21.583771 speed and 3885 yaw units (21.341°)**. Changing the path before 1042 might avoid needing this correction.

**What is excluded** — For the two observed first-person deceleration updates, any sign flips still leave magnitude 292.392120. The static wall calculation also rules out a wall in the specified intervening sector. To close this family, rule out other reachable actions, geometry and earlier entries that arrive at a working post-turn state.

[Earlier tests](../instrumentation/late-1042/README.md) · [Lower-speed departures](../instrumentation/alternate-1042/README.md) · [Two-update study](../instrumentation/transfer-1042/README.md) · [Rocq](../proofs/Transfer1042.v)

## 10. The 1192 bypass

**1035 → 1192 → corner → T11** skips both 1041 and 1189. The controller brushes 1038 and 1037 and reaches floor 1510 at (995.246, −2368.881, −5615.865), −270.074 and yaw 28940. All 65,536 headings fail to reach the pair on the next neutral update at this speed. Supplying +317.468719 and yaw −14288 gives +316.469 at T11, then landing and pickup. The negative-speed counterpart has a verified landing only.

**Other branches** — `gap` falls east of T11. The `bank` and `rapid` lines turn on 1038 → 1191 and fall. `short` goes via 1037 → 1189. The 1038 → 1191 return can also continue via 1042 or 1037 to 1189. The latter gets within 0.02841 horizontally of a known departure and collects if supplied +313.2113 at yaw −14096. Tapping Z after the fall reaches 1023 but sacrifices the speed.

**To connect**, get the westward component at the corner. One fast route via the 1008/1009 rail leaves 1192 at −318.163 with only 32.642 westward. The assisted corner moves 310.100 west on launch. The fast line reflects off 1037 and heads back through 1188 and 1041. A late westward turn near 1038 is still interesting if it can avoid that diversion.

**To exclude**, bound the westward motion and height after every viable final push near 1038, including earlier takeoffs and paths through 1191. The last row of the next table rules out a direct ground quarter at the slow controller corner. It does not rule out the bypass as a whole.

[1192 routes and corner](../instrumentation/bypass-1192/README.md) · [1023 recovery](../instrumentation/rail-1023/README.md)

## 11. Direct ground entry on 1510

**Lowest demonstrated launch with pickup** — Set up (993.00006103515625, −2369.000244140625, −5614.00048828125) on 1510 at +307.0458984375 and yaw −14480 in the tested deceleration and camera state. One neutral update gives **+306.0458984375**. The first quarter hits 903 then 1034, ending at X = 919.066589. Mario lands two updates later and collects the box star at +174 with inherited A. Another setup two updates out gets +306.045929 on quarter four. Separate examples give +306.048 with the later landing and +317.613 with the next-update landing.

**Proved local minima** for the magnitude of signed forward speed **after the speed update**, rounded here to six decimals. The direct query uses the 1510 grade, one undisturbed quarter, bounded coordinates (absolute X and Z ≤7000), finite magnitude ≤512, both signs, US and JP facing tables and the stated upper wall tests. The last column adds the two specified corrections in order.

| Starting region | Contacts 903 and 1034 | Contacts with corrected X ≥ 919 |
| --- | ---: | ---: |
| X ≥ 993, Z ≤ −5614 | 305.959351 | 306.045654 |
| X > 993, Z < −5614 in binary32 | 305.959595 | **306.045898** |
| X ≥ 995.24603271484375, Z ≤ −5615.865234375 | 316.365112 | 316.463593 |

**To connect**, reach the launch setup by controller or produce a different successful approach. **To exclude**, first prove that the proposed approach always meets the hypotheses. In particular, nobody has shown that all successful returns require corrected X ≥ 919. The contact-only example at +305.959595 leaves X = 918.968811 and loses the return in the tested next-stick sweep.

**Why Kieran’s numbers are higher** — On his fixed fourth-quarter line +332.097931 is enough for contact. The observed adjacent-speed cutoff for pickup under the recorded inputs is +332.613892 there, or +342.744354 when varying the speed back at the saved start. These answer different questions from the direct ground result.

[Exact theorem scope](t11-facing.md) · [306 replay](../instrumentation/contact-306/README.md) · [Landing choices](../instrumentation/lower-t11/README.md) · [Reference speed tests](../README.md#t11-in-the-reference-movie)

## 12. Grounded or airborne butt slide

**Road corner** — Inputs alone reach (997.48450, −2369.03833, −5618.12109) at +40.926998. Scaling the motion to +333 and using stick (−85, +82) gives +333.824, next-update landing and pickup. A separate +357 trial collects. Changing the last two approach sticks gives +42.001 naturally. Supplying +327.75 at that point gives +328.270 and pickup. On another line, scaling +66.471 to +307 gives paired contact with 1,824 next sticks. That test stopped at contact.

**Airborne approach** — A prepared airborne butt slide roughly 418 units upstream at (1404.51209, −2290.03833, −5711.49285), speed +335.7 and vertical velocity −64 lands at +333 with two neutral updates, then completes the pickup.

**To connect or exclude**, check attainable slide X/Z velocity, facing, floor, vertical velocity and landing timing together. An airborne approach can skip ground travel constraints. To exclude it one must also bound ways to regain the correct action and height on landing. A proof about first-person deceleration alone does not cover butt sliding.

[Controller corners and air delivery](../README.md#building-speed-and-bringing-it-to-t11) · [Slower slide](../instrumentation/lower-t11/README.md) · [Corner inputs](../rail-entry/aligned-box.py)

## 13. Contact, landing and near misses

These approaches illustrate other movement types and places where reachable motion falls short. None of the listed runs collects the box star from normal entry using controller input alone. Two rows link to separate assisted pickups.

| Approach | Furthest result | Required next result or exclusion |
| --- | --- | --- |
| Normal road descent | +64.693 within 0.01474 horizontally of Kieran’s last grounded point. The tested next sticks hit 1038 only | Build enough displacement before the inner wall push, or bound it for the entire reachable approach |
| Dive, roll out, ride the rail | +81.175 within 0.01343 horizontally of the intended point, 91.888 above it | Lose height at the right time while keeping useful motion, or prove the rail support prevents this |
| [Floor 982 to 1186](../instrumentation/exit-1186/README.md) | Arrives in the working strip 29.584 speed short and 37.10° away. All 648 prepared strip positions collect with A inherited | Try a faster entry between 1183 and 1044, avoiding the full 1183 crossing |
| [Floor 982 via 1190](../instrumentation/before-1190/README.md) | Controller inputs reach the exact point with insufficient speed. The ground route at the requested motion meets a 108.473-unit drop. An assisted 1041 departure bypasses the point and collects the star | Reach the [shifted departure through 1186](#6-enter-at-1044-or-1186) or change movement before the drop |
| Rise from below | Supplied freefall at 54.233 horizontal and +45.922 vertical contacts the pair on update 5 and lands downstream on 18 | Generate the upward state, then reach the box. A ground-quarter minimum cannot exclude it |
| Uphill from the finish room | Replacing +8.162 by +466 gives a −421 pair, then a fall | Show how to produce the return and survive it, or exclude its entire landing region |
| Reverse direction after 1189 | At a +293.182 controller position, supplying +362.417 and yaw 24290 gives −358.417 at T11 and a landing at −356.067 | Find a post-landing continuation and legal incoming motion. The 17,000 sampled continuations are a finite negative result |

[Road and rail](../README.md#two-approaches-from-the-slide-entrance) · [Underneath](../README.md#a-slow-contact-from-underneath) · [Uphill](../README.md#building-speed-and-bringing-it-to-t11) · [Reverse landing](../README.md#turning-west-on-the-uphill-return)

## Where the speed can come from

| Source | Evidence | What is missing |
| --- | --- | --- |
| Lower east 982 / 768 | Controller −401.120728. The rear return reaches −376.783966 at the chute mouth. The [front turn](../instrumentation/early-turn/README.md) saves three updates but gives −358.168 at the mouth. The [early east turn](../instrumentation/early-east/README.md) gives −361.689 | Carry the speed into one of the right positions and headings before it decays |
| Lower west 1131 / 767 | Controller −401.375183, the strongest recorded freefall release. The west side can also yield +358.924561 followed by three more positive updates | Transport it to a useful wall. Positive speed elsewhere on the slide alone does not give the upper setup |
| Oblique 982 | A delayed return achieves +8.454833 sideways with either A history and releases at −399.817322 | Preserve both sideways and total speed. The 8.45 goal belongs to an older 1042 calculation |
| Upper east 1541 / 1667 and 1541 / 881, west 1220 / 894 | Controller −200.874, −200.853 and −200.340 respectively | A different acceleration or transfer into a viable setup. The measured loops fall well short |
| 981 / 768 and 1220 / 1687 | Prepared backward landings build to about −201. No loop on 1133, 1408 or 1409 in two trials each | Prove access, sustain a faster cycle, or bound all candidate landings |
| [Near-vertical floor 868](../braking-speed/access-and-transfer.md) | [Controller climbs](../braking-speed/access-and-transfer.md#climbing-beneath-868) gain 151.792 uphill or 9.676 under 868. The [early rollout](../braking-speed/access-and-transfer.md#earlier-airborne-approaches) lands on 853 and later reaches 1571 at +99.623, still 532.302 below. Prepared +35 reaches +617.100464 on exit, bounded by +626.88481 under the straight-charge assumptions. Separate prepared flight lands on 1510 at +107.998787 in knockback | Enter 868 already braking or find another action transition. The direct fall and final 57 freefall updates face separate speed and distance limits |
| After 1192, rail floors 1023, 1033, 1032, 1029 | Z recovery stops Mario. Best measured exit 57.477. Rocq excludes the specified single-wall reset. A separate same-height screen also tested multiple walls | Vary height, movement after the last wall query or the action. A nearby sustained charge above 309 remains open |
| Dive conversion | +373.625 for one update, then −16 | Preserve the motion in a usable action and location |

The established release limits below 401.126 east and 401.406 west assume the specified ordinary charge, including at most one unit of sideways speed on the preceding air return. The delayed and angled calculations have their own hypotheses. No result here gives a global maximum over all PSS movement.

[Source table and bounds](speed.md) · [Release limits](charging-limit.md) · [Sideways motion](../instrumentation/oblique-982/README.md) · [Prepared braking](../braking-speed/README.md) · [Nearby charging](../instrumentation/near-charge/README.md) · [Rail proof](../proofs/InsideRail.v)

## What would settle the question

- **One successful route.** Save a single reproducible input history through ordinary entry with the initial A bit documented. No in-stage state changes. Verify the same version, action, camera and C-up history, XYZ, slide vector, facing, velocity, floor, ordered wall pushes and quarter timing at the join. Continue through the return, box break, child spawn and use of that exact star. A successful 0× or inherited 0.5× run settles practical feasibility. Record which one worked. A formal existence theorem would additionally need an execution argument linking the input history to the game semantics.
- **One impossible route.** Define the family precisely. Show every reachable state at a chosen checkpoint is outside the set from which any permitted continuation in that family can collect. It suffices to bound both sets by disjoint supersets. Prove the assumptions of any travel, speed or geometry bound, including the time window. A finite search suffices only if the coverage and state equivalences are justified.
- **All routes impossible.** Cover both A histories, arbitrary time spent charging, alternate actions, both speed signs, all road shortcuts, corrections before the measured quarter, launch from other floors or the air, returns with corrected X below 919 and different landing delays. A time cutoff needs a proof that later states add no successful possibility. Even an exhaustive exclusion of T11 would leave independent box approaches to check for a global box-star verdict.

The [Rocq boundary](../proofs/MainTheorem.v) contains the local results. The [replay guide](guide.md) explains validation. The [one-unit ground-pound setup](../README.md#the-one-unit-difference) and [landing on the box from above](../README.md#an-alternative-finish-from-above) are separate prepared finish studies. Neither supplies a route to T11.
