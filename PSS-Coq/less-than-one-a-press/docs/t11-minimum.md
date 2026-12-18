# What speed does T11 actually require?

**+305.98699951171875 is the lowest launch speed demonstrated here with a box-star pickup.** Rocq proves an exact minimum at that value for the direct floor-1510 slide calculation with the clearance and exit conditions below. Mario collects in three [prepared JP replays](../instrumentation/contact-306/slide-components.md). The minimum over unrestricted gameplay remains open. The starting position and velocity in those replays still need controller access.

nim identified the T11 overlap. Kieran developed the reference recordings. The successful tests hold A across the normal PSS window warp. No new A press occurs in PSS.

## Three different speed measurements

* **Approach.** A speed at floor 982, at the first 770 reflection or before 1189 still has to pay for the intervening movements. At [row 8866](../instrumentation/fast-reset/join5841.md), 314.37835693359375 is the first passing magnitude in a fixed-position, fixed-yaw model search over 300…315. Other starting positions give different results.
* **Launch.** The table measures the movement that takes Mario off the slide, after updating horizontal velocity. For a slide the displayed magnitude is the rounded square root of the rounded sum of the two rounded squares. The exact Euclidean length at the new clean minimum is about 305.987000069. For ordinary deceleration, speed and a table heading first determine the two components.
* **Recovery.** The two wall pushes, returning to floor 1033, breaking the box and collecting the star are different tests. The Rocq minimum below concerns the wall query with its X correction. The pickup evidence comes from the JP game.

| Start on 1510 | Horizontal velocity model | Exact minimum magnitude with corrected X ≥ 919 | Evidence of pickup at that speed |
| --- | --- | ---: | --- |
| Closed floor including the corner seams | Independent components, slide speed formula | 305.98638916015625 | Arithmetic witness only |
| Clear of 1037 and 1038 at the starting upper probe | Independent components, slide speed formula | **305.98699951171875** | Butt slide, aimed butt slide and stomach slide |
| Same clear start | Signed speed times facing table | 306.0458984375 | [Deceleration](t11-facing.md) |

The lower, closed-floor figure uses X 993 and Z −5614 exactly. Both seams matter. The clear witness starts at the next representable position inward on each axis, **X 993.00006103515625, Y −2369.000244140625, Z −5614.00048828125**. The two new slide minima concern the same wall correction as the facing calculation. Contact alone can occur more slowly.

## What the proof covers

1. [T11Floor](../proofs/T11Floor.v) checks the JP and US triangle data, floor-coordinate casts and height expression. It ties the integer coordinates to truncation and checks the determinant ranges. The start must pass the three floor tests, with the calculated floor height. In the clear case the radius-50 upper probe at that height plus 60 must miss 1037 and 1038. A previous movement need not have queried the same height.
2. Starting anywhere on this triangle, a competitive velocity reaching X ≤ 919 puts the initial X below 995. The integer triangle tests then limit the starting cells to X 993 or 994 and Z −5615 or −5614. This derives the corner restrictions from the full floor. The two wall guards exclude equality at the critical seams in the clear case. The [facing-table lower bounds](t11-facing.md) extend to the corresponding floor starts.
3. [T11Post](../proofs/T11Post.v) and [T11Sharp](../proofs/T11Sharp.v) bound the X correction from both pushes using the same original query point. At or below pre-push Z −5600.42041015625, even the most favorable combined correction leaves X below 919. Near the edge the proof splits the last narrow interval of X into four pieces and bounds the binary32 operations separately. Monotonicity and adjacent binary32 values then force both component thresholds in the competitive range.
4. At the clear minimum the velocity is **(−300.960968017578125, +55.231693267822265625)**. The exact pair passes the projected edges, bands and planes for 903 → 1034. The raw query has X 919 and Z −5600.419921875. The corrected X is 919.00030517578125. The lower bound only needs the X edge and the two X corrections, so the same argument applies when 1038 supplies the second correction with the same normal and plane constant.
5. [T11Neighbors](../proofs/T11Neighbors.v) checks the two neighboring grades. For the same direct exit on **1515**, horizontal length strictly exceeds **307.53** even with an initial overlap. The rounded slide speed under the component bounds is at least 307.5. On **1511**, horizontal length ≤ 307 requires X < 993 and an existing horizontal overlap with the inner wall plane. Starting clear therefore requires more than 307 and a rounded slide speed of at least 306. The horizontal test ignores Y.

The proof uses a single direct ground quarter with the actual velocity components and floor grade, no displacement before the upper query, then the specified two X pushes. Positions are finite with |X| and |Z| ≤ 7000. The 1510 Euclidean lower bound allows every finite component pair. The displayed slide bound assumes |VX| and |VZ| ≤ 512 and the [slide calculation](../proofs/SlideSpeed.v) on the same components that move Mario. Generated expressions and map checks are included. Full game execution and controller reachability are separate questions.

## Why the last fraction matters

The two neutral slide preparations start at +311.25. The aimed butt slide instead starts at +307.640472412109375 with facing and slide yaw −14224. Stick (15, 59) gives the same rounded launch speed and position. The game uses the movement velocity before the slide limit affects the following update. The new pickup saves 0.05889892578125 over the ordinary facing-table launch.

Reducing movement Z by one binary32 step in the neutral examples leaves the displayed speed unchanged. Mario still hits both walls but ends at X 918.99981689453125. All 65,536 first sticks with inherited A alone give only a 903 push over the death floor on the next update, separately for each slide action. In the passing examples Mario lands on 1033 two updates after launch, breaks the box at +62, spawns its star at +71 and collects that star at +174. The A-up comparisons land and miss the box.

[Testing the overlap on 1511](../instrumentation/contact-306/neighbor.md) located 2,224 candidate cells in a conservative static calculation at length ≤ 307. The upper probe at road height intersects 1038 in every one. A prepared JP start 59.955566 units below the road produces the pair at +195.947723, then lands back on 1511. A separate slide at +305.986938 matches the successful X and Z from over 70 units lower. It fails to return to the rail. These are tests of contact and recovery outside Rocq.

A global pickup proof would have to cover recovery below X 919, pre-existing overlaps, intervening displacements, other starting surfaces and movement actions, and show that a minimizing starting state is attainable. The [neighboring-triangle pickup](../instrumentation/bypass-1192/late-aim.md) already shows why restricting every launch to 903 → 1034 would be too narrow.

## What this means for the 1001 route

[Turn1001](../proofs/Turn1001.v) checks the map yaws, signed reflection arithmetic, glancing guard and sine bounds for JP and US. Consider **1001 → 1198 → 1191 → 1189** as ordinary, sign-changing ground turns with no other heading change. Coasting between turns is allowed.

* Even the last three turns exclude outgoing yaw −16384…−13266 and its half-turn opposite. Working launch yaws −14034 and −14322 fall in the excluded sector. Producing one of those through the three turns would require a glancing contact at 1198.
* Using all four turns limits the absolute sine to 14915994/16777216. At either sign of speed with magnitude ≤ 338.5, a direct facing-based 1510 quarter from X ≥ 993 stays strictly east of X 919. Mario cannot hit 903 on that quarter. The theorem also checks the equal wall directions at 997, 1197 and 1190. It does not cover additional turns, a changed heading, an independent slide velocity or a different final step.

The [west walk](../instrumentation/fast-reset/west1001.md) reproduces the eight intended turns through 1191. The [fast sidestep](../instrumentation/fast-reset/fast1001.md) generates enough speed for an assisted pickup with no supplied position or speed. The proof explains why completing this version needs a change in how Mario turns. Merely improving the timing of the same four ordinary reflections at these speeds cannot produce the required direct exit.

[Aim1001](../proofs/Aim1001.v) bounds both heading changes. The [fast reset](../instrumentation/fast-reset/reset5673.md#what-rocq-rules-out) cannot produce the target sector through rear-room reflections alone. From −28809 after 1191 no two ordinary turns anywhere in PSS, or three in the specified local set, reach the −7328…−7313 direction bin. The [demonstrated alternative](../instrumentation/fast-reset/late7328.md) uses a different approach to 1191. Prepending an ordinary 1198 turn to it excludes the required sector again.

[RearTiming](../proofs/RearTiming.v) checks how much distance is available if all fourteen walks fit. Even granting 385 per update, the heading sector restricts ordinary progress toward the chute to 1407.65625 units under the [stated motion conditions](../instrumentation/fast-reset/walk3605.md#why-the-corridor-is-too-long). [Return1191](../proofs/Return1191.v) checks a different limit. A final isolated upper push on 1037 in the [local box](../instrumentation/fast-reset/return1191.md#what-the-proof-covers) leaves X below 1347. Coasting at −7328 toward the earlier working position requires additional displacement. An [alternative prepared pickup](../instrumentation/fast-reset/feed1191.md) gets that heading on 1041 instead. Neither bound changes the launch minimum.

See the [route inventory](t11-routes.md) and [build and audit commands](guide.md).
