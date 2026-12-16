# Can Mario steer the first fast slide off the road?

**He can reach the west wall before sliding and can delay the first butt slide until the 1129/1136 corner. Both braking setups still hit the rail. [Two controller routes in deceleration](west-gap.md) now leave through that gap.** Changing the rear approach cuts the closest measured miss at that corner from 16.531 to **8.608 units**. A separate release on 982 demonstrates speed retention in freefall. The controller route to nim's T11 and the box star remains open.

These are JP Wafel replays from the prepared castle window approach, ordinary PSS spawn and [floor 982 charge](../east-charge/README.md). The in-level inputs use A released throughout or A held from before entry, with no new press. Saves repeat controller prefixes. The common route uses the opening of Kieran's high-speed recording. nim found the T11 overlap. Sample numbers are completed updates on the aligned movie timeline.

## The closest crossing

![The last quarter-step with B and stick (73, 26) at sample 3660. The blue line is the attempted movement and the orange line follows three wall pushes.](slide-corner.svg)

The two rails meet at **X −6564, Z −3761**. Measure the X shortfall on the first intended quarter-step at or beyond that Z, **before** the first wall push of the quarter. The end of the whole update is a different position.

1. [Use fast44](../air-1044/starts.py) through 3609, then the first 20 [EAST sticks](../rear-walk/alternatives.py) through 3629. This changes the usual western turn before 3626.
2. On 3630–3634 use (99, −74), (94, −80), (87, −88), (75, −98), (53, −111). On 3635 press Z and C-up at (38, −117). Center the stick and release the extra buttons for 24 updates. Mario is braking on 1416 at **−323.501221 and yaw 2478** on 3659.
3. Press **B with (73, 26) on 3660**. This triggers a butt slide. On quarter four Mario starts at (−6533.396484, −3686.455078) in XZ and tries to move to (−6555.392090, −3761.000488). He needs 30.604 units west to reach the corner's X and gets 21.996. Wall 1136 pushes him back, followed by 1129 and 1136. He ends on floor 1414 at (−6500.296875, −3721.252441).
4. At the end of 3660 the signed forward-speed field is **−315.161346**. The actual horizontal velocity is **(+83.869583, +32.648014)** with magnitude **90**. Neutral on 3661 clears both camera-related bits and gives +88.982140. Without B the comparison stick stops Mario on 3660.

The [slippery-wall handler](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L1391-L1414) reflects the stored slide vector, already limited to 100, with a factor of 0.9. It overwrites both XZ vectors and leaves the earlier signed-speed field visible. Treating that field as the speed available after the bounce would overestimate this route by about 225 units.

## Which changes were tested?

The [east brake replay](east-brake.py) fixes each arrival and varies all 65,536 raw sticks with a fresh B press, followed by a neutral update. The rows below give counts **per A history**. Results matched for A up and inherited A. The first probe at or beyond Z −3761 hits 1136 in every case where it exists.

| Approach | Before B | First crossing during slide | Closest X shortfall | Speed magnitude after neutral |
| --- | --- | --- | ---: | ---: |
| Earlier in the update | 3660, −322.186768, yaw 1507 | 65,536 on quarter 2 | 16.530762 at (67, 27) | 88.606–88.806 |
| Later in the update | 3659, −323.501221, yaw 2478 | 52,064 on quarter 4, 13,472 did not cross | 8.607910 at (73, 26) | 88.791–88.982 |

All **262,144** trials stayed grounded in butt slide on 1414 on both updates. The variation covers only the one B input from each fixed prefix. It does not exhaust earlier controls or other buttons. For the first row replace step 2 by (96, −78), (88, −87), (80, −94), (71, −101), (61, −107), (32, −118), then Z and C-up at (21, −120) on 3636 and 24 neutral updates. Press B on 3661.

**An earlier use of the speed cap delay succeeds.** On that first row the Z and C-up input starts a crouch slide on the flat at −345.924103. The stored slide vector has magnitude 100. On the next update first person sends Mario from [crouch slide to braking](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L1452-L1487), rebuilding both vectors at magnitude 344.524109. He can then brake all the way to the bend. The order matters because a crouch slide already above a slippery slope chooses butt slide first.

**West wall of 778.** [Delayed C-up replay](west-slide.py) changes the walk starting on 3623 and presses C-up on 3633. Mario starts the first slide at X −6819, exactly 50 units inside the west side at −6869. The [earlier fixed prefix](flags.md#one-update-of-steering) ended its first slide at least 386.987 inside the strip. The new approach can finish just 50 inside. Of 65,536 unbuttoned sticks on 3634 per A history, 39,741 ended exactly at −6819. The remaining 25,795 moved east. Every trial stayed grounded on 778, with signed speeds −354.232 to −340.063, then 97.067–97.069 magnitude after neutral. Wall 779 holds the west side. The adjoining faces beyond Z 3251 also continue the road.

**Farther east at 1140/1212.** [West approach and B timing screen](brake-bend.py) follows fast44 through 3622. Four walking updates and Z with C-up at (−31, −106) on 3627 sustain braking to 3655 at −328.005035 and yaw −4412. B with (97, −52) on 3656 gives −320.785339 but only 90 actual horizontal speed after contact and +88.513504 on neutral. Both A histories reproduce this. The A-up grid tried three Z and C-up directions per observed walk group. Of 1,041 attempts, 160 crossed the mouth in braking and 145 reached Z below −2600. At 938 later braking positions, 17 B sticks each gave 15,946 grounded slides and less than 96.769 horizontal speed after neutral. Walk grouping and sampled stick directions leave other prefixes open.

## What Rocq proves

[SlideCorner.v](../../proofs/SlideCorner.v) checks the meeting point and wall vectors in both generated PSS collision maps, the generated ground coordinate expressions and the upper radius-50 call. It joins the [capstone](../../proofs/MainTheorem.v). Let X and Z denote the position at the start of a quarter, and X′ and Z′ its intended endpoint before wall pushes. The inward signed line expression for 1128/1129 is

```text
L = 964 (X + 6564) + 277 (Z + 3761).
```

This is scaled by the length of the wall's XZ edge. **The input conditions below are explicit**, including the starting clearance. They are not asserted for every possible route.

* If L ≥ 49,000, Z − Z′ ≤ 80 and Z′ ≤ −3761, reaching X′ ≤ −6564 requires **more than 27.75 units west**. At most 16 units west leaves more than 11 units of shortfall.
* If L ≥ 50,150 and Z − Z′ ≤ 78 on such a crossing, reaching that X requires **more than 29.5 units west**. At most 22 units west leaves more than 7.5 units of shortfall.
* A separate binary32 calculation covers the intended ground probe from finite X and Z in [−7500, −3000], Z ≥ −3761, L ≥ 49,000, floor normal Y strictly between 0 and 1, and finite velocity components Vx ≥ −96 and Vz ≥ −336. If Z′ ≤ −3761 then X′ > −6563 and the signed line expression for 1136, 712 (X′ + 6564) + 774 (Z′ + 3761), exceeds −48,000. This uses the actual division, multiplication and addition rounding order.

**Connection to the replays.** The first setup gave L ≥ 50,150, at most 14.950 west and 78.022 toward decreasing Z. The second gave L ≥ 50,150, at most 22 west and 77.104 toward decreasing Z. These measurements use the wall log's last pushed XZ of the previous quarter and first pre-push XZ of the next one. The replay checks the displacement hypotheses directly. The proof does not execute collision selection, compute all pushes or derive those measurements from arbitrary controllers. Reaching the west side of this vertex is only a necessary condition for the specific bypass.

## Would an actual departure keep the speed?

The [slide calculation](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L198-L216) copies the current XZ velocity and calculates the signed speed before normalizing the stored vector. In the [ordinary butt-slide departure](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L1367-L1438), leaving the ground selects [butt-slide air](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_airborne.c#L1435-L1460). With no wind, [air steering](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_airborne.c#L186-L213) uses the signed speed and facing to rebuild horizontal velocity before the next air collision. At large negative speed the ordinary scalar loss is approximately 0.85 to 3.85, depending on the stick. The new vector can differ in direction. Landing or a wall hit still matters.

There is a **controller example with a different slide action**. On 3584 the [982 release](west-slide.py) has signed speed −401.120728, horizontal magnitude 401.120712 and a stored vector near 100. It leaves a stomach slide into freefall. With the first fast44 stick, the next horizontal magnitude is 400.266754. This demonstrates the delayed cap in play. It does not establish a reachable butt-slide-air transition at 1136.

**Direction diagnostic.** [Static ground probes](gap.cpp) use the first setup's 3660 position, replacing the velocity with 15 integer magnitudes from 306 through 320 and 1,024 yaw bins for each. Of 15,360 trials, 876 left the road over death floor 1653. The first successful supplied yaw was 6656 across the grid. At magnitude 319, yaw 6688 gave (−190.813, −255.639) and left on quarter three. This is a geometry test with supplied motion. It neither establishes a minimum nor realizes a controller trajectory. The [model limitations](../late-1042/search/README.md) apply.

**Next route decision.** The two late approaches run along 1128/1129 before trying to turn. Their normal yaw is 13468. On a final upper contact there, [ordinary ground movement](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_step.c#L295-L313) needs a wall-to-facing difference of at least 10922 to treat that contact as glancing. For a positive yaw approaching from below 13468, that leaves at most 2546. The revised approach already has 2478. An earlier change would have to avoid that last contact, deliver substantially more westward displacement, or reach a different gap. A westward exit also points away from T11. The [turn near 1139/1140](early-ground.md#controller-alternatives) that carries speed east remains a better transport target than another last-stick sweep here.

## More routes from the room and a different edge

[The expanded controller test](bend-actions.py) tries the west walk from fast44 through 3622 and the east walk via the first 20 EAST sticks through 3629. It branches on the earlier walking direction, the stick on the C-up or Z+C-up update and the slide input. During braking it tries a fresh B press at every tested position with Z below −3000. Each slide poll tries center and 16 full-stick directions, then neutral. The script keeps the first representative of matching position, speed, yaw and camera yaw per approach. The counts below are per A history. A held from before entry and A up gave the same results.

| Approach | Distinct walk groups | Delayed C-up slide polls | Braking crossings | B slide polls | Largest XZ speed after neutral |
| --- | ---: | ---: | ---: | ---: | ---: |
| East | 115 | 7,548 | 136 | 1,139 | 97.495621 |
| West | 166 | 5,865 | 133 | 10,183 | 97.462258 |

All 24,735 slide trials per history remained grounded on their first slide movement. The best post-neutral XZ speeds among just the B branches were 96.408182 and 96.765634 respectively. No change to input before the bend on these grids put the slide into air. Across both histories there were 49,470 first slides.

**The mechanism works at a different edge with supplied motion.** On [rail 1177](../near-charge/approach.md), braking into B gives butt-slide air over 1507. With B and (10,73) Mario is still moving at 314.749 horizontally one update later. The missing parts are getting onto that rail in braking with enough speed and descending in time. The [two controller exits](west-gap.md) through the 1136 gap use ordinary freefall from deceleration.

## Reproduction

Use the [guide's PowerShell variables](../../docs/guide.md). The tests use the local movie prefix through 3584. Omit `--sweep` for individual replays.

```powershell
$study = "$pss/instrumentation/fast-reset"
$movie = "build/pss-tyler/into1044/fast44.m64"
& $python -B "$study/west-slide.py" $movie --sweep
& $python -B "$study/brake-bend.py" $movie --sweep
& $python -B "$study/east-brake.py" $movie --sweep
& $python -B "$study/east-brake.py" $movie --late --sweep
& $python -B "$study/bend-actions.py" $movie
```

For the static comparison use the existing local [surface dump](../late-1042/search/README.md#local-inputs) and run from the workspace root in Ubuntu-24.04.

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
out=build/pss-tyler/corner-study
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$study/gap.cpp" -o "$out/gap"
(cd "$out" && ./gap)
```

Use the [full project audit](../../docs/guide.md#checking-the-speed-proof) in Ubuntu for the 37 proof modules. The controller and static runs are separate from the Rocq result.
