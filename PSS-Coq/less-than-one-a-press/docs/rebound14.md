# Can one of the fourteen high rebounds feed Rory’s corner?

**[Follow-up on 1597 and 1591](flight1591.md)** The third-update openings below closed once we checked the preceding floor and launch height. The 1591 flight also fails the two-way position check for the current 1541 landing. The [six direct transfers](direct1597.md) fail a different test. By the time the air timer allows freefall, the road beneath Mario is too close.

**We found three ways to finish the flight from a supplied bounce. None of the 4,225 distinct bounce states that worked in the calculator connected to an ordinary takeoff under the tested conditions.** The upper-road starts that survived a separate test are on 1597, 1599 and 1601. Only 1597 survived the initial projection check. Both follow-ups above narrow that result.

This is a search for a 0.5× route with A already held. It uses the [aligned target on 1541](../instrumentation/fast-reset/pin_feed_actions.md) and the [earlier inverse timings](../instrumentation/fast-reset/pin_feed_inverse.md). The test ends at geometric overlap with the box. It doesn't run object interactions, prove a pickup or provide controller access to the supplied starts. There was no new emulator run.

## Where the timer actually resets

The [game checks](../proofs/BounceClock.v) distinguish two landings. All 14 triangles pass the first-bounce slope comparison on both regional meshes. If Mario arrives descending in airborne butt slide with the bounce available, he stays in that action, goes up and keeps the time already spent. A rebound on air update one gives him +2 vertical speed and leaves the timer at one. Once the timer passes 30, a gap over 500 can force freefall before he steers.

On the aligned route he uses up the bounce high on the road. When he lands again on 1541 he can enter grounded butt slide. Leaving the road on that first grounded slide preserves the large horizontal movement and gives him a fresh airborne clock. The alternative is to transfer to freefall before 1541 and use sideways control on landing.

## Which floors connected?

| Floor group | What the searches found |
|---|---|
| 1548, 1549, 1550, 1552, 1553 | The floor 982 ground scan reaches these five. None of the completed visits combines downhill facing and positive speed. |
| 1597, 1599 | No box overlap from the high bounce on the backward steering grid. Separate fresh launches from both leave unresolved cases. |
| 1601 | Lowest-speed supplied bounce that worked. Also a potential fresh launch floor, using a different position and heading. |
| 1602, 1606 | Supplied bounces worked. No tested ordinary launch fed those states. |
| 1612, 1614, 1615, 1619 | No surviving flight on either grid. Other approaches remain open. |

The [forward calculation](../instrumentation/fast-reset/feed14.md) tested 15,657,404 saved or projected return rows including repeats. Its 611,800 end-of-update visits top out at +260.884 on 1553. Even granting a different heading and a fresh slide at one fastest endpoint per floor, the strongest immediate departure was +262.002. Reaching the ground in deceleration doesn't establish a bounce.

## Backward from the box

The [calculator](../instrumentation/fast-reset/back14.cpp) starts from X 1494, Z −2786, speed +291.265625 and yaw −23216. It reverses the velocity calculation for 26–32 complete movements and each final quarter. It tries two successive full-strength stick directions relative to facing, switching once. The first direction ranges from 0 to 32768 in steps of 512, the second in steps of 256. The 7,043,400 combinations include repeated directions and empty first segments. Reversing with no wall displacement proposes a starting point. Each proposal then runs forward with static wall, floor, ceiling, timing and action checks.

| Bounce on | Air update | X, Y, Z after bounce | Speed | Facing | Box overlaps | Distinct states |
|---|---:|---|---:|---:|---:|---:|
| 1601 | 1 | 4877.083, −347.046, 5781.684 | +299.621918 | −31453 | 389 | 389 |
| 1602 | 2 | 4455.081, −432.690, 6154.644 | +315.752930 | −31632 | 332 | 332 |
| 1606 | 2 | 4328.510, −450.172, 6076.904 | +321.476868 | −32374 | 3,632 | 3,504 |

Each row shows the lowest-speed example found for that floor, alongside counts across all successful speeds and timings. From the 1601 example, the calculator steers at +1536 relative to facing for 17 movements, then +11776. Mario reaches X 1493.260, Z −2785.085 on 1541 at +291.265625, yaw −23216. The existing first slide and 1585 flight reach the box. These directions are ideal relative inputs. The approach to 1601 is the missing part.

The [reverse takeoff test](../instrumentation/fast-reset/fresh14.md) leaves only 760 distinct states with a possible drop and nearby support. All 760 need movement toward increasing Z on the last ground quarter, while the incoming air velocity points toward decreasing Z. Even allowing a 45° difference between ground travel and facing, plus 512 units of turn on each intervening air update, the sign disagrees. This finite check assumes a zero vertical launch, at most 130 intended units per axis on the last ground quarter, the normal floor-height relation, and no canceled movement or intervening action. It includes the static wall passes.

## What Rocq rules out

[Rebound14.v](../proofs/Rebound14.v) connects the JP and US terrain, heading tables, slide clock and floating-point floor comparisons to the PSS boundary. Its timing limits come from the calculator. It doesn't certify the completeness of the route search.

* For an uninterrupted high-speed airborne slide with at most 33 movements remaining and an arrival at +290.5 or faster, Mario needs at least **+285.451 at the bounce**. This is later than the +285.298 check at takeoff.
* The stick that turns Mario can't simultaneously give full acceleration or full braking. At the 1601 example’s heading, reaching −23216 at +291.265625 or faster within 32 movements requires **more than +292.79**. This is a necessary lower bound. The example uses +299.622.
* In the other direction, from yaw +26000 through +27000, reaching the aligned yaw band −23248…−23201 at +292 or slower within 33 movements requires **less than +368**. Starting faster can prevent the turn and slowdown from happening together.
* At X 4874…4880, Z 5779…5785, speed +298…301 and yaw −31500…−31400 on 1601, reversing any of the four possible first-air quarters leaves an eligible road at most **21 units below Mario**. If that floor is selected, the required gap greater than 100 is impossible. This theorem uses zero vertical motion and no horizontal push on that step. The wider 20-by-20 neighborhood with wall pushes was checked separately in the calculator.

The turn bounds use the same ordinary positive-speed update for the entire leg, with the signed yaw lifted across wraps. For each update the checked inequalities charge 7/4096 speed per unit of net yaw against upper allowances of 0.392 gain or 3.092 loss. The ordinary 0.153 gain bound still applies. A facing reset, different action or exceptional collision needs its own check.

## A different way to use 1597

The [fresh-launch scan](../instrumentation/fast-reset/fresh14.md) starts with a supplied **grounded landing**, granting that Mario has already spent his bounce. Of 4,425,728 trials, 776,523 left the ground immediately with at least +281.3526. The tighter checks count cases that still need examination, including uncertainty in wall pushes.

| Launch floor | Rebound, stay in slide | Rebound, transfer to freefall | Freefall without a new rebound |
|---|---:|---:|---:|
| 1597 | 13 | 39 | 24 |
| 1599 | 6 | 6 | 0 |
| 1601 | 5 | 3 | 0 |
| Other eleven together | 0 | 0 | 0 |

A trial can appear in more than one column. In all 24 aligned trials, the velocity steps alone leave Mario **over 1,297 units too far east** even after granting favorable steering. A successful route would need at least that much net westward correction after the rebound. The wall search has not produced it.

Of the three groups, only transfers starting on 1597 included trials where the projection test could not require any net correction. There were seven. Six transfer directly, and the lowest-speed one bounces on 1591 first. Passing this test means the velocity envelope is wide enough to include the target. It doesn't mean a stick sequence reaches it.

### A quick second landing

In [the local calculator](../instrumentation/fast-reset/entry1597.cpp), a bounce on 1597 can feed another contact on the **next quarter**, even while Mario is still rising. The road rises faster. The second contact grounds him, so he can get a fresh air timer on the following update. All seven supplied entries admitted this sequence.

| Stage of the +310 example | X | Y | Z | Speed | Facing |
|---|---:|---:|---:|---:|---:|
| Supplied first rebound on 1597 | 5172.882 | −256.815 | 5292.661 | +309.850 | +30208 |
| Next movement, quarter one, grounded on 1597 | 5191.713 | −245.257 | 5217.483 | +310.000 | +30208 |
| Immediate slide departure over 1652 | 5210.050 | −245.257 | 5143.605 | +308.529 | +30232 |
| First rebound of the new flight on 1591 | 5231.286 | −222.571 | 5069.529 | +308.239 | +29869 |

If the supplied rebound on 1597 is on air update three, Mario gets +6 upward speed. He rises 1.5 on the next quarter while the road rises about 11.56. The calculator uses full forward relative to facing on that movement, full forward relative to stored slide yaw on the ground and −8192 relative to facing on the next air movement. No new A press is needed in this calculation. The controller history that would give those positions, speeds, camera and stick directions is missing.

I also checked the approach to those seven first rebounds. Launching just one or two updates before them fails the ordinary drop test. Five still have a possible predecessor on update three. For the +309.850 example the first two contact quarters survive. The two +329.850 examples need at least four updates under the same assumptions. These are earliest unresolved windows, not demonstrations. A [separate wider search](../instrumentation/fast-reset/prior1597.cpp) for the earlier bounce feeding the seven grounded entries retained 2,618 of 88,312 timing cases on six triangles, 1597, 1599, 1601, 1602, 1606 and 1612.

The initial forward search alone left the other end open. From the seven supplied launches, 44,392 of 338,432 sampled steering schedules transferred to freefall. None landed on 1541 with the tested continuations. This counts schedules, including repeats. The search varied two constant steering directions and the time of the change, then tried five freefall directions. A different sequence of inputs or an action change can give a different result.

**Follow-up completed.** The [combined test](flight1591.md) rules out those two quarters under the ordinary takeoff assumptions. It also finds a separate obstacle after the 1591 rebound. The projected floor 982 returns don't currently feed this chain.

The selected PSS discipline audit passed for `pss_speed_boundary` and `rebound14_checked`, with all 148 modules connected and only the allowed foundations. The numeric search results are calculator evidence.
