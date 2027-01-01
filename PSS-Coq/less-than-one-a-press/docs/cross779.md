# Turning uphill across the road from 784

Mario can charge against the right wall, cross to the left and turn uphill with the star still waiting. The higher of the first two crossings barely changes his direction. The lower one actually lifts his feet.

## What counts as a higher climb?

Start at the normal PSS window with A held from before the warp. Follow Kieran’s opening, break the box with the rollout on sample 4245 and reach the finish-room floor. Compare completed movements after returning from that floor at Y −4587. The star must still be active on the climb. Looking uphill, west is on the left and east is on the right. A crossing has its own milestones and only changes the climb record if it goes higher than the existing peak.

| Measure | Y | Rise from room |
| --- | ---: | ---: |
| [Left, west controller replay](west-rhythm.md) | −3906.934082 | 680.065918 |
| [Right, east controller replay](climb-height.md) | −3940.995850 | 646.004150 |
| [Conditional HillRoute ceiling](climb-barrier.md#testing-the-ceiling-against-controller-histories) | −3877.914500 | 709.085500 |
| Universal upper bound for the climb | Open | Open |
| Exact maximum | Open | Open |

The ceiling covers the stated support, wall and speed conditions, including repeated retreats. It leaves 29.019582 units above the west record and 63.081350 above the east record. We have yet to show that every controller history satisfies those conditions. It also leaves a gap to the long flights in the [799 comparison](climb-thresholds.md).

## The two triangles on the left

Walls 779 and 772 are the lower and upper triangles in one vertical plane at X −6869. Mario’s radius puts him at X −6819 after the push. The ground step tests the upper wall 60 units above his feet. The diagonal between the triangles rises as the road descends. Farther uphill the game reports 772 even when a viewer sees the same wall.

The [original fast turn](wall784.md) crossed to 772 on sample 6752 at Y −4058.761230. It had already acquired negative Z velocity by then. Its recovery reached −4057.059814 on sample 6769. That last number measured the return across the road. It was never the contact height of 779.

| Controller suffix | West contact | Stored X, Z just after contact | Highest Y measured on the uphill part after or at contact |
| --- | --- | --- | --- |
| [Upper triangle](../instrumentation/fast-reset/cross779_upper.csv) | 772 on 6758 at −4048.459717 | +16.300100, −0.025004 | −4048.459717 |
| [Lower triangle](../instrumentation/fast-reset/cross779_lower.csv) | 779 on 6750 at −4066.416260 | +27.958689, +1.502527 | −4062.163330 on 6783 |

* **Upper.** Change the charging inputs after 6703. Mario reflects on 784 on 6719. From 6753 to 6754 his Z velocity goes from +0.053123 to −0.006180. The floor lookup still truncates his Z to −1625 through contact on 6758. He has turned and reached the wall 10.301514 units higher than the original contact. This particular suffix establishes no new lift after contact.
* **Lower.** Change the stick after 6714. Mario goes through 770 and reflects there on 6720. He is moving downhill when he touches 779. The turn bottoms out at Y −4066.605225. On 6755 the Z component is negative. By 6783 he has regained 4.441895 units and moved 45.018 units uphill along Z from the contact position. Touching floor 1585 in this grounded slide gives no airborne rebound.

These are separate controller histories. In particular, the speed of the lower collision cannot be assigned to the position of the higher one. Neither one surpasses the uninterrupted climb.

## Expanding the search before the charge

The four batches tried **109,043 schedules** in total. Earlier steering improves the crossing. Separate runs give three different answers depending on what gets measured.

| What we measured | Where it happened | What followed |
| --- | --- | --- |
| [Highest contact with 772](../instrumentation/fast-reset/cross779_touch.csv) | −4046.569580 on 6729 | Z velocity was still +0.634624, downhill. |
| [Highest 772 contact while moving uphill](../instrumentation/fast-reset/cross779_early.csv) | −4047.041992 on 6757 | Stored Z was −0.026263. The turn recovered 0.094482 by contact. |
| [Further lift after a high contact](../instrumentation/fast-reset/cross779_lift.csv) | −4047.987305 on 6757 | Y increased to −4047.892578 two updates later. |
| [Highest hit on 779 followed by a recovery](../instrumentation/fast-reset/cross779_return.csv) | −4066.416260 on 6750 | The low point was −4066.605225. Mario reached −4062.068604 on 6785, a gain of 4.536621. |
| [Largest measured recovery in these searches](../instrumentation/fast-reset/cross779_gain.csv) | 779 at −4107.054688 on 6747 | From −4109.322754 to −4098.737793, a gain of 10.584961. |
| [Stomach slide with negative Z at 772](../instrumentation/fast-reset/cross779_belly.csv) | −4049.026611 on 6723 | The stored Z component was −0.027122. |

The best **779** contact is **32.605225** higher than the [previous gain run](../instrumentation/fast-reset/turn784_highX_gain.csv) on that same triangle. All four batches reached the same contact height at their best. This is evidence of a local boundary, without a proof of optimality.

On the highest uphill **772** arrival, Mario bounces off 784 at −4027.854004 on sample 6719. He turns just before hitting the left wall. Z goes from −1639.966431 to −1640.003052. That tiny movement crosses an integer boundary, enough to change the floor height. He is 10.017822 higher than the earlier −4057.059814 recovery, yet still 19.187988 below the right-wall bounce and 140.107910 below the west record. None of the archived crossings regains the height of the record climb.

| Batch | Schedules | 779 contacts | 779 with uphill motion | 772 contacts | 772 with uphill motion |
| --- | ---: | ---: | ---: | ---: | ---: |
| Original late steering | 14,306 | 6,926 | 4,189 | 6,856 | 4,565 |
| Earlier butt slide | 43,316 | 21,543 | 14,029 | 21,172 | 12,640 |
| Stomach slide | 28,842 | 14,168 | 6,867 | 14,290 | 6,061 |
| Shorter charge | 22,579 | 10,359 | 5,923 | 11,652 | 5,306 |

Count only the first reported west wall of a trial. Uphill motion means a negative stored Z component at or after contact within the horizon, regardless of height gained. Neither 785 nor 1130 was the first west contact in these batches. The search did not classify every direction at every quarter-step.

The [existing Rocq boundary](../proofs/HillRoute.v) is unchanged. The PSS pipeline checked the assumptions of `PSS.Proofs.MainTheorem.pss_speed_boundary` with Coq 8.16.1 and CompCert 3.15. It reported the six existing foundations and no project-local assumption. These new measurements are controller replays. The assumption check does not turn them into an upper bound.

## Reproduction

Use the [normal window controller export and JP calculator](climb-barrier.md). The files contain only inputs and observations. The first two archived suffixes and the earlier butt-slide results begin on 6671, following the verified controller history through 6670. The shorter charge begins on 6641. The stomach slide uses the separate belly history through 6636. The checker replays the pads and compares every recorded field, including the star check in the replay helper. The last two columns retain the axes of 784 throughout. Use vx and vz for motion on the other side of the road.

```powershell
$jp = '../../SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
& $jp -B instrumentation/fast-reset/verify784.py
& $jp -B instrumentation/fast-reset/cross779.py 13500 779
& $jp -B instrumentation/fast-reset/cross779.py 45000 1779 front
& $jp -B instrumentation/fast-reset/cross779.py 29000 2779 belly
& $jp -B instrumentation/fast-reset/cross779.py 22000 3779 short
```

The [calculator](../instrumentation/fast-reset/cross779.py) counts distinct schedules within each batch, including the initial grid. Several schedules can produce the same inputs. The [replay checker](../instrumentation/fast-reset/verify784.py) matched all 19 archived suffixes, including eight new crossings. These checks leave other inputs, actions and longer climbs open.
