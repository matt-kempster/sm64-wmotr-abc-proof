# East wall, from the first 1067 reflection through the turn

**The recorded height is the ceiling for this family of ordinary slides in the calculator.** It reaches Y −3940.995849609375, which is **646.004150390625 above the room**. Both controller histories reach that value. Changing the stick at every movement inside the checked family still leaves Mario turning back downhill. This rules out looking for an extra fraction of height just by adjusting the glancing contact on this particular approach.

This is a **conditional numerical check**. A separate energy calculation covers arbitrary continuation on the two floors under additional movement and reset conditions. The upper bound for the entire east climb remains open. A different entry, a missed push, an action change or a return via another floor could change the answer.

## The two records

The [butt slide](../instrumentation/fast-reset/glance1067.csv) and [stomach slide](../instrumentation/fast-reset/rail783_trace.csv) are archived controller observations. The [climb report](climb-height.md) documents the window opening with inherited A. The box has broken and the child star is still waiting. Each run touches the new wall, glances along it once and then reflects again. Both arrive at the same integer floor coordinates (−5875, −2620) on 1412. The [calculator](../instrumentation/fast-reset/east_tube.py) checks these observations against the entry and release intervals. It does not supply a position or angle to the game.

| Event | Butt slide | Stomach slide |
| --- | ---: | ---: |
| First 1067 reflection | 6699 | 6704 |
| Glancing contact | 6700 | 6705 |
| Second reflection | 6701 | 6706 |
| Peak | 6704 | 6709 |
| First downhill movement from the peak | 6705 | 6710 |

## Which approaches does this cover?

At the end of the first 1067 reflection take signed distance to its plane in [49.995, 50.005], Z in [−2611.04, −2610], speed restored to four and stored slide yaw from +26688 to +28159. Use facing from 24307 to 35742 in unsigned angle units. The position, velocity and facing intervals contain both first contacts. X comes from the plane distance and Z. The calculator groups yaw by its sine and cosine table index. It propagates **whole ranges of steering**, including the extremes of each subdivision.

Require ordinary sliding with continued pushes on this plane up to the next reflection. The horizon ends after six further movements following that reflection. If the next three movements all glance, stop at the fourth movement along the wall. The height check concerns the end of each game update. It assumes no external interruption, competing support or added movement.

* The 1067 normal is yaw −18872. The positive glancing interval corresponds to facing 24819–35742. If slide yaw is 24819–32768 before the wall response, a face starting in 24307–35742 either reaches the slide yaw or turns 512 toward it and ends in the glancing interval. A previous glance already leaves the facing there. Consequently a reflection in the first two movements must have incoming yaw at most 24818. Reflecting yields signed yaw at least −29794.
* The projected travel along 1067 constrains where that reflection can happen. For movement three a separate incoming direction bound follows from velocity. X is positive, and the ratio Z speed divided by X speed lies between −0.81 and +0.27. The arctangent table then gives a reflected yaw of at least −28465. The calculator allows the slightly wider interval starting at −28500.
* Starting from 92 groups of incoming slide yaw, the calculator splits the lateral choice eight ways per movement. It allows the velocity to pass unchanged through each wall response on the branch leading to a later reflection, even if the face would have forced an earlier one. This conservative choice keeps every possible delay.

| Delay to another reflection | Steering cuboids | Lowest Z allowed |
| --- | ---: | ---: |
| One movement | 736 | −2613.785358 |
| Two | 5,888 | −2615.483097 |
| Three | 47,104 | −2616.136627 |

If the wall keeps pushing without reflecting, movement four advances at least 0.353156 toward increasing Z, back downhill.

## Why there is no higher lookup

For one or two movements to reflection, allow the full interval [−2615.50, −2611] with yaw −29794 through −16384. For three allow [−2616.15, −2611] with yaw −28500 through −16384. These larger regions use 105 and 95 yaw groups respectively. Each following update takes twelve steering intervals and merges their results outward. Every integer X and Z covered by each resulting position rectangle is tested against the two possible road triangles and the selected binary32 heights.

The highest cell in each family has Y −3940.995849609375. Both controller records reach it after the first kind of release. In the second kind, the outer bound merely allows the same cell. The stored Z component four moves after release is at least +0.267378 in the first region and +0.339065 in the second. Across the six movements the minimum clearance beyond the 50-unit wall test, after the error reserve, exceeds 0.387 on the 1066/1067 plane. The calculator also checks separation from 783/784 at quarters near their Z ranges.

## Can a later slide beat the record?

**The height limit also holds for arbitrarily long continuations on 1409 and 1412 under additional conditions.** Start at the second reflection in either release region. Keep the six-movement conditions above. The next six movements also use ordinary steering, ground travel and the two possible supports. From movement thirteen onward allow changes of direction and repeated visits anywhere on those two floor triangles under the energy conditions below.

A tempting shortcut is to use the lower of the two continuous floor heights, as in the [west calculation](west-tube.md). On this side the inclination changes the other way. At the top vertex of 1412, extrapolating 1409 gives about −3866.408 when the actual vertex is at −3842. The lower plane can miss over 24 units of height. We use the continuous plane of **1409 alone**, called P9, and check when even crossing onto 1412 becomes impossible.

Let E9 equal squared stored speed plus 20 times P9 minus 20 times the peak height. Require the [HillFuel.cost](../proofs/HillFuel.v) hypotheses for steering, including the 0.04 allowance for squared speed gain before slope and friction. Use attempted horizontal components p and q, and allow displacement equal to those components multiplied by a factor from 0.9888 to 0.99375, with 0.002 error per axis. This covers both normal Y values. After twelve movements, any additional position correction must leave P9 no higher than allowed by that travel calculation. Stored squared speed cannot exceed attempted squared speed, except for the resets below.

The contribution of slope and steering to the change of squared speed is at most 2(gx p + gz q) + 0.1 − 0.95 |g|², where g is the slope push on the current support. Add 20 times the change of P9. For each coordinate take the larger of |g_axis − 10 N_axis r / Ny| at the two travel endpoints r, using the 1409 normal N. Twice this residual times the maximum attempted component, summed over both axes, plus the allowance for travel error, bounds the part that does not cancel. The script checks the following conservative costs by rational arithmetic.

| Source floor and period | Attempted component bounds in X, Z | Minimum decrease of E9 |
| --- | --- | ---: |
| 1409, first six | 8, 8 | 0.97 |
| 1412, possible only on movements three and four here | 3.04, 1.52 | 0.47 |
| 1409, seven through twelve | 20, 20 | 0.79 |
| 1409, every later ordinary step | 46, 46 | 0.39 |

At the second reflection E9 is at most 8.703. Even charging the lower cost twice leaves at most 3.883 after six. The sixth movement ends on 1409. Continuing the velocity and position intervals for six more movements gives a downward retreat, still on 1409 if support stays in the pair. A separate static wall check covers the rectangle X [−5960, −5879], Z [−2618, −2505] and wall query Y [−3960, −3830]. E9 is **at most −0.857 by movement twelve**.

Why is −0.6 enough to maintain the bound from then on?

* The plane of 1409 has positive slope in X and negative slope in Z. Truncating both negative coordinates toward zero can raise P9 by at most 0.021. Evaluating 1409 in binary32 adds less than another 0.001. At E9 ≤ −0.6, P9 is at least 0.03 below the record. Neither effect can close that gap.
* At every integer lookup passing 1412, P9 is at least −3941.001. Its minimum over the triangle occurs at a vertex. Even allowing 0.021 for truncation, such a position would have E9 greater than −0.6. This rules out a first transfer onto 1412 while maintaining the energy bound.
* A passing 1409 lookup has P9 at least −4035 before undoing truncation. This gives stored speed below 44 at E9 ≤ −0.6. The steering and slope allowances then give an attempted speed below 46. The last row of the table applies. Thus E9 stays below the threshold for another ordinary movement.

**Restoring speed matters.** Resetting squared speed to at most 16.01 is safe if the endpoint's P9 is at least 0.84 below the peak. Then E9 ≤ −0.79. For the ordinary 783 or 784 contact with Z ≥ −2610.01 and signed plane distance at least 49.98, the wall geometry itself ensures this margin. The same is true on 1067 at Z ≥ −2611.95. A new arrival in the original 1067 entry region can restart this whole argument if it follows the same conditions. A higher reset outside these cases, a departure via another support such as 1404, an external displacement or different action remains open.

There is a little slack for a later correction. After movement twelve, an extra rise of at most 0.019 in P9 per step costs at most 0.38 of the 0.39 allowance. A push along the normal of 783 or 784 actually lowers P9. At 1067 it raises P9. A total displacement of up to three times that unit normal per step fits the slack, provided the stated rounding and speed limits still hold. A larger pressure push needs its own check.

This extension combines a calculator check with the existing conditional inequality. It does not certify the calculator in Rocq or claim that an infinite trajectory can stay on these floors. The two controller records already attain the bound in finite time.

## Assumptions and reproduction

The earlier [ClimbPeak](../proofs/ClimbPeak.v) theorem bounds a different, more general projection with two travel budgets. [CrestReturn](../proofs/CrestReturn.v) checks the precise two recorded peak states and their immediate retreat. This new calculation starts before the peak. It uses their checked road data and the JP static calculator export. It is separate from the Rocq theorems.

Coordinates and velocities use integer intervals rounded outward to millionths. The ordinary slide comparison uses the [slope constants](../proofs/CrestReturn.v) on 1409 and 1412, lateral coefficient t within ±0.05001 and renormalization in [0.998, 1.002]. Allow 0.001 error per component before friction. The comparison requires (friction − 0.98)² + (0.4t)² ≤ 0.02001². This allows full steering or full forward input on the very slippery road and their mixtures. Steering uses the updated X component to compute Z. The arctangent index allowance is 0.51.

During pressure use the road normal Y on 1409 and projection down the tangent, with 0.01 Z allowance per movement for rounding and wall adjustment. After reflection allow either normal Y, 0.0005 coordinate error per quarter and 0.0011 per quarter along the wall normal. Begin that clearance check at 49.98 and reserve another 0.005 for distance evaluation. The JP static scan checks 1,126 faces in the relevant neighborhood. It uses the projected floor tests on 1409 and 1412 within X [−5910, −5870], Z [−2624, −2575] and screens walls in the height band [−3960, −3840]. These allowances and action conditions still need a connection to every reachable execution before making a universal claim.

Run from the PSS project with the existing `build/t11-static/surfaces` and `build/t11-static/trig_tables.inc.c` exports.

```powershell
python -B instrumentation/fast-reset/east_tube.py
```
