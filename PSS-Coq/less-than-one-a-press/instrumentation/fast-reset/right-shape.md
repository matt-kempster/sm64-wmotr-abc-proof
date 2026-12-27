# The right post holds Mario facing the other way

**The [controller charge](right-inside.md) works. Its speed points east.** The earlier [straight line to sample 543](charge544.md) from X 2251 required yaw −24576 through −24561. The new hold faces +24579. Those two diagonal directions are about a quarter turn apart. The right post can stop Mario while he is moving toward it from the road. Moving west at the proposed heading takes Mario away from the post.

## Where the push comes from

The [JP mesh calculation](right_shape.py) looks at the arch at road height. At this point the road ends at X 2275, with the inside face of the post directly above that edge. Increasing X goes east and decreasing Z goes downhill.

| Post face | Triangles | Position | Push |
| --- | --- | ---: | --- |
| Road side | 1661, 1662 | X 2275 | West |
| Outside | 1675, 1676 | X 2327 | East |
| Uphill | 1667, 1671 | Z −1668 | Uphill |
| Downhill | 1663, 1670 | Z −1719 | Downhill |

The outside face could push east against a westward approach. Even the larger radius of 50 needs a proposed X of at least 2277. A westward step starting on the road with X below 2276 cannot reach that face by itself. The road sides 1182 and 1302 point east but end at road height. In an ordinary downhill step the probes start 30 and 60 units above the previous road height. The far end of the post pushes downhill, so simply slipping behind it also fails to oppose downhill travel. A different push, support outside the road, or a change of action would need its own check.

### Why the charge ends near +272.88

Consider one symmetric quarter step from (2251, −1644) with yaw +24579. Its proposed position is (2251 + d, −1644 − d), where d is speed times floor normal Y times the sine magnitude, divided by four. The smaller wall test has radius 24. When 24 ≤ d ≤ 48 the proposal is inside both the front and side strips. A single push from each puts Mario back at (2251, −1644). The calculation assumes one contact per plane, away from triangle seams. Lower speeds can take several quarters between pushes.

For these two direction components the ideal single-quarter speed window runs from +136.438597 to +272.877194, before position rounding. At +272.872070 the proposed X is about 2298.9991. At +272.882202 the proposal is about (2299.0009, −1692.0009). Both near faces are now beyond radius 24. The radius-50 test can see **all four faces**. Because all corrections in a single list use the same initial proposal (X, Z), the result for one hit on each is (4602 − X, −3387 − Z), about (2302.9991, −1694.9991). The controller replay goes over the edge there. This calculation explains a specific exit. It does not set a maximum for all possible charges.

## Could airborne steering curve back?

The calculation below uses the JP sine table, the static collision mesh and an ordinary airborne butt slide without a bounce or other action change. It bounds projected displacement before pushes and position rounding. It does not simulate actual contact with walls or a course boundary.

For all 1,126 triangles in the JP surface table, keep those with at least one vertex at Y ≤ 0 and at least one above the bottom at Y −8191. The largest X on triangles extending below Z −1500 is **2378**. Across this whole height selection, the largest **X − Z is 8095**. Both bounds follow by checking all three vertices of each triangle. The second quantity grows when Mario goes east or downhill. It catches the case where Mario finally turns west after passing the end of the road.

* **Fast releases.** Start at X ≥ 2298, Z ≤ −1618, yaw +24000 through +25100 and speed +255 through +274. Projected X stays above 2433 on updates 1 through 28. By update 15, X − Z is already above 8275. By update 30 it exceeds 9795. Turning back west at that point still leaves Mario beyond the useful surfaces.
* **Earlier releases.** Start at X ≥ 2276, Z ≤ −1618, yaw +24000 through +24571 and speed +130.5 through +144. Projected X stays above 2438 on updates 2 through 30. A downward flight starting at Y ≤ −1826 and vertical speed zero would be at or below Y −3335 by then, given gravity of 4 per update and terminal speed −75. Check the first two updates separately for any push from the arch.

These are finite calculations using generous input ranges. They leave open departures outside these ranges, an early collision or action change, and effects after a failed floor query. A projected point beyond the course is not a recorded Mario position.

### Method

Use up to 513 yaw units of turn per update and speed increments between −2.86 and +0.16. For every update, scan all sine-table bins between the two extreme headings allowed by elapsed time. For X use the smallest sine. For X − Z use the smallest sine minus cosine evaluated together in one bin. Each speed increment contributes to all subsequent movements including the current one. Weight that increment by the sum of the remaining coefficients, taking the lower speed increment for a positive sum and the upper one for a negative sum.

The earlier release needs a tighter bound. The [steering rule](../../proofs/RorySteering.v) gives a speed increment at most 1.16 minus the absolute turn divided by 256. Write d for 513 minus the signed turn on a particular update, using unwrapped yaw. Then the increment is at most the smaller of 0.16 and 1.16 − (513 − d)/256. From update 16 onward the code checks each bin to bound its sine above the minimum by at least 0.000038 times the accumulated d minus a 15-unit bin allowance, with the allowance inside the product. Weight that extra eastward travel by a lower speed bound. For negative suffix sums the two linear pieces give their lowest combined cost at d = 0 or d = 257. The calculation uses exact rational numbers for table values and weights. The resulting trajectory bound is a separate JP check outside Rocq.

Run from the workspace with the [guide variables](../../docs/guide.md) and the [JP surface table](../late-1042/search/README.md).

~~~powershell
& $python -B "$pss/instrumentation/fast-reset/right_shape.py"
~~~
