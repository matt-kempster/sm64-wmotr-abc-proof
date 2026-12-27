# Arriving at 1155 and 1195 on the fourth quarter

**The calculator can start the charge below +190.** The first paired movement itself still exceeds +190, consistent with [HoldCadence](../proofs/HoldCadence.v). The earliest reconstructed start already requires +188.305 in braking at yaw −25552 on the upper side of the bend. We have no controller history reaching it.

## Why the timing matters

Start on 1466 at (−1821.482300, −3094.622314, −3992.788330) with +189.698410. The braking update spends 0.4, then adds 1.141586 for the grade. Its first three quarters are clear. Quarter four meets both lower walls at +190.440002 with no upper hit. The very next quarter gets the next update’s acceleration, reaching +191.181595. After 255 completed updates there have been 1,017 paired quarters and speed is +378.807007. Reversing the wall order preserves this speed. The path then leaves the local model.

Working backward from this example, the calculator found these earlier starts. Each one recovered the same position, speed and floor when run forward to the entry, with no wall contact on that segment.

| Updates before entry | Floor | X | Y | Z | Speed |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 1464 | −1464.916 | −3027.744 | −3562.365 | +188.305 |
| 2 | 1464 | −1583.972 | −3051.210 | −3706.081 | +188.686 |
| 1 | 1462 | −1702.776 | −3073.536 | −3849.493 | +189.068 |

The sixteenth backward quarter found no support in the local inverse screen. The fifteenth would put Mario just 17.785 from wall 1009. Probing that point at its floor height activates 1009 at either radius. A different preceding correction near 997 and 1009 remains open. The screen follows the first matching floor per step and allows less than 80 height difference.

## Can a stray wall hit save the slower attempt?

On the [previous +118 seed](brake-holds.md), update 97 ends at +189.934357. Update 98 uses +190.675949. Quarter one hits 1195 low. Quarters two through four hit 1195 at both radii. The earlier upper contacts move Mario, but the fourth returns a wall hit that ends braking.

The [calculator](bend_entry.py) sampled 43 direction bins in −25856 through −25169, four approach phases and three families of supplied offsets. It checks both probes each quarter. A hold here requires 15 complete updates with at least 40 consecutive clean paired quarters from the first consecutive pair onward.

| Starts | Trials | Any consecutive pair | Holds | Fourth-quarter bonks |
| --- | ---: | ---: | ---: | ---: |
| Alternating-cadence offsets | 13,760 | 0 | 0 | 13,760 |
| Deeper upper-pair offsets | 17,200 | 0 | 0 | 17,200 |
| Direct approaches | 24,768 | 7,829 | 862 | 23,906 |

All 7,829 entered without an earlier contact in the sampled window. The +190.44 example comes from separate refinement at the fourth quarter.

There is a geometric reason to doubt a single intervening push. Measure positions relative to the shared vertex along the two unit wall normals A and B. Their dot product ρ is about 0.88149. For a first lower pair at Q followed by another at R, the projection A·R is 24 + ρ(24 − B·Q) minus the next projected travel, up to error. Both projections of both queries must be nonpositive. Each wall’s projected travel per unit of speed lies between 0.226 and 0.240 on the three local grades for these yaws. With first movement speed 189–200, next speed at most 202, at most 0.2 error in the displayed relation and 0.1 in projected approach, the point before Q needs **38.56 to 48.1** on both axes measured along the normals. A final isolated push on either face leaves about 24 or 50 along that normal. Insert one empty quarter at speed at least 187 and the earlier point needs more than 80.7. This argument assumes ordinary travel and small residuals. It leaves linked pushes and other normals open.

Run `python -B docs/bend_entry.py` from the PSS proof directory, or add `--quick` for just the projection and refined witness. The [braking model](brake_hold.py) assumes continued first-person braking with no button exit, static geometry and no ceiling obstruction. Floor priority and edge tests are approximate. The calculations are neither emulator validation nor a proof of reachability. The [exit turn](brake-holds.md#even-a-fast-exit-needs-a-turn) remains unresolved.
