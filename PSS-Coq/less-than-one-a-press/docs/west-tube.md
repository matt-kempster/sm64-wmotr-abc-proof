# How many ways can Mario leave the west wall?

Two [continuous controller runs](west-rhythm.md) start at the window, break the box and climb the left wall with the star still waiting. Both reach **Y −3906.93408203125**, a rise of **680.06591796875** from the room floor. In both, a reflection on wall 1130 restores speed four just as the floor changes from 1408 to 1406. Could a different approach to that same reflection do better?

The [static calculator](../instrumentation/fast-reset/west_tube.py) checks a whole family of approaches. **The same height is an upper bound for the next eight movements under the conditions below.** The first four always stay on 1406 in the static projection test. The next four can use 1406 or 1408. A separate energy argument extends the bound to longer slides on those two floors with the stated collision restrictions. No new controller history or initial game state was created.

## Which arrivals does this cover?

Use the geometry and final displacement conditions of [WestRange](../proofs/WestRange.v). Just before the last movement on 1408, require the road side of the wall, measured by D = 1019(X + 6869) + 28(Z + 1778) ≥ 50950. That movement must finish on 1406 with D between 50950 and 51000. The condition on steering and travel in WestRange.shift limits uphill progress on the last movement to 2.584 units of Z. A faster entrance can fall outside this test.

These are the same geometric tests as in the existing proof. At the last lookup on 1408, integer Z at most −2672 would demand integer X at most −6795. That would put D below 50950. At the first lookup on 1406, integer Z at least −2671 would demand integer X at least −6793 and D above 51000. Together with the displacement limit, this puts the release in **Z −2674.584 to −2672 and X −6794.5 to −6794.3**.

The new calculation varies the incoming slide heading over **32483 through 49152**, written as unsigned yaw. This is the uphill half of the directions into the wall in the integer yaw model, including the tangent and horizontal endpoint. It does not claim every actual contact must be in this range. Use the game's reflection about normal yaw 16099, giving outgoing yaw 64966 minus incoming yaw. Fix the restored speed to four. There are 1,043 output table bins from 988 to 2030. The fixed-facing rhythm previously needed only the last 19. Each bin is covered by one of 16 velocity boxes, using the static direction table. Granting extra directions makes it harder to exclude a higher climb. It does not grant controller access to those directions.

## How the boxes rule out one more strip of floor

The subtle case is integer (−6794, −2678). That cell on 1406 is higher than the record. Rounding X and Z separately at the start would leave it in the outer cover during the second quarter of the second movement. Dividing the initial Z range at −2674 and using D ≥ 50950 separately on each half fixes this. The more uphill half requires Mario to start a little farther right.

Apply the [WestRange](../proofs/WestRange.v) steering intervals to the resulting 32 position and velocity boxes. Divide lateral steering into ten intervals on each of the first two movements. For each interval keep the corresponding upper limit on the friction multiplier. Use one broad interval for each later movement. All interval products round outwards on the integer grid. Keep the ±0.001 slope error, the 0.998–1.002 normalization allowance and the lower friction limit 0.95. For movements one through four use a travel multiplier of 0.991–0.992, then 0.990–0.992 for either floor. Each quarter allows ±0.00025 travel error on each axis.

| Movement | Boxes at completion | Lower bound on Z | Lower bound on stored Z speed |
| --- | ---: | ---: | ---: |
| 1 | 320 | −2677.295091 | −2.731946 |
| 2 | 3,200 | −2678.756530 | −1.473155 |
| 3 | 3,200 | −2678.998888 | −0.275868 |
| 4 | 3,200 | −2678.127150 | +0.842025 |
| 5 | 1 | −2676.433379 | +1.711890 |
| 6 | 1 | −2673.959185 | +2.500196 |
| 7 | 1 | −2670.785516 | +3.206737 |
| 8 | 1 | −2666.993634 | +3.831194 |

For the first four movements the calculator checks 39,680 quarter boxes, covering 318 distinct floor cells across all quarters and 286 at completed movements. Every projected lookup has only 1406 above the death plane. The higher corner cell is absent. On the third completed movement, even the lower bound on Z is 0.001112 short of entering the −2679 row. By the fourth, Mario is moving downhill.

The calculator takes the enclosing box of all fourth movement outcomes before continuing. It admits both slopes for all four later movements, even allowing their separate effects on X and Z to mix. It checks another 3,152 projected cells. Where both floors could qualify, it uses the higher one. None beats the record.

At each stage the projected heights stay in the road band −3920 through −3897, too close for the 78-unit floor test or 100-unit drop test to separate them. No static ceiling interferes there. For the first four movements the X velocity is at least +0.21 and the Z velocity at least −2.8 after steering. D increases by more than 33 on every quarter. This gives at least 50.01368 distance from the two west wall planes before rounding, beyond the 50-unit collision radius even allowing 0.01 of error. On the next four movements, even the full boxes give D ≥ 51000. The script also checks the other static walls. This reasoning assumes normal ground updates, the static road is available to the floor query, and no dynamic object or action change intervenes. It does not execute the collision engine in Rocq.

## Can he come back later on the same two floors?

There is an additional conditional bound for **arbitrarily many completed movements**. Let P6 and P8 be the two continuous floor heights from the exported binary32 plane coefficients, evaluated as exact rationals. Use the lower one H at each position. Let E equal squared stored speed plus 20 times (H − record height). Use the following conditions throughout the energy comparison.

* Use the [HillFuel.cost](../proofs/HillFuel.v) steering hypothesis for the appropriate floor. This adds the normalization condition that squared speed before slope and damping rises at most 0.04. Keep incoming squared speed at most 10201 and each attempted horizontal component at most 103 in magnitude.
* Every completed movement starts and ends on 1406 or 1408. Use the travel intervals above, including ±0.001 total travel error, and the ordinary slide updates through movement eight. After eight, a correction can move Mario farther in positive X or Z. It cannot increase stored squared speed above the attempted squared speed except for the low resets described below.

Integer lookup matters at the seam. On each selected triangle, its plane exceeds the other plane by at most 0.0002 at the integer lookup. Checking the vertices suffices because the difference is affine. At the actual position the excess is at most 0.034 after allowing truncation of both coordinates. The on-screen floor height is at most H + 0.001 because truncation toward zero moves both negative coordinates downhill and the rounded plane evaluation adds less than 0.0008.

For attempted components p and q, slope push g and plane normal N, HillFuel bounds the change in squared speed by 2(gx p + gz q) + 0.1 − 0.95 |g|². The change in H offsets the linear term. In particular, on either selected floor, for each axis take the maximum of |g_axis − 10 N_axis r / Ny| over the travel interval r. Multiply the sum by twice the component bound and add 0.02(Nx + Nz)/Ny for the travel error. When a switch is possible, add 20 × 0.034 for the seam. This bounds the uncompensated part of the linear term. For movements one through four compare P6 directly at both ends, then switch to H at movement four, which can only lower E.

The calculator checks the following rational inequalities.

| Stage | Attempted component bound | Minimum decrease of E per movement |
| --- | ---: | ---: |
| First four movements on 1406 | 12 | 1.480 |
| Next four, either floor | 16 | 0.736 |
| Later ordinary movements, either floor | 103 | 0.012 |

At the initial reflection E using P6 is at most 8.215. After eight movements E is at most −0.649. Any later reset to squared speed at most 16.01 is also safe if its **ending H is at least 0.82 below the record**. Such a reset gives E ≤ 16.01 − 20 × 0.82 = −0.39. Consequently E remains at most −0.39 by induction and the 0.001 lookup allowance cannot close the gap.

A speed-restoring wall collision closer to the top, travel across another floor, a different action or an entrance outside the tested release conditions remains open. This is a calculator certificate and a mathematical consequence of the cited conditional inequality. It is not a global Rocq ceiling.

## Could a late speed-four bounce break the energy bound?

Consider the **first** reset after movement eight with ending H higher than record − 0.82. Call that a high reset. A reset at or below that height is a low reset. The following additional screen needs two explicit wall conditions.

* A reset finishes at D in [50950, 51000] with squared speed at most 16.01.
* Before the next reset, a response to attempted velocity (p,q) has stored Z speed at least min(q, 0.9q) − 0.005 times the attempted speed magnitude. This allows unchanged motion and a small loss beyond 90 percent on a downhill reflection. It leaves out larger adverse turns. This is a condition to check on other histories. The calculator does not derive it for arbitrary wall contacts.

The calculator checks how conservative that second condition is. At an ordinary reflection with attempted speed 4 through 100, let the slide yaw be the game's arctangent of the attempted vector and the wall yaw be 16099. Check the 4,101 octant and arctangent-table combinations giving incoming yaw 32483–65251. For each, allow the smaller-to-larger component ratio to vary by 0.5002 of an index either way, including rounding. With S the attempted speed and c the reflected cosine, even the greatest possible min(q/S, 0.9q/S) is at most 0.9c + 0.004. The usual rounded speed, damping and component stores cost less than another 0.001 S. This check requires an unmodified vector at reflection and the indicated heading range. It does not cover a change of action or another wall.

The energy estimate also applies immediately **before** adding the reset speed. It gives E ≤ −0.39 − 0.012, hence H ≤ record − 0.02. Both planes are nonincreasing as D or Z increases. Substituting the two extreme distances gives the following necessary ranges.

| Event | X | Z |
| --- | --- | --- |
| First high reset | −6794.453 to −6794.233 | −2677.54 to −2671.365 |
| Immediately preceding low reset | on the same D strip | −2671.366 to −2665 |

**The earlier low reset is necessary.** Without one there is no way back into the first box under these conditions. Here is how the timing works.

1. Start at movement eight with speed at most 16.5 and E ≤ −0.649. After a low reset start instead with speed at most 4.01 and E ≤ −0.39. Each unboosted movement adds at most 1.41 to the speed bound R by the normalization allowance and slope of magnitude at most 1.4. Using Cauchy–Schwarz on the two residual coefficients above gives a minimum energy decrease of 0.869 − 0.0059 R, using the attempted speed bound. After 24 movements the pre-reset E is at most −16.6729 in the first case or −18.182484 in the second. Either precludes a high reset. The remaining comparison is at most 23 movements long.
2. With nonnegative stored Z speed and incoming speed at most 22.5, attempted Z speed is at least 0.95 × (1.276 − 0.050111 × 22.5). After the wall allowance it remains positive. A turn from downhill to uphill therefore needs speed above 22.5. Even at the farthest east X permitted on either floor, that much kinetic energy requires **Z greater than −2574**. The same restriction covers the first negative attempted Z, even if its response would still be downhill.
3. Beginning with that turn, grant the largest speed permitted by the elapsed time. A lower bound v on stored Z, initially zero, gives an attempted lower bound q = min(0, 1.000002 × (1.002v − 0.050111R + 1.276)) using the current incoming speed bound. Advance R by 1.41, set v to q − 0.005R and add 0.992q − 0.001 to the lower bound on Z travel. The recurrence is monotone, so starting it earlier with zero also bounds a later reversal. Even across all 23 movements the uphill travel is less than 80 units. At least 97.365 are needed. Without such a turn the travel errors alone allow at most 0.023 uphill.
4. Movement eight ends with Z at least −2666.993634 and positive Z speed. That rules out a first high reset from the direct retreat. A low reset can instead start uphill, so restart the calculation with Z speed as low as −4.01. The first five unboosted movements allow at most 6.203 Z units uphill in total and restore positive Z speed. This uses the positive lower friction bound when the sign changes. Starting at Z ≥ −2665 still leaves Mario short after all travel errors. Any later reversal again faces step 3. At the other end, Z ≤ −2671.366 already makes the reset too high to qualify as low.

This leaves the indicated narrow strip for the **last low reset before the first high one**. There can be earlier low resets. The result does not claim that either box is reachable or that a high reset is enough to improve the record. A reset landing back inside the original 1406 release boxes with the covered heading and action can be analyzed by the same calculation again.

## What if Mario gets that earlier bounce?

A second pass covers repeated speed-four reflections on these two floors under additional movement conditions. **It rules out gaining a higher completed movement by chaining more such bounces.** The key is to return to a set of cases we already understand after every reset.

Here are the additional conditions.

* Each completed movement stays on 1406 or 1408 with D at least 50950. Require ordinary ground travel, the preceding energy and wall-response conditions and the coupled friction bound f ≤ 1.0000015 − 4t² for the lateral coefficient t. This follows from [Oblique982.friction](../proofs/Oblique982.v) with t equal to normalized magnitude times lateral sine divided by 20 and normalized magnitude at most one. Keep the attempted squared speed within the normalization allowance in [HillFuel.turn](../proofs/HillFuel.v).
* Every reset is a speed-four reflection on the western plane with D at most 51000 and incoming unsigned slide yaw in 32483–65251. Use both the uphill and downhill parts of this range. The first movement after a reset on 1408 obeys WestRange.shift. Later steering remains unrestricted inside the specified intervals.
* In the first seven movements after a reset on 1408, require that a nonreset response leaves velocity unchanged if the endpoint has D above 51000 or attempted speed below four. An ordinary glance leaves velocity unchanged. In the usual slippery-wall reflection the 0.9 multiplier and minimum speed of four force a reset at such low speed. This condition excludes action interruptions and other impulses.

Each segment begins with one of three cases.

| Start after reflection | What keeps the peak safe? | When a further high reset runs out of energy |
| --- | --- | ---: |
| 1406, uphill in the release boxes | First eight movements checked above, then E ≤ −0.649 | 24 more movements |
| 1408, any covered heading | Z > −2672. On the first movement Z ≥ −2674.584. By the second E ≤ −0.26. | 25 movements |
| 1406, downhill in the release position range | Nonnegative Z speed for the first twelve movements. By then E ≤ −0.39. | 37 movements |

For the second and third rows, use H ≤ P8 and the bounds Z ≥ −2672 and Z ≥ −2674.584 respectively. These give initial E at most 1.405 and 8.707. The same energy decrease as above gives the times in the table. In the downhill case, speed before each of the first twelve movements is below 22.5. The positive lower bound on Z speed covers the travel error.

**Can a reset occur farther uphill than Z −2674.584?** For the 1408 row the calculator groups all 2,049 output direction bins into 129 velocity boxes. It branches on both floor choices for seven movements, for 16,383 boxes in total. The boxes retain lower bounds on D and Z. At each movement with attempted components p and q, advance those bounds with the smallest allowed travel along each axis. Apply D ≥ 50950 and, on 1408, Z > −2672. When a nonreset reflection could change the heading, allow the full speed range in X and the earlier response bound in Z. At every possible reset either D is too high for contact or Z is at least −2674.584. By the eighth movement, the separate Z recurrence guarantees Z at least −2673.621 and a positive Z speed, even from the most uphill initial component. The first and third rows already point downhill at their respective checkpoints.

**Could a late turn undo this?** Once the initial downhill movement is established, at most 24 further movements can lead to a high reset. In the third case the first twelve are downhill, and movement 37 is already too late. For the longer third case we also keep track of how much steering a slide can afford. In [HillFuel.pay](../proofs/HillFuel.v), let s be the squared incoming speed and t the lateral coefficient. Friction f ≤ 1.0000015 − 4t² gives f(s + 0.04) ≤ s + 0.056 − 4t²s. So the earlier energy decrease includes an additional 4t²s. From E ≤ −0.39 until the next attempted high reset at E > −16.4, the sum of t²s can be at most 4.0025.

Let d be the magnitude of the negative part of Z speed. The update and response bounds give the next d at most max(0, d + 1.003 |t| √s − 0.37). This also covers the attempted Z speed before a final reset. The 0.37 comes from the smallest downhill slope push, allowing damping, the wall loss, rounding and normalization on speeds up to 101. Starting from d = 0, Cauchy–Schwarz over the last m movements without a return to zero bounds d by 1.003 √(4.0025 m) − 0.37m. Its maximum is below 2.73. The first reversal still requires Z > −2574. Even 24 movements at 2.73 cannot get back to −2674.584.

Consequently, when the next reset occurs, either its floor is 1408, or it is on 1406 with Z between −2674.584 and −2672 and X in the original release range. The wall condition puts it in one of the same three cases. This induction allows an arbitrary number of resets. The numerical checks and the argument are conditional. An approach that first gets above the gate by another route, a switch to another floor or action, or a contact outside the stated distance, yaw or response conditions still needs investigation.

## Reproduce

Use the existing static PSS export with `surfaces` and `trig_tables.inc.c` in `build/t11-static`. From the PSS project directory run

```sh
python -B instrumentation/fast-reset/west_tube.py
```

The calculation checks the exported normals, lookup bins, 1,126 static faces and rounding bounds. This numerical extension has not independently checked both regional game builds. [WestFan](../proofs/WestFan.v) checks both maps for the widened 1,043-bin release, bounding the projected height on 1406 at the first four completed movements. The quarter-step coverage, actual choice of floor and repeated-reset argument remain separate from that Rocq theorem.
