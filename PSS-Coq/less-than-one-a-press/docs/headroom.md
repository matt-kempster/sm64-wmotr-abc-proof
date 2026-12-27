# Can a tight ceiling lift Mario without moving him sideways?

**Set this particular idea aside for ordinary static landings.** There is an unusual branch in the air step. If Mario lands where the space overhead is at most 160 units, the game can store the new Y without copying the proposed X, Z and floor in that branch. It looked like a possible way to get a useful change of height at the rail.

The closest positive separation in the static Princess’s Secret Slide mesh is **517280/1333, about 388.057014** units. The floor and ceiling meet this bound at X 2275, Z −1668 on floor 1541 and ceiling 1664. This is a geometric minimum. It does not imply the player reaches the point or the game selects that pair.

## What the checks cover

* [StaticGap](../proofs/StaticGap.v) reads all 1,126 triangles for JP and US. It tests 467 floors, including the two death faces, against 53 ceilings. For each of the 24,751 pairs at a common X and Z, the ceiling is either no higher than the floor or at least 517280/1333 above it. Horizontal bounds and heights settle most pairs. Eight separating planes settle the other 203. The proof includes a point attaining the minimum.
* [MeshCasts](../proofs/MeshCasts.v) checks the three oriented edge tests for floors and the reversed tests for ceilings in the generated game code. It bounds the determinants in the query range and converts accepted integer X and Z into points on the triangles. A pair of overlapping bounding boxes alone would give the wrong answer.
* [Plane32](../proofs/Plane32.v) checks the modeled single-precision normals and plane offsets at every vertex. A linear expression bounded at the three vertices is bounded everywhere on the triangle. Including the arithmetic of the height query, either computed height is within 1/8 of the exact height at the queried integer coordinates. The calculation uses the project's correctly rounded square root assumption and the double-precision reciprocal before the single-precision cast.
* [Headroom](../proofs/Headroom.v) checks the local floor and ceiling height statements and the comparison constants in both generated versions. It uses the floor height plus 80, truncation toward zero and the 78-unit tolerance. A ceiling passing this test is high enough to force the positive side of the geometric result. After the subtraction the clearance is **greater than 387**, so the 160-unit check succeeds. The floor tolerance on its own also limits the upward snap to **79.02** above the Y used for that query, within the stated input range. That limit is per accepted floor query.

The results apply to static faces with the specified orientation and accepted tests, queried at a common integer X and Z in the area. They do not require a particular list priority. They do not verify the whole caller, every conversion, dynamic objects, a missing-floor fallback, ceiling effects during ascent, or sequences of landings and launches. They do not rule out a large horizontal push or a change of action.

Run `python -B docs/headroom.py` from the PSS proof project to reproduce the exact arithmetic and the separating directions. The calculator reads the two generated data sets. No controller test is part of this calculation.

## What to test when controller work resumes

**Follow-up.** [The room tests](../instrumentation/fast-reset/arch-restart.md) confirmed a fresh timer. [The 985 replay](../instrumentation/fast-reset/arch-edge.md) then demonstrated the immediate high-speed version. The [three bend tests](brake-holds.md#test-queue) have controller approaches but still lack a working charge. The original questions are kept below.

1. **Keep the first rebound at the upper arch.** Start with the known floor 1585 flight. Change the approach to the rebound and look for a later transition to freefall, or a landing that sends Mario back into an airborne slide. Record the facing and clearance before the switch. The [direct-flight limits](skip-flight.md) rule out several earlier switches under their stated conditions.
2. **Distinguish a rebound from a new action.** Record the air timer, rebound flag, floor, action, Y velocity and actual horizontal velocity on both sides of the landing. Look for a change to grounded butt slide followed immediately by leaving an edge. The earlier 1024 to 1021 departure demonstrates the pattern. Check whether the first ground update retains enough speed.
3. **Verify access before counting the [faster braking bends](brake-holds.md).** Start from normal entry. Account for the westward or off-heading movement into the brake. Use inherited A first, then a separate release of inherited A and A up throughout. Record all four quarter-steps at any contact proposed to supply extra displacement.

Credit Kieran for the earlier opening and comparison inputs, nim for T11 and Rory Coughlan for the guardrail pin. The direct controller-only yellow-box pickup remains open.
