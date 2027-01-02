# The last ground step before ordinary freefall

**No supported launch survives the joint test for these 134 timings.** Mario needs to move off a real edge, keep his height, and be at the start of the required flight on that same quarter-step. Treating these as three separate tests leaves misleading openings at the rail.

The target is the [specific 1033 landing](t11-join.md) near X 680.34, Z −5775.43, with incoming speed +268 to +269, facing −13872 to −13857 and an aligned landing vector. This calculation concerns the 134 timing and depth combinations still open after the last six movements were checked. Here we use exact flight lengths 8 through 25. The six-movement suffix repeats for longer falls, but this takeoff calculation does not equate their starting heights.

## Which starts survived?

The [backward flight check](t11-sweep.md) leaves 22 timing classes after checking the possible takeoff side of the slide and subdividing the landing depths. The [ground calculation](../instrumentation/fast-reset/t11_sources.cpp) reduces those 22 to seven. Each of the seven is an overlap between two generous position enclosures. No controller sequence follows from one.

| Air movement and landing quarter | Depth below floor before snap | Possible launch Y, rounded outward | Broad source tiles overlapping the flight | Tiles left with west/+Z motion and a possible >100 drop |
|---|---|---|---:|---:|
| 8.4 | 0–14 | −2250.884 to −2236.755 | 14 | 5 |
| 9.1 | 0–14 | −2242.886 to −2228.753 | 28 | 5 |
| 9.2 | 0–14 | −2234.888 to −2220.750 | 21 | 2 |
| 9.2 | 14–50 | −2270.888 to −2234.750 | 17 | 5 |
| 9.3 | 0–14 | −2226.890 to −2212.749 | 4 | 0 |
| 9.3 | 14–50 | −2262.890 to −2226.749 | 22 | 3 |
| 9.4 | 14–50 | −2254.892 to −2218.747 | 5 | 0 |

Two independent tests start with the same seven rows.

* **Movement aligned to facing.** Five rows survive the loose west/+Z test, which only checks the signs of the components with a small tolerance. Once we use the flight speed range, facing, slope and up to ten units of sideways velocity, zero rows remain.
* **Oblique ground slide.** Skip the west/+Z test and allow the entire forward half-disk, including perpendicular movement. Enforce the possible speed magnitude separately. Zero rows remain. In particular, a broad interval near X 2084 and Z −5588 in 9.2, depth 0–14, looked open until we subdivided the intended positions before the two ground wall queries. The earlier interval spanned a joint between walls 1188 and 1189, so a possible miss on one side could enlarge the enclosure across the joint. Subdivision to at most one eighth of a unit per coordinate removes this apparent opening.

The [separate forward test](../instrumentation/fast-reset/t11-forward-join.txt) starts even more generously, from the broad post-ground positions before either direction check. It includes all seven overlaps and allows every direction in the initial box. These are static calculator results. They do not establish a route to a different part of 1033, nor rule out every route to the box.

## Why ground direction matters

The ten-unit steering figure comes from `src/game/mario_actions_airborne.c`, in `update_air_without_turn`. Without horizontal wind, the sideways term is ten times a sine times intended magnitude divided by 32. `game_init.c` limits stick magnitude to 64. `mario.c` squares its normalized value and sets intended magnitude to at most 32. Each freefall update recomputes the vector. An unusually large sideways ground motion does not persist as a free choice on every air update.

The ground code has several ways to set that first movement.

* In `mario_actions_moving.c`, `apply_slope_accel` aligns horizontal velocity with facing. Walking, braking, moving punches and turning actions use this logic directly or via a helper. Deceleration uses `mario_set_forward_vel`, also aligned. These are statements about velocity for the branches in question. They do not imply any of these actions can reach the required speed here.
* In `common_landing_action`, the nonzero-stick branch can apply a 0.98 friction factor to forward speed after horizontal velocity is set. The broad calculation allows the pre-friction velocity. The aligned test allows a factor of 1.021, greater than 1 / 0.98.
* `update_sliding_angle` sets the actual velocity before reducing the stored slide vector to length 100. The first ground movement can therefore use the larger speed. The signed forward speed is the magnitude, negated if the updated facing differs from the slide yaw by more than a quarter turn. The exact perpendicular case can have positive speed, particularly at −0x4000. Stomach, dive, crouch and slide-kick slides have branches leading into freefall. A normal butt slide leaves into airborne butt slide. Action selection and controller access are granted for this screen.
* Entering freefall does not itself convert a large negative speed into a large positive one. Going backward from the required positive landing, every one of these high-speed freefall updates requires a positive predecessor. Even at 25 movements the lower envelope stays near +264. Thus a slide with negative signed speed would need another action or a different velocity change before this segment.

## Calculation and boundaries

1. For movement count `n` and landing quarter `q`, let `Q = 4(n − 1) + q`. From zero initial vertical velocity, sum `min(floor(j/4), 18.75)` for `j = 0…Q−1`. Add that drop to the unsnapped landing interval at Y −2348.819091796875 minus the depth band. Include ±0.002 per quarter. Gravity decreases vertical velocity by four per movement down to −75.
2. The existing static calculator indexes 465 non-death support triangles in 120,185 tiles of 32 × 32 integer columns. It includes each entire interval of fractional coordinates represented by truncation toward zero. Clipping source tiles to the required Y bands gives 125,309 rows across the 134 timings, counting repetitions.
3. Grant the ordinary ground step and, optionally, a fresh pair of body probes before it. Body offset/radius order is 60/50 then 30/24. Ground order is 30/24 then 60/50. Keep all uncertain collision branches in mesh order. An overly large branch list falls back to an outer interval summing possible pushes. The general step bound per axis is `(269 + 2.86n + 1) / (4 × 0.98) + 0.05` before the wall corrections. The broad destination check discards a tile only where a sufficiently high first-priority floor is guaranteed. It preserves 295,174 post-ground rows, including overlaps and false positives.
4. Intersect those positions with the [matching backward air boxes](../instrumentation/fast-reset/t11-departures.csv), keeping the timing and depth together. The finer test uses the game's truncated integer floor selection, checks the source at its own height, and keeps whole subcolumns grouped at most four integer columns per axis. At the destination `perform_ground_quarter_step` needs a floor and a strict drop greater than 100. Evaluate the floor at the low Y endpoint and grant the high Y endpoint for the drop. A higher query can only admit additional higher floors. If the low query finds no floor, any new floor is too high to permit that drop in these intervals, all less than 50 units wide. Ceiling clearance is granted.
5. For the aligned test use the same velocity intervals as the backward flight and scale by the range of possible floor-normal Y values. Include the starting normal and every floor bounding the possible post-body coordinates. For the oblique test use the same upper step bound as in step 3, a conservative lower radius of `(268 − 0.16n − 1) × minimum_normal_y / 4 − 0.05`, and allow the forward projection of a quarter step to be as low as −0.5. This grants slack for the angle table. Split surviving displacement intervals down to 1.25 units per axis, then split remaining intended positions to 0.125. Only empty intersections are rejected. Any unresolved leaf counts as a possibility.

All trials use in-bounds static movement, a true support at the start of the last ground quarter before optional body probes, ordinary ground displacement, zero initial vertical velocity, and uninterrupted freefall to the same patch. Remote origins already elevated above support, different landing vectors, wind, interrupted quarters, intervening actions, other movement counts and different targets require separate checks. No emulator or supplied Mario state was used.

## Reproduce

From the PSS project in Ubuntu, run `bash pipeline/check-t11-freefall.sh --sweep`. The [combined script](../pipeline/check-t11-freefall.sh) verifies the inputs, regenerates the reverse tables, and compares the ground and forward results to the archived summaries. Large intermediate files stay in `build/t11-freefall-sweep/`.

The [per-class summary](../instrumentation/fast-reset/t11-sources.txt) starts each row with movement, quarter and the lower limit of the depth band. The `pre` and `post` columns count the broad tile and post-ground enclosures, reproduced as `pre.csv` and `post.csv`. Both tables use the source triangle ID and inclusive X/Y/Z bounds. The `air` column counts reverse boxes, `loose` counts overlapping source tiles, `west` and `drop` count progressively filtered tiles, and `fine` counts grouped subcolumns. The `aligned` column counts any surviving aligned boxes. The separate `oblique` flag reports whether any potential positive slide survives. Running `t11_sources` without the third argument generates only the ground diagnostics and makes no route decision.
