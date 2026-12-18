# Glancing reflections under three PSS arches

**Three prepared JP examples bypass the usual glancing check.** They require a ground action hundreds of units above the road. No controller route to that condition has been established.

## How a glancing wall can turn Mario

In `src/game/mario_step.c`, `perform_ground_quarter_step` resolves the two wall queries, looks up the floor and ceiling, and saves the upper wall. If Mario would leave the floor but Y + 160 reaches the ceiling, the function returns the stop-quarter wall result before accepting the new position or testing the wall angle. The same early return occurs with a missing floor or too little floor-to-ceiling clearance. The result doubles as a ground hit (`include/sm64.h` 71–73). In very slippery deceleration, `act_decelerating` then calls `mario_bonk_reflection`. With a wall it reflects facing and negates speed. Without one it only negates speed.

The [JP test](../instrumentation/fast-reset/exceptional_ground.py) starts from the normal window entry after the prepared castle approach. Kieran made the reference opening. nim identified T11. Keeping A inherited or up throughout, the unmodified 5057 replay makes eight ordinary turns during samples 3630–3679. Neither history produces an exceptional turn in that window.

For the separate **prepared** comparisons, reload 5057 after sample 3629 with first-person deceleration active. Supply X 1860, the Y and Z below, signed speed −350 and facing −15000. Center the stick on the next poll. The game recomputes contact and velocity.

| Initial Y | Initial Z | Starting road | Height above road | Ceiling Y | Upper pushes in order |
| ---: | ---: | ---: | ---: | ---: | --- |
| −1452 | −1693 | 1220 | 381.651 | −1421 | 1672 → 1679 |
| −1101 | 57 | 1231 | 378.673 | −1070 | 1715 → 1719 |
| −845 | 1690 | 1246 | 378.811 | −814 | 1754 → 1760 |

In all six runs, the last upper wall has normal yaw 32768. The absolute wrapped difference of **17768** is strictly inside the ordinary glancing interval 10922–21845. Yet Mario turns to **+15000 at +349**, on the first quarter, without moving from the action's starting position. Initial input collision can shift the supplied Z by one before the action starts. The first example ends its upper pushes at X 1946.065, Z −1681.580, underneath the beam formed by ceilings 1674 and 1678. The 31-unit clearance above Mario's initial Y is below 160. The beam is encountered while he is already far above the floor, so this is the blocked drop branch.

Two controls keep every other supplied value fixed. Starting 60 lower still blocks the drop, but there is no upper wall. Mario reverses to +349 while retaining facing −15000. Starting 380 lower, near the actual road, gives four quarters and −349 with no reflection. The exceptional turn requires an explanation of how Mario can still be in a ground action at the raised position. Merely reaching the arch at high speed on the road does not reproduce it.

### Can the previous ground step set up that height?

No static floor triangle supplies the required height locally. For each prepared start, take every upward static face whose bounding rectangle intersects the square extending 182 units each way in X and Z. At the three respective sites the vertex height spans avoid the open intervals (−1812, −1370), (−1431, −1018) and (−1201, −763). The prepared Y values are at least 82 units from the nearest endpoint. This rules out a direct geometric floor snap in those squares, assuming ordinary triangle support and height error under 82. It leaves other ways of retaining a ground action above a floor open.

The [controller bounce on 1220](air-butt-access.md) occurs near (1469, −1916, −2518) in butt-slide air. It heads toward decreasing Z, away from the prepared 1679 contact. Sharing the road number does not join those two results.

## Why a missing floor is unlikely

The [mesh reader](wall_geometry.py) checks JP and US agreement. Death floors 1652 and 1653 tile the entire in-bounds XZ square at Y −8191. In `src/engine/surface_collision.c`, an ordinary in-bounds floor lookup at or above this height has a fallback even if the road disappears. Falling onto the death-plane lookup is different from a null floor.

A finite check conditions on each static wall testing within 100 units of its triangle's XZ bounding rectangle, at most one push per triangle per pass, and at most 101 outward units per coordinate per push. This leaves slack around the 50-unit probe and its normal displacement. The check bins all 606 padded wall boxes in 128-unit cells. Each pass tests walls at a common input coordinate. For each axis and sign, count every outward-facing candidate in the cell, regardless of Y, and charge each the full allowance. The resulting bounds after a nonempty pass are **X −8010 to 6804 and Z −7444 to 7700**, inside the ±8192 limits. Use the last nonempty pass, including a lower-only push if the upper one misses.

For an unpushed quarter, ordinary non-death floor vertices lie within X [−7688, 6292] and Z [−7167, 7088]. Starting inside those bounds, even 500 horizontal units in one quarter would stay inside the lookup domain. These calculations do not address dynamic objects, positions outside the assumed range, or proof of the floating-point margins. They are geometry checks and JP replays, not a Rocq theorem.

## Reproduce

After building the PSS wall table, run from the workspace with the local JP Wafel installation.

```powershell
$fork = 'reference-sm64-wmotr-abc-proof'
$python = "$fork/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe"
$script = "$fork/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset/exceptional_ground.py"
& $python -B $script build/pss-tyler/into1044/fast44.m64
```
