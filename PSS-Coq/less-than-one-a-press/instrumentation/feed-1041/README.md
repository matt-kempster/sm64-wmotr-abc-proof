# From floor 982 through wall 1008 to 1041

**The controller can reach 1041 via 1008. The tested routes leave 1041 travelling toward positive Z, away from the working 1189 approach.** Mario can also pass through a useful position one update before 1041. There he has +288.096 and yaw −9467. Supplying +317.127 and yaw −20470 once gives 1041 → 1189 → nim’s T11 and collection of the box’s own star. The speed and direction still need to come from the same controller route.

nim identified the T11 overlap. Kieran made the T11 and high-speed reference recordings. These routes retain the first 482 inputs of Kieran’s high-speed opening in the released-A movie and use the [982 charge](../east-charge/README.md) through sample 3584. The inherited-A opening has one extra poll and uses the same aligned sample labels.

## Controller routes

The [input table](inputs.csv) starts at 3585 after the shared −401.120728 release. Use neutral input after the listed controls and keep A in its initial state. The wall column below uses the last push on each sign-changing deceleration update. The [observations](observations.csv) preserve the other wall contacts on those updates.

| Route | Selected reflections | Sample | Result at that sample |
| --- | --- | ---: | --- |
| `close` | 1008 → 1197 → 1190 → 1041 | 3703 | **−262.635**, yaw −23436, X = 1355.518, Z = −5167.392 |
| `rail` | 1008 → 1198 → 1188 → 1041 | 3694 | **−291.651**, yaw −18307, X = 1402.338, Z = −4964.987 |
| `seam` | 1009 → 1200 → 1192 → 1037 → 1188 → 1041 | 3682 | **+306.150**, yaw 15956, X = 1391.484, Z = −5011.906 |
| `approach` | 1008 → 1198 → 1188 | 3694 | +288.130, yaw −9467, next reflection on 1045 |
| `retimed` | 1008 → 1198 → 1188 | 3694 | +288.096, yaw −9467, next reflection on 1045 |
| `direct` | 1135 → 1008 | 3652 | −333.1269226, yaw 1532, then 1199 → 1194 → 1187 |
| `split` | 1135 → 1007 | 3652 | −333.1269531, yaw 9468, then 1204 and a longer route to 1189 |

The earlier [prepared 1041 departure](../incoming-1189/README.md#getting-the-right-direction-from-1041) was X = 1355.881, Z = −5165.823 with velocity (+209.826, −236.564) in X/Z. The `close` departure is just **1.611 horizontal units** away, but its velocity is (+204.797, +164.424). On `rail` the Z velocity is +53.824 and the next wall is 1186. On `seam` it is +12.676 and the next wall is 1187. Signed forward speed alone hides this difference.

**Which wall is 1008?** Triangles 1008 and 1009 form the same flat rail. On `seam` the pushes on sample 3656 are 1008, 1009, 1008, 1009. This is the fastest recorded arrival at 1041 among these routes that touch 1008. Both `rail` and `close` actually finish their earlier reflection on 1008.

### A sharp change on the fast route

`direct` and `split` differ only at samples 3602 and 3603. The stick pairs change from (−44, −117), (−39, −110) to (−39, −122), (−42, −105). At 3652 the two speed magnitudes are adjacent binary32 values. The positions also differ. Mario gets four pushes on 1008 on `direct`. The last of those four pushes changes to 1007 on `split`. That changes the outgoing yaw by 7936 units. On `split` he eventually reaches 1189 on 3691 at +294.127 and yaw −5792. Neither return gets the T11 pair. The adjacent speeds characterize this local transition, with no claim of a universal maximum on 1008.

In a separate [JP grid](survey.py), start from `direct` at 3608, keep yaw zero and set integer X from −5923 through −5895, magnitude v from 372 through 383 by 0.125, signed speed −v and Z = 6475 − v. Keep the stick neutral. Of 2,581 prepared starts, 485 first reflected from 1139 and 1,456 took 1135 → 1007. All 640 that took 1135 → 1008 subsequently hit 1194, then 1187 or 1188.

## Two conditional pickups from the approach

On `approach` the controller reaches X = 1622.335, Z = −5040.823, within **4.632 horizontal units** of the old pre-1041 target. On `retimed` it reaches X = 1622.231, Z = −5041.599. Both are going toward positive Z after 1188. At sample 3694 of each inherited-A replay, keep the achieved position, floor, action and camera. Supply only the two motion fields shown below. Use eight neutral updates, then the corresponding [finish inputs](finishes.csv).

| Sample | Event | `approach` | `retimed` |
| ---: | --- | ---: | ---: |
| 3694 | Reached speed, yaw | +288.129761, −9467 | +288.095551, −9467 |
| 3694 | Supplied speed, yaw | +317.211304, −20470 | +317.126923, −20470 |
| 3695 | 1041, yaw −7554 | −316.211304 | −316.126923 |
| 3698 | 1189, yaw −14096 | +313.211304 | +313.126923 |
| 3702 | 903 then 1034 on the first quarter, freefall | +309.211304 | +309.126923 |
| 3704 | Landing | Second update | Second update |
| 3762 | Box hit | Yes | Yes |
| 3771 | Child star appears | Yes | Yes |
| 3874 | Mario uses that same child | Yes | Yes |

The smaller change on `retimed` is **+29.031372 speed and −11,003 yaw units** (60.44°). The signed change of yaw is the same in both tests. On each route, changing only speed hits 1045, and changing only facing misses the rail on the next update. Neither produces the pair within eight updates. The assisted pickup tests are JP only.

The second target was chosen to match the magnitude left **16 updates** after `direct` reaches 1008 at 333.126923 under unit deceleration. The prepared target is 17 updates from 1008 to the 1041 bounce. That would put the pre-1041 position at 3668 and 1041 at 3669 on `direct`. Those times describe a hypothetical join. The actual position used for the pickup comes from a different, slower route at 3694.

## Why a late turn fails

**The direct heading check is stronger than distance alone.** After `direct` reflects at 3652, supply each of the 65,536 possible yaws separately with the actual signed speed, A released and a neutral stick. Track the first sign reversal ending on 1041 during uninterrupted deceleration for 20 further updates. No heading does this on updates 1–19. Exactly 348 do it on update 20, three updates too late even for the second target. This test covers one actual starting state and one action.

**After arriving near 1041**, repeat the all-yaw test with A inherited at `approach` sample 3694 and `seam` sample 3682, retaining each route’s actual speed. Respectively 7,968 and 22,480 headings touch 1041 on the first update. None produces the 903/1034 pair on first freefall within eight updates. Those touch counts include continuing contact on the same wall.

A further check sampled every sixteenth yaw with A inherited at `seam` samples 3671, 3673, 3674 and 3675 and `direct` sample 3665. None produced the pair at the first departure from deceleration in ten updates. At 3675, just before the 1037 reflection, 40 sampled headings gave immediate freefall with a 1037 push. All 40 were still airborne two updates later. Their ability to reach the box by some other route is untested.

## Correcting the straight-line distance estimate

The [previous estimate](../incoming-1189/README.md#where-to-diverge) allowed a straight path across the inside of the bend. The [new calculation](distance.py) intersects the PSS road and rail tops at X = −465, −285, −31, 308, 620 and 919. At those sections the largest allowed Z values are −5061, −5388, −5634, −5717, −5702 and −5544 in the selected height range from −3200 to −2000. It assumes those crossings in order, unit deceleration, and no extra net travel beyond nominal speed. The shortest allowed horizontal path bends around the limiting sections.

| From 1008 to the original 1186 exit | Available travel | Minimum distance | Shortfall |
| --- | ---: | ---: | ---: |
| Previous `turn` at −332.473 | 4231.144 | 4490.047 | 258.904 |
| New `direct` at −333.127 | 4239.650 | 4485.886 | 246.236 |

Even skipping the exact 1186 exit, the incoming direction matters. Trace the original pre-1041 velocity backward to the 50-unit collision line on 1186. It meets that line at (2201.442, −4798.036), within 0.002 of the prepared 1186 exit. If the last seven quarter-steps into the original pre-1041 target are clear of pushes at that angle with floor-normal Y at least 0.98, they must start at X ≥ 2121 and Z ≥ −4832. The new `direct` route is **79.887 units short** of that region at the original speed requirement.

For an isolated final radius-50 push on 1008, the [projection rule](../../../../../reference-sm64-decomp/src/engine/surface_load.c#L123) and [wall displacement](../../../../../reference-sm64-decomp/src/engine/surface_collision.c) give the relaxed starting corner (−949, −3957). Even crediting this corner and magnitude 333.21 leaves 8.37 units missing under the seven-quarter assumptions. This applies to the **original** target. It excludes neither multi-wall pushes nor the retimed target.

For `retimed`, projecting the new incoming direction back to 1186 gives approximately (2201.327, −4801.729). A 14-update trip from `direct` to that point has about **74.84 units to spare** by distance alone. The all-yaw test above still misses the timing. The projection is a geometric estimate, with no verified 1186 bounce at that point.

## What to investigate next

**Follow-up.** [The 1192 tests](../bypass-1192/README.md) reached the corner without 1041 or 1189. The controller falls east of the overlap. A late turn toward negative X is still needed on the fast return.

The best new controller lead is the **1192 approach via the shared 1008/1009 rail**. On `seam`, Mario reaches 1192 on 3671 at −317.150. He is at X = 925.082, Z = −5728.561 with −314.150 on 3674. Pushes on 1038 and 1037 move him east to X = 1039.052, Z = −5660.351 with −313.150 on 3675. The 1037 reflection on 3676 sends him toward 1188. Vary the inputs before first-person deceleration to move the 1192 bounce. Check each quarter-step over the next four updates for the 903/1034 pair, then test the landing. This could bypass 1041. The sampled headings at the current positions miss, so a new position is important.

## Evidence and limits

The [verifier](verify.py) checks seven controller routes through 3720 with A released and with A continuously held from the castle. Each enters PSS through the castle window after the usual test placement outside the stage. The released-A stock US traces agree on action, XYZ, velocity, signed speed and yaw from 35 through 3720, **25,802 comparisons** counting shared prefixes. The assisted tests verify the parent of the spawned star and the object Mario uses. See the [guide](../../docs/guide.md) for commands. The searches varied flight, finish-room sticks and C-up timing. The [survey](survey.py) and distance calculation are finite or conditional checks outside the Coq proof. Neither 0× nor 0.5× is settled.
