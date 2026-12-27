# Can a wall turn the first airborne step back west?

**The useful turn on 1662 happens on the ground.** [B before the hold](right-entry.md) gives an airborne crossing later. [B during the hold](right-ground.md) makes a grounded return possible even after the full charge. Here we check what happens if B puts Mario directly into airborne butt slide instead.

## A wall number can be misleading

On the longer [right-post walk](right-inside.md), tap B with (23, 118) on 1031. Give (70, 102) on 1032. The first quarter of movement logs 1662, 1670, 1671, 1675, 1661, 1663, 1667 and 1676. **The eight recorded pushes sum to zero on both horizontal axes.** Mario goes from X 2302.840 to 2398.975. He stays in airborne butt slide at +137.020. On the grounded turn a single last push from 1662 actually reverses X velocity.

The [JP check](right_window.py) tried 30 standard movement sequences and 130 stick or B choices on 1032. It repeated them on 1033 after the eight pushes. In all 320 comparisons per A history the first action remained airborne butt slide. Steering at a quarter turn after the chosen sequence, none returned to the road on 1584 beyond Z −2810 above Y −2500, turned west at +118 or more, or produced a T11 or box-star event before 48 updates, leaving the level or falling below Y −4500.

## First movement after B

These are counts for **each** of inherited A and A up throughout, starting from Kieran’s opening at the normal window entry after castle setup. Every launch and continuation here uses controller input in PSS. The two late rows try every raw B stick. The earlier row tries 65 sticks on each of 112 polls of the longer walk.

| B poll | Air launches | Representatives | Next inputs each | First movement results |
| --- | ---: | ---: | ---: | --- |
| 2103, faster walk | 38,911 | 7,560 | 3 | 22,549 without pushes, 131 with 1676 |
| 2112, longer walk | 38,660 | 7,442 | 3 | 22,209 without pushes, 117 with 1676 |
| 997–1108, longer walk | 1,071 | 1,057 | 17 | 13,635 still in air slide, 4,334 in backward air knockback |

For each poll the first launch with each observed position, velocity, signed speed, facing and camera yaw represents that tuple. Other game fields can differ. The follow-ups target relative stick angles −16384, 0, +16384 on the late releases or every 2048 between the extremes on the earlier ones. Those comparisons do not exhaust histories or inputs. All 45,006 late trials stayed in airborne butt slide. The movement pushes occurred only on quarter one and went east. On the earlier row the net X correction from logged movement pushes was never negative, even on the eight-wall trace. X velocity after movement was at least +90.81.

The game also resolves walls **before** moving. In `update_mario_geometry_inputs` the two wall probes precede the action. We estimate movement-start X by subtracting the logged wall displacements and the four velocity quarters from final X. All compared traces reached step four. Allow for single-precision rounding. The inferred shift before movement reached about 3.99 units west on late launches and 3.68 west on early ones. The minimum inferred X was about 2299 and 2276 respectively. The proof takes the resolved X as a hypothesis.

## What the new proof covers

[RightWindow.v](../../proofs/RightWindow.v) checks two distinct claims on the generated JP and US geometry and direction tables. Both use the [ordinary airborne slide rule](../../proofs/RorySteering.v). The full discipline check passed for `right_window_checked` and `pss_speed_boundary`, with 90 of 90 modules connected.

* **Fast first update.** Start movement at X ≥ 2298 with speed ≥ +259, facing +24000 through +25100. For each quarter probe allow a quarter unit of westward error from the ordinary proposed X. Test projected static triangle points with Y from −1860 to −1600 and Z from −2300 to −1540. Allow 50 units of X reach, tightened to one unit of X tolerance when the wall normal has zero X component. The only possible matches are on quarter one at X 2327 with a purely eastward normal. Even at the slow end the step adds at least 256 × 0.62 / 4 = 39.68 X per quarter. This constrains movement probes in the stated rectangle. It does not constrain the earlier geometry adjustment.
* **Slower flight.** Start at X ≥ 2275 with speed +130.5 through +144, facing +24000 through +24571. At every projected position from the end of update two to the end of update 30, including intermediate quarters, X is at least 2435. Every point on the checked static mesh above Y −8191 through Y −1400 has X ≤ 2378. The gap is at least 57. A turn costs speed. The proof bounds those quantities together, allowing different steering on every update. It checks a lower bound on the eastward component in every possible direction bin and sums it using the speed cost of turning. The 57 units must cover contact reach, position rounding and any other westward correction with room to spare for a physical exclusion.

The [existing fast-flight result](right-release.md) covers a different starting range from the end of update one. Neither proof executes the complete game. Collisions outside the stated conditions, the first two updates before the slower bound, other speeds, interrupted motion and later returns remain open. In particular, the grounded return uses another movement rule.

## Reproduce

Use the [workspace variables](../../docs/guide.md). Run once for each mode below.

~~~powershell
$study = "$pss/instrumentation/fast-reset/right_window.py"
$movie = "build/pss-tyler/into1044/fast44.m64"
& $python -B $study $movie fast both
& $python -B $study $movie both
& $python -B $study $movie early both
& $python -B $study $movie overlap
~~~
