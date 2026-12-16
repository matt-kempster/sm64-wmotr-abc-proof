# Replacing wall 1001 on the eastward return

[The next controller tests](inner-bend.md) obtain turns on 1010, 1018, 1027 and 1031 with different preceding walls. The direct third turn faces an additional Rocq clearance bound.

**Mario can move east and uphill together.** In a JP controller replay he leaves wall 1000 at **(+228.950, −228.950)** in X and Z. The [1001 approach](east-turn.md) gave (+37.07, −320.75). Another input avoids the early westward turn and gets to 1193 at +308.784. The speed runs out before Mario gets back into position for the direct T11 launch. No replay here obtains the 903 → 1034 pair at a shared point or collects the star.

nim identified T11. Kieran made the reference recordings. The [controller replays](second-turn.py) use the prepared castle approach, ordinary window warp and floor 982 release on 3584. They work with A up throughout and with A held from before the warp. No in-stage positions, velocities, angles or actions are supplied. Sample numbers refer to completed updates. A turn below means the speed sign changed, with the wall named by the last push on that update. Touching a wall need not turn Mario.

![Three controller paths from 1000. The routes through 1193 and 1194 remain too far uphill at sample 3681.](second-turn.svg)

## Controller inputs

Use [fast44](../air-1044/starts.py) through 3624, then the raw sticks below. For the balanced row only, also replace 3623 and 3624 with (−66, −127) and (−81, −122). Press C-up on 3627 only. Use (0, −120) on 3628, then center. All six enter deceleration at −360.783844. The script checks both A histories for a pair through 3710.

| Replay | 3625 | 3626 | 3627 with C-up | Second turn | Next turn |
| --- | --- | --- | --- | --- | --- |
| Balanced | −65, −126 | −44, −117 | −35, −125 | 1000 on 3665 | 1019 on 3673 |
| Skip | −54, −125 | −40, −122 | **−21, −127** | 1000 on 3664 | 1193 on 3680 |
| One unit left | −54, −125 | −40, −122 | **−22, −127** | 1002 on 3665 | 1015 on 3672 |
| Closest with speed | −54, −125 | −40, −122 | −18, −120 | 1000 on 3664 | 1193 on 3680 |
| Shallow | −57, −125 | −40, −113 | 9, −59 | 1000 on 3665 | 1194 on 3680 |
| Near | −43, −127 | −30, −126 | −19, −121 | 1000 on 3665 | 1019 on 3673 |

**Why one unit matters.** On the skip route Mario leaves 1140 one update earlier, at yaw 10499. He leaves 1000 at −324.783844, yaw −8085, with (+227.533, −231.761). On 3673 the log has four 1019 pushes followed by three 1018 pushes. He keeps the heading. The next sign change comes on 1193 at (835.082, −2342.754, −6693.025), yaw +5491, velocity (+155.075, +267.019). With the stick one unit farther left he turns on 1015 and enters freefall at 1199 on 3677 at +311.784, moving west and toward decreasing Z.

The balanced update touches both 1000 and 1002, ending on **1000**. The two share the same normal. Its −323.783844 speed and yaw −8181 give equal component magnitudes because the game drops the low four yaw bits. At 1019 the X velocity falls to −100.894. The route later touches 1034 without the required preceding 903 push.

## Position versus remaining speed

Distances below are between completed X/Z positions and the [working prepared start](../../docs/t11-facing.md) at (993.000061, −5614.000488). They measure distance to one example, not to the whole overlap. To reproduce its 306.045898 launch under unit deceleration, a completed sample needs at least **307.045898** before the next movement.

| Replay | Sample | X | Z | Signed speed | X/Z distance | Problem |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Closest with speed | 3681 | 969.259 | −6432.104 | +307.784 | 818.448 | Still too far uphill |
| Shallow | 3684 | 1047.753 | −5634.800 | +304.784 | 58.570 | Moving east, 2.262 short for the next update |
| Near | 3690 | 1011.847 | −5628.876 | −298.784 | 24.010 | Moving east at +89.797 X after six turns |

The shallower line leaves 1194 at +308.784. It passes 1037 and 1042 on 3685 without reversing. In the main grid one later C-up got closer via 1194. With fast44 through 3624, use (−32, −115), (−22, −123), (−10, −112), C-up (10, −55), then (0, −120) and center. With A up this passed within 40.712 units on 3685 at +303.684. The closest line overall in the main grid uses 1140 → 1000 → 1019 → 1198 → 1027 → 1194 and touches 1038 and 1037 on 3690. Proximity alone misses the problem with the direction.

### Other second turns

The [replay](second-turn.py) also checks these changes through the first exit from deceleration or 3710, whichever comes first. Retain each template’s 3627 input and center thereafter.

| Template and replacements | Turns after the chute | Velocity after 1054 | Outcome |
| --- | --- | --- | --- |
| `positive`, 3603 (−32, 86), 3626 C-up (−23, −50) | 1212 → 1054 → 1192 | +256.912, −190.539 | 1192 sends Mario west at +301.858 on 3684. He turns east on 1038. |
| `fast44`, 3624 (−46, −13), 3626 C-up (−14, −27) | 1211 → 1054 → 1019 | +259.343, −192.342 | 1019 reverses X early. Freefall on 3684. |
| `fast44`, 3625 (10, 101), 3626 C-up (−49, −105) | 1209 → 1054 → 1194 | +206.327, −244.448 | 1038 at −298.884 on 3690, moving east. |

## What Rocq proves

[SecondTurn.v](../../proofs/SecondTurn.v) feeds [pss_speed_boundary](../../proofs/MainTheorem.v). It checks the additional glancing test in the generated JP and US ground routines, calculates six more normal angles from the generated geometry and tables, and uses the earlier direct-probe, facing and [east-turn](east-turn.md#what-rocq-proves) results. These are conditional arithmetic results with generated data and syntax checks. The proofs do not execute a complete controller history.

* **What decides the early turn.** Start with negative speed and facing between −16384 and 0. Take ordinary, sign-changing upper-wall turns on 1139/1140 and 1000/1002. Let a be the first departure yaw. Then 6614 ≤ a ≤ 12129, and the second yaw is 2414 − a. If 1015/1019 decides the next ordinary contact, it passes the angle test exactly when a ≥ 10269. This does not force it to be the deciding contact. The skip route has a = 10499. If 1193/1194 turns Mario instead, the next direct 1189/1190 contact is glancing.
* **Any single intermediate turn before 1189.** Allow any normal for the third ordinary turn, then 1189/1190 for the fourth. With no other heading changes, the negative final speed in [−496, 0] cannot move the unmodified first quarter-step from X in [993, 7000] to X ≤ 919 on the floor 1510 grade. This uses the actual sine entries for both versions. The 496 is a bound for the calculation.
* **Distance after the observed 1193 and 1194 departures.** Start at Z ≤ −6693 with speed magnitude ≤308.9. Count n completed movements before the launch. Require at least one unit of magnitude lost per movement including the launch, or the equivalent aggregate speed bound. The direct pair alone needs at least 305.9593505859375 for X ≥ 993, Z ≤ −5614 under the [facing-table assumptions](../../docs/t11-facing.md). This leaves at most **one** completed movement. The rounded X and 903 plane tests require Z **above −5680** before launching. Even allowing 309 of Z travel per completed movement, the net extra Z displacement required is **strictly greater than 704**. This holds for any intervening headings. It does not assume the stronger corrected-X goal. Other movement formulas, large extra displacements and different starting regions remain open.

## What the finite checks cover

The [JP replay](second-turn.py) varies walking directions, C-up timing and C-up direction with A up. The main grid retained 3,095 distinct position, yaw and speed readings after releasing C-up. Of these, 1,727 turned first on 1139/1140 then on 1000/1002. The next turn was 1015 in 354 cases, 1019 in 525, 1193 in 716 and 1194 in 132. A separate shallower grid kept 553 readings, with 444 using the new second turn. Trials may overlap across grids.

With the skip route fixed through 3626, all 65,536 stick pairs on the C-up update were tested. Of these, 32,221 entered deceleration at Z ≤ 4067 with negative facing. One representative per distinct position, yaw and speed gave 132 continuations, of which 112 turned next after 1000/1002 on 1193/1194 and 18 on 1015/1019. No sweep representative produced the T11 pair through the first exit from deceleration or sample 3710. Grouping by these fields does not establish equivalence of all future inputs or hidden state.

The separate contact test changes one poll at a time on samples 3672–3676 of the skip route. Each poll uses all 256 subsets of B, Z, L, R and the four C buttons, nine sticks with axes in {−120, 0, 120}, and A up, held or released from held. All **34,560** trials matched neutral on that update in position, velocity, signed speed, facing, action, floor and both camera flags. This leaves earlier changes to the approach and effects on later updates open.

### The shorter route straight to 1189

The [separate JP geometry calculation](second-legs.py) allows every first departure yaw in the proved range, ordinary reflections and the [direct 1510 probe](../../docs/t11-facing.md). It checks the 606 static wall faces with the [existing leg test](east-legs.py). Between the last two turning walls, model displacement as a nonnegative multiple of the tabulated direction. Allow 300 units of total error per axis on that leg and separately on the final approach. This allowance must cover any offsets from the projected wall rectangles, pushes, rounding and deviations from straight travel.

* After 1000 → 1019, 1000 → 1193 or 1000 → 1019 → 1198, zero or one more turn fails the necessary heading or travel checks up to launch magnitude 334. Equal-normal triangle partners with the same projected bounds are included.
* Straight from 1000 to one last wall, only 975/976 and 1189/1190 survive at 334. At magnitude ≤325 leaving 1000, allow up to 325 horizontal travel per update plus the stated errors. Even the easier wall requires at least 3277 east and 2144 toward decreasing Z, over 3916 in total distance. That takes at least 13 updates. The return to the raw X edge needs at least 464 west, two more updates including launch. With unit loss the remaining ceiling is 310. No final wall survives the check at 310.

### Can the bend at 1018 give the missing reflection?

[SecondTurn.bend_checked](../../proofs/SecondTurn.v) uses the JP and US normal angles of eight further triangles. Keep the same two ordinary turns on 1139/1140 and 1000/1002. Until another heading change, the facing b after the second is between −9715 and −4200. The ground test treats absolute differences from 10922 through 21845 as glancing.

| Next deciding upper triangle | Normal yaw | Absolute difference from b | Result of the ordinary test |
| --- | ---: | ---: | --- |
| 1018 or 1010 | −21643 | 11928–17443 | Always glances |
| 1022 or 1026 | −24858 | 15143–20658 | Always glances |
| 1027 or 1031 | −30222 | 20507–26022 | Can turn exactly when the first departure yaw a ≤ 10790 |

The skip replay has a = 10499 and b = −8085. On a deciding 1027/1031 contact it would turn to +13177 at positive speed. The angle is eligible. Actual contact and height remain unestablished. If this turn occurs, an ordinary 1034/1038 contact immediately afterward glances. The glancing rule allows position changes from pushes. The result does not cover an early ground-step exit that bypasses this test, an intervening heading change or a new action.

**Any two more turns.** The separate [JP screen](second-legs.py) also tries the full set of 606 possible third walls. It permits any fourth wall that can still approach X ≥ 993 and Z ≤ −5614 with the 300-unit allowances above, requiring at least one vertex at Y ≤ 0 on that fourth wall. This leaves 24 possible fourth walls. Grant up to 334 launch speed magnitude for the direct probe. The only surviving third and fourth wall pairs are 701 followed by 971, 972, 1193 or 1194. But even the lowest vertex of 701 is at Y = +7035. Requiring the same height condition on the third wall eliminates all four. This finite calculation covers exactly two more ordinary turns after 1000/1002 under those assumptions. It is outside Rocq.

### When the skip line runs out of room

The [replay](second-turn.py) reports the following for both A histories. For each completed sample, allow the entire remaining speed along an ideal straight line to one of the two [306 preparations](../contact-306/README.md). Subtract one unit before each movement, with no extra displacement. Stop at the last update retaining **at least** the preparation speed. Each entry is available horizontal travel minus straight-line X/Z distance. A positive entry only leaves room to investigate. The calculation ignores turning, height, fractional speed mismatch and approach history.

| Sample | Event | One-update start by 3681 | Two-update start by 3680 |
| ---: | --- | ---: | ---: |
| 3673 | 1019 then 1018 | +871.352 | +37.554 |
| 3674 | 1010 | +746.904 | −87.489 |
| 3675 | 1022 | +650.940 | −174.646 |
| 3678 | Still heading toward decreasing Z | +18.102 | −631.078 |
| 3679 | Last sample before 1193 | −371.817 | −897.044 |

**Next experiment.** Start earlier than the 3672–3676 contact tests. Vary the walk and C-up timing that select the second wall, then check whether an earlier departure from the road or a different approach to this bend changes the action or the deciding wall. Retain glancing pushes when they change the next quarter-step. A search that requires an ordinary reflection on 1018 or 1010 itself after those first two turns cannot work. For the separate 1044 approach, keep the [cut between 1183 and 1044](../exit-1186/README.md#best-next-test) in view.

## Reproduction

Use the [guide’s variables](../../docs/guide.md) and the [local JP surface dump](../late-1042/search/README.md#local-inputs) for the geometry calculation. The sweep is optional. The PSS discipline audit covers all 39 modules, with six allowed foundations and no project-local axioms.

```powershell
$study = "$pss/instrumentation/fast-reset"
$movie = "build/pss-tyler/into1044/fast44.m64"
& $python -B "$study/second-turn.py" $movie --trace --sweep --contact
& $python -B "$study/second-legs.py"
```
