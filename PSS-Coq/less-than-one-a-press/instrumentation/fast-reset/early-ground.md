# Can Mario leave the ground before 1135?

**No tested controller input got the −376.783966 return airborne before the bend.** The observed lane climbs continuously. [Two slower controller routes](west-gap.md) now reproduce the west exit first found with supplied motion. It sends Mario away from nim's T11. Three slower controller approaches avoid 1135 and regain control later. None completes the pickup.

nim identified the T11 overlap. Kieran made the reference movies. All JP Wafel replays below use the prepared castle window approach, normal slide spawn and [982 charge](../east-charge/README.md). Both A up and A held from before entry work without a new A press. The separate static calculations use the local JP geometry. Supplied headings in those calculations are not controller results.

## The moving lane

Use [fast44](../air-1044/starts.py) through 3606, C-up with a stick on 3607, (0, −120) on 3608 and center thereafter. [Controller replay](corridor.py) groups the 3607 moving sidesteps by position, facing and camera yaw, using one representative per group. Grouping leaves open whether other sticks with those same readings always behave identically. Of 371 representatives per A history, 44 stopped at the mouth and 327 crossed at −376.783966 on 3614. Those 327 gave 188 different positions and floor readings. They all faced zero.

The [ground check](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_step.c#L258-L339) tests for a floor more than **100 units below Mario** after the lower and upper wall pushes on each quarter step. The ceiling must also leave room. A null floor stops the ground movement. A transition to freefall would let [the next poll](flags.md) return control.

| First push at the bend | Sample | Quarter | Representatives |
| --- | ---: | ---: | ---: |
| 1135 | 3637 | 2 | 199 |
| 1135 | 3637 | 3 | 51 |
| 1135 | 3637 | 4 | 29 |
| 1136 | 3637 | 3 | 16 |
| 1136 | 3638 | 1 | 32 |

The **first push** can differ from the [wall determining the reflection](README.md#how-to-reproduce-the-different-turn). For example, with (11, −39) Mario touches 1136, then 1135, then turns on 1139. The other 295 representatives turn on 1135.

The [quarter-step check](corridor.cpp) starts at each recorded 3614 crossing. Position, signed speed, facing, floor and first bend wall matched JP at the end of all 7,553 subsequent updates through the contact update. The two A histories yielded identical records. Wafel reported four movement steps per update. The interior floor heights and contact quarters come from reconstruction.

* Across **29,324 quarters strictly before the first push**, Mario rose by 8.410889 to 18.861328 per step. Across all 30,212 quarters including the contact updates, the smallest rise was still 2.836914.
* The 59,066 integer queries with X from −5901 to −5895 and Z from −4370 to 4067 also have continuous support. In the static floor query at Y −3500, each one-unit decrease in Z raises the road by 0.092285 to 0.214600 at fixed X. A 95-unit decrease raises it by at most 20.361817. This fixed query height is a diagnostic. The reconstructed quarter steps separately use Mario's current Y.
* The largest observed discrepancy between a reconstructed road height and its exact plane at the integer query was below 0.00075 units, using double precision for the comparison. This measures the samples only.

## What Rocq proves

[EarlyGround.v](../../proofs/EarlyGround.v) reads both generated collision maps. It checks the strict binary32 comparison of next Y with floor height plus 100 and the presence of the zero return inside the branch in both generated ground-quarter functions.

1. Every integer point of the strip above passes the three projected edge tests for at least one listed road face. The proof covers intervals of Z using their endpoints, then constructs a point on the triangle using the edge determinants. This rules out a hole in this projection.
2. Take **any two points on the 26 listed road triangles**. There is no restriction on sideways movement. For the change in projected Z, the exact drop in height is at most **28.53 + 0.21 × max(0, ΔZ)**. The proof checks all ordered face pairs. For each pair it finds a slope that bounds the difference at the vertices, then extends that bound to the whole triangles by weighted averages.
3. Suppose the previous height is at most one unit above its exact plane and the next floor height at most one below its plane. For finite binary32 heights with the next floor in [−8192, 8192] and ΔZ ≤ 300, the drop is at most 93.53. Rocq verifies that the rounded comparison is false. In particular, for nonincreasing Z the bound including both errors is 30.53.

The [capstone](../../proofs/MainTheorem.v) includes these results. The full audit passed for 30 proof modules with six allowed foundations. The proof does not execute floor selection or show every controller history stays on the surveyed road, respects the error limits or remains in deceleration. Selecting a lower surface outside this set is precisely how the following diagnostic gets around the bound.

## The gap beside 1136

At each of the 188 measured mouth positions, the [heading search](corridor.cpp) **supplies** one yaw per negative-Z movement bin, −16368 through +16368 in steps of 16. It uses the [static ground model](../late-1042/search/README.md). Across 384,836 trials, 143,723 reached 1135, 1136 or 1139 first, 148,137 passed Z −4473, 91,189 ran for 77 updates without either event, and **1,787 left the road**. The search stops on any update with a bend push before counting a departure. No departure occurred before reaching the near end of the bend at Z −3761.

All departures occurred at X −6581.211 to −6564.012 and Z −3805.145 to −3761.009, near the shared endpoint (−6564, −3761) of 1129 and 1136. The preceding update ended on 1407 or 1416. The next floor was **1653, the death plane**. Forty supplied yaws produced these cases. The smallest absolute starting yaw was 5776, versus zero on the measured returns. The first departures occurred 25 updates after 3614 at speed magnitude 351.783966.

[First airborne movement](corner.cpp) tests center and 4,096 full-magnitude directions relative to Mario at each departure, assuming ordinary freefall with initial vertical speed zero. All 7,321,339 trials had X velocity below −158.2687 and Z velocity below −223.4196. Each encountered the lower wall 943. Its push was along the motion, failing the [opposing-displacement condition for grabbing the ledge](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_step.c#L347-L373). All completed the first air movement west of X −6750.89. T11 is far to the east. These are model results for one movement, with no claim of controller access, arbitrary stick magnitudes, later inputs, ceiling resolution, dynamic actors or other actions.

## Controller alternatives

[West turn trials](corner.py) tested the ordinary C-up timing on 3626 and a delay to 3627. The first varied the 3626 stick. The second varied 3623, then used (−128, −128) through 3627. Each used one stick per predicted walking yaw at the varied update and (0, −120) after C-up. Both then centered.

| Per A history | Decelerating crossings | Most negative crossing yaw | Reached bend wall | Passed Z −4473 | Still moving at cutoff |
| --- | ---: | ---: | ---: | ---: | ---: |
| Ordinary | 354 | −8192 | 47 | 295 | 12 |
| Delayed | 73 | −8505 | 38 | 32 | 3 |

None of the 427 crossings went airborne in this window. In a separate [geometry test](corner.cpp) for the delay, grant integer X from −7260 to −6750 at Y −4587, Z 4168, a last walking displacement at −361.783844 and yaw −10240 through −7800 in steps of four. Keep the yaw on contact. Of 99,094 modeled crossings, 1,004 fell near the corner. Their least negative supplied yaw was −9188. In the real delay trials, 121 cases reached yaw ≤ −9188 on the C-up update but went into a butt slide on the next input. [Walking checks for sliding first](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L777-L792). The yaw comparison applies to this one grid.

[Three controller bypasses](oblique_air.py) use fast44 until the indicated C-up press, (0, −120) next and center until freefall. Each misses 1135 but goes beyond the bend before regaining control.

| C-up sample and stick | Crossing speed | Freefall sample | Signed speed entering freefall | Closest tested horizontal distance to the direct launch during the next 20 updates |
| --- | ---: | ---: | ---: | ---: |
| 3626 (−38, −128) | −361.883850 | 3670 | +318.883850 | 2818.23 |
| 3626 (−53, −128) | −361.883850 | 3684 | −304.883850 | 1064.57 |
| 3611 (−128, −128) | −372.383942 | 3686 | +304.383942 | 3191.40 |

The first follows 770 → 779 → 770 → 1130 → 1140. On 3657 wall 1140 turns Mario to yaw +13013 with +331.883850 speed. He leaves the road at 997 on 3670. The first controllable update reaches up to +319.014435 but increases Z by at least 139.60 in the tested inputs. Mario is already 653 units below the [direct launch](../contact-306/README.md). Each bypass used nine stick choices for three updates and nine for the next 17. All 486 trials across the two A histories missed the shared 903 and 1034 contact.

**Decision.** [Two braking approaches](slide-corner.md) reach the vertex area while a first butt slide is still available. The closest measured probe on crossing Z −3761 misses the vertex by 8.608 along X. The west edge is a poor target for a direct approach. On the controller line with speed to spare, investigate changing the collision on 1139 and 1140 before Mario heads toward 997. A useful turn must carry him farther toward negative Z and uphill while he is still on the road.

## Reproduction

Use the [guide variables](../../docs/guide.md) and [local surface dump](../late-1042/search/README.md) from the workspace root.

```powershell
$study = "$pss/instrumentation/fast-reset"
$out = "build/pss-tyler/corner-study"
& $python -B "$study/corridor.py" $movie "$out/corridor.txt"
& $python -B "$study/corner.py" $movie
& $python -B "$study/oblique_air.py" $movie
```

In Ubuntu-24.04 run the following from the same workspace root. The first executable writes the local air cases used by the second.

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
out=build/pss-tyler/corner-study
for name in corridor corner; do
  g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$study/$name.cpp" -o "$out/$name" || exit 1
  (cd "$out" && OMP_NUM_THREADS=5 "./$name") || exit 1
done
```

Run the [PSS build and discipline audit](../../docs/guide.md#checking-the-speed-proof) in Ubuntu for the proof.
