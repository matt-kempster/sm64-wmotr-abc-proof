# Joining the reflection sequence from floor 982

**Mario can reflect off 1044 → 1186 → 1041 → 1189 in order from normal entry.** This controller-only route loses too much speed to reach nim’s T11 overlap. Five other approaches reach positions from which changing only speed and facing once gives the box star with A inherited. The missing step is to generate that motion at the same position through controller input.

nim identified T11. Kieran developed the T11 and high-speed reference recordings. This study starts from the [east charge](../east-charge/README.md) at sample 3584, signed speed −401.120728. All recorded routes use the ordinary castle window warp into PSS and preserve the initial A state throughout the slide.

## What the controller can do

The `chain` route uses the [43 inputs](inputs.csv) beginning at 3585, then neutral. The turn across the finish room uses C-up on 3626. On 3627 Mario crosses the chute mouth in first-person deceleration at −361.064. By the time he arrives at the desired part of the road, 154 more updates have elapsed. A reflection here means a sign change in deceleration, attributed to the last wall push in the update. Several triangles can push on the same update.

| Wall | Sample | Actual signed speed | [Working departure](../../hsg/pre-1186/geometry.md) | Actual facing yaw |
| --- | ---: | ---: | ---: | ---: |
| 1044 | 3781 | −207.064 | −345.845 | −13660 |
| 1186 | 3785 | +203.064 | +342.845 | −18456 |
| 1041 | 3790 | −198.064 | −339.845 | −9568 |
| 1189 | 3795 | +193.064 | +336.845 | −12082 |

The gaps are **4, 5 and 5 updates**. The working line takes **3, 3 and 3**. At 3798, when the working timing would launch Mario, he is still on the ground at (1512.34, −2269.03, −5345.60). His next reflection is 1041 on 3800. A different route, `timed`, gets the three-update interval from 1044 to 1186 at −263.541 and +260.541, then hits 1045 instead of 1041.

**Closest saved pass to the corner.** The `nearpass` route takes 1041 → 1188. At 3763 it reaches (1001.27954, −2368.79053, −5620.37646), **4.422 units** in 3D from the reference corner at (997.484497, −2369.03833, −5618.12109). The velocity is (−217.310, −8.672) in X/Z. It touches 1037, then 1038 and 1034 on 3764. The required consecutive pushes by 903 and 1034 never occur together. This measures completed updates. Kieran’s post-launch position is a different point.

## Which reached positions can lead to a pickup?

Each row is a separate route from 982. The first three columns describe regular gameplay. The last three describe an **inherited-A diagnostic in Wafel JP**. Immediately after the wall contact, supply the two listed values once. Keep the reached position, floor, action, camera and other state. Use a neutral stick through T11 and the corresponding [finish inputs](finishes.csv) thereafter.

| Wall and route | Sample and 3D distance to the reference bounce | Actual speed and yaw | Supplied speed and yaw | T11 sample | Pickup sample |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1044 · `contact` | 3760 · 0.000122 | −212.426, −17064 | −345.845, −11826 | 3772 | 3944 |
| 1186 · `right` | 3742 · 0.492 | +237.541, −16180 | +342.845, −20290 | 3751 | 3923 |
| 1041 · `left` | 3754 · 0.254 | −226.386, −11554 | −339.845, −7734 | 3760 | 3932 |
| 1189 · `close` | 3727 · 0.689 | −236.396, +28208 | +336.845, −13900 | 3730 | 3902 |
| 1189 · `single` | 3693 · 11.555 | +297.336, −5792 | **+338.125, −14016** | 3696 | 3868 |

On `contact`, X differs by just one binary32 step from the [reference](../../hsg/pre-1186/geometry-us.csv). Y and Z match. The actual departure has positive Z velocity where the working route needs negative Z. The direct controller run reaches a suitable point without reproducing the required motion.

On all five paths the unchanged, speed-only and facing-only controls miss the paired push at the scheduled time. For the last two paths the exact reference values (+336.845, −13916) also miss. On `close`, changing that yaw by just 16 units makes the diagnostic work. On `single`, the working speed is 40.789 higher than the reached speed. All 65,536 supplied facing yaws at its actual +297.336 speed fail to produce freefall on updates 3–5 with neutral controls. This rules out a facing-only fix in that window at this state.

Each successful diagnostic enters freefall when the T11 faces push in succession at the same point and lands on the following update. Relative to the launch, the box enters its hit state on +57, the child appears on +66 and Mario uses that child on +172. The [verifier](verify.py) checks the spawned star’s parent and the identity of the object Mario collects. The [observations](observations.csv) separate the reached states, controls and conditional finishes.

## Can more of the original speed survive?

The [distance check](budget.py) tests every completed update of the [eight-reflection line](../../hsg/pre-1186/geometry-us.csv) through the launch. It uses the [four road constraints](../../hsg/pre-1186/budget.md), one unit lost per update in uninterrupted deceleration and no extra net travel beyond nominal horizontal speed. Each exact-speed calculation credits the entire mouth-crossing update and ignores slope losses. A later join can skip every earlier reflection in this estimate.

| Wall | Mouth magnitude needed one update before | Mouth magnitude needed at the bounce | Shortfall in travel to the bounce from the faster return |
| --- | ---: | ---: | ---: |
| 1050 | 400.845 | 399.845 | 8,904 |
| 890 | 397.845 | 396.845 | 8,014 |
| 1048 | 393.845 | 392.845 | 6,232 |
| 1183 | 391.845 | 390.845 | 5,473 |
| 1044 | 386.845 | 385.845 | 3,634 |
| 1186 | 384.845 | 383.845 | 3,005 |
| 1041 | 380.845 | 378.845 | 1,047 |
| 1189 | 378.845 | 377.845 | **494** |

The [front turn](../early-turn/README.md) crosses at magnitude 358.168. The faster back-wall turn has 376.782. The last column uses that faster return and allows arrival at or above the reference magnitude. It is a lower bound on the missing travel under the assumptions. The 1189 deficit is **745.02 units before the bounce** and **493.58 at the bounce**. The post-bounce check also ignores the direction needed to leave the wall.

**What about joining after 1189?** At the mouth, the remaining travel alone leaves ticks 25 and 26 open. The reference already travels west at both. Following the actual fast rear line removes that margin. From the end of sample 3634 even straight-line travel at the required speed falls short for every pre-launch checkpoint. At 3636, one update before the 1135 reflection, even the post-launch coordinates at the reference magnitude are 83.24 units too far. The [full table](budget.csv) counts only future movement for this second check. It allows any direction and still assumes no extra net displacement.

**Lower-speed tests.** From the inherited-A rear replay at 3614, the [sensitivity test](speeds.py) supplies the prepared start of the reference sequence, including position and floor. It checks the movement against the archived stock trace. At each of ticks 0–26 it then varies only speed magnitude downward, preserving sign. The grid includes zero through 5 in 0.05 steps and 5.25 through 160 in 0.25 steps. Each trial must hit the remaining scheduled walls on their original updates with the expected speed signs, then get both T11 pushes and enter freefall on tick 27. Of the 721 choices at each checkpoint, the largest successful reductions were 0.05 on ticks 0–17, 0.10 on 18–21 and zero on 22–26. [All 19,467 trials summarized](speeds.csv). This test ends at launch. It leaves altered positions, headings and timings open.

## Follow-up experiment

The [early east turns](../early-east/README.md) reach 1189 without 1135. They still miss T11. Allowing a direct path after the first bend leaves a 186.48-unit deficit to the exact bounce at the revised fast rear speed. The follow-up also tests the last two pre-launch points with a condition on their westward movement. A new action, a shortcut before that bend or extra wall displacement could change the calculation.

## Reproduction and limits

Follow the [guide](../../docs/guide.md). The saved input sequences came from sampled variations of air steering, walking along the finish-room walls, and C-up timing. They are witnesses, with no claim of an exhaustive controller search. Inputs start after 3584 and use neutral after the listed rows. The sample labels follow the released-A movie. The inherited opening has one extra poll as described in the [982 replay](../east-charge/README.md). All eight controller routes replay in JP with A released and held, with no new A press. Only the inherited-A diagnostic branches use the finish input table.

The optional `--all-yaws` also checks one movement from each `nearpass` sample 3761–3764 at 4,096 facing values in steps of 16, at the reached speed and at supplied +334.845. No tested update touches both faces. At 3763 the higher speed gives 736 freefalls, showing why the two-wall test matters.

The stock US comparison uses the [observer](../../hsg/observe-hsg.lua) with the released-A controller routes. Store logs as `<route>-us.csv` through the last samples listed in `verify.py`. All seven routes other than `timed` matched the JP position, velocity, signed speed, facing and action over 26,095 aligned comparisons including their shared prefixes. The five diagnostic pickups are JP results. Original movies, savestates and full logs stay local. This work adds controller tests and conditional calculations outside the Coq proof.
