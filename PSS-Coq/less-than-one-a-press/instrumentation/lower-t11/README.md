# A lower-speed T11 finish and a new return from 982

**The box star is collectible after a T11 launch at +306.048 in a prepared JP test.** Mario spends one extra update airborne. A separate controller route from floor 982 reaches a useful position on wall 1189. The game gives him +297.537 and facing −5792 there. Changing only speed and facing to +313.211 and −14096 gives a complete pickup via the later landing. Producing that motion from normal entry is open.

nim identified T11. Kieran developed the high-speed and T11 recordings. This study uses Kieran’s opening for the 982 returns. All five successful finishes below have A held across the slide warp with zero new A presses. Each needs a supplied state or motion somewhere in the slide. None of the three unmodified controller returns enters T11.

## How the later landing works

On [Kieran’s original approach](../../rail-entry/README.md) +332.6138916 finished and the next smaller float missed. Both got both pushes. The slower replay landed an update later. That timing can work with a different approach and different subsequent inputs.

| JP test | What was supplied | Signed speed at the pair | Updates to land | Updates to collect |
| --- | --- | ---: | ---: | ---: |
| `delayed` | X, Z, speed and facing two updates before T11 | **+306.048** | 2 | 174 |
| `immediate` | Same four fields, different values | +317.613 | 1 | 172 |
| `slide` | Speed magnitude at a controller-reached butt slide | +328.270 | 1 | 262 |
| `matched` | Speed and facing at a controller-reached 1189 position | **+309.211** | 2 | 173 |
| `upstream` | X, Z, speed and facing one update before 1189 | +309.211 | 2 | 173 |

For `delayed`, Mario completes the update before T11 at **(1215.01526, −2346.35718, −5654.98486)**, speed +307.048, yaw −14480 in first-person deceleration. On the fourth quarter-step his upper wall check aims at X = 918.999878 and Z = −5600.339844. Walls 903 and 1034 push him to X = 919.066956 over the death plane. He enters freefall at +306.048004. One update later he is still in freefall. On the second he lands on the rail at (690.752, −2347.842, −5779.299). The third begins an airborne butt slide at +302.73. The first three stick pairs after the T11 event are (−18, −101), (−27, −100) and (−33, 98). Mario breaks the box 62 updates after the pair, the box’s child appears at 71 and Mario collects it at 174. The verifier checks the parent and the exact object used.

The `delayed` and `immediate` tests use the camera and action history from tick 25 on the [prepared eight-reflection line](../../hsg/pre-1186/geometry.md). They replace X, Z, signed speed and facing there. For `delayed` those four values are 1511.66274, −5709.74595, +308.048 and −14480. The game steps once to establish the preceding ground state, then once to T11. No changes are made during the finish. These examples came from varying position and heading to put the last grounded step near the inside corner, then varying air steering and the timing of the ground pound. The values are successful examples, with no global minimality claim.

**Why near 306?** In the simple geometry where the preceding position has X ≥ 993 and Z ≤ −5614 and no earlier push helps the final quarter-step, the outer wall ends at X = 919. Its 50-unit collision band there begins at Z ≈ −5600.552. Going farther west increases the distance from this quadrant. The closest ideal movement is about 75.212 units. At a floor normal Y of 0.9835167 that corresponds to about 305.89 speed. This continuous estimate explains the narrow margin in this approach. It does not cover other corner positions, floor normals, air steps or collision sequences.

For `slide`, the [corner approach](../../rail-entry/aligned-box.py) with the last two sticks changed to (−86, −8) and (−95, −3) reaches +42.00053 naturally. Scaling the horizontal motion to +327.75 there works. With the same inputs, +327.725 misses the pair. The verifier includes all four changes to the continuation. This is an independent speed-only test at a reachable position.

## What floor 982 now delivers

Use the [east charge](../east-charge/README.md) through 3584, then the 24 [controller inputs](inputs.csv) for the chosen route through 3608, then neutral. Keep A unchanged. The three routes go through 1135. The [earlier bypass](../early-east/README.md) remains a separate route.

| Controller return | Speed at mouth 3614 | 1189 sample | Speed after 1189 | Facing | X, Z |
| --- | ---: | ---: | ---: | ---: | --- |
| `rearfast` | −373.537 | 3680 | **−307.537** | +29392 | 2026.61, −5586.56 |
| `positivefast` | −375.315 | 3689 | **+300.315** | −5792 | 1864.31, −5861.51 |
| `matched` | −373.537 | 3690 | +297.537 | −5792 | 1891.90, −5814.77 |

The largest magnitude here happens at a different wall position and with the opposite speed sign to the useful departure. It is still one wall away from T11. The `rearfast` X/Z velocity is (−97.81, +291.57). On all three arrivals, 4,096 supplied yaws at intervals of 16 with speed unchanged produced no freefall over the next five neutral updates. The unmodified returns miss the consecutive pushes through sample 3724.

In exploratory searches, 1,848 changes to the earlier fast return’s landing and C-up timing did not improve its −376.784 mouth speed. Across another 32,000 sampled branches varying B, Z, steering and C-up, 438 reached the first completed sample past Z = −1778 under the search filters. None reached X ≥ −5528 there. One inherited-A jump kick moved outside the chute at X = −4797 and Z = 3872 but fell over the death plane. These searches stopped on loss of speed, falling, repeated deceleration states or the sample limit. The verifier replays the retained examples, not those exploratory searches.

## Connecting the two results

The most useful position is **(1891.89661, −2253.74731, −5814.76514)** at 1189. On `matched`, the natural motion goes back to 1045. Changing just speed misses the pair. Changing just facing hits 1037 and 1038 before 1034. Changing both once works. The position, action and camera stay as reached.

| Sample | Result with +313.211304 and yaw −14096 supplied after 1189 |
| --- | --- |
| 3693 | X = 993.16632, Z = −5614.39648 at +310.211 |
| 3694 | **First quarter-step** hits 903 then 1034 at +309.211 |
| 3695 | Still airborne |
| 3696 | Lands at +306.511 |
| 3755 | Box breaks |
| 3764 | Child star appears |
| 3867 | Mario collects that child |

The [original sequence](../../hsg/pre-1186/geometry.md) uses the fourth quarter of the third update after 1189. This line uses the first quarter of the fourth. The extra quarter-step allows a slower departure. The difference at the reached point is **15.674 speed and 8,304 yaw units** (45.62°). These are differences to one working example.

**One step earlier.** In a separate test, start from `matched` at 3689 with X = 1720, Z = −5602.562, speed −314.211304 and yaw −7554 supplied once. The game reflects from 1190 and 1189 and gives +313.211304 at yaw −14096. The same controls collect the box star. The controller actually reaches X = 1655.724, Z = −5834.486, −298.537 and yaw −15858 at that sample. The upstream test also needs a different position.

**A concrete next target.** The [four road sections](../../hsg/pre-1186/budget.md) give a 14,793.16-unit minimum to the new position. Under uninterrupted unit deceleration, no extra travel and credit for the full mouth update, 45 updates ending at +313.211 need at least **357.211** magnitude at the mouth. The old 1189 target needed 377.845. The new target passes that distance test. It still requires a feasible path and heading.

Starting at 373.537 magnitude on 3614, only 60 further updates fit before dropping below 313.211. The `matched` route takes 76. Try reaching the incoming line by **3673** and reflecting by **3674** while matching the speed and direction. This is a timing target for this mouth speed. A different arrival time or additional speed loss changes it.

**[Follow-up from 982](../incoming-1189/README.md).** A faster path reaches a usable position at −314.473 on 3670. Supplying only the facing gives the launch and pickup. The controller route is going the wrong way along Z. A prepared approach through 1041 produces the desired direction and points to an earlier turn near wall 1008.

## Checks and files

See the [guide](../../docs/guide.md), [replay verifier](verify.py), [distance calculation](budget.py), [observations](observations.csv) and [finish inputs](finishes.csv). Controller and incoming rows use aligned movie samples. Rows marked `from_pair` count updates relative to the T11 launch at zero. The slide opening counts from the stationary start in the stage.

All three controller routes were checked in Wafel JP with A released and with A inherited, with no new A press. US released-A playback agreed on position, velocity, signed speed, facing and action at samples 35–3724 inclusive. That is 11,070 comparisons including shared prefixes. The five assisted finishes are JP tests only. The evidence is replay and conditional arithmetic outside the Coq proof. The unassisted 0× and 0.5× box-star questions remain open.
