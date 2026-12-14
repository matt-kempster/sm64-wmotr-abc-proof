# Can another contact repair the turn after 1042?

**On the [near approach](../alternate-1042/README.md), 1042 leaves Mario two updates to make the correction.** He moves freely on both. His next wall push is 1189 on quarter three of sample 3696. On quarter four he hits 1190 and 1189 again. These two triangles share a plane. The extra pushes leave him travelling too far toward positive Z. There were no object interactions on samples 3692–3696.

| Completed sample | X | Z | Signed speed | Facing | Wall pushes |
| ---: | ---: | ---: | ---: | ---: | --- |
| 3693 | 1257.894 | −5376.124 | −294.392120 | −11471 | 1042 twice |
| 3694 | 1514.739 | −5506.894 | −293.392120 | −11471 | none |
| 3695 | 1772.181 | −5637.968 | −292.392120 | −11471 | none |
| 3695 assisted target | 1772.181 | −5637.968 | −313.975891 | −7586 | motion supplied |
| 3696 controller | 1947.497 | −5720.577 | +291.392120 | −10179 | 1189, 1190, 1189 |
| 3696 assisted | 1890.438 | −5817.236 | +312.975891 | −14064 | 1190, 1189 twice each |

The assisted pickup needs an extra 21.583771 magnitude and 3885 yaw units (21.341 degrees) at this particular state. The [controller replays](observations.csv) in this study use only inputs in PSS. nim identified T11 and Kieran developed the reference recordings.

## Why the controller did not redirect Mario

C-up on sample 3626 sets the camera flag 0x2000. Mario enters deceleration on 3627. The slide camera stays in mode 9, even though Mario receives the first-person input flag. In `src/game/camera.c`, `mode_slide_camera` sets the flag. The ordinary B and C-button exit handling in `mode_c_up_camera` belongs to a different mode. R can change the camera yaw without affecting Mario's path.

In `src/game/mario_actions_moving.c`, `act_decelerating` skips its movement action choices when the first-person input bit is set. The speed update moves the signed speed one unit toward zero. In `src/game/mario_step.c`, the very slippery wall reflection reverses the sign of that remaining speed and changes the heading. More such reflections cannot add the missing speed. With the flag clear on this slope, `should_begin_sliding` takes priority over punch, stick and Z choices.

The [JP verifier](verify.py) uses the normal window entry from the shared castle setup and checks for no A press. The movement comparisons include action, position, velocity, signed speed, yaw, floor, wall sequence and first-person input status. They allow camera yaw to vary.

- Both A histories gave identical recorded rows. For each history, 2,048 tests held every subset of B, Z, L, R and the four C buttons from each of 3693–3696 through 3696, with either a neutral stick or alternating opposite corners.
- With A inherited, all 65,536 ordered pairs of those button masks on 3694 and 3695 gave the original motion through 1189. The sticks were (−128, 127), (127, −128), then neutral on 3696.
- With A released, every raw stick pair without buttons preserved movement on 3694. Separately, all 65,536 did so on 3695 from its original preceding state. The tests do not enumerate all joint button and stick histories.
- Moving C-up from 3626 to 3627 or 3628 or omitting it, with the same stick sequence, gives a butt slide on 3628. Speed falls to −97.303513 by 3629. Those three variants lose the high-speed approach.

## Geometry check

The [numerical screen](screen.py) uses the 606 static walls in the game surface dump. Start at the measured 3693 position, keep X at least that large and Z at most that large, and consider horizontal distances from 1 to 768 with query Y between −3000 and −1500. Wall 1042 recedes and the 1189 plane starts about 818.955 away. Even allowing a radius of 50, the latter needs about 768.955 travel. The first two updates cover only 577.107 in total displacement. This leaves routes that double back, change height or enter elsewhere open.

## Reproduction

Use the [guide's PowerShell variables](../../docs/guide.md) from the workspace root. For the last command, first produce the local [surface dump](../late-1042/search/README.md).

```powershell
& $python -B "$pss/instrumentation/transfer-1042/verify.py" $movie --sweep pairs
& $python -B "$pss/instrumentation/transfer-1042/verify.py" $movie --sweep sticks
& $python -B "$pss/instrumentation/transfer-1042/screen.py" build/pss-tyler/corner-study/surfaces "$pss/instrumentation/alternate-1042/observations.csv"
```

Omitting `--sweep` replays the baseline, C-up alternatives and holds.

## What Rocq checks

[Transfer1042.v](../../proofs/Transfer1042.v) connects three separate checks to [the capstone](../../proofs/MainTheorem.v).

1. For both generated Clight versions it checks the first-person guard immediately before the speed call, the unit approach call, the comparison, clamp and add/subtract expressions in `approach_f32` and the negated-speed setter in `mario_bonk_reflection`. Applying these binary32 speed operations to −294.392120361328125 twice yields magnitude **292.392120361328125** under all four choices of sign reversal. That leaves exactly **21.583770751953125** below the supplied magnitude. This assumes those are the only speed operations on each update. The syntax checks do not execute camera or action dispatch in Rocq.
2. Both generated level maps decode to 1,126 triangles, with 606 walls under the integer normal test. The proof checks the sector above for all real query centres using integer plane data. It keeps potential walls within the height and projected vertex spans, widening those spans and considering both projections near the .707 cutoff. For each retained plane it proves separation greater than 50.1 using an upper bound on the normal length. This covers static contact under the stated projection conditions with up to 0.1 plane-distance error. It does not certify game rounding or dynamic objects. Queries at the initial position or less than one unit away lie outside the sector.
3. At the 3695 target, the desired negative speed and yaw −7586 give travel toward (+0.665856, −0.746080) from both generated sine tables. Suppose the second update has this direction throughout and each update allows at most 309.64 units of travel, allowing 0.005 error per final coordinate. Even **an arbitrary first direction** cannot reach the target. The proof projects both movements onto a direction nearly parallel to the required first displacement. A change of direction after moving, added displacement from walls, or a different destination can escape this calculation.

## What if Mario turns back into the rail?

[angles.cpp](angles.cpp) keeps the 3693 position and speed and grants each of the 65,536 facings once. This uses the [static model](../late-1042/search/README.md). With the first turn on 1189 or 1190 required within eight updates, 7,712 facings went directly and 6,063 first reflected back off 1037 or 1042. None of the 65,536 gave the paired query within 12 simulated updates or through the end of ground motion if earlier.

[assisted.py](assisted.py) checks three examples in JP. Facing 20849 gives 1037 → 1190, 21600 gives 1042 → 1190, and 23281 gives 1042 → 1189. In each case the second reflection is four updates after 3693, leaving speed −290.392120. These examples artificially change facing. They demonstrate what the extra collisions do, without showing how to initiate them by controller.

## A slower working approach through 1041

There is a different way to feed the successful turn. Move the starting point back along the desired incoming direction. The radius-50 line of 1042 crosses that ray beyond its triangle. Wall 1041 is closer to the required location. Shifting the departure along 1041 lets Mario reach a slightly different position on 3695. The collision with 1189 absorbs much of that difference.

The [JP replays](assisted.csv) use the same inherited-A controller prefix as `near` until the indicated completed sample. **Each row is a separate prepared start.** Change position, signed speed and facing once, then use a neutral stick through 3700. The numbers here are rounded. [assisted.py](assisted.py) stores the full values.

| First wall | Sample | Supplied X, Y, Z | Speed | Yaw | New finish inputs |
| --- | ---: | --- | ---: | ---: | --- |
| 1041 | 3692 | 1641.916, −2233.084, −5052.544 | +316.975891 | −20438 | [16](finish1041.csv) |
| 1186 | 3689 | 1917.714, −2177.863, −4670.618 | −319.975891 | −11687 | [11](finish1186.csv) |
| 1044 | 3686 | 1777.870, −2132.880, −4293.201 | +322.975891 | −19881 | [29](finish1044.csv) |
| 1185 | 3683 | 1928.389, −2086.942, −3948.038 | −325.975891 | −12235 | [28](finish1185.csv) |

The longest line uses 1185 → 1044 → 1186 → 1041 → 1189 → nim's T11. The wall labels describe reflections. On 3687 the game also pushes against 1049. Mario leaves 1044 at **−321.975891**, saving 23.869110 compared with the [earlier eight-turn line](../../hsg/pre-1186/geometry.md). The [controller chain](../sequence-entry/README.md) reaches that wall at just −207.064 and a different angle. Its three gaps are four, five and five updates. The new line takes three updates between each reflection.

At 3695 the longest line has X/Z (1768.814, −5635.991), speed −313.975891 and yaw −7595. This is about 3.90 units from the original target. The reflected velocity at 3696 matches the assisted `near` velocity. All four lines launch at **+308.975891** on the first quarter of 3700. Use the listed new inputs after launch and then resume the [near finish](../alternate-1042/finishes.csv) at the corresponding following offset. The replays land on 1033 at +2, trigger the box at +61, produce its child at +70 and use that same child at +173.

Position alone and motion alone both failed for all four starts. Changing each prepared magnitude by ±0.1 retained the intended reflections and missed T11 on all eight tests. This measures sensitivity at fixed positions and headings. It does not give an overall speed tolerance or minimum.

Use the same PowerShell variables to replay the preparations and comparison runs.

```powershell
& $python -B "$pss/instrumentation/transfer-1042/assisted.py" $movie
```

To repeat the heading screen, run from the workspace root in Ubuntu-24.04 with the same surface dump.

```bash
pss=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press
dir=build/pss-tyler/corner-study
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
    "$pss/instrumentation/transfer-1042/angles.cpp" -o "$dir/angles3693"
cd "$dir"
./angles3693
```

## Changing the earlier C-up stick

[early.py](early.py) tries all 65,536 raw sticks with C-up at 3626 on the inherited-A approach. For longer continuations it retains the first representative of each recorded motion and camera key. There were 766 keys on 3626 and 454 deceleration keys after the usual stick on 3627. The key contains the recorded action and timer, position, velocity, signed speed, facing, floor, slide yaw, camera yaw and movement flags. Other game state could differ. This is a sweep of one input followed by representative replays.

Advance with neutral stick until the first exit from deceleration or through 3720. The [59 recorded 1042 reflections](turns.csv) include 29 followed by a turn on 1189 and two on 1190. Each of those 31 went directly there in three updates. The largest departure magnitude at 1189 was 291.392120. The remaining paths turned on 1187 or 1188 first and did not connect to the intended wall in the tested window. No representative launched at the pair. The full approach through 1185 remains open.

```powershell
& $python -B "$pss/instrumentation/transfer-1042/early.py" $movie
```
