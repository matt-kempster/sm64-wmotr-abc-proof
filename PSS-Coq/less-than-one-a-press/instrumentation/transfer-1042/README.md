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
