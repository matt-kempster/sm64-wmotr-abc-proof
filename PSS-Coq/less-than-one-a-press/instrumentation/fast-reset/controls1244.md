# What the controller can do on 1244

**Mario reaches the fast spot. The stick works, but the slide never starts.** On sample 3712 the game registered 20,129 different combinations of intended direction and strength. Every one gave me the same decelerating Mario.

I replayed the [floor 982 return](../../docs/pin-feed.md) in JP Wafel from the usual castle setup outside PSS. The window warp, Kieran’s opening and the existing charge lead to sample 3584. The [controller script](controls1244.py) includes the remaining stick sequence through 3628. I used the same test twice, once with A already held and once with A released throughout the slide. Neither run pressed A in PSS. Each comparison restores a checkpoint generated from these inputs. The script makes no edits to Mario inside the stage.

## Where the turn gets lost

The decisive C-up input is on 3627 with stick (−53, −127). That last walking step takes Mario to −361.784, facing −4492. The first-person request is active when the next step starts. From 3628 to 3716 the action stays in deceleration. A chain of reflections through 1140, 1002, 1015, 1199 and 1192 sends him back up the slide.

| Completed sample | Floor | Action | Y | Speed | Facing |
|---|---|---|---:|---:|---:|
| 3685 | 1501 | Decelerating after 1192 | −2314.055 | +303.784 | +1310 |
| 3705 | 1230 | Decelerating | −1483.949 | +283.784 | +1310 |
| 3710 | 1244 | Decelerating | −1403.958 | +278.784 | +1310 |
| 3711 | 1244 | Decelerating | −1289.375 | +277.784 | +1310 |
| 3712 | 1247 | Decelerating | −1227.675 | +276.784 | +1310 |
| 3717 | 1652 | Freefall | −1176.820 | +271.784 | +1310 |

The sample 3711 state matches the [forward scan](pin_feed_high.md). X is 2132.719238 and Z is 680.694397. The stored slide yaw is still −4492. Its velocity components are +34.426579 and +275.642303. Facing is +1310 and camera yaw is −31471.

On the next poll, sticks (46, 71), (47, 73), (48, 75) and (50, 78) all give full strength. The intended yaw offsets relative to the stored slide yaw are +36, +58, +88 and +66. These are real controller inputs for the candidate steering calculation.

Two checks in the game explain why that is insufficient.

* In `src/game/mario.c`, the first-person request sets `INPUT_FIRST_PERSON` for an action that permits it. In `src/game/mario_actions_moving.c`, `act_decelerating` skips the slide, punch, walking and crouch decisions while that bit is set.
* Even without that bit, a slide on the same incline would have a direction problem. PSS uses `TERRAIN_SLIDE`, so `should_begin_sliding` can choose the slide action on a slippery floor even facing uphill. In `set_mario_action_moving` the uphill choice becomes a **stomach slide**. Floor 1244 faces downhill at −32768. Mario needs at least 15,075 yaw units of change from +1310 to satisfy the strict downhill half-turn test for a butt slide.

## What changed when I varied the controls?

Counts below are **per A history**. These are schedules and may overlap.

| Input comparison | Trials | Observed outcome |
|---|---:|---|
| Every raw stick on 3712, no extra buttons | 65,536 | Zero changes to action, position, velocity, speed, facing, floor or stored slide vector and yaw. Both camera flags stayed on. |
| Thirty [movement alternatives](controller_transitions.py) at 16 starts from 3628 through 3712 | 480 | Zero changes to motion, action or the two flags through 3712. Later inputs in a sequence are cut off at 3712. |
| Every subset of B, Z, L, R and the four C buttons with five sticks | 5,120 | Camera yaw changed on 1,344 schedules. No change to motion, action or the two flags in the comparison windows. |
| Same thirty alternatives on 3602–3607 and 3620–3627, then the original suffix | 420 | 418 changed action or motion at least once. Six touched 1244. Only the two unchanged paths reached it at Y ≥ −1301. |
| Freefall from 3718, centered or 32 relative directions, with no action or one B or Z on 3718 or 3719 | 165 | All went below Y −2200 over 1652 before touching 1244 or landing. |

The button tests hold the pad through 3688 starting on 3684, or through 3712 starting on 3705, 3710 or 3712. The two flags are the camera request and the first-person input. The early tests run through 3718 or until a fall below −6000 or a level change.

Earlier action changes cost us this return. B and C-up on 3627 with (−53, −127) produced a jump kick with inherited A and a moving punch with A up. Mario was already in butt slide down on 782 at −345.209 by 3630 in the first run, or on 778 at −353.341 by 3628 in the second. Both missed 1244. Omitting C-up also produced a low butt slide at −359.808 on 3629.

Both camera flags do clear on the first full freefall update, 3718. The 165 continuations included contact with walls 1321–1326. Without B or Z, 18 ended in backward air knockback and 15 remained in freefall at the cutoff. The B trials all dived and the Z trials all ground pounded. This tests one drop with fixed relative steering. Different collision chains, changing the approach before C-up more than once and separate speed sources remain open.

## Replay

From the workspace root in PowerShell, using the existing local JP pilot and `build/pss-tyler/into1044/fast44.m64`:

```powershell
$repo = 'reference-sm64-wmotr-abc-proof'
$python = Join-Path $repo 'SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$script = Join-Path $repo 'PSS-Coq/less-than-one-a-press/instrumentation/fast-reset/controls1244.py'
& $python -B -u $script --late --early --sticks --fall
```

Omit the options to replay both baselines and the four specific sticks. The controller tests are finite JP simulation results. The [conditional launch requirements](../../proofs/PinFeed.v) are separate.
