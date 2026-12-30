# What happens over 1541 in JP?

**The direct flight can reach the right part of the road in a supplied three-movement test and still take the wrong action.** Mario bounces up at +37.5. On the very next movement every stick position I tried from that bounce gave backward air knockback.

## What was supplied

[The JP replay](direct_tail_jp.py) starts just before movement 31. It takes **only the six launch heights** from the +330 and +350 ground entries in the [1597 calculation](entry1597.cpp). It computes Y for 30 complete movements by rounding each quarter as binary32, starting with zero vertical velocity and applying ordinary gravity down to −75. Launch Y runs from −211.887 to −210.660. The first case reaches movement 31 at Y −1719.667480.

I supplied X 2181.143066, Z −2227.623535, speed +295, yaw −23584, downward velocity −75 and timer 30 in airborne butt slide. I chose X and Z by working back three centered-stick movements from X 1505, Z −2786. These are **local comparisons**. No input history from 1597 to this pose is known. The six heights do not provide the horizontal history, camera or stored slide yaw. The prepared camera comes from the fast44 checkpoint and the supplied slide yaw equals facing.

## The action makes a difference

Here are the first height's results with A held throughout. A separate A-up run and all six heights gave the same action outcomes. I kept the stick centered except for the two freefall tests, which used raw (−71, −127) on movement 33 for +10 sideways. Nothing else was pressed. Every test reached 1541 at +290.949982 and yaw −23584 on movement 33.

| Start on movement 31 | X, Z on 33 | Result on 33 | Centered stick on 34 |
|---|---|---|---|
| Unused bounce | 1505.000, −2786.000 | Air timer 33, first bounce +37.5 | Backward air knockback |
| Bounce already spent | 1505.000, −2786.000 | Grounded butt slide | Air timer 0 at +285.751495 |
| Already in freefall | 1498.633, −2778.290 | Freefall land | Air timer 0 at +285.893829 |
| Unused bounce, X 2275.999023 | 1599.856, −2786.000 | Air timer 33, first bounce +37.5 | Backward air knockback |
| Unused bounce, X 2276 | 1593.490, −2778.290 | Transfers on 31 and lands from freefall | Grounded slide on 1584 |

The last two starts differ by **1/1024 of a unit** in X. At X 2275.999023 the game queries integer X 2275, over the road. At 2276 the ground is far below on 1652, so the timer can switch Mario to freefall. Both finish movement 31 back over 1541. That difference matters at the start of the movement. The freefall example lands 81.490 units east of the target rectangle and has speed −88.962 after movement 35.

On the direct example, the gaps above the road at the three timer checks are 167.164, 110.822 and 54.380. None exceeds 500. At movement 34 with a centered stick Mario contacts 894, 1050, 894 and 894 in order. The displayed +289.600 speed on that movement lasts only until knockback takes over at −16 on movement 35.

The optional stick test branches from the first height and the direct bounce at X 1505.000488, Z −2785.999512. With A held, **all 65,536 signed-byte stick pairs** on movement 34 gave backward air knockback. Even the highest speed on that poll, +291.099976 with (−128, 57), was already in that action. This exhausts that one stick decision only.

I also branched [the 30 standard movement alternatives](controller_transitions.py) at movements 31, 32, 33 and 34 from the direct example for both A histories. That gives 120 schedules per history including repeats. In each history, 0, 1, 8 and 30 respectively retained floor 1541 and the target position, speed and yaw ranges at movement 33. All 39 then went into backward air knockback on movement 34. The first 90 schedules in each history all ended movement 33 still in airborne butt slide, including nine that retained their unused bounce. Other approaches, other starting actions and later continuations from misses remain open.

## Reproduction

Run from the workspace root with Kieran’s local opening at `build/pss-tyler/into1044/fast44.m64`. The script prepares each branch once and advances with controller samples, checking the A button after each poll. Omit `--grid` to skip the single-poll exhaustive test.

```powershell
$fork = 'reference-sm64-wmotr-abc-proof'
$python = "$fork/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe"
$pss = "$fork/PSS-Coq/less-than-one-a-press"
& $python -B "$pss/instrumentation/fast-reset/direct_tail_jp.py" --grid
```
