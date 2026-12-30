# A JP pickup from a supplied rebound on 1601

**The [aimed example](spent1541.md) works all the way to the box star once we give Mario the first rebound.** The missing part is reaching that rebound in play. For this particular starting point, all four contact quarters fail the calculator’s earlier ordinary takeoff test. Mario cannot get the required drop of more than 100 units in that model. The test fails before we even ask about the approach direction.

The [JP Wafel script](spent1541_jp.py) first chooses real stick positions and then starts again from the same supplied pose to verify all 215 [saved inputs](spent1541_jp.csv) without adapting them. Both passes check A down and no new A press on every update. The only button besides inherited A is Z on update 66. These are Wafel results. The direct-flight Mupen64Plus checks cover other starts.

## What was supplied

We use Kieran’s fast44 opening through sample 3584 for the camera and level context. We then set up the state **after** the first rebound, once per run. No later position, action, timer or direction is supplied.

| Field | Value |
|---|---|
| Mario and displayed position | (4573.7958984375, −403.5018310546875, 5935.4306640625) |
| Action and previous action | Airborne butt slide after grounded butt slide |
| Air timer, action state, argument | 2, 1 (bounce spent), 0 |
| Floor and floor height | 1601, equal to Mario’s Y |
| Facing and stored slide yaw | +32573 for both |
| Speed | +305.3633117675781 |
| Velocity | (+6.089075088500977, +4, −305.3025817871094), with the same X and Z for slide velocity |
| Peak height | −399.5018310546875 |
| Camera movement flags | 0 |

## What the inputs produced

Update 0 is the relaunch off 1541. The first stick sample after the supplied rebound is −32.

| Update | Event |
|---:|---|
| −1 | Grounded butt slide on 1541 at X 1494.015991, Z −2785.979004, speed +291.264740 and yaw −23215. The stored slide yaw is still +32573. |
| 0 | Walls 894, 1050, 894 and 894. Mario leaves at +291.579803 and yaw −23408, with timer and bounce state both zero. |
| 40 | Rebound on 1585 with upward speed +37.5. |
| 56 | Mario is 500.796387 above floor 778, barely enough to switch on the next movement. |
| 57 | Freefall. |
| 65 | Mario’s feet reach (−6400.984375, −4417.564453125, 5770.740234375), inside [BBMaths’s box-star cuboid](../../docs/box-star.md) with 6.435546875 units above the lower Y limit. |
| 66 | Ground pound starts. |
| 70 | The box starts breaking. |
| 79 | First observed star spawned by that box. |
| 182 | Mario collects that star. |

[The observer](controller_observe.py) tracks the exclamation box at X −6385, Z 5770. It identifies a spawned star whose parent is that box. On the star grab it checks that Mario’s used object is that same star, ruling out the slide timer reward.

We also played the 215 saved samples on the JP ROM with the local Mupen64Plus 2.5.9 stage-select recorder. The opening reached sample 3584 before the single supplied start. The ten fields matched Wafel on every update, including the final star grab. We compared the binary32 values of X, Y, Z and horizontal and vertical speeds, plus action, facing, floor ID, action timer and action state. The object identity check above is from Wafel. The local comparison records are in `build/pss-tyler/direct1597-rom/checkaim` and `aim.csv` at workspace level.

Run from the workspace root in PowerShell with the existing Wafel setup and opening.

```powershell
$repo = 'reference-sm64-wmotr-abc-proof'
$python = "$repo/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe"
& $python -B "$repo/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset/spent1541_jp.py"
```

To isolate this point in the earlier approach test, give [spent1541entry](spent1541entry.cpp) the following three lines. Its target 0 summary gives one distinct start and zero passing the drop test.

```text
contact 1601 2 4573.7959 5935.43066 305.363312 32573
trials 1
trials 0
```
