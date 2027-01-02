# Repositioning before the east charge

**The player can move slowly along wall 768, start the charge from below four and leave with more than 400 speed.** This happens on the first descent, before breaking the box. Mario is already on rail 982. Getting back onto this rail after the box break is a separate open question.

## How to do it

Use the [pass recording](t11-rails-jp.md) with inherited A, following Kieran’s opening and the [east route](../instrumentation/east-charge/README.md) through sample 906. The first contact with floor 982 is on 905. On 907 center the stick and keep it centered through 1071. Mario bounces off 768 eight times, climbing a little way up the rail and returning to the wall each time.

| Sample | What happens | X | Signed speed |
|---|---|---:|---:|
| 916 | First contact with 768 on his stomach | −5766.316 | −37.503 |
| 967 | Second contact | −5750.187 | −23.297 |
| 1071 | First restoration of the stored slide speed to four | −5782.677 | −4.278 |
| 1073 | Farthest west after steering starts | −5782.912 | +1.668 |
| 1161 | Last low-speed reflection | −5742.121 | −3.847 |
| 1168 | Slips off the east edge into freefall | −5741.999 | −3.846 |
| 1169 | Lands on 982 | −5742.003 | −4.996 |
| 1392 | Exceeds the speed of the original first departure | −5741.994 | −43.036 |
| 3234 | Passes 290 in magnitude | −5741.995 | −290.045 |
| 3554 | Passes 333 | −5741.994 | −333.150 |
| 4050 | Passes 400 | −5741.987 | −400.053 |
| 4056 | Last departure of this run | −5741.997 | −400.863 |
| 4057 | With (−8, −128), clears the wall | −5742.165 | −400.013 |

From 1072 use the [raw sticks](../instrumentation/fast-reset/wall_charge.csv). Initially aim for +0.8 in X. As the gap closes, reduce the target to 8% of the remaining distance plus 0.012, aiming just beyond the edge at X −5741.990. The stick adjusts the stored velocity before gravity, drag and any reflection. From 1073 to 1168 Mario gains **40.912598** units eastward. All 15 contacts from 1071 through 1161 leave stored slide speed four. Together with seven earlier bounces that gives 22 contacts before takeoff. This is a series of short trips away from the wall and back. The [map’s single-angle rhythm](wall-climb-map.md) remains a separate idea.

On 1168 the stick (12, −80) gives freefall at Y −3925.243164, Z −1828, facing −32727 and slide yaw 41. The original launch on 916 shares those four numbers. The original X is −5741.994629 and the new X is −5741.999023. The new run starts at a much lower speed. It alternates one air movement inward and one ground movement outward for **1,444 returns**. Steering in the air aims just inside the edge, steering on the ground aims just outside it. Full-strength sticks near the desired direction keep the loss small.

On 4056 the new X is −5741.996582, Y −3925.243164, Z −1828, facing −32768. The [old release](wall-carry.md) on 3584 has X −5741.987793 and the same Y, Z and facing. The new line reaches this point 472 updates later and is 0.257233 slower in magnitude. With (−8, −128) on 4057 the new line moves 400.013 along Z in a single update.

## What survives the charge?

Compare the two touches on Z −1828. From sample 1071 to 1168 the net change is **+40.678223 X** and **+0.044189 Y**. That sets up the charge, but does not move the charging edge. The [column calculation](charge-strip.md) explains why. At this height with ordinary one-update returns to 982, only the last unit of support is high enough. The releases are just 0.008789 X apart. A delayed landing can break this restriction.

Copying the old inputs after release gets two pushes on 695 and zero speed on 4071. Instead hold (−21, −128) on samples 4057–4070, then use the original inputs from sample 3599 onward. The first freefall movement retains −400.002197. The **695 and 780** pushes on 4071 leave −387.947876. After the turnaround the reported walls from 4100 are 770 → 779 → 770 → 1130 → 1140 → 997 → 1196 → 1030 → 1192.

The two closest visits to the T11 reference (919, −5600) illustrate the tradeoff. Distances compare completed controller updates in X and Z.

| Line | Sample | X, Y, Z | Speed | Facing | Action | Distance |
|---|---:|---|---:|---:|---|---:|
| [Original](wall-carry.md) | 3714 | 933.444, −2368.881, −5588.695 | +272.949 | −12126 | Freefall | 18.342 |
| Reposition first | 4164 | 1029.040, −2371.135, −5660.698 | +294.613 | −2512 | Decelerating on 1511 | 125.671 |

On 4165 Mario gets pushed by 1037 and 1042, still grounded on 1510. No box or star event occurs through 4220. This is a faster pass in the wrong direction and action. It does not establish a route to nim’s T11.

The calculator tried 30 pairs of stick X values, first −18 through −22 for 4057–4067, then −15 to −30 in steps of three through 4070. Stick Y stays at −128 and A stays held. Only (−21, −21) and (−20, −24) came within 300 of T11 over 4100–4220. The latter missed by 125.673. This grid leaves other air steering and later turnaround inputs open.

## Reproduce

Run [wall_charge.py](../instrumentation/fast-reset/wall_charge.py) with the same local records as [wall_carry.py](wall-carry.md). It checks the existing window-warp observations through 906, the complete pad stream through 4056 by digest and all the new contacts from the raw sticks. Each two-byte pair in the CSV gives signed stick X then Y. The only button throughout this suffix is inherited A. The JP Wafel calculator starts from the level menu and ordinary stage spawn. No game states are set or loaded.

```powershell
& '../../SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe' -B instrumentation/fast-reset/wall_charge.py
```

Add `--grid` for all 30 histories. For the closest line, `--export` writes the full controller stream to the local replay folder as `near-film/wall-charge-pads.csv`. From the workspace’s `build/pss-tyler` directory, the existing JP Mupen helper takes `bash near-film/play.sh wall-charge check-wall-charge 4645 4645 320x240`. It stops at the requested frame. Run the Python checker with `--check` against the completed replay. All 4,187 controlled updates from 34 to 4220 agreed in action, signed speed, X, Y, Z, floor height and facing. The five extra neutral A-only polls are padding after the comparison. Wall IDs and slide yaw come from the JP calculator.
