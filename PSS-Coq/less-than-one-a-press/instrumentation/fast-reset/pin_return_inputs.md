# Can the floor 982 return start braking at Rory's pin?

**The camera route has the speed, but it reaches the corner from the wrong side.** On 3706 Mario is already past the target Z of −2786.16, at Z −2996.143. He is traveling toward increasing Z. On 3707 his horizontal velocity is (−212.595, +185.099). The lower-speed diagonal braking example needs both components negative. By 3708 he has fallen off the road. His camera request and first-person input clear on 3709.

I used the [camera replay](rory-access.md) from Kieran's opening with the standard castle setup and ordinary PSS window warp. Every branch starts by replaying controller inputs within the level. I tested inherited A first, then A up throughout the level, checking for new presses. Counts below are **per A history**. Both histories gave the same key results.

The camera path in [rory_access.py](rory_access.py) uses (−31, 53) on 3627. The instructions give (0, −120). I replayed both. Position, velocity, facing, speed, floor, pushes, action and the two indicators matched through 3714. Either one gives +281.883850 in deceleration, yaw −8901, at (1479.983, −2786.155) on floor 1541. The one adjacent 894 → 1050 pair in the update log does not establish sustained contact.

## When can the player still steer?

I applied each of the [30 movement alternatives](controller_transitions.py) starting on every update from 3620 through 3709. After each short sequence I resumed the original inputs through 3714 or level exit. This tests early changes far enough to see the approach.

| Start | Trials | What changed through 3708 |
| --- | ---: | --- |
| 3620–3625 | 180 | Motion and action changed in 177. Nine entered braking. |
| 3626 | 30 | All changed motion and action. Five entered braking. |
| 3627–3707 | 2,430 | Identical motion, action, camera request and first-person input. All reached the same corner and fell off. |
| 3708–3709 | 60 | No motion change through the drop. 57 affected motion later. |

None of these 2,700 trials entered positive-speed braking. The closest route that changed motion before the pin came within **23.30 units** on 3697. It used C-up with (−34, −128) on 3626, held that stick without C-up on 3627, used (−120, 0) on 3628 and centered. Mario reached floor 1541 in deceleration at −291.884, moving (−112.939, +269.149). He pushed against 1050 six times and fell on 3698. Getting this close still leaves the wrong travel direction. Distances here use the rounded pin reference (1480, −2786.16).

## Could simultaneous buttons undo the camera request?

For each A history I also tried all 256 combinations of B, Z, L, R and the four C buttons at each sample from 3627 through 3707. For each mask I tried (0, 0), (8, 0), (−47, −116) and (100, 3), then centered on the next poll. Across **82,944 trials**, motion and action matched the replay and both indicators stayed set on the two observed updates. This checks short responses only. It does not test all stick choices, long button combinations or delayed changes after the second poll.

## Can Z and C-up start the brake earlier?

I tried all 65,536 signed-byte stick pairs with Z and C-up on 3626 and centered on 3627. **53,422** ended 3627 braking, all with speed at or below −281.5. Their 147 distinct facing angles ranged from −6656 to −5634. Keeping the stick centered until each brake ended, none reached +281.5 or either floor 1220 or 1541 during the brake. The closest was still 9,168.11 units away. Stick (−23, −67) reached (−5895.257, 2659.924) on 1417 at −351.536 on 3631.

These are controller tests for a fixed approach. A different approach, or another input during the early brake, remains open. No complete pickup or general impossibility result follows.

## Reproduce

From the workspace root with the project's JP Wafel Python runtime, run

```sh
python -B reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset/pin_return_inputs.py build/pss-tyler/into1044/fast44.m64 --menu --buttons --braking
```

Leave off the switches to check just the camera replay and the two follow-up sticks.
