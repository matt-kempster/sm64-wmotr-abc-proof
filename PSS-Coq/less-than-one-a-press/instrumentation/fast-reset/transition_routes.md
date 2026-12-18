# Movement changes on the 1184 and 1191 approaches

**The earlier inputs still matter.** None of the 11,328 tested changes reached the selected target or produced a logged T11 pair. Reusing a kick and changing the landing inputs did produce freefall at −336.950. Mario went too far west. The full controller route remains open.

These are [JP controller replays](transition_routes.py) with the ordinary window warp after a prepared castle approach. nim identified T11 and Kieran developed the reference recordings. No in-stage facing or speed was supplied. The [successful continuations](front1191.md#one-supplied-change) still require a supplied heading.

## What changes before the turn

Each trial replaces two to four consecutive controller polls with one of [24 input sequences](controller_transitions.py), then resumes the original inputs by sample. The [starting programs](../../docs/controller-studies.json) come from floor 982. For each program, try every starting sample from 3602 through the target plus one. Try inherited A first and A up separately. Score the named target only, then observe through 12 more updates or area exit. A trial starting after the target can reveal a later action or contact but cannot score a target match. Attempts can share identical controls.

| Original program | Target sample | Attempts per A history | Motion changed at target, held / up | Latest start that changed any motion |
| --- | ---: | ---: | ---: | ---: |
| Direct via 1184, row 14485 | 3674 | 1,776 | 143 / 143 | 3608 |
| Repeat approach via 1193, row 41481 | 3675 | 1,800 | 243 / 249 | 3613 |
| Via 1202 to 1191, row 588 | 3687 | 2,088 | 479 / 504 | 3626 |

Motion compares position, velocity components, signed speed, yaw, floor and ordered pushes on updates shared with the original. The table counts each attempt at most once per comparison. Flag changes alone do not count.

- **Direct** requires X 1221.522, Z −5667.026 and +316.587463. Test yaw −14032 through −14016. This includes the full working range and one extra yaw at the upper end.
- **Repeat** requires X 1520.191, Z −6062.248, −314.721741 and yaw −4832. Both position tests use radius 1 and speed tolerance 0.001.
- **Side** checks only yaw −7438 through −7328. This deliberately includes both the proposed positive 1191 exit and a later correction. A match would need separate wall, sign and position checks.

On direct at 3608 and repeat at 3613, just one of 24 attempts changes motion in each history. The (7, 0) neutral test enters first person at zero speed. With (8, 0), Mario continues decelerating at −382.587 and −376.722 respectively, facing zero. A useful change on those lines should begin by **3607 or 3612** in this test set. On side, all 24 changes starting on 3626 affect motion and none starting on 3627 do. These times depend on the incoming program and the sampled controls.

To inspect the threshold, load the corresponding [calculator](../../docs/wall-orders.md#searching-controller-inputs) movement check. Clear the position, speed and yaw filters. Set first scored update, last scored update and movement start to 27 for direct or 32 for repeat. Inspect the two neutral outcomes. Update 1 follows sample 3581.

## A second change after the kick

Keep inherited A. At the indicated sample press B with the listed X and Y = 0, keep that stick without B for one update, then center for one update. Resume the original inputs. For each landing, try all 24 changes starting on the landing update and each of the following five updates. Score horizontal velocity magnitude of at least 306 six updates after landing. This is a screening value, independent of the required direction and the exact T11 minimum.

| Original program | Kick sample and X | Landing | Scored sample | Reached velocity threshold |
| --- | --- | ---: | ---: | ---: |
| Direct | 3607, −120 | 3617 | 3623 | 17 / 144 |
| Repeat | 3609, +120 | 3619 | 3625 | 21 / 144 |
| Side | 3623, +120 | 3633 | 3639 | 21 / 144 |

None of the three unchanged kick continuations passed this test. **59 of 432** two-stage attempts did. None produced a T11 pair in the observed interval. On direct, for example, the kick begins at −382.400 but moves only 9.992 units on 3607 against 735. Early C-up on 3621 after the landing restores an actual 355.844 units of travel on 3623 at yaw zero.

## A freefall with both camera bits clear

Choose **After the kick · land on 3633**, then the **Sustained stick 120** match starting on 3637. Mario lands on 1790, remains centered through 3636 and walks with (120, 0) on 3637. He leaves by 697 on 3638 at −336.950, yaw +4096, with the request and first-person bits clear. On 3639 he pushes on 762 twice, moves 369.532 XZ units and retains −334.352. Continuing west brings him to X −8167 with speed zero on 3643.

The two **Freefall near 762** studies keep this prefix through 3638. On 3639 use no button, B or Z with each stick axis from −120 through 120 in steps of 40. On 3640 use no button with each axis in {−120, 0, 120}. Center afterwards. The two studies reuse the same 1,323 schedules.

- **Speed** finds 441 schedules at or above 306 horizontal velocity magnitude on 3643. In the top example, B with (−40, 120) then (0, 120) gives a dive. Backward air knockback shows +313.19 on 3643 with **zero XZ travel**. On 3644 forward speed is −16.
- **Actual travel** adds the requirement to move at least 306 units on 3643. Zero schedules satisfy both. The automatic pass adds 120 attempts on the first missed schedule and also finds zero. The speed-only pass uses a different parent because it has matches. Clearing the velocity requirement and testing displacement alone also gives zero of 1,323.

The [revised 3637–3638 walk](walk3637.md) reduces the westward component at takeoff from −128.945 to −50.463. With continued air steering Mario now retains −313.623 through 3651. The boundary still stops this trajectory on 3652.

## Reproduction

From the workspace root with the [guide variables](../../docs/guide.md), run the full sweep or use `--edges` for the two short windows per route.

```powershell
& $python -B "$pss/instrumentation/fast-reset/transition_routes.py" $movie
```

The [calculator build instructions](../../docs/wall-orders.md) reproduce the eight added studies. The first three cover eight selected starts apiece from the full sweep. Their counts overlap the table. The three landing studies and two freefall studies use separate follow-up inputs. These finite observations do not exclude other actions, longer input sequences or alternative approaches.
