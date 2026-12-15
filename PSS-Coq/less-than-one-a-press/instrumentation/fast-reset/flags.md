# When can Mario regain control after the rear turn?

**Unrestricted persistence is false.** From the −376.783966 departure, Mario can regain stick control with over 300 speed remaining. On the ordinary fast return this first happens on 3689, **52 updates after the first turn on 1135**. He is already east of nim's T11 and moving away. Clearing the request while keeping the fast line **before** that turn remains open.

nim found T11. Kieran made the reference movies. These are JP Wafel controller replays from the prepared castle approach, window warp, ordinary PSS spawn and [floor 982 charge](../east-charge/README.md). Each branch works with A up throughout and with A held from before entry. No new A press or in-stage state edits are used. The Rocq results below concern both JP and US.

## Two different bits

The camera remembers the C-up request in `gCameraMovementFlags & 0x2000`. Mario clears his input word and [rebuilds it at each poll](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario.c#L1373-L1392). The request can then give him `INPUT_FIRST_PERSON` (0x10). That input bit makes [deceleration skip the normal action choices](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L1072-L1100). This can happen in slide camera mode 9, even though Mario never entered the stationary first-person action.

[Objects update before the camera](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/level_update.c#L980-L985). On 3607, the slide camera sets the request after Mario's poll. At the end of the update the request is on and the input bit is off. The check that matters to movement is the one inside Mario's update.

## Three ways to observe a loss

Use the [fast44 prefix](../air-1044/starts.py) from 3585 through 3606. The table gives states at the **end** of each numbered sample. Center the stick and release the extra buttons wherever the instructions omit an input.

| Route and controller input | First loss | What happens to speed |
| --- | --- | --- |
| C-up with (−128, −128) on 3607, center on 3608, B on 3623 | Request off on 3623, input bit off on 3624 | Zero since 3608. Mario never makes the fast crossing. |
| Same 3607, use (0, −120) on 3608 and center thereafter | Both off on 3689 | Cross at −376.783966 on 3614, turn on 1135 on 3637, enter freefall at +302.783966 on 3688, then +301.433960 on 3689. |
| C-up with (11, −39) on 3607, use (0, −120) on 3608, B on 3782 | Request off on 3782, input bit off on 3783 | Same fast crossing. Turn on 1139 on 3638. Speed falls from +225.783966 on 3765 to zero at Z 6475 on 3766. First person starts on 3767. |

On the stopped branch, Mario enters [first person](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_stationary.c#L1055-L1067) in mode 6. [Single-button tests](flags.py) used both 3607 sticks, both A histories and one press of each of B, C-down, C-left, C-right, C-up, Z or R on each sample 3608–3625. Across these 504 trials the first four buttons each worked on 3623, 3624 and 3625. None of the earlier pulses cleared the request through the observation window ending at 3637. Exiting brings Mario back to idle in mode 9.

[Moving replays](moving_flags.py) used the same 371 distinct 3607 position, facing and camera-yaw groups as the [sidestep study](README.md#how-to-reproduce-the-different-turn). They fixed the 3608 stick and centered thereafter. Per A history, 44 representatives stopped at the mouth. **All 295 representatives on 1135** first lost both bits on 3689. We replayed **all 242 raw sticks in the 32 groups on 1139**. With neutral input they kept both bits through 4010, including after stopping. The B branch in the table worked on every one. Grouping does not establish equivalence under arbitrary later input.

## Can the freefall help?

On the ordinary line Mario ends 3688 at (2303.504150, −1942.605347, −2731.631104), yaw 7978. Both bits are still set because the poll ran during deceleration. On 3689 the poll runs in freefall, which disallows first person. With no new button edge, every one of the 65,536 raw sticks tested under each A history cleared both bits and kept yaw 7978.

| Quantity on 3689 | Minimum | Maximum |
| --- | ---: | ---: |
| Forward speed | +299.933960 | +302.933960 |
| X velocity | +201.224274 | +215.815170 |
| Z velocity | +210.672073 | +224.675858 |

Stick (−10, 87) reached the observed maximum. All sticks moved away from the [direct launch](../contact-306/README.md) near X 993, Z −5614 on both axes. From center, B dives at +46.650002 and Z ground pounds with zero forward speed. Pressing C-up on 3689 restores the **request** by the end of that update. For sticks (0, 0), (0, 127) and (0, −120) the input bit stayed off and position, velocity and facing matched the corresponding trials without C-up. Both bits were off after the following neutral update.

Holding (0, 127) from 3689 gives +302.931793 immediately and +306.194519 on 3711. Mario is then airborne at X 7145.225586, Z 2330.193115. The [306.045898 ground result](../../docs/t11-facing.md) has position, direction and action requirements. There was no shared 903 and 1034 contact through 3716 on this continuation.

## What Rocq proves

[CameraRequest.v](../../proofs/CameraRequest.v) extracts signed-short mask operations and zero stores from individual generated functions. An independent [pipeline check](../../pipeline/check-camera-writes.py) compares the function lists against the printed Clight in the camera, level update and Mario translation units. It finds 65 direct writes in 26 functions per version. This coverage comparison is a mechanical source check outside Rocq.

* **History of writes.** For the 55 sites in the first 20 functions, an initially set request survives any finite sequence of their operations, in any order, for arbitrary other flag bits. Three more sites in the six remaining functions preserve it. Seven clear it. The proof `prefixes` characterizes uninterrupted persistence over all the classified edits. The bit is set after every prefix exactly when no clearing operation occurs. A later reassertion cannot repair an earlier loss for this property.
* **Input poll.** [FlagPoll.v](../../proofs/FlagPoll.v) uses CompCert's Clight execution semantics on the actual generated request clause in both editions. With the request present, action bit 26 determines the outcome for **every** action word and raw input word. An eligible action such as deceleration ORs 0x10 into Mario's input and preserves the request. An ineligible action such as freefall clears the request and leaves the incoming input unchanged. The earlier input rebuild explains why that bit starts clear in the freefall replay. With the request absent the clause leaves memory unchanged.
* **Movement guard.** If the input reaches the deceleration guard unchanged or with any additional bits ORed in, the [guard execution](../../proofs/FastReset.v) skips the ordinary action choices and reaches the speed call. The connection uses the actual post-poll field load. These local executions require the specified Mario pointer, field layout, separate blocks and successful memory accesses. The proof does not execute intervening functions or the speed call.

| Function containing a clearing site | Sites per edition |
| --- | ---: |
| `exit_c_up` | 1 |
| `mode_c_up_camera` | 1 |
| `reset_camera` | 2 |
| `cutscene_intro_peach_start_to_pipe_spline` | 1 |
| `update_mario_sound_and_camera` | 1 |
| `update_mario_inputs` | 1 |

**Remaining proof obligation.** For the moving 3614 crossing through the poll before first contact with 1135, show that every allowed controller history stays on the eligible action path, avoids the clearing sites, and carries the polled field to the guard. Include pauses and camera transitions. The write model does not by itself prove that every intervening store is covered, that no indirect or other translation-unit write intervenes, or that a geometric event cannot change the action. For example, a [separate intro routine](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_cutscene.c#L1764-L1769) also clears the request. A full gameplay proof must justify excluding such paths. The [early freefall study](early-ground.md) now bounds the drop on the ordinary road and checks the corner at 1136. A departure from that road with a useful heading remains open.

## Reproduction

Use the [guide's PowerShell variables](../../docs/guide.md) and the local movie. The scripts save and reload controller prefixes to repeat trials.

```powershell
$study = "$pss/instrumentation/fast-reset"
& $python -B "$study/flags.py" $movie --sweep
& $python -B "$study/moving_flags.py" $movie
```

Run the [full project audit](../../docs/guide.md#checking-the-speed-proof) in Ubuntu. Both modules feed [pss_speed_boundary](../../proofs/MainTheorem.v). The 30-module audit passes with six allowed foundations. The replay observations and absence of a known controller-only pickup remain separate from the formal results.
