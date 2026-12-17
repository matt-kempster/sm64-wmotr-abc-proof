# When can Mario regain control after the rear turn?

**Unrestricted persistence is false.** From the −376.783966 departure, Mario can regain stick control with over 300 speed remaining. On the ordinary fast return this first happens on 3689, **52 updates after the first turn on 1135**. He is already east of nim's T11 and moving away. Clearing the request while keeping the fast line **before** that turn remains open.

nim found T11. Kieran made the reference movies. These are JP Wafel controller replays from the prepared castle approach, window warp, ordinary PSS spawn and [floor 982 charge](../east-charge/README.md). Except where marked, the branches work with A up throughout and with A held from before entry. No new A press or in-stage state edits are used. The Rocq results below concern both JP and US.

**[Grounded alternatives](#grounded-steering-after-the-982-charge)** on a different rear departure allow a steerable update at −354.738495 or a moving punch with both bits off at −347.983856. Each loses the extra speed shortly afterward.

**[Jump kick and landing](other-actions.md)** with inherited A give another choice before entering the fast deceleration. B and C-up together on 3608 set the request while starting a jump kick. The next poll clears the request at −382.082 and leaves the first-person input off. Three centered landing updates preserve speed and Mario resumes walking at −373.331 with a new C-up tap. A different approach allows walking at −355.717 with both bits still off. These cases change the action before the lock begins.

## Two different bits

The camera remembers the C-up request in `gCameraMovementFlags & 0x2000`. Mario clears his input word and [rebuilds it at each poll](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario.c#L1373-L1392). The request can then give him `INPUT_FIRST_PERSON` (0x10). That input bit makes [deceleration skip the normal action choices](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L1072-L1100). This can happen in slide camera mode 9, even though Mario never entered the stationary first-person action.

[Objects update before the camera](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/level_update.c#L980-L985). On 3607, the slide camera sets the request after Mario's poll. At the end of the update the request is on and the input bit is off. The check that matters to movement is the one inside Mario's update.

## Grounded steering after the 982 charge

**A one-update delay in C-up gives a steerable slide above 350 speed.** The request and first-person input can both be on during that steering update. They can also both be off while the stick has no effect. The deciding factor is which action handles the input. This changes the departure before Mario settles into deceleration. An exit from the uninterrupted −376.783966 return before 1135 remains open.

The [JP controller comparisons](grounded.py) follow the same floor 982 buildup and the [fast44 inputs](../air-1044/starts.py) through 3625. Mario is walking at −363.983856 there. Only the part from this checkpoint through the tests below is required to remain grounded. These are different prefixes from the 3607 sidestep below. Sample numbers count from PSS entry. Stick pairs are raw X and Y. Unless specified, keep A up throughout or hold A continuously from before entry. Add no other buttons.

### One update of steering

Use (−34, −128) on both 3626 and 3627. Tap C-up on just one of those two samples. On 3628 compare (−120, 0) with (120, 0), then center on 3629. For **both timings**, Mario reads 0x19 on 3628, or 0x99 with inherited A. These mean nonzero analog, above slide and first person, with the extra A-down bit in the second case.

| C-up tap | Action going into 3628 | Result with left stick | Result with right stick | On 3629 |
| --- | --- | --- | --- | --- |
| 3626 | Decelerating | −360.883850, yaw −5503 | Identical motion | Both bits on |
| 3627 | Walking | Butt slide at −354.738495, yaw −7039 | Butt slide at −352.850433, yaw −6036 | Both bits off, speed magnitude below 98 |

The delayed pair ends 3628 about 35 units apart in XZ. [Walking checks for a slide first](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L777-L789). [Deceleration](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L1072-L1100) skips that choice with first person set. The [geometry check](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario.c#L1335-L1342) supplies `INPUT_ABOVE_SLIDE` (0x08) with a floor, a slippery surface and Y above water level minus 40. On slide terrain this suffices for [the slide decision](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L467-L477).

[All 65,536 stick pairs](slide-edge.py) tried on 3628 for each A history gave grounded butt slide on 778. Speed ranged from −361.013123 to −346.572479, facing from −7039 to −6036. Every endpoint was at least 386.986572 inside the outer edges of the 778/782 strip (X −6869 to −5845 and Z 3251 to 4067). The next **neutral** update always ended on 782 at −97.275932 to −97.220520 with both bits off. The [slide code](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L198-L216) copies this update's velocity before reducing the stored slide vector to magnitude 100 for the next update. This is the cost of staying on that strip. The sweep fixes the earlier prefix, excludes extra buttons and fixes 3629.

### A grounded way to clear the request

With **A up**, press **B and C-up together** on 3626 at (−34, −128). Use (0, −120) without buttons on 3627. Mario stays in moving punch. The camera request goes from on to off while the first-person input stays off. Speed is still **−347.983856**. All 392 tested stick and button combinations on 3627 produced identical motion. With neutral input on 3628 and 3629 Mario enters butt slide at −340.249207 and slows to −97.226830. Varying the two sticks independently over a 7 by 7 grid each gave at most 99.233162 speed magnitude at 3629 in 2,401 trials. With A held the initial punch attempt gives a jump kick, outside this grounded case.

**Braking gives a different opening.** Press Z and C-up together on 3626 at (−35, −104), then center on 3627. Test the same left and right sticks on 3628. Without B both give −354.399872 and identical movement. A fresh B press gives butt slide at −347.203613 or −345.873383 with facing −6654 or −5649. Both bits are on, then both clear on the neutral 3629 below 98 speed magnitude. This works under both A histories. The [braking handler](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L1037-L1052) still tests B after the speed check. [Moving punch](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L840-L849) checks for a slide before the held-A jump kick.

### The independent neutral input

[Walking has two tests that can start braking](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L777-L803). One is first person. The other is `INPUT_UNKNOWN_5` (0x20), set when neither nonzero analog nor a new A press is present. Inherited A sets A-down (0x80), which leaves this test unchanged. With no new A press, positive intended magnitude supplies the [analog bit](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario.c#L1293-L1308) that prevents 0x20 from returning.

On the same 3625 prefix with **no C-up**, (7, 0) on 3626 gives standing against the wall at zero speed. (8, 0) keeps Mario walking at −362.883850. Both camera-related bits are off in both cases. Switching to (−34, −128) on 3627 clears 0x20 on the stopped branch but gives only +6, compared with −361.783844 on the moving branch. This pair works with A up and with inherited A.

### Matched gameplay at sample 3626

Both JP Mupen64Plus recordings use level select to start PSS and keep A released. After entry the runs use only controller inputs. Replay the A-up `fast44` prefix through 3625, use (7, 0) or (8, 0) without buttons on 3626, then hold (−34, −128) without buttons through 3710. The single differing input tests whether Mario retains the [speed already built on 982](../east-charge/README.md).

| Completed sample | (7, 0) branch | (8, 0) branch |
| ---: | --- | --- |
| 3625 | Walking, 0x20 off, −363.983856 | Same |
| 3626 | Standing against wall, 0x20 on, 0 | Walking, 0x20 off, −362.883850 |
| 3627 | Walking, 0x20 off, +6 | Walking, 0x20 off, −361.783844 |
| 3628 | Walking, +6 | Butt slide, −360.859558 |
| 3629 | Walking, +6 | Butt slide, −95.303726 |

In each recording, speed, position, floor height, action and facing matched the JP Wafel replay on all 3,676 completed samples from 35 through 3710. The first differing game image was render 4050, corresponding to sample 3626. The flag display uses the synchronized Wafel input word, masked with 0x20. This comparison checks the replay timing and movement. The Rocq result for the input test is unchanged.

The local comparison file `build/pss-tyler/flag-3626/PSS-3626-comparison.mp4` shows sample 3626 at 11.8 seconds. In the same directory, `PSS-3626-run.mp4` follows the (8, 0) branch in real time from sample 35 through 3710. The charge peaks at −401.120728 on 3584. `PSS-3626-inputs.csv` lists the paired controls, input word, neutral bit, speed and action. The recordings and input table remain local.

### Independent tunnel check

In the [upper tunnel replay](../../braking-speed/access-868/grounded.py) follow the braking inputs through 247. B with (−100, 0) or (100, 0) on 248 produces two different butt slides at +117.223969 and +115.425850 while both bits are on. Both bits clear on 249. A fresh C-up on 249 restores only the request after Mario moves. Holding it through 250 leaves both bits off again. In a separate continuation of the original inputs through 272, a wall gives backward ground knockback at −131.736053 on 273. Both bits clear on 274 at −32.805939, with identical movement for the centered stick and the two side inputs. Both tests work with either A history.

**[Follow-up at the wall and the bend](slide-corner.md).** Moving the approach earlier reaches the west wall on 778. Delaying B while braking reaches 1129/1136 above 320 speed, with a closest pre-push miss of 8.608 units in the revised approach. Neither prefix gives a high-speed airborne exit.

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

[CameraRequest.v](../../proofs/CameraRequest.v) extracts signed-short mask operations and zero stores from individual generated functions. An independent [pipeline check](../../pipeline/check-camera-writes.py) compares the function lists against the printed Clight in the PSS units and every shared unit listed in the PSS Makefile. It finds 66 direct writes in 27 functions per version. All are in the camera, level update, Mario and cutscene action units. This coverage comparison is a mechanical source check outside Rocq.

* **History of writes.** For the 55 sites in the first 20 functions, an initially set request survives any finite sequence of their operations, in any order, for arbitrary other flag bits. Three more sites in the seven remaining functions preserve it. Eight clear it. The proof `prefixes` characterizes uninterrupted persistence over all the classified edits. The bit is set after every prefix exactly when no clearing operation occurs. A later reassertion cannot repair an earlier loss for this property.
* **Input poll.** [FlagPoll.v](../../proofs/FlagPoll.v) uses CompCert's Clight execution semantics on the actual generated request clause in both editions. With the request present, action bit 26 determines the outcome for **every** action word and raw input word. An eligible action such as deceleration ORs 0x10 into Mario's input and preserves the request. An ineligible action such as freefall clears the request and leaves the incoming input unchanged. The earlier input rebuild explains why that bit starts clear in the freefall replay. With the request absent the clause leaves memory unchanged.
* **Movement guard.** If the input reaches the deceleration guard unchanged or with any additional bits ORed in, the [guard execution](../../proofs/FastReset.v) skips the ordinary action choices and reaches the speed call. The connection uses the actual post-poll field load. These local executions require the specified Mario pointer, field layout, separate blocks and successful memory accesses. The proof does not execute intervening functions or the speed call.

* **Reset and rebuild.** [GroundFlags.v](../../proofs/GroundFlags.v) executes the input reset for arbitrary old input and checks the direct OR masks in the button, joystick and geometry helpers and the remaining input code. Given any sequence of the listed pre-poll masks from zero, the request clause and any sequence of the listed later input masks, both output bits equal **incoming request AND action bit 26**. This concerns the camera word immediately after the clause and the resulting input word, before later camera logic. The proof also recognizes the fresh C-up test and request setter in the generated slide camera and proves the effect of that mask.
* **Neutral input.** [InputNeutral.v](../../proofs/InputNeutral.v) executes the next clause. None of the earlier listed masks, including 0x10, can set bit 5 from zero. The clause sets it precisely when bits 0 and 1 are both absent on that rebuilt word, preserving bit 4. The generated walking code has separate braking tests for bits 4 and 5. The proof checks the two test sites syntactically. The raw stick boundary in the replay is empirical.
* **Action order.** [GroundChoice.v](../../proofs/GroundChoice.v) proves that the four listed ineligible actions below leave both bits off at the poll. With bit 3 set and terrain masked to 6, it steps through `should_begin_sliding` to the `return 1` statement for any loaded speed. It checks where the calls occur and steps from that result to the slide setter in walking and moving punch. During braking, first person skips the common exits. Given a still-moving result from the speed call and the B-pressed bit, the next check reaches the moving-punch setter. These executions stop before the setters. They assume the stated field reads, temporaries, memory layout and access conditions. They do not execute the intervening calls, determine the concrete slide action, integrate movement or prove the controller reaches these states.

| Action at Mario's poll | Effect of an incoming request |
| --- | --- |
| Walking, braking, decelerating, crouch slide, braking stop, idle | Keeps request and sets first-person input |
| Butt slide, stomach slide, moving punch, backward ground knockback | Clears request and leaves first-person input off |

The action property `ACT_FLAG_ALLOW_FIRST_PERSON` belongs to the action word. Changing action selects a new set of properties. Crouch slide and butt slide give different results. Changing action **during** movement can leave the old input visible through that sample.

**Other camera exits from source review.** In [slide mode](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/camera.c#L2533-L2543), a fresh C-up press can put the request back after Mario has cleared it. Releasing the button does not itself clear the request. In [actual C-up mode](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/camera.c#L2752-L2795), zooming in returns before the exit test. Once that ends, a fresh B, C-down, C-left or C-right press can call [the exit routine](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/camera.c#L2589-L2667) without pressing A. It needs a pending request with no exit already in progress. Returning to slide mode clears the request immediately. Some other modes defer clearing until the outgoing transition finishes. [Leaving the stationary first-person action](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario.c#L718-L728) has another clear. These source paths have no demonstrated fast mode-6 entry at the rear turn.

The direct camera writes classified by the existing proof include these clearing sites.

| Function containing a clearing site | Sites per edition |
| --- | ---: |
| `exit_c_up` | 1 |
| `mode_c_up_camera` | 1 |
| `reset_camera` | 2 |
| `cutscene_intro_peach_start_to_pipe_spline` | 1 |
| `update_mario_sound_and_camera` | 1 |
| `update_mario_inputs` | 1 |
| `intro_cutscene_set_mario_to_idle` | 1 |

### The intro cutscene clear

The earlier three-unit inventory omitted the [transition to idle](../../../../../reference-sm64-decomp/src/game/mario_actions_cutscene.c#L1764-L1769). The expanded [CameraRequest](../../proofs/CameraRequest.v) groups this direct write separately. The previous preservation result for 55 writes still holds. The full inventory now classifies 58 preserving writes and eight clears in each edition. A regression test removing the new function from the proof list in memory makes the coverage check reject each edition.

[FlagPoll](../../proofs/FlagPoll.v) checks the generated JP and US switch sites. The action group mask is 0x1C0. Deceleration (0x0400044A) selects moving group 0x40. The opening cutscene (0x04001301) selects cutscene group 0x100. The intro handler has the call to this routine at action argument 6. The generated routine tests `gCamera->cutscene == 0`, clears 0x2000 and requests idle when that test succeeds. It also calls the floor-stop helper after the conditional.

The CompCert proof evaluates the guard given the loaded byte and executes the skip branch for a nonzero byte. With the camera flag symbol, signed-short load and writable access, it executes the clearing store and proves that the reloaded bit 13 is zero. The result agrees with the mask used by the history proof. It stops before executing the action setter. The switch and call checks establish code structure. They do not establish a complete execution from the warp. Having a zero camera cutscene byte during ordinary slide play alone does not invoke this handler.

**Remaining proof obligation.** For the moving 3614 crossing through the poll before first contact with 1135, show that every allowed controller history stays on the eligible action path, avoids the clearing sites, and carries the polled field to the guard. Include pauses and camera transitions. The write model does not by itself prove that every intervening store is covered, that no indirect or other translation-unit write intervenes, or that a geometric event cannot change the action. A full gameplay proof must justify which of the eight clearing sites are reachable during the interval, including any change of action before dispatch. The [early freefall study](early-ground.md) now bounds the drop on the ordinary road and checks the corner at 1136. A departure from that road with a useful heading remains open.

## Reproduction

Use the [guide's PowerShell variables](../../docs/guide.md) and the local movie. For the two 982 grounded scripts the checked run used `'build/pss-tyler/into1044/fast44.m64'` for the first 3584 inputs. The scripts save and reload controller prefixes to repeat trials.

```powershell
$study = "$pss/instrumentation/fast-reset"
& $python -B "$study/flags.py" $movie --sweep
& $python -B "$study/moving_flags.py" $movie
$groundMovie = 'build/pss-tyler/into1044/fast44.m64'
& $python -B "$study/grounded.py" $groundMovie --sweep
& $python -B "$study/slide-edge.py" $groundMovie
& $python -B "$pss/braking-speed/access-868/grounded.py"
```

Run the [full project audit](../../docs/guide.md#checking-the-speed-proof) in Ubuntu. The flag and action modules feed [pss_speed_boundary](../../proofs/MainTheorem.v). The 39-module audit passes with six allowed foundations. The replay observations and absence of a known controller-only pickup remain separate from the formal results.
