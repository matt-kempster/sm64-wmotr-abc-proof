# Can Mario interrupt the uphill stomach slide?

**For the ordinary return beside the rails, changing buttons, waiting out the timer, slowing down and hitting the wall all leave Mario in the slide.** The useful action change here would be a fresh, fast slide or a transition to freefall. The missing step is still getting Mario off the road or changing what happens *before* the ordinary slide runs.

This is a local result for the [rail search](belly-rail.md). The west record is Y −3906.934082, a gain of 680.065918 above the finish-room floor at Y −4587. East is Y −3940.995850, a gain of 646.004150. The universal upper bound, exact maximum climb and minimum climb for a successful return are open. These climbs have yet to collect the exposed star.

## Why waiting five updates and pressing B fails

Take the east climb. Kieran’s opening breaks the box at sample 4245. The child star is present from 4254. Jump kick at 4448, land at 4458 and start sliding on Mario’s stomach at 4459. The slide timer starts at zero. After the first five sliding updates it reads five. From 4464 onward the game can consider a rollout. It first checks whether the **above-slide** input flag is clear. Every sampled sliding update on this path ends with that flag set. The condition comes from the slippery road under Mario. A fresh B press can be present in the input word at the same time.

The wall can change Mario’s direction. On a slippery surface a hit with a recorded wall reflects the slide velocity. Slowing below four is also insufficient because the low-speed stop first requires a nonslope. A real departure from the floor still selects freefall. That distinction matters because freefall can check for a ledge.

## What Rocq checked

All three theorems use generated JP and US Clight and are in [the PSS main theorem](../proofs/MainTheorem.v). They distinguish execution of a specific part of the code from checks of the shape of that code.

1. **Before the slide.** [BellyContact](../proofs/BellyContact.v) executes the object-loop guard for stomach slide and an empty collision mask. It executes the kick detector's body with the punch, kick and trip flags clear. Both paths leave memory unchanged. The detector call precedes the assignment that clears those flags. Rocq evaluates its right-hand side for every old flags word and proves the new mask is zero. Skipping its wall probe requires those flags to be clear *before* the call. A yellow coin sits at (−6290, −3937, −2545) in the search region. A separate syntax check of the coin handler limits direct writes to the coin count, healing counter and object status. Its only allowed call is the star-spawn helper. The check does not execute that helper.
2. **Moving-action cancellations.** [BellyCancels](../proofs/BellyCancels.v) executes the whole common cancellation test with stomach slide selected, Mario at or above water level minus 100, health at least 256, and the stomped and squished bits clear. It returns zero and leaves memory unchanged. The dispatch order and the ordinary surface type 0 branch clearing quicksand are syntax checks.
3. **Timer and floor.** [BellyInterrupt](../proofs/BellyInterrupt.v) checks the ordinary terrain group and actual binary32 normal on every one of the 29 return-road faces in both meshes. Given the area, slide terrain value 6, floor and normal reads, both floor tests execute to true. The dry geometry poll sets bit 8 for a slippery floor at Y strictly above water level minus 40. The poll pattern checks the water threshold, slippery call and OR with 8. Identifying Y on the other side of the comparison comes from reading the source. Given that bit at handler entry, the timer proof works for every timer and all other input bits. At five the button check short-circuits. Otherwise the timer advances. The action, facing, forward speed and stored slide components survive this prefix.
4. **Stopping and reflecting.** The generated speed calculation initializes the stop flag to zero. The check covers all temporary destinations up to the slope test. Given the slope result and zero flag, execution skips the squared-speed comparison and returns zero. Back in the handler the stop action is skipped. Given a slippery result in the wall case, a Clight step skips the bonk. Reflection then requires a non-null wall. The ground and reflection branches have checked direct write targets and helper names. The left-ground case forwards the air action, freefall on an unladen stomach slide.

The execution proofs use the stated local memory layouts, field reads and call results. They do not link all helper bodies, prove the absence of other interactions along arbitrary controller histories or execute a complete frame. In particular a new support, a fall, a different starting action or a prior interaction can change which branch applies. The [eight-update geometry calculation](belly-rail.md) is separate from these theorems.

## Controller checks from the JP window warp

[The JP calculator](../instrumentation/fast-reset/belly_poll.py) holds inherited A and restores only checkpoints reached by the same controller histories. No in-course position, velocity, button history or action is supplied. These are calculator runs. The logged action at dispatch and the fields observed after the update are separate measurements.

| Controller history | Last attack flag at end of update | First stomach slide | Last sample | Sliding updates |
| --- | ---: | ---: | ---: | ---: |
| West 183 | 4486 | 4489 | 7111 | 2,623 |
| West 204 | 4493 | 4496 | 7099 | 2,604 |
| East original stomach | 4456 | 4459 | 6709 | 2,251 |
| East transfer at 6302 | 4456 | 4459 | 6709 | 2,251 |

At each of these 9,729 updates, keep the recorded stick and try the seven nonempty combinations of B, Z and C-up for **one update**. Restore the unmodified continuation after each test. All **68,103 comparisons** match the original action dispatch sequence and measured movement, including camera yaw and the sequence of recorded wall contacts. The first poll on each path runs freefall landing and then stomach slide in the same update. Every subsequent one dispatches stomach slide alone. The count includes shared prefixes, especially on the two east histories. It measures individual input changes. It gives no coverage guarantee for arbitrary strings of button presses.

For [the 70 east arrivals](../instrumentation/fast-reset/belly_inputs_windows.csv), replay eight more updates each way. In one branch keep the recorded sticks and use neutral after the suffix ends. In the second, also tap B, Z and C-up together on offsets 1, 3, 5 and 7. That gives **280 fresh presses of the combination**. All 560 paired comparisons match. Each branch uses 415 recorded sticks and 145 neutral continuations. At arrival, 32 histories are on 1404 and 38 on 1389. Across all 1,190 sampled updates including both continuations there is one stomach-slide dispatch per update and four ground quarters. The post-update timer is five, health 2176 and water level −11000. The slide flag stays set. Neither an attack flag nor an object collision mask remains set. The button combination changes the input bits as expected, so the result cannot be explained by the calculator losing the presses.

Three extra comparisons use the [proposed grab sticks](ledge-lead.md) on the very next update, which can differ from the recorded continuation. For example, the recorded stick after 6688 is (39, 62). The grab calculation uses (−7, −79). Each comparison starts at its own controller arrival with A still held.

| After sample | Stick on next update | Stick alone and with B, Z and C-up |
| ---: | --- | --- |
| 6688 | (−7, −79) | Same movement, stomach slide on 1404 |
| 6689 | (16, −72) | Same movement, stomach slide on 1404 |
| 6743 | (32, −68) | Same movement, stomach slide on 1404 |

These six outcomes print separately from the 1,190-row table.

## Could a last kick supply the missing speed?

There is a subtlety in the source. In `interaction.c`, `check_kick_or_punch_wall` can respond to a leftover attack flag even with an empty object mask. A detector hit in stomach slide would set signed forward speed to −48. The special switch to moving punch requires the action to be punching. In `mario.c`, `mario_set_forward_vel` replaces both horizontal components with the facing vector times the new speed. **The −48 replaces the old speed. It cannot add 48 to it.** This active-kick case is a source reading and a numerical bound. Rocq executes the inactive detector path.

The [speed calculator](../instrumentation/fast-reset/belly_speed.py) now checks all 4,096 facing bins. I corrected the earlier sine and cosine pairing, which stopped at 3,072 pairs because the sine reader returns just one period. Wrapping the last quadrant confirms the earlier reflected norm bound below 93. The replacement by −48 gives a stored norm **below 49**, including the component and norm rounding allowances. Under the ordinary speed and road assumptions the first movement still falls well inside the 26-cell bound. Exceeding 44 intended cells in one quarter requires more than 175.99 speed on at least one axis before wall correction.

The [cuboid check](../instrumentation/fast-reset/belly_refresh.py) keeps the actual 70 starting observations in 45 X/Z cells. It allows the replacement before any slide update, even repeatedly. It widens the initial speed allowance from 46 to 50 and then grants four additional units per update up to the previously checked cap. This increases the first intended movement allowance from 13 to 14 cells per axis per quarter. The velocity replacement is the only extra effect admitted. The wall corrections and support lookups are still recalculated after every move.

**No drop or exceptional support appeared in 32 quarters.** After update seven the possible cells still fit entirely inside the search region. On update eight the widened result spans X [−6456, −5855] and Z [−2546, −1190]. The overestimate includes 31,822 endpoint cells past the downhill boundary. These cells need not be controller reachable. This is the limit of the calculation. It covers the proposed fifth- and ninth-quarter grabs with room to spare. It cannot settle a longer retreat and return.

A useful next question is whether Mario can arrive **already airborne** from another support, with enough vertical clearance to reach the rail. Pressing a new combination when the feet are still planted at 6688 is a poor target.

## Reproduce

Use the PSS project directory and the [continuous input history prerequisites](belly-inputs.md). The default calculator command checks the 70 arrivals and the paired continuations. The second command covers the four climbs. Use `--approach` in place of `--buttons` for just the unmodified climbs.

```powershell
$jp = '../../SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
& $jp -B instrumentation/fast-reset/belly_poll.py --rows build/belly-interrupt-rows.csv
& $jp -B instrumentation/fast-reset/belly_poll.py --buttons
python -B instrumentation/fast-reset/belly_speed.py
python -B instrumentation/fast-reset/belly_refresh.py --windows 12 --growth --kick
```

The joint audit passed for the main theorem and all three new theorems. Each used the six allowed foundations. The audit found no proof holes or link problems and included 238 of 238 modules in the main import closure. These checks concern the local claims above. The calculator and controller observations remain separate evidence.

Run the joint audit in Ubuntu from this directory. Two initial joint builds exhausted memory. Referring to earlier definitions by name instead of adding local module aliases reduced the largest new compiled file from 45,488,399 to 2,666,661 bytes. The memory limit stayed at 6,815,744 KiB.

```bash
OCAMLRUNPARAM=o=8,i=524288 bash pipeline/discipline-check.sh \
  --build-timeout 1500 --assumption-timeout 1500 \
  PSS.Proofs.MainTheorem pss_speed_boundary \
  PSS.Proofs.BellyCancels belly_cancels_checked \
  PSS.Proofs.BellyInterrupt belly_interrupt_checked \
  PSS.Proofs.BellyContact belly_contact_checked
```
