# Steering at speed in Princess’s Secret Slide

The [390-unit comparison](steering-390.md) adds controller-confirmed walking, braking, kick and rollout examples. The earlier +499 result holds for a fixed dive landing. Changing the landing stick as well gives +512. The new Fixed Camera setting expands the exact angles available from one position within the existing walking bound.

**Classify the action before searching the walls.** A missed heading can mean an unavailable action, an impossible integer angle, insufficient speed on the next update, or good velocity absorbed by a wall. Check the action flags and final collision result before applying an angle or speed exclusion.

The [writer inventory](technique-index.md#facing-changes-by-access-condition) classifies 76 direct writes across 59 functions. The [controller guide](techniques.md) gives the inputs, and the [1201 study](yaw1201.md) defines the two example orders. The 0.5× comparison inherits A before the normal PSS window warp. The 0× comparison keeps A up. Both can use fresh B and Z. A castle approach can be prepared. Nothing in the controller checks assigns Mario an in-stage position, action, velocity or yaw.

## Which families can we set aside?

| Candidate | Decision | Evidence and limit |
| --- | --- | --- |
| One ordinary walk on the five-turn order from yaw 0 | Exclude for the entire +20560…+20575 band | [Rocq](../proofs/Yaw1201.v) requires at least 2158 total change, even with edits between turns. One walk has at most 2048. |
| One ordinary ground-slide adjustment on the 13-turn order from −7498 | Exclude exact +20560, +20566, +20571 and +20575 at all 14 placements | [Rocq](../proofs/YawCosts.v) assumes ordinary guarded turns, one slide whose vector yaw comes from the game arctangent table, and no other facing change. Twelve other values in the same movement bin survive an angle-only check. |
| Ordinary walk on a positive 300-speed leg | Exclude as continuous fast transport through that walk on a flat floor | The walking update caps the positive scalar at 48 before slope effects. This excludes the positive walk immediately after 783. A B or camera transition that skips the walk update is a different case. |
| Air lateral control alone from facing +20156 | Exclude a direct velocity match to the +20560 ray at positive forward speeds 290…1000 | [Rocq](../proofs/YawDynamics.v) allows any side component from −10 to +10. A different contact position or a later turn remains possible. |
| One airborne butt-slide turn of at least 404 units with no speed loss | Exclude on the high-speed air-turn expression | [Rocq](../proofs/YawDynamics.v) gives loss greater than 0.4 forward or 1.4 backward for the stated range and rounding conditions. It does not exclude paying that cost. |
| Turnaround helper, ordinary ledge hang or release, steep-floor push, ground pound, hard knockback | Exclude as uninterrupted high-speed transport once the stated speed assignment executes | Source review below. An earlier action change, an edge push without that action, or a later recharge is separate. |
| Steering the original short line with the tested buttons around 783 or 1201 | Deprioritize those precise inputs and starts | 420 JP substitutions left all eight subsequent movement and action observations unchanged. Other timings and histories remain open. |
| Sign alignment, early ground-step returns, glances, airborne landings | Keep separate | These can violate the hypotheses of the ordinary turn or speed calculation. The [prepared sign read](sign-access.md) kept −350. Reaching it at speed remains open. |

The cutoff of 306 used in controller comparisons is a screening value from earlier finishes. It is neither a proven global minimum nor a required speed on every prefix. The positive 1201 comparison has +298.125092. The prepared pickup uses +329.776733, a difference of 31.651641 at that contact, plus a further supplied yaw near 1041.

## The 404-unit correction

The standard order is 770 → 779 → 770 → 779 → 783 → 1129 → 1209 → 1054 → 1156 → 997 → 1195 → 1014 → 1201. From −7498 facing with negative speed it exits with +20156 at positive speed. Each remaining reflection reverses the sign of a correction. Aiming for +20560 requires **−404 before 783 and +404 after it** at the adjacent checkpoints.

The old 512-unit test was only a range test. An ordinary slide adjusts facing by a full 512, leaves it unchanged, or aligns it with or opposite to the updated slide vector. For a partial turn the final angle must therefore occur in the octants of the arctangent table. [YawCosts.v](../proofs/YawCosts.v) checks the JP and US assignment from the slide velocity components, proves the discrete restriction and checks all splits of this order using the generated tables and guarded inverse. The proof admits the table's entire angle set. It does not require a stick to generate the vector. It also checks an angular witness from −7498 using slide yaw +24864 to give −7904 and an exit of **+20562**.

These are the [calculator](yaw-costs.py) results for sign-preserving edits. Each row assumes the original turn order survives. The numbers in the last column are the possible final facings after 1201 from a single ground-slide adjustment at that point.

| Position in order | Speed sign | Exact correction | Surviving final facings in the movement bin |
| --- | --- | ---: | --- |
| Start or after either 779 | − | −404 | 20562, 20568, 20573 |
| After either 770 | + | +404 | 20562, 20568, 20573 |
| After 783 | + | +404 | 20562, 20568, 20574 |
| After 1129 | − | −404 | 20565, 20574 |
| After 1209 | + | +404 | 20561, 20570 |
| After 1054 | − | −404 | 20563, 20568, 20574 |
| After 1156 | + | +404 | 20562, 20567, 20572 |
| After 997 | − | −404 | 20562, 20572 |
| After 1195 | + | +404 | 20569 |
| After 1014 | − | −404 | 20564, 20570 |
| After 1201 | + | +404 | 20565, 20574 |

Immediately after 783 the three candidate corrections are +406, +412 and +418. These lead to slide vector yaws −25434, −25428 and −25422. An exact +404 turn would need −25436, absent from the table. The fact that +20562 and +20560 give identical sine and cosine lookups does not guarantee the same later reflection or pickup.

**Correction to the earlier five-turn example.** The unrestricted equation gives `slide 7400 7290 = 7290`. The calculator finds that +7290 is absent from the arctangent outputs. The example with that final slide cannot be treated as a physical vector choice. Reversing the order is arithmetically possible. A slide vector yaw of −24576 moves facing +9448 to +8936, then an ordinary walk aimed at +7290 is within range. Access to both actions at that speed and position remains open.

## Action and speed reference

The source locations below refer to `reference-sm64-decomp/src/game`. “Moving”, “airborne”, “automatic”, “stationary” and “cutscene” refer to the corresponding `mario_actions_*.c` files. Numbers refer to scalar forward speed unless explicitly specified. Each line describes the branch reached after its earlier tests.

| Action or event | Controller access | Direction and speed effect |
| --- | --- | --- |
| Ordinary high-speed walk | Reach the walk update with analog input before the camera, slide, B or Z paths take over. On slide terrain the above-slide condition usually preempts a walk below normal Y 0.9998477. | Camera-relative aim changes facing by at most 2048. For −1000…−290 the JP/US checked binary32 addition moves speed toward zero by 1.099…1.101. Positive speed is capped at 48 before slope acceleration. Moving 438–477, 777–836 and mario.c 573–632. |
| Sidestep, first-person and braking | With a wall and absolute wrapped facing difference below 0x71C8, the sidestep stores wall yaw plus 32768. Entering braking with action state 1 restores it. Use a nonzero stick to leave standing against the wall before a stationary stop. | The push path caps positive speed at 6 and can retain a large negative speed. This resets facing independently of the walk turn limit. Deceleration with first-person set skips normal steering. Braking has a distinct B check after slope deceleration. Moving 501–516, 670–708, 1035–1115 and stationary 487–510. |
| Ordinary reflection or glancing push | On very slippery deceleration get a final ground wall result. The ordinary glancing interval is 10922…21845 inclusive in absolute wrapped yaw. | The ordinary turn reflects facing and reverses the sign of the remaining speed. A glance can move Mario without turning him. A hit on a different floor class can stop him. The tested fast deceleration normally spends one unit per update. |
| First ground slide | Enter butt, stomach, crouch or dive sliding with the right floor and preceding action. | Speed depends on slope, stick and loss factor. Current velocity can exceed 300 before the stored vector is capped to 100. A slippery slide-wall response uses slide yaw and 0.9 times the stored magnitude with a floor of 4. A stored 100 then gives 90. Moving 158–217 and 1385–1406. |
| B during crouch sliding | The above-slide branch wins first. Otherwise fresh B at signed speed at least 10 selects slide kick. Below 10 it requests moving punch, which can give a held-A kick. | Slide kick starts with Y 12 and at least 32 forward. A fast positive entry is preserved at setup. The first descending landing can bounce. The later slide-kick-slide rollout requires a fresh A edge. Moving 1452–1495, mario.c 875–884 and airborne 1580–1628. |
| Dive and B rollout | From walking, B with speed ≥29 and stick magnitude >48 can dive. Freefall B takes priority over Z. On dive slide with above-slide clear, fresh B can roll out immediately. Stomach slide requires timer 5 and the appropriate floor. | Dive setup gives min(v + 15, 48). A positive charge is lost, while a large negative charge loses about 15 magnitude before air control. Dive-slide B selects backward rollout at nonpositive speed. Delay by one slide update to steer, then escape the stored cap. Moving 484–498, 1520–1565, mario.c 856–861 and airborne 525–549. |
| Punch and jump kick | First eligible moving punch with A down can become a jump kick. A up takes a different punch path. Stationary neutral B after a landing has separate behavior. | Negative moving punch adds 8 toward zero before slope effects. Jump kick sets Y 20 and uses air steering without a facing turn. An actual wall hit can set speed to zero. Moving 839–870 and airborne 1631–1659. |
| Freefall, kick, dive or rollout air control | Aim the stick during an update using the helper without a turn. | Lateral velocity can change by up to 10 relative to the facing axis. The helper does not turn facing. Use this to move the next contact, including the final air stick before a landing. Airborne 215–251. |
| Airborne butt slide | Leave the floor in the butt-slide air action with analog input and no horizontal wind. | This helper directly rotates facing. A descending landing with action state 0 and normal Y ≥0.9848077 can bounce. Inherited A can preserve rise. [Direct steering works above 100](air-butt-access.md). Access above 300 remains open. Airborne 186–213 and 1435–1460. |
| Freefall landing | On a moving landing at negative speed try neutral and nonzero sticks separately. Distinguish the subsequent landing-stop action. | [Three neutral updates](neutral-position.md) carry ±10 sideways with identical speed and facing. Nonzero analog rebuilds it and applies 0.98 scalar friction on a nonslope. Landing stop can zero out on the next neutral poll. Moving 321–347, 1722–1749, stationary 839–901. |
| Other direct resets | A turn-around animation can directly copy intended yaw at low speed. Ledge grab or climb down can snap to the wall. The steep-floor push chooses floor yaw or its opposite. | Turnaround copy uses +8 or flips a positive speed below 18. Ordinary ledge hold stops, let-go sets −8. Steep push sets ±16. An inherited hold cannot supply a fresh wall-kick or side-flip press. Moving 94–135, 961–1011, automatic 490–651, mario_step.c 158–169, 223–227, 384. |
| Hard air collision and knockback | Use the final air-step result, including any landing override. | A fast freefall hit can show reflected speed before backward air knockback sets −16. Jump kick and rollout wall hits stop. Ground knockback normally clamps to ±32 before slope effects. A glancing push, earlier action change or landing is separate. Airborne 371–443, 1097–1166, 1309–1460 and moving 1605–1626. |

### Coupled speed and turn limits

[YawDynamics.v](../proofs/YawDynamics.v) checks the generated walking addition and cap, the two air control expressions, approach constants, drag assignments and the call from airborne butt slide. It bounds the arithmetic of the selected branches. These syntax and numerical checks do not establish that a full input history reaches them.

With normalized magnitude m in [0,1] and intended yaw relative to facing d, the yaw term is 512 × sin(d) × m and the forward term is 1.5 × cos(d) × m. The controller cannot maximize both. Across all 4096 generated JP and US direction entries, either the absolute sine is at most 25/32 or the absolute cosine is at most 5/8. If an unwrapped change is at least 404 in magnitude and differs from the computed yaw term by at most two units, the computed boost is between −0.94 and +0.94. The two-unit tolerance is an explicit premise.

For speeds of magnitude 290…1000, the checked expression first moves toward zero by 0.35, adds the boost, then subtracts 1 on the positive branch or adds 2 on the negative branch. The resulting loss exceeds 0.4 or 1.4 respectively, including the binary32 arithmetic bounds. This concerns one turning update before subsequent wall effects.

For the separate no-turn helper, the generated +20156 facing and its lateral axis give **21 X + 50 Z > 0** for all forward speeds 290…1000 and side components in [−10,10]. Every positive multiple of the +20560 table direction gives **21 X + 50 Z < 0**. Thus even the best direct air vector at +298.125 cannot match the required ray. The separation applies before collision displacement.

## Controller checks

The [action comparison](../instrumentation/fast-reset/action_costs.py) restored each checkpoint before replacing up to four controller polls and resuming the original schedule. Fifty-two starts on ten schedules, 30 choices and two A histories give **3,120 branches and 24,960 post-update observations**. On the short approach, the 30 choices at each of 3651–3656 and 3688 changed neither action nor movement in the next eight updates on either history. This covers the original 783 and 1201 contacts only.

The stricter comparison asks how many branches differ in facing from the original at the indicated update while keeping absolute forward speed, XZ velocity magnitude and actual XZ displacement all ≥306 at every update through that point.

| History | First | Second | Third | Fourth | Fifth through eighth |
| --- | ---: | ---: | ---: | ---: | ---: |
| Inherited A | 107 | 65 | 46 | 17 | 0 |
| A up | 84 | 108 | 46 | 17 | 0 |

Counts include coincident inputs. They can increase when facing first differs on a later update. This strict comparison rejects intentional wall alignment, short quarter steps and brief slowdowns even when a later recovery is useful.

### Crouch slide followed by braking

On the turn prefix at 3627, Mario is walking at −361.783844 facing −1646. At 3628 the complete Z plus C-up grid of 65,536 raw sticks per A history gives the same split for both histories. There are 19,234 crouch slides, 46,077 crouching outcomes and 225 standing against a wall. The slide offsets take 28 values from −512 through −248. Only −405 and −415 fall in the required magnitude band 404…419. **Both have the wrong sign immediately after 783.** They could help elsewhere with an odd number of ordinary turns left.

For (−127, −116), the −405 edit gives −2051 facing and −352.021790 speed with just 138.933 travel. Center on 3629 gives braking at −350.621796 with 356.220 travel, then −349.717468 with 348.131 travel. The fastest representative of each offset kept facing and reached at least 306 on all three measures on the first centered braking update. With fresh neutral B instead, A up retained all 28 through moving punch. Inherited A produced freefall land by the end of the update and only four representatives met the same three thresholds. The useful A history depends on the transition.

### Neutral input can preserve or destroy a charge

The [landing comparison](../instrumentation/fast-reset/neutral_landing.py) uses the backward rollout through 3619, stick (−127, 0) on 3620 and neutral B on 3621. The earlier freefall-land stop loses speed with (7, 0) and walks at approximately −336.7 with (8, 0). Fresh neutral B gives a −335.447 kick with inherited A, or a +10 stationary punch with A up.

For the held continuation, use (0, 127) on 3622–3630, aim (−127, 0) on the final airborne poll 3631, then compare the following three inputs. These observations use the same facing −32269.

| Stick on 3632–3634 | Action on 3634 | Speed | X on 3634 | Fresh B on 3635 |
| --- | --- | ---: | ---: | ---: |
| (7, 0) | Freefall land | −323.819427 | −5240.686523 | Jump kick at about −321.469 |
| (8, 0) | Freefall land | −304.776276 | −5268.221680 | Jump kick at about −302.426 |

Neutral retains 19.043152 more speed magnitude. It keeps (vx, vz) = (24.266321, 323.031097), yet the wall holds Z at 6475. Each update gains only 24.265625 X. Changing only the 3631 aim to (+127, 0) with the neutral continuation shifts final X by **70.71875**. This is a confirmed position adjustment without a facing change. A fourth neutral poll stops the line. The script also compares 30 alternatives at the earlier landing on both histories and four held-A approaches to the later landing.

## Cases to keep outside the ordinary reflection model

* **Ground step before the angle test.** In `mario_step.c` 275–316, a missing floor or insufficient ceiling clearance can return the stop-quarter wall result after assigning the upper wall, before testing the glancing interval. `include/sm64.h` 71–73 maps that result to the ground hit code. With a wall, very slippery deceleration could reflect despite an otherwise glancing normal. With no wall, the helper can reverse speed while keeping facing. [Three prepared PSS turns](exceptional-ground.md) have incidence 17768. Their height access remains open. A proof for ordinary guarded turns cannot reject these cases.
* **[Entrance sign](sign-access.md).** A fresh B works with inherited A or A up at +6. A prepared −350 read allowed four walking directions at −348.900 after dialog. A neutral stick lost the speed. The solid sign requires a closer approach than the text hitbox. Rocq bounds the last walking step and all 69,444 prepared fast approaches missed the read.
* **Object and environmental turns.** No rotating collision platform, damaging enemy, shell, pole, water area or hangable ceiling was identified in the normal PSS placements. A rotating display alone does not supply platform rotation. The [source index](technique-index.md) lists these separately from demonstrated controls.
* **Box interaction.** A fast transport action may still need an exit before the box. In `interaction.c` 27–45, 182–244 and 1435–1457 the breakable mask 0x8F excludes slide kick (0x10) and a fast attack (0x20). A dive or attacking slide already classified as a fast attack cannot rely on the fallback hit from below on that same poll. An eligible airborne hit from below, an active punch, kick or trip in range, or a ground pound has different conditions. A successful punch, kick or trip applies recoil of −16 airborne or −48 grounded. Confirm the target box's own child as in the [route inventory](t11-routes.md#how-to-read-the-evidence).

## Reproduction

From the workspace after building PSS, use the local Wafel runtime and Kieran's opening. nim identified T11. The [controller calculator](wall-orders.md#searching-controller-inputs) has three saved comparisons named **Crouch slide · −405**, **Landing · stick 7** and **Landing · stick 8**. They use the live 30-choice movement menu. Their windows differ from the standalone comparison.

```powershell
$fork = 'reference-sm64-wmotr-abc-proof'
$pss = "$fork/PSS-Coq/less-than-one-a-press"
$python = "$fork/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe"
$study = "$pss/instrumentation/fast-reset"
$movie = 'build/pss-tyler/into1044/fast44.m64'
& $python -B "$study/action_costs.py" $movie --grid
& $python -B "$study/neutral_landing.py" $movie
python -B "$study/techniques.py" --check
python -B "$pss/docs/yaw-costs.py" --check --bin
python -B "$pss/docs/yaw-costs.py" --start 0 --target 20560 --walls 1135 1007 1204 1015 1201
```

The last tool takes a list of ordinary turning wall IDs in order. Add `--positive` for a positive initial speed sign and `--bin` for all 16 angles in the target's movement bin. It prints one vector witness per angular possibility using generated JP and US arctangent data. It stops if the unedited prefix is already blocked. It does not simulate stick access, speed retention or contact geometry.

For the Rocq checks, run in Ubuntu from the PSS project directory.

```bash
bash pipeline/discipline-check.sh --full-build --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.YawCosts yaw_costs_checked PSS.Proofs.YawDynamics yaw_dynamics_checked
```

Both modules are connected to the [capstone](../proofs/MainTheorem.v). The action catalogue, controller counts and offline angular witnesses are separate evidence. No continuous controller pickup or universal impossibility result is established.
