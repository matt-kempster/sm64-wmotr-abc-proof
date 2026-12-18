# Can Mario read the entrance sign at high speed?

**The dialog can preserve speed and allow a new heading. Getting there at speed from normal PSS entry is open.** A straight, uninterrupted final walking update of 300 or more units cannot make its first contact with the loaded sign on the fourth quarter under the conditions below. I would set this route aside unless a new approach supplies an earlier collision, a different eligible action or a way back to the entrance at speed.

## What actually happened in JP

The [replay](../instrumentation/fast-reset/sign_access.py) uses the [ordinary window warp](../normal-entry/replay.py) after a prepared castle position. The two histories hold A continuously from before the warp or leave it up. Neither adds an A press in PSS. Polls start after the entry helper returns.

* Hold raw stick (−18, +127) for 77 polls. Mario pushes at (3650, 6144, −5194.109375), facing −13102, walking animation 108, speed **+6**. Center the stick and tap B on poll 78 and every fourth poll thereafter until idle on 137. This is the controller result in both histories.
* From the same poll 77 checkpoint, replace **only** signed forward speed immediately before B. Both −350 and +350 persist through the dialog to poll 137, facing −16380 at approximately (3685, 6144, −5180). These are prepared tests. The stored number does not mean Mario travels 350 units on each dialog update.
* From the −350 test, change just the first stick after idle. The four cardinal sticks all walk at **−348.899994**. Centering the stick instead loses all speed. From the +350 control, (0, +127) ends pushing at +6.

| Raw stick on poll 138 | Facing after that update | Signed speed from the −350 control |
| --- | ---: | ---: |
| (0, +127) | −13743 | −348.899994 |
| (0, −127) | +19025 | −348.899994 |
| (−127, 0) | +2641 | −348.899994 |
| (+127, 0) | −30127 | −348.899994 |
| (0, 0) | −16380 | 0 |

A separate inherited-A test moved the preparation one walking update earlier. It supplied 643 nearby starts, 12 headings and 9 speeds from −305 to −380, then used (−127, 0) for that update and B on the next. **Zero of 69,444 preparations read the sign.** The test sets the Mario object's XZ to match Mario's XZ. Leaving the object at its old position had produced a misleading read from a start outside the sign's collision loading radius. The grid restricts positions, headings, walking state and inputs. It cannot exclude every approach.

## Two distances matter

The panel at (3580, 6140, −5180) faces +X and drops to the floor at Y 6144. The text hitbox has radius 150 and Mario's radius is 37. Their centers must be **less than 187** apart horizontally, with vertical overlap. The solid panel walls have a different test. The message panel's collision loads at distance **below 150**. The loader uses the object distance, so the two checks need not use the same position or occur on the same update.

For B to work Mario needs an idle-flag action or walking with a pushing or sidestepping animation (108, 127 or 128), along with both facing checks. Simply passing through the text radius in a run or slide is insufficient. The ordinary pushing speed check caps values above +6. Large negative speeds escape that particular comparison.

Source locations in the decomp are `levels/pss/areas/1/macro.inc.c`, `actors/wooden_signpost/collision.inc.c`, `data/behavior_data.c` (Mario and message panel), `src/engine/behavior_script.c` (panel distance), `src/engine/surface_load.c` (object collision), and `src/game/` files `object_collision.c`, `interaction.c` 1669–1720, `mario_actions_cutscene.c` 496–533, `mario_actions_stationary.c` 20–48 and `mario_actions_moving.c` 670–710.

## What Rocq proves

[SignAccess.v](../proofs/SignAccess.v) is imported by the [PSS capstone](../proofs/MainTheorem.v).

1. On the JP and US generated Clight bodies, the checker finds the button, animation, facing, action, collision-distance and positive-speed cap expressions. None of the talk eligibility, read check or sign action bodies directly selects `forwardVel`. This is a syntax check. It does not follow indirect references or callees. The runs above check the actual dialog behavior on specific inputs.
2. In both static meshes all 1,126 faces pass a separation check. Every triangle whose bounding box overlaps X 3330–3830, Z −5430 to −4930, Y 5900–6500 is flat at Y 6144. No static slope or wall in this box supplies the charge or pushing animation. Dynamic objects, including the sign, are separate.
3. Mario's facing must be in [−30947, −1821] in JP or [−32768, 0] in US for this panel orientation. The JP sine table proves that signed speed at or below −300 projected along an accepted facing contributes **at least +46.875 along X** before other motion. On the front side that points away from the panel. A prior heading or a collision can change the approach.
4. For the last walking update, assume the loader starts within 150 horizontally. Use the rotated wooden panel footprint X [−12, 20], Z [−45, 44] relative to the sign and a probe radius of at most 50. Contact with an X wall requires X in [−62, 70] over that Z span. A Z wall requires Z in [−95, 94] over the original X span. Either probe lies within 98 of the center. The two endpoints are therefore **less than 248** apart. If the planned horizontal displacement has length at least 300, the net correction before contact must exceed **52** units. At 350 it must exceed **102**. The proof counts earlier pushes, any initial position mismatch and rounding in the correction. It uses horizontal displacement, which can differ from the speed display. The panel dimensions and loading radius are explicit inputs to this geometry argument.

The last result excludes a clean full-length arrival with first panel contact in the final quarter. Earlier contacts, early returns, a different animation history and an idle transition still need separate arguments. No global maximum or impossibility of fast sign access follows.

## Reproduce

From the workspace with the local JP runtime already built, run

```powershell
$fork = 'reference-sm64-wmotr-abc-proof'
$python = "$fork/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe"
& $python -B "$fork/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset/sign_access.py"
```

The script writes `reads.csv` and `arrivals.csv` under the PSS project's local `build/pss-tyler/sign-study`. Repeated poll 138 rows start independently from poll 137. Run the audit in Ubuntu from the PSS project directory.

```bash
bash pipeline/discipline-check.sh --full-build --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.SignAccess sign_access_checked
```
