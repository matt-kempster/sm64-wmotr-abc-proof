# Prepared slide pickups below +306

**The JP game launched Mario through nim’s T11 overlap at +305.98699951171875 and he collected the box star 174 updates later.** This worked with both a butt slide and a stomach slide, each with A inherited. The [replay](slide-components.py) supplies position and slide velocity inside PSS. No controller-only route to that state is known. nim identified the overlap and Kieran made the reference recordings.

The [facing-table minimum](../../docs/t11-facing.md) of +306.0458984375 for this strict corner and corrected X ≥ 919 applies when velocity comes from signed speed and facing. The slide update handles horizontal components individually. It writes the movement velocity and calculates the rounded speed before limiting the stored slide components for the next update. The resulting launch speed is **0.05889892578125 lower**. The starting speed for these tests is higher than either launch speed.

## What the controller supplies

* **Butt slide.** Use the [656-input approach](../lower-t11/verify.py) from the normal window warp after the prepared castle approach. The controller reaches floor 1511 at X 996.441162109375, Y −2369.207763671875, Z −5618.74169921875. Mario is already butt sliding at +42.00053024291992 with yaw −14109. An unchanged neutral update gives four pushes from 1038 and +42.413601. The new preparation retains the controller action, facing and camera, shifts X by −3.441101 and Z by +4.741211, supplies the new height and floor and changes the incoming slide velocity.
* **Stomach slide.** Reuse the [earlier prepared deceleration sequence](verify.py) through tick 26, including its modified approach inside PSS. Supply the same position, floor and slide velocity as above and change the action to stomach slide. The previous facing −14480 stays unchanged.

For both, supply floor 1510 at **X 993.00006103515625, Y −2369.000244140625, Z −5614.00048828125**, with cached floor height equal to Y. Supply forward speed +311.25 and the incoming slide components in the table. From this point onward only controller inputs are used. The launch uses neutral stick.

| Value | Decimal | Binary32 word, unsigned decimal |
| --- | ---: | ---: |
| Incoming slide X | −305.8602294921875 | 3281579548 |
| Incoming slide Z | +57.67224884033203125 | 1114026082 |
| Incoming speed | +311.25 | 1134272512 |
| Movement X on the launch | −300.960968017578125 | 3281419009 |
| Movement Z on the launch | +55.231693267822265625 | 1113386305 |
| Speed on the launch | +305.98699951171875 | 1134100054 |

The two exact components have Euclidean length about 305.987000069. The speed field is rounded. Both actions give yaw −14490. The first and only movement quarter reaches the upper query at **X 919, Y −2309.000244140625, Z −5600.419921875**. Wall 903 pushes first and 1034 immediately follows. Mario leaves at X 919.00030517578125, Z −5597.5791015625 over the death floor. The butt slide enters airborne butt slide. The stomach slide enters freefall.

## Can the incoming slide velocity come from a single speed and heading?

**Yes, at the same rounded launch speed.** A third prepared pickup keeps the controller butt-slide action and camera on sample 656. Supply the same strict position and floor, then +307.640472412109375 with facing and slide yaw both −14224. Use the corresponding binary32 sine and cosine products from the JP table for the incoming slide components, as in `mario_set_forward_vel`. On launch use stick **(15, 59)** instead of neutral.

The resulting movement X and rounded speed equal the values in the table. The movement Z word rises from 1113386305 to **1113386312**. Rounding gives the same pre-push coordinates, corrected position and launch yaw. The same butt-slide continuation collects the star with inherited A. This demonstrates that selecting arbitrary components separately is unnecessary for *this rounded launch speed*. How to generate the supplied starting position, speed, facing and slide yaw together from controller input remains open.

## The finish and adjacent controls

All three preparations land on floor 1033 two updates later. Use the first 59 sticks in the verifier for the butt slide, then the remaining [delayed inputs](../lower-t11/finishes.csv). The stomach slide uses the delayed inputs with the third stick changed to (−98, −61). With A inherited the box breaks on update 62, the box’s child appears on 71 and the [observer](../fast-reset/controller_observe.py) identifies that same star as Mario’s used object in action 0x1904 on 174. With A up all three approaches still land but miss the box with the same sticks.

Reducing the magnitude of the supplied X component by one binary32 step loses the 903 contact. Reducing the supplied Z component by one step gives movement Z word **1113386304** instead of **1113386305**. The two contacts still occur and the rounded speed remains identical. They leave X **918.99981689453125**. The next update has a single push on 903 over the death floor. With inherited A and no other buttons, the next update gave that same single push over the death floor for **all 65,536 raw stick pairs in each slide case**. This checks one update at these two supplied arrivals. It leaves other button choices, approaches and later recovery open.

The replays demonstrate attainable continuations from supplied game states. They cannot establish an unrestricted speed minimum or prove that every successful path needs these starting coordinates, contacts or corrections.

## Reproduction

Run the first command for both butt-slide preparations. The second also tests the stomach slide with Kieran’s local opening. Both use the [guide’s PowerShell variables](../../docs/guide.md) and compare inherited A with A up.

```powershell
& $python -B "$pss/instrumentation/contact-306/slide-components.py"
& $python -B "$pss/instrumentation/contact-306/slide-components.py" $movie --sweep
```
