# The late turn over 1541

**[Follow-up on quarter one](pin-shift.md)** Changing three of the last five air inputs in the calculator brings the pair forward to quarter one. The new movement bounds explain why the additional wall contact still matters. The JP results below refer to the original inputs.

**We can make the turn. We can also land at the exact spot where the box-star replay works. Those are still two separate runs.** In both I used JP Wafel, Kieran’s opening and inherited A. The castle approach is prepared outside the level. From the PSS window warp onward the game gets controller inputs only. No new A press occurs.

[Rory’s guardrail](rory-pin.md) · [Working pickup from supplied freefall](pin-landing.md) · [JP replays](../instrumentation/fast-reset/pin_arch_jp.py) · [Rocq](../proofs/PinLate.v)

## How much can we turn at the arch?

Mario rolls out onto the crossbar at sample 517. That leaves very little room to turn. Here are three ways off the downhill edge. Each enters freefall **above 1541**, moving west and downhill, and lands on 1541.

| Inputs after the rollout | Drop sample | Forward speed at drop | Facing | Landing sample and speed |
|---|---:|---:|---:|---:|
| Z and (−23, 120) immediately | 518 | +79.159 | −31773 | 536 at +47.127 |
| Walk with (−105, 127), then (−100, 127) | 519 | +47.000 | −27165 | 536 at +49.550 |
| Shift the rollout east, center once, walk along the beam and turn off it | 534 | +14.840 | **−24368** | 551 at **+30.747** |

The two walking updates change facing by 2048 each. The first caps +78.541 at +48. The second costs one more unit. On the precise line the neutral poll instead spends all +79.845 at once. The longer walk lets Mario build back some speed and choose the heading exactly. This improves on the [short walk and crouch slide](../instrumentation/fast-reset/pin_late_inputs.md) that landed at +25.010. His new landing is at X 1927.884, Z −2046.768, still well uphill of the corner.

## What if we match the landing instead?

The [calculator](../instrumentation/fast-reset/pin_arch_fit.cpp) matched the last five sticks to the coordinates of the closest working pickup. All eight candidates reproduced the **exact three binary32 coordinates** in JP. For the fastest of those eight, use [the crossing](../instrumentation/fast-reset/rory_upper.md) through 518, Z with (19, −89) on 519, then (58, 15) through 532 except for (58, 14) on 524. Finish with (32, 28), (52, 20), (32, 26), (44, 14) and (−16, 65). The stick changes the direction of travel in freefall. The facing stays fixed.

| At touchdown | Controller approach, sample 537 | Successful supplied approach |
|---|---:|---:|
| Floor and action | 1220, freefall land | 1220, freefall land |
| X | 1462.2501220703125 | 1462.2501220703125 |
| Y | −1942.40576171875 | −1942.40576171875 |
| Z | −2784.9384765625 | −2784.9384765625 |
| Forward speed | +54.159672 | +301.628540 |
| Facing | −28708 | −24368 |

The controller arrival is **247.469 slower and 4340 yaw units (23.84°) off**. This is a comparison to one success. Neither number is a global requirement. The controller arrival also has a different incoming velocity vector and fall history.

I tried all 65,536 raw stick pairs on sample 538 with A held and no extra buttons. The largest downhill Z component recorded after the update was 51.006245 at (61, 64).

* **49,116 launched.** They touched 894 twice and missed 1050. For example, (−127, −30) gives airborne butt slide at +53.803. The first wall contact happens at Z −2808.961. For that one launch, all 65,536 stick pairs on the following poll gave four more contacts with 894 and backward air knockback.
* **16,420 stayed grounded.** They caught 894 and then 1050 three times. With (8, 112) the pair first acts at Z −2810.111 and Mario finishes on 1584 at +55.089. The side wall keeps returning him to the road.

Getting the same walls in the same order can be misleading. On the working line the pair acts on **quarter one** and Mario launches on quarter two. On the slower (8, 112) line the pair acts on **quarter two**. The first quarter never reaches the side wall.

## Why the first quarter matters

Rocq checks the [corner calculation and late turn](../proofs/PinLate.v) for both the JP and US meshes. Wall 1050 ends at Z −2810. From this exact touchdown, the first slide quarter must cover just over 25 units downhill before it can reach that wall.

* For an uncorrected quarter on 1220, the down-slope **Z component** must exceed **100.70** in magnitude to reach 1050’s projected extent with 0.01 tolerance. The slide velocity on the (8, 112) run has Z component −50.596. It takes two quarters.
* To go past the smaller front-wall check in the same way as the [reference timing](pin-landing.md#what-the-calculator-and-proof-establish), requiring a first proposed Z at or below −2834 plus 0.01, the bound rises to **197.17**.

These are necessary component bounds for those particular events. The second does not apply to every way of touching 1050. The proof uses the binary32 slope and quarter-step operation, exact initial Z, a finite magnitude in [0, 512] and a directional coefficient in [−1, 1]. It assumes no intervening Z correction. It does not derive the slide velocity from every possible controller input.

## Can the faster returns turn late?

On the +304.384 floor 982 return, Mario already moves west. The trouble is the other axis. He is moving **uphill** at +279.947 in Z. On the next poll the stick can change velocity without changing his facing. Even the best raw stick still has +274.544 uphill velocity in ordinary freefall. B selects a slower dive. Z spends the speed on a ground pound.

* The [JP input checks](../instrumentation/fast-reset/pin_late_inputs.md) tried 17,230 schedules across eleven returns, including changes before the fall. None changed action or motion by takeoff. All 262,144 single-poll stick and B comparisons on two westward drops still moved uphill.
* The [forward calculator](../instrumentation/fast-reset/pin_after_drop.md) found 72,499 first drops at sufficient height with speed magnitude at least 290 among 402,571 archived starts. All the corresponding freefall boxes travel uphill and outward until below Y −2024. No box touches a wall or lands first. This assumes first-person deceleration to the first drop, followed by the listed dry air actions. The archive includes repeated paths.
* The [backward calculator](../instrumentation/fast-reset/pin_turn_geometry.md) looked for a collision into the fast fall. One update before the closest supplied start, Mario would already need X 2386.38–2400.26, beyond the road’s X 2275 edge. No compatible last wall push appeared in the screened paths. A separate check went straight to the landing, including other timings and up to 128 yaw units either side of −24368. None of the 116 ordinary drop and rebound timing cases had possible support. Those cases assume uninterrupted movement and the listed vertical speeds, with no extra impulses or vertical corrections. This is calculator evidence.

## What the late-turn proof covers

For fixed yaw −24368, speed +290 through +350 and independent sideways speed up to 10 either way, Rocq bounds each ordinary uncorrected air quarter by 50 to 65 units west and at least 48 downhill. The weighted coordinate 104X − 100Z cannot increase. That limits the wall positions that could feed the flight, regardless of earlier turns.

| Window | X | Z | Maximum remaining quarters from the stated support |
|---|---|---|---:|
| Three supplied freefall starts | 2172…2200 | −2126…−2097 | 2 |
| One update before their landings | 1514…1521 | −2736…−2729 | 15 |

The support bound assumes live projected support at Y ≤ −1450, at most one extra unit east and one uphill before the counted leg, and no later correction. Starting at zero vertical speed needs 16 or 20 ordinary air quarters to get to −16 or −20, and 28 or 32 to reach −28 or −32. Neither window has that much space at the requested facing. The arch at Y −1370 lies above this support bound.

The separate last-wall theorem screens 606 static walls per edition. It assumes a projected point (x, y, z) with y ≤ −1450, and an exit (X, Z) with 104(X−x) − 100(Z−z) ≤ 16000. If z ≤ −2810 it allows up to 70 uphill. If x ≤ 1456 it allows up to 56 east. For walls 1182 and 1302 it requires X in [2274, 2426], Z ≥ z−1, and y ≥ −1846 for the first window or at least 12 remaining quarters. At 14 or more it requires y ≥ −1840. These are hypotheses about the actual wall test, including any combined corrections. No such last wall followed by the stated freefall can feed either window.

**Decision.** Stop spending time on the stick after the archived fast drops. Keep the controller touchdown as a comparison for new approaches. Screen for a different landing or quarter of contact, or a turn while Mario still has ground control. A candidate should demonstrate both the first 894 and 1050 contact and a clean following air update before spending time on a full flight. A controller-only box star from normal entry remains open.

## Reproduction

From the workspace root use the existing JP Wafel Python.

```powershell
$repo = 'reference-sm64-wmotr-abc-proof'
$python = "$repo/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe"
$tools = "$repo/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset"
& $python -B "$tools/pin_arch_jp.py" --sticks --follow
& $python -B "$tools/pin_late_inputs.py" --upper
& $python -B "$tools/pin_late_inputs.py" --menu --sticks
```

In the PSS proof directory, use Ubuntu-24.04 for the calculator and Ubuntu for the audit.

```bash
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/pin_arch_fit.cpp -o build/pin_arch_fit
build/pin_arch_fit
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.PinLate pin_late_checked
```
